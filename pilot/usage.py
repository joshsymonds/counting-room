from collections import Counter, defaultdict
from datetime import datetime, timedelta
import json
from pathlib import Path
import sqlite3

def report(start, now, jobs, root, all_time):
    if not all_time:
        start = max(start, now - timedelta(hours=4))
    print("Window", start, "through", now)
    names = {job["thread"]: name for name, job in jobs.items()}
    totals = defaultdict(Counter)
    seen = set()
    missing = 0
    for home in ('.local/state/orrery/codex-home','.codex'):
        path = Path.home()/home/'state_5.sqlite'
        if not path.exists():
            continue
        with sqlite3.connect(path.as_uri()+'?mode=ro', uri=True) as db:
            rows = db.execute('SELECT id, cwd, rollout_path FROM threads WHERE updated_at>=? AND (cwd=? OR cwd LIKE ? OR cwd LIKE ?)',
                              (int(start.timestamp()),root,root+'/%',root+'-worktrees/%')).fetchall()
        for ident, cwd, filename in rows:
            group = names.get(ident, 'other root' if cwd == root else 'worktrees')
            try:
                stream = open(filename,'rb')
            except OSError:
                missing += 1
                continue
            with stream:
                for line in stream:
                    if b'"type":"token_usage_record"' not in line[:180] or not line.endswith(b'\n'):
                        continue
                    event = json.loads(line)
                    if not start <= datetime.fromisoformat(event['timestamp'].replace('Z','+00:00')) <= now:
                        continue
                    data = event['payload']
                    key = data.get('response_id') or (ident,event['ordinal'])
                    if key in seen:
                        continue
                    seen.add(key)
                    counts = data['usage']
                    totals[group].update(calls=1, uncached=counts['input_tokens']-counts.get('cached_input_tokens',0),
                                         cached=counts.get('cached_input_tokens',0), output=counts['output_tokens'])
    for group, counts in sorted(totals.items()):
        print(group, ' '.join(f'{k}={v:,}' for k,v in counts.items()))
    print('Unavailable transcripts:',missing)
    print('Includes manual work in scope. Worktree totals may include unrelated workers and omit other directories. Token counts only.')
