"""Manage this project's existing Orrery pilot and dispatch checkpoint questions."""
import argparse
from datetime import datetime, timedelta
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import usage


def orrery(job, args, data):
    env = dict(os.environ, ORRERY_SESSION=job["session"])
    return subprocess.check_output(
        ["orrery", *args], env=env, input=json.dumps(data), text=True, timeout=15
    ).strip()


def listing(job):
    text = orrery(job, ["tool", "cron_list"], {})
    if text == "This session has no orrery cron jobs.":
        return {}
    if not text.startswith("This session's orrery cron jobs:"):
        raise RuntimeError(text)
    return {row.split()[0]: row for row in text.splitlines()[1:] if row.strip()}


def save(path, jobs):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(jobs, indent=2) + "\n")
    tmp.replace(path)


def next_time(now, cron, offset):
    # Avoid a second turn immediately beside a routine wake. The pilot uses
    # explicit minute lists every hour and runs entirely in Pacific standard time.
    minutes = [int(x) for x in cron.split()[0].split(",")]
    for delta in range(2 + offset, 62 + offset):
        candidate = now.replace(second=0, microsecond=0) + timedelta(minutes=delta)
        if all(3 <= (candidate.minute - m) % 60 <= 57 for m in minutes):
            return candidate
    raise ValueError("No gap in director schedule")


def dispatch(name, job, plan, config, review, now, offset, dry_run):
    start = datetime.fromisoformat(config["start"])
    cutoff = datetime.fromisoformat(config["cutoff"])
    slot = int((now - start.replace(second=0)) // timedelta(hours=4))
    due = next_time(now, plan["cron"], offset)
    if now < start or due >= cutoff:
        print(name, "outside pilot window")
        return
    if job.get("slot") == slot:
        print(name, "checkpoint already issued")
        return
    note = (review / "next" / (name + ".md")).read_text().strip()
    if not note or len(note) > 3000:
        raise ValueError(f"Expected a short question in next/{name}.md")
    digest = hashlib.sha256(note.encode()).hexdigest()
    if job.get("digest") == digest:
        print(name, "unchanged question")
        return
    journal = review.parent / ("program-" + name) / "PROGRAM.md"
    if not journal.is_file():
        raise FileNotFoundError(journal)
    prompt = f"""Counting Room checkpoint {slot} · {name}. {plan['aim']}
{config['approach'].strip()}

{note}

Follow {review}/DIRECTORS.md and {journal}. Respect later owner directions, pauses and the {plan['workers']}-worker limit including queued work. Check the latest next/{name}.md in the review worktree. If superseded or already covered, skip this question. Fold it into one ongoing round. Do not duplicate work, publish, push or change schedules. At or after {cutoff:%Y-%m-%d %H:%M} Pacific only preserve progress."""
    cron = f"{due.minute} {due.hour} {due.day} {due.month} *"
    if dry_run:
        print(name, cron, prompt)
        return
    request = {
        "tool_name": "CronCreate",
        "tool_use_id": f"counting-room-{config['start']}-{slot}-{name}",
        "tool_input": {"cron": cron, "prompt": prompt, "recurring": False},
    }
    response = json.loads(orrery(job, ["hook", "cron"], request))
    reason = response["hookSpecificOutput"]["permissionDecisionReason"]
    match = re.match(r"orrery scheduled this job as ([\w-]+)\.", reason)
    if not match:
        raise RuntimeError(reason)
    job.update(pending=match[1], digest=digest, slot=slot)
    print(name, match[1], "scheduled for", due)


def run(args, config, path):
    jobs = json.loads(path.read_text())
    start = datetime.fromisoformat(config["start"])
    now = datetime.now(start.tzinfo)
    review = Path(jobs["review"]["worktree"])
    if args.action == "usage":
        return usage.report(start, now, jobs, jobs["review"]["root"], args.all)
    if args.action == "checkpoint":
        owner = jobs["review"]
        if owner["job"] not in listing(owner):
            raise SystemExit("Review schedule inactive. No checkpoint sent.")
    cutoff = datetime.fromisoformat(config["cutoff"]).strftime("%Y-%m-%d %H:%M Pacific")
    for i, (name, job) in enumerate(jobs.items()):
        if args.program not in ("all", name):
            continue
        live = listing(job)
        plan = config["programs"].get(name)
        jid = job["job"]
        pending = job.get("pending")
        schedule = plan["cron"] if plan else config["review"]
        if args.action == "status":
            print(name, live.get(jid, jid + " absent").split("  prompt ")[0])
            if jid in live and f"  cron {schedule}  recurring" not in live[jid]:
                print("  schedule differs from Nix configuration")
            if pending in live:
                print("  checkpoint", live[pending].split("  prompt ")[0])
        elif args.action == "cancel":
            for key in (jid, pending):
                if key in live:
                    if "Counting Room" not in live[key] or cutoff not in live[key]:
                        raise SystemExit(f"Unexpected prompt for {key}, left alone")
                    print(name, orrery(job, ["tool", "cron_delete"], {"id": key}))
        elif plan:
            if jid not in live or pending in live:
                print(name, "inactive or already waiting")
                continue
            if f"  cron {schedule}  recurring" not in live[jid]:
                raise SystemExit(f"{name} schedule changed, left alone")
            dispatch(name, job, plan, config, review, now, i, args.dry_run)
            if not args.dry_run:
                save(path, jobs)


def main():
    config = json.loads(Path(os.environ["PILOT_CONFIG"]).read_text())
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for action in ("status", "cancel"):
        commands.add_parser(action).add_argument("program", default="all", nargs="?",
                                                choices=["all", "review", *config["programs"]])
    commands.add_parser("usage").add_argument("--all", action="store_true")
    checkpoint = commands.add_parser("checkpoint")
    checkpoint.set_defaults(program="all")
    checkpoint.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    state = Path(os.getenv("XDG_STATE_HOME", Path.home() / ".local/state")) / config["state"]
    path = state / "jobs.json"
    if not path.is_file():
        parser.error(f"No local Orrery session bindings at {path}")
    with (state / "pilot.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        run(args, config, path)


if __name__ == "__main__":
    main()
