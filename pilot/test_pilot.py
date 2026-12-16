"""Offline checks for the pilot. No calls to Orrery."""
from datetime import datetime, timedelta
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import pilot


class CheckpointTest(unittest.TestCase):
    def test_window(self):
        for m in range(60):
            now = datetime.fromisoformat("2026-12-15T23:00:30-08:00") + timedelta(minutes=m)
            due = pilot.next_time(now, "0,15,30,45 * * * *", 0)
            self.assertGreater(due, now)
            self.assertIn(due.minute % 15, range(3, 13))

    @patch("pilot.orrery")
    def test_dispatch(self, mock):
        now = datetime.fromisoformat("2026-12-15T23:08:19-08:00")
        config = dict(start="2026-12-15T22:57:22-08:00", cutoff="2026-12-22T22:57:00-08:00",
                      approach="Try a new geometry")
        plan = dict(cron="0,15,30,45 * * * *", aim="SAT", workers=6)
        job = {}
        mock.return_value = json.dumps({"hookSpecificOutput": {
            "permissionDecisionReason": "orrery scheduled this job as cron-01234567."
        }})
        with TemporaryDirectory() as directory:
            review = Path(directory) / "program-review"
            (review / "next").mkdir(parents=True)
            journal = review.parent / "program-sat" / "PROGRAM.md"
            journal.parent.mkdir()
            journal.touch()
            brief = review / "next" / "sat.md"
            brief.write_text("First angle")

            def send(when, dry=False):
                pilot.dispatch("sat", job, plan, config, review, when, 0, dry)

            send(now, True)
            send(now - timedelta(days=1))
            mock.assert_not_called()
            send(now)
            self.assertEqual(job["pending"], "cron-01234567")
            self.assertFalse(mock.call_args.args[2]["tool_input"]["recurring"])
            send(now + timedelta(hours=4))
            brief.write_text("Second angle")
            send(now)
            send(datetime.fromisoformat(config["cutoff"]) - timedelta(seconds=30))
            mock.assert_called_once()
            send(now + timedelta(hours=4))
            self.assertEqual(mock.call_count, 2)
            self.assertIn("Second angle", mock.call_args.args[2]["tool_input"]["prompt"])
