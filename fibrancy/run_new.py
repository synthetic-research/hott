#!/usr/bin/env python3
"""Compatibility entry point for the checkpoint XV run; replay without overwriting results.json."""

import subprocess
import sys
from pathlib import Path

raise SystemExit(
    subprocess.call(
        [
            sys.executable,
            str(Path(__file__).resolve().parents[1] / "verify.py"),
            "replay",
            *sys.argv[1:],
            "--suite",
            "square",
        ]
    )
)
