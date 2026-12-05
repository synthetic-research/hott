#!/usr/bin/env python3
"""Compatibility entry point; replay without overwriting archived results."""
from pathlib import Path
import subprocess
import sys
raise SystemExit(subprocess.call([sys.executable, str(Path(__file__).resolve().parents[1] / "verify.py"), "replay", *sys.argv[1:], "--suite", "obstruction"]))
