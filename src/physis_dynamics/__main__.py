"""CLI entrypoint for ``python -m physis_dynamics self-check`` and ``physis-dynamics``."""

from __future__ import annotations

import argparse
import json
import sys
from typing import Optional, Sequence

from .certificates import run_all_certificates


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="physis-dynamics",
        description="PHYSIS continuous developmental physics & discrete positive-cone modal verifier.",
    )
    parser.add_argument(
        "command",
        nargs="?",
        default="self-check",
        choices=("self-check",),
        help="Run all exact rational Semantic C14 v3 certificates (default: self-check).",
    )
    parser.parse_args(list(sys.argv[1:] if argv is None else argv))
    report = run_all_certificates()
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0 if report["all_certified"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
