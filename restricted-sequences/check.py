#!/usr/bin/env python3
"""Check the complete local proof closure under the package's pinned toolchain."""

import json
import os
from pathlib import Path
import subprocess


def main():
    package = Path(__file__).resolve().parent
    sources = package / "Proofs"
    work = package / ".lake" / "verification"
    work.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(
        ["lake", "build", "+ExtendedRestrictedSequences:olean"],
        cwd=package, env=env, check=True,
    )

    modules = [
        {"module": ".".join(path.relative_to(sources).with_suffix("").parts)}
        for path in sorted(sources.rglob("*.lean"))
    ]
    manifest = work / "modules.json"
    manifest.write_text(json.dumps({"modules": modules}, indent=2) + "\n")
    helper = (package.parent / "tools/lean_audit/Audit.lean").read_text()
    driver = work / "Audit.lean"
    driver.write_text(
        "import ExtendedRestrictedSequences\n" + helper
        + "\nset_option maxHeartbeats 0\n"
        + "run_cmd do\n  Lean.Elab.Command.liftCoreM <| LeanAudit.auditRegistered "
        + json.dumps(str(manifest)) + "\n"
    )
    subprocess.run(["lake", "env", "lean", str(driver)], cwd=package, env=env, check=True)


if __name__ == "__main__":
    main()
