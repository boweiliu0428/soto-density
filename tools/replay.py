"""Use the current Lake environment to replay every SotoDensity module."""

from pathlib import Path
import os
import subprocess

tools = Path(__file__).resolve().parent
sources = [tools.parent / "SotoDensity.lean", *sorted((tools.parent / "SotoDensity").glob("*.lean"))]
for source in sources:
    name = ".".join(source.relative_to(tools.parent).with_suffix("").parts)
    subprocess.run(["lean", "-j1", str(tools / "CheckModule.lean")],
                   env=dict(os.environ, LEAN_VERIFY_MODULE=name), check=True)
print(f"Completed {len(sources)} module replays.")
