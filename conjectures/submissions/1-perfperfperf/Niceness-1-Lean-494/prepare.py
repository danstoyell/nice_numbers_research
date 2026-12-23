from pathlib import Path
import sys, subprocess
here=Path(__file__).resolve().parent
upstream=Path(sys.argv[1]).resolve()
def run(name,source):
    subprocess.run([sys.executable,str(here/'scripts'/name),str(source),str(here)],check=True)
run("low.py",upstream/"Nice3.lean")
run("spectrum.py",upstream)
run("jointweyl.py",upstream/"Middle.lean")
run("middle.py",upstream)
