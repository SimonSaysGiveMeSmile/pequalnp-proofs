"""Run the project's native checks for one side-five unit on the hosted runner."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

unit = sys.argv[1]
if not re.fullmatch(r'L-meta-[0-9]+', unit):
    raise SystemExit('Invalid desk ID')
record = json.loads(Path('.github/side-five/units.json').read_bytes())[unit]
gap = record['gap']
name = unit.replace('-', '_')
source = Path('lean/PEqualNP/Outside') / (name + '.lean')
if gap['id'] != unit or gap['file'] != str(source) or gap['module'] != 'PEqualNP.Outside.' + name:
    raise SystemExit('Mismatched desk assignment')
original = source.read_bytes()
if hashlib.sha256(original).hexdigest() != record['sha256']:
    raise SystemExit('Proof source changed')
state = Path('.pnp')
state.mkdir(exist_ok=True)
(state / (unit + '.json')).write_text(json.dumps({'gap': gap}))
receipt = Path(os.environ['RUNNER_TEMP']) / 'side-five-receipts' / unit
receipt.mkdir(parents=True, exist_ok=True)
allowed = receipt / 'imports.json'
allowed.write_text(json.dumps(gap['imports']))
term = receipt / 'statement.txt'
term.write_text(gap['statement'] + '\n')
subprocess.run(['tools/pnp.sh', 'check', unit], check=True, timeout=1200)
subprocess.run(['node', '.github/scripts/outside-guard.mjs', 'imports', str(source), str(allowed), str(source), 'check'],check=True)
subprocess.run(['lake', 'env', '.lake/build/bin/checklemma', gap['module'], str(term), 'check'],cwd='lean',check=True,timeout=1200)
if source.read_bytes() != original:
    raise SystemExit('The native checker changed the candidate source')
shutil.copyfile(state / (unit + '.checked'), receipt / 'native-receipt.txt')
shutil.copyfile(source, receipt / 'proof.lean')
(receipt / 'checked.json').write_text(json.dumps({'unit':unit,'commit':os.environ['GITHUB_SHA'],'original_sha256':record['sha256']}))
