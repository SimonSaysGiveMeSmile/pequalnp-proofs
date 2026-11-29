"""Skip exact fork proof branches that a previous successful run already exposed."""
import json
import os
from pathlib import Path
import subprocess
from urllib.request import urlopen

records=json.loads(Path('.github/side-five/units.json').read_bytes())
refs=subprocess.check_output(['git','ls-remote','--heads','https://github.com/SimonSaysGiveMeSmile/pequalnp-proofs.git','refs/heads/submit/L-meta-*'],text=True).splitlines()
existing={ref.rsplit('/',1)[1]:sha for sha,ref in (line.split() for line in refs)}
closed=set()
try:
    with urlopen('https://data.pequalnp.com/data/desk/gaps.json',timeout=15) as response:
        desk=json.load(response)
    closed.update(r['id'] for r in desk.get('checked',[]) if isinstance(r,dict) and 'id' in r)
    closed.update(desk.get('withdrawn',{}))
    closed.update(r['id'] for r in desk.get('gaps',[]) if r.get('reserved'))
except (OSError,ValueError,KeyError):
    pass
new=[unit for unit,row in records.items() if unit not in closed and existing.get(unit)!=row['public']]
with Path(os.environ['GITHUB_OUTPUT']).open('a') as output:
    print('any='+('yes' if new else 'no'),file=output)
    print('units=|'+'|'.join(new)+'|',file=output)
print(f'{len(new)} files require checking')
