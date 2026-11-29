"""Expose the one-file fork branch only after its exact hosted proof has passed."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.error
import urllib.request

repo = 'SimonSaysGiveMeSmile/pequalnp-proofs'
if os.environ.get('GITHUB_REPOSITORY') != repo or os.environ.get('GITHUB_REF') != 'refs/heads/ci/side-five-proofs':
    raise SystemExit('Unexpected verifier context')
unit = sys.argv[1]
if not re.fullmatch(r'L-meta-\d+', unit):
    raise SystemExit('Invalid unit')
row = json.loads(Path('.github/side-five/units.json').read_bytes())[unit]
sha = row['public']
if not re.fullmatch(r'[0-9a-f]{40}',sha):
    raise SystemExit('Invalid proof commit')
proof = 'lean/PEqualNP/Outside/'+unit.replace('-','_')+'.lean'
receipt = Path(os.environ['RUNNER_TEMP'])/'side-five-receipts'/unit
verified = json.loads((receipt/'checked.json').read_bytes())
if verified != {'unit':unit,'commit':os.environ['GITHUB_SHA'],'original_sha256':row['sha256']}:
    raise SystemExit('Missing proof receipt for this run')
subprocess.run(['git','fetch','--no-tags','--depth=2','https://github.com/'+repo+'.git',sha],check=True)
diff = subprocess.check_output(['git','diff','--name-status',sha+'^',sha],text=True).splitlines()
source = subprocess.check_output(['git','show',sha+':'+proof])
if diff != ['A\t'+proof] or source != (receipt/'proof.lean').read_bytes() or hashlib.sha256(source).hexdigest()!=row['sha256']:
    raise SystemExit('The single-file commit differs from the hosted proof')
api = 'https://api.github.com/repos/'+repo+'/git/'
headers = {'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'side-five-proof-verifier'}

def lookup():
    try:
        with urllib.request.urlopen(urllib.request.Request(api+'ref/heads/submit/'+unit,headers=headers),timeout=20) as f:
            return json.load(f)['object']['sha']
    except urllib.error.HTTPError as e:
        if e.code==404:return None
        raise

current = lookup()
if current is None:
    payload=json.dumps({'ref':'refs/heads/submit/'+unit,'sha':sha}).encode()
    try:
        with urllib.request.urlopen(urllib.request.Request(api+'refs',method='POST',headers=headers,data=payload),timeout=20):pass
    except urllib.error.HTTPError as e:
        if e.code!=422:raise
    current=lookup()
if current != sha:
    raise SystemExit('The submission branch belongs to a different proof')
print('Verified one-file submission branch for '+unit)
