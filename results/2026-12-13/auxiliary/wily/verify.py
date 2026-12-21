"""Check the period and first-arrival bound with the pinned upstream definitions."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import urllib.request

REV = 'bb8757e06f69109e14fd6ed1e4d9d51285b1f423'
BASE = 'https://raw.githubusercontent.com/gamer6969795/BB-project/' + REV + '/'
UPSTREAM = {
    'Machine':'8c67a8db4662574effa7401c9ddfa23c3ed264b78031585088950323252895c2',
    'Statement':'a243d9b790c346e46201f361835a93c6898024bcef4cdd4ec7ef7856b882805f',
    'Targets':'79debb260e2a50d39e3c996d0228a77ccc29b60ae65994fa4f7835f8358e0c2c',
}
parser=argparse.ArgumentParser()
parser.add_argument('--lean',default='lean')
mode=parser.add_mutually_exclusive_group(required=True)
mode.add_argument('--upstream',type=Path,help='root of the pinned BB-project checkout')
mode.add_argument('--fetch',action='store_true',help='download the three pinned source files')
args=parser.parse_args()
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    root=Path(tmp).resolve()
    (root/'WilyCoyote').mkdir()
    modules=[]
    for name,digest in UPSTREAM.items():
        module='WilyCoyote/'+name
        path='lean/'+module+'.lean'
        if args.fetch:
            with urllib.request.urlopen(BASE+path,timeout=30) as f: data=f.read()
        else:
            data=(args.upstream/path).read_bytes()
        if hashlib.sha256(data).hexdigest()!=digest: raise SystemExit('Unexpected source: '+path)
        (root/(module+'.lean')).write_bytes(data)
        modules.append(module)
    for module in ('Recurrence','CellBase','Correct','Incoming','Bridge','Block','Low','Period','Audit'):
        (root/(module+'.lean')).write_bytes((here/(module+'.lean')).read_bytes())
        modules.append(module)
    env={**os.environ,'LEAN_PATH':str(root)}
    def check(*argv):
        subprocess.run([args.lean,'-j1',*argv],cwd=root,env=env,check=True)
    check('--version')
    for module in modules:
        print(module,hashlib.sha256((root/(module+'.lean')).read_bytes()).hexdigest(),flush=True)
        check('-o',module+'.olean',module+'.lean')
    print('All modules checked against',REV)
