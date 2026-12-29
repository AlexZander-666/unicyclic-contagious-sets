"""Build only the local proof modules, then check types, axioms and kernel replay."""
from pathlib import Path
import os,sys,subprocess as sp,re,hashlib,json,shutil
def require(ok, msg):
    if not ok: raise SystemExit(msg)
def audit(text, names):
    pat=r"(?m)^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$"
    hits=re.findall(pat,text)
    require([name for name,_ in hits]==names,'missing, malformed or reordered result')
    for name,ax in hits:
        require(re.search(r'(?m)^@?'+re.escape(name)+r'\s*:',text),'type missing '+name)
        require(set(x.strip() for x in ax.split(',') if x.strip())<={'propext','Classical.choice','Quot.sound'},'unexpected dependency '+name)
def run(*args):
    r=sp.run(args,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    if r.returncode: print(r.stdout); raise SystemExit(r.returncode)
    return r.stdout
os.chdir(Path(__file__).resolve().parent)
os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1')
mods=Path('modules').read_text().split()
require(sorted(mods)==sorted(p.stem for p in Path('.').glob('*.lean')),'unexpected local module set')
for dep in json.load(open('lake-manifest.json'))['packages']:
    p=Path('.lake/packages')/dep['name']
    require(run('git','-C',str(p),'rev-parse','HEAD').strip()==dep['rev'],'dependency pin')
    require(not run('git','-C',str(p),'status','--porcelain','--untracked-files=no').strip(),'dirty dependency')
    print('PIN',dep['name'],dep['rev'])
lib=Path('.lake/build/lib/lean')
require(not lib.exists() or not list(lib.rglob('*.olean')),'start with empty project objects')
lib.mkdir(exist_ok=True,parents=True)
logs=Path('verification')
logs.mkdir(exist_ok=True)
print(run('lean','--version').strip())
require('version 4.33.1' in run('lean','--version'),'version mismatch')
names=[]
for mod in mods:
    path=Path(mod+'.lean')
    scope=[]
    for line in path.read_text().splitlines():
        if line.startswith('namespace '): scope.append(line.split()[1])
        if line.startswith('end '): scope.pop()
        m=re.match(r'^(?:@\[[^]]+\] )?(?:theorem|lemma) ([\w.]+)',line)
        if m:names.append('.'.join(scope+[m[1]]))
    print('BUILD',mod,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    print(run('lean','-j1','-DwarningAsError=true','-o',str(lib/(mod+'.olean')),str(path)),end='')
require(len(set(names))==len(names) and 'P268.extremal' in names,'bad theorem list')
cmd='import Extremal\nexample : P268.Claim := P268.extremal\n'
for name in ['Claim','Sharp','SingleCycle','Can','demand','Active','Enough','Wins','target','treeTarget']:
    cmd+='#print P268.'+name+'\n'
for name in names:cmd+='#check @'+name+'\n#print axioms '+name+'\n'
(logs/'Audit.txt').write_text(cmd)
r=sp.run(['lean','-j1','-DwarningAsError=true','--stdin'],input=cmd,text=True,capture_output=True)
text=r.stdout+r.stderr
(logs/'audit.log').write_text(text)
require(r.returncode==0,'failed audit compilation')
audit(text,names)
for bad in [text.replace('propext','sorryAx',1),text.replace('Quot.sound]','Quot.sound',1),text.split("'P268.extremal'")[0],text+text]:
    try:audit(bad,names)
    except SystemExit:continue
    raise SystemExit('mutation escaped')
print('AUDIT',len(names),'types and axiom reports, four negative controls',flush=True)
with (logs/'kernel.log').open('w') as out:
    for mod in mods:
        msg=run('leanchecker','-v',mod)
        require('replaying '+mod in msg.splitlines(),'missing kernel replay of '+mod)
        out.write(msg); out.flush()
        print('REPLAY',mod,'exit=0',flush=True)
print('PASS',len(mods),'modules')
