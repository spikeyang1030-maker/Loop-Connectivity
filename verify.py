"""Rebuild the local theorem files, rejecting holes and nonstandard axioms."""
import hashlib, os, re, subprocess, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
os.chdir(root)
os.environ.setdefault('LEAN_NUM_THREADS', '4')
files = sorted(Path('Loops').glob('*.lean')) + [Path('Loops.lean')]
def report(s):
    print(s, flush=True)
sources = {str(p.with_suffix('')).replace('/', '.'): p for p in files}
def run(cmd):
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.stdout.strip():
        report(result.stdout.strip())
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout
version = run(['lean', '--version'])
if not re.search(r'version 4\.24\.0\b', version):
    raise SystemExit('Install the Lean version in lean-toolchain')
for p in files:
    if re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|extern)\b', p.read_text()):
        raise SystemExit('Review forbidden token in ' + str(p))
done = set()
def compile_module(name):
    if name in done:
        return
    p = sources[name]
    for dep in re.findall(r'^import (Loops\.\w+)$',p.read_text(),re.M):
        compile_module(dep)
    out = dest / p.with_suffix('.olean')
    out.parent.mkdir(exist_ok=True,parents=True)
    report('Checking ' + str(p))
    data = run(['lean', '-DwarningAsError=true', '-o', str(out), str(p)])
    done.add(name)
    return data
with tempfile.TemporaryDirectory(dir='.lake') as td:
    dest = Path(td).resolve()
    # Never use old project oleans. Only the dependency packages are on the search path.
    libs = sorted(Path('.lake/packages').glob('*/.lake/build/lib/lean'))
    os.environ['LEAN_PATH'] = os.pathsep.join([str(dest), *(str(p.resolve()) for p in libs)])
    data = compile_module('Loops')
    if done != set(sources):
        raise SystemExit('An unimported module was found')
    audited = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",data))
    need = re.findall(r'^#print axioms (\S+)',Path('Loops.lean').read_text(),re.M)
    targets = {'Loops.PathSpace.Local.' + s for s in
               ('five', 'affineC2', 'endpoint_near', 'regularReturn', 'D_to_E', 'one', 'infinity')}
    if not targets <= set(need) or len(need) != len(audited) or set(need) != set(audited):
        raise SystemExit('Missing or duplicate axiom check')
    for key, val in audited.items():
        if set(val.split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Unexpected axiom in '+key)
    report(f'PASS {len(done)} modules, {len(need)} axiom checks')
for p in files+[Path('verify.py'),Path('lakefile.toml'),Path('lean-toolchain')]:
    report(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p))
