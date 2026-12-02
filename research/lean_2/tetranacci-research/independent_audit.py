"""Audit full numerical checkpoints with an independent ordinary-integer implementation."""
import argparse
from concurrent.futures import FIRST_COMPLETED,ThreadPoolExecutor,wait
from pathlib import Path
import json
import os
import struct
import subprocess
import tempfile
import time

ROOT=Path(__file__).resolve().parent
LIMITS=(1000190133959,3103113621185,6000000000000)
def lower_bound(f,n):
    lo,hi=0,f.seek(0,2)//72
    while lo<hi:
        mid=(lo+hi)//2
        f.seek(mid*72);v,=struct.unpack('<Q',f.read(8))
        if v<n:lo=mid+1
        else:hi=mid
    return lo

def job(directory, key, rows, audit):
    before=time.monotonic()
    ledger=directory/('371916-global-'+key+'.bin')
    spec=[]
    with ledger.open('rb') as f:
        for i in range(len(rows)-1):
            n,a=rows[i];m,b=rows[i+1]
            lo,hi=lower_bound(f,n),lower_bound(f,m)
            spec.append(' '.join(map(str,(n,m,*a,*b,lo,hi-lo))))
    with tempfile.NamedTemporaryFile(mode='w',dir=directory,prefix='integer-job-',suffix='.txt') as f:
        f.write('\n'.join(spec)+'\n');f.flush()
        run=subprocess.run(['nice','-n','10',str(audit),f.name,str(ledger)],check=False,text=True,capture_output=True)
        if run.returncode:
            raise RuntimeError(f"{key} {rows[0][0]} via {f.name}: {run.stderr}")
    tag,steps,marks=run.stdout.split()
    assert tag=='MATCH' and int(steps)==rows[-1][0]-rows[0][0]
    return dict(chunk=key,start=rows[0][0],end=rows[-1][0],steps=int(steps),markers=int(marks),seconds=round(time.monotonic()-before,3))

def run(directory,audit,workers):
    record=directory/'tetra-integer-audit.jsonl'
    done=set()
    if record.exists():
        for line in record.read_text().splitlines():
            item=json.loads(line);done.add((item['chunk'],item['start']))
    futures={}
    with ThreadPoolExecutor(max_workers=workers) as pool,record.open('a',buffering=1) as out:
        while True:
            pending=set()
            entire=True
            for key,cap in zip('abc',LIMITS):
                rows=[]
                for line in (directory/('371916-global-'+key+'.log')).read_text().splitlines():
                    tok=line.split()
                    if len(tok)==8 and tok[0]=='CHECK':
                        rows.append((int(tok[1]),tuple(map(int,tok[2:6]))))
                complete=rows[-1][0]==cap
                entire=entire and complete
                if not complete:rows=rows[:-1]
                for i in range(0,len(rows)-1,8):
                    part=rows[i:i+9]
                    if len(part)<9 and not complete:continue
                    ident=(key,part[0][0])
                    if ident in done:continue
                    pending.add(ident)
                    if ident in futures.values() or len(futures)>=workers:continue
                    futures[pool.submit(job,directory,key,part,audit)]=ident
            if not futures:
                if entire and not pending:break
                time.sleep(8);continue
            finished,_=wait(futures,timeout=20,return_when=FIRST_COMPLETED)
            for future in finished:
                ident=futures.pop(future)
                result=future.result()
                assert ident==(result['chunk'],result['start'])
                out.write(json.dumps(result)+'\n');done.add(ident)
    print('Independent replay complete',record,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=ROOT)
    p.add_argument('--executable',type=Path,default=ROOT/'tetranacci_independent')
    p.add_argument('--workers',type=int,default=4)
    a=p.parse_args()
    run(a.data.resolve(),a.executable.resolve(),a.workers)