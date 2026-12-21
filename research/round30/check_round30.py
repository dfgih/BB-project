import subprocess,sys,time,json
res=[]
for s in ['check_parent.py','yx_full.py','fwd_check.py','yy_grid.py']:
    t=time.time(); p=subprocess.run([sys.executable,s],capture_output=True,text=True)
    open(s.replace('.py','.log'),'w').write(p.stdout+p.stderr)
    res.append({'script':s,'exit':p.returncode,'seconds':round(time.time()-t,2)}); print(s,'exit',p.returncode); print(p.stdout[-900:])
json.dump({'all_passed':all(r['exit']==0 for r in res),'checks':res,'lean_kernel_check':False},open('verification_summary.json','w'),indent=1)
