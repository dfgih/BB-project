"""Concrete ancestry status of Y_rY_s predecessors -2+12*4^r-224*4^(r+s) (finite grid; not a uniform proof)."""
from parent import ancestry
import json
CAP=100000; out={}
for r in range(1,11):
    for s in range(0,11):
        a=-2+12*4**r-224*4**(r+s); ch,st=ancestry(a,CAP)
        out['%d,%d'%(r,s)]={'status':'excluded' if st=='source' and ch[-1]!=4 else 'open','steps':len(ch)-1,'root':ch[-1] if st=='source' else None}
json.dump(out,open('yy_grid.json','w'),indent=1)
op=[k for k,v in out.items() if v['status']=='open']
print('grid r=1..10, s=0..10:',len(out)-len(op),'excluded,',len(op),'open (cap %d parent steps):'%CAP,op)
