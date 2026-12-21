/* GPT-6.3 Astra. One process, one call.
   A direction bit of 1 moves right. A tape tag is 0 (virgin) or slot + 1.
   key/4 has five base-13 digits: head, left near/far, right near/far.
   mask stores possible next tags past each side window. head/prev links
   pending pop requests. A push also revisits all matching requests. */
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
int DllMain(void*x,int n,void*y){return 1;}
#else
#define EXPORT
#endif
typedef unsigned long long u64;
static int T[12],O[12],sym[13];
static int seen[1485172],prev[1485172],req[1485172],todo[1485172],size,serial;
static int head[338],lg[338],mask[338];
static int tape[16388],used[16388];
static int unset(int r){if(lg[r]==serial)return 0;lg[r]=serial;head[r]=-1;mask[r]=0;return 1;}
static inline void push(int w){if(seen[w]!=serial){seen[w]=serial;todo[size++]=w;}}
static int clos(int q){
 size=0;push(q);unset(0);unset(169);mask[0]=mask[169]=1;
 while(size){
  int key=todo[--size],k=key/4,act=3*(key%4)+sym[k%13],v=T[act];
  if(v<0)return 0;
  int l=(k/13)%169,r=(k/2197),b=act+1,dir=(v>>2)&1;
  int old=(dir?l:r)/13,val=b+13*((dir?l:r)%13),ins=dir?val:val+169,pop=dir?r:l,reg=dir?r+169:l;
  int stride=dir?8788:52,base=(v&3)+4*(pop%13)+(8840-stride)*val+stride*(pop/13);
  unset(ins);unset(reg);
  if(!(mask[ins]&(1<<old))){
   mask[ins]|=1<<old;
   for(int j=head[ins];j>=0;j=prev[j])push(req[j]+(8840-stride)*13*old);
  }
  prev[key]=head[reg];head[reg]=key;req[key]=base;
  int bits=mask[reg];
  while(bits){int z=__builtin_ctz((unsigned)bits);bits&=bits-1;push(base+stride*13*z);}
 }
 return 1;
}
/* -1 means saturated, -2 means unclassified, other returns count moves. */
static int check(int q0){
 ++serial;
 int h=8193,q=q0;
 for(int i=0;i<8192;i++){
  int a=used[h]==serial?tape[h]:0;
  int v=T[3*q+a];
  if(v<0)return i;
  if(i==26&&clos(q0))return -1;
  used[h]=serial;tape[h]=v>>3;q=v&3;h+=(v&4)?1:-1;
 }
 return -2;
}
static int *res,cap,nrec;static u64 *tot;static int best;
static void add(int q,int k){if(nrec<cap){
 int *u=res+14*nrec;for(int i=0;i<12;i++)u[i]=T[i];u[12]=q;u[13]=k;
 }nrec++;}
static void solve(){
 tot[0]++;
 for(int i=0;i<12;i++)sym[i+1]=T[i]<0?0:T[i]>>3;
 for(int q=0;q<4;q++){
  int k=check(q);
  if(k<0){
   if(k==-1)tot[1]++;
   else{tot[2]++;add(q,k);}
  }else{tot[3]++;if(k>best){best=k;add(q,k);}}
 }
}
/* holes[0] is the original missing action. Its index is 6. */
static int holes[5],places[5];
static void fill(int n){
 if(!n){solve();return;}
 int k=places[n-1];
 for(int t=0;t<24;t++)if(t!=O[k]){T[k]=t;fill(n-1);}
 T[k]=-1;
}
static void choose(int n,int d,int low){
 if(!n){
  for(int j=0;j<=d;j++){
   int h=0;for(int i=0;i<=d;i++)if(i!=j)places[h++]=holes[i];
   fill(d);
  }return;
 }
 for(int i=low;i<12;i++)if(i!=6){
  holes[n]=i;T[i]=-1;
  choose(n-1,d,i+1);T[i]=O[i];
 }
}
EXPORT int run(int *orig,int d,int *out,int limit,u64 *stats){
 for(int i=0;i<12;i++){O[i]=orig[i];T[i]=orig[i];}
 res=out;cap=limit;nrec=0;tot=stats;best=0;
 holes[0]=6;choose(d,d,0);tot[4]=best;return nrec;
}
