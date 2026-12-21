// OpenBeaver: each cell's signal stream (WC-141..WC-145), via the one-cell machine cellStep, and when
// each blank cell first hears a signal. Build: gcc -O2 -o cell_streams tools/cell_streams.c  Run: ./cell_streams 2097152 75
// Codes: 0 none, 1-3 arrive 0-2, 4 died, 5-7 make 1-3, 8 halt.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int DT[4][3]={{3,1,2},{3,2,1},{3,0,3},{3,3,3}};
static int flip(int x){return x==1?2:x==2?1:0;}
static int mid(int a,int x){return a==1?flip(x):x;}
static int lst(int a,int x){ if(a==0&&x==1) return 0; if(a==1&&x==2) return 0; return mid(a,x);}
static void cell(int *v,int s,int *o){
  if(s==0){*o=0;return;}
  if(s==4){ if(*v==0){*v=2;*o=5;} else {*v=flip(*v);*o=0;} return;}
  if(s>=5){ int j=s-4; *v=(j==3)?1:2; *o=(j>1)?(s-1):0; return;}
  int a=s-1;
  if(*v==0){ if(a==0){*v=2;*o=0;} else if(a==1){*v=1;*o=7;} else {*o=8;} return;}
  int a2=DT[a][*v];
  if(a2==3){*v=flip(lst(a,*v));*o=4;} else {*v=flip(mid(a,*v));*o=1+a2;}
}
int main(int argc,char**argv){ long T=atol(argv[1]); int K=atoi(argv[2]);
  unsigned char *s=malloc(T),*t=malloc(T);
  // cells 1..3 by direct simulation of the chain on the word's first 3 cells
  int v1=1,v2=2,v3=2;
  for(long n=0;n<T;n++){ int o; int sig=1; cell(&v1,sig,&o); sig=o; cell(&v2,sig,&o); sig=o; cell(&v3,sig,&o); s[n]=o;
     v1=1; v2=flip(v2); }   // cStep
  printf("cell  events  runs  first-event(tick,signal)  last-event-tick\n");
  for(int k=4;k<=K;k++){
    long ev=0,runs=0,first=-1,lastt=-1; int fsig=-1; int prev=-1,prev2=-1; int halt=0;
    for(long n=0;n<T;n++){ int x=s[n]; if(x==8) halt=1;
      if(x){ ev++; if(first<0){first=n;fsig=x;} lastt=n;
             if(!(x==prev || x==prev2)) runs++;   // new token unless it continues a run or a period-2 alternation
             prev2=prev; prev=x; } }
    printf("%4d %8ld %6ld   %10ld %s %12ld%s\n",k,ev,runs,first,
      fsig<0?"-":(const char*[]){"N","S0","S1","S2","X","M1","M2","M3","H"}[fsig],lastt,halt?" HALT":"");
    int v=0; for(long n=0;n<T;n++){int o; cell(&v,s[n],&o); t[n]=o;}
    unsigned char*tmp=s;s=t;t=tmp;
  }
}
