// OpenBeaver: checks ExitInA (WC-135) and TripRule (WC-137) on every step. Build: gcc -O3 -o check_trips tools/check_trips.c  Run: ./check_trips 3000000000
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[3][3]={{1,2,1},{2,0,2},{-1,0,2}},M[3][3]={{1,-1,-1},{-1,1,1},{0,-1,1}},N[3][3]={{1,0,0},{0,0,2},{0,2,0}};
int main(int c,char**v){long long lim=atoll(v[1]);long long L=1<<24;unsigned char*t=calloc(L,1);long long o=L/2,p=0,hi=0;int s=0;
 long long exits=0,exitNotA=0,trips=0,ruleBad=0,keepBad=0,posBad=0,firstExit=-1; int inTrip=0,cell0=0; unsigned char snap[8192]; long long snapn=0,snaphi=0;
 for(long long i=0;i<lim;i++){
  int y=t[p+o]; int np=p+M[s][y]; int ns=N[s][y]; int w=W[s][y];
  if(W[s][y]<0){printf("HALT\n");return 0;}
  t[p+o]=w;
  if(p==1&&np==0){ exits++; if(firstExit<0)firstExit=i; if(ns!=0){exitNotA++; if(exitNotA<4)printf("exit not in A at step %lld (n=%lld)\n",i,i);} 
     if(i>=6){ inTrip=1; cell0=t[0+o]; snaphi=hi; memcpy(snap,t+o+1,hi); } }
  if(inTrip && np>0 && !(p==0&&np==1)) posBad++;
  if(inTrip && p==0 && np==1){ trips++; inTrip=0;
     int okr=(cell0==1&&ns==2)||(cell0==2&&ns==1); if(!okr){ruleBad++; if(ruleBad<4)printf("trip rule fails at %lld: cell0=%d enters %c\n",i,cell0,"ABC"[ns]);}
     if(hi!=snaphi||memcmp(snap,t+o+1,hi))keepBad++; }
  p=np; s=ns; if(p>hi)hi=p;
 }
 printf("exits %lld (first at step %lld), not into A: %lld; trips checked %lld: rule failures %lld, right side changed %lld, went right of 0 %lld\n",exits,firstExit,exitNotA,trips,ruleBad,keepBad,posBad);
}
