// OpenBeaver: iterate tickWord from 1 2 2 and print every word (one per line). Same definitions as
// lean/WilyCoyote/Targets.lean. Stops with "DANGER" if an iterate is dangerous.
// Build: gcc -O2 -o iterate_ticks tools/iterate_ticks.c   Run: ./iterate_ticks 2097152 > words.txt
// tickWord iterated: same definitions as lean/WilyCoyote/Targets.lean (visitAux, cStep)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int DT[4][3]={{3,1,2},{3,2,1},{3,0,3},{3,3,3}}; // dangerStep a y (y=0,1,2)
static int flip(int x){return x==1?2:x==2?1:0;}
static int mid(int a,int x){return a==1?flip(x):x;}
static int last(int a,int x){ if(a==0&&x==1) return 0; if(a==1&&x==2) return 0; return mid(a,x);}
int main(int c,char**v){ long n=atol(v[1]); int w[4096],o[4096],L=3; w[0]=1;w[1]=2;w[2]=2;
 for(long it=0;it<=n;it++){
   for(int i=0;i<L;i++) putchar('0'+w[i]); putchar('\n');
   if(it==n) break;
   int a=0,k=0,i=0;
   for(;;){
     if(i==L){ o[k++]=2; break; }               // visitAux _ [] = [s2]  (only for empty word)
     int y=w[i]; int a2=DT[a][y];
     if(i==L-1){ // rest empty
       if(a2==0){o[k++]=flip(last(a,y)); o[k++]=2;}
       else if(a2==1){int t[5]={2,1,1,2,2}; for(int q=0;q<5;q++)o[k++]=t[q];}
       else if(a2==2){ fprintf(stderr,"DANGER at %ld\n",it); return 1;}
       else {o[k++]=flip(last(a,y)); o[k++]=2; o[k++]=2;}
       break;
     }
     if(a2==3){ o[k++]=flip(last(a,y)); o[k++]=flip(w[i+1]); for(int q=i+2;q<L;q++) o[k++]=w[q]; break; }
     o[k++]=flip(mid(a,y)); a=a2; i++;
   }
   if(k>=2){ o[0]=1; o[1]=flip(o[1]); }
   memcpy(w,o,k*sizeof(int)); L=k;
 }
}
