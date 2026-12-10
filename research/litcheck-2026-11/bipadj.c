#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
/* reads adjacency list "v n1 n2 ..." per line from stdin; reports n, maxdeg, bipartite (2-colouring), connected */
int main(){ size_t cap=1<<20; int *src=malloc(4*cap),*dst=malloc(4*cap); size_t m=0; int maxv=-1;
 char *line=NULL; size_t lc=0; ssize_t L;
 while((L=getline(&line,&lc,stdin))>0){ char*p=line; while(*p&&isspace(*p))p++; if(!*p||!isdigit(*p))continue; long v=strtol(p,&p,10); if(v>maxv)maxv=v;
  for(;;){ while(*p&&!isdigit(*p)&&*p!='\n')p++; if(!*p||*p=='\n')break; long w=strtol(p,&p,10); if(m==cap){cap*=2;src=realloc(src,4*cap);dst=realloc(dst,4*cap);} src[m]=v;dst[m]=w;m++; if(w>maxv)maxv=w;} }
 int n=maxv+1; int*deg=calloc(n,4); for(size_t i=0;i<m;i++)deg[src[i]]++;
 long*off=calloc(n+1,8); for(int i=0;i<n;i++)off[i+1]=off[i]+deg[i]; int*adj=malloc(4*m); long*pos=calloc(n,8);
 for(size_t i=0;i<m;i++)adj[off[src[i]]+pos[src[i]]++]=dst[i];
 int md=0; for(int i=0;i<n;i++)if(deg[i]>md)md=deg[i];
 signed char*col=malloc(n); memset(col,-1,n); int*q=malloc(4*n); int bip=1,comps=0;
 for(int s=0;s<n;s++){ if(col[s]>=0)continue; comps++; col[s]=0; int h=0,t=0; q[t++]=s; while(h<t){int u=q[h++]; for(long k=off[u];k<off[u+1];k++){int w=adj[k]; if(col[w]<0){col[w]=1-col[u];q[t++]=w;} else if(col[w]==col[u]) bip=0;}}}
 printf("n=%d arcs=%zu maxdeg=%d components=%d bipartite=%d\n",n,m,md,comps,bip); return 0;}
