#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){FILE*f=fopen(argv[1],"r");int n,m;fscanf(f,"%d %d",&n,&m);
int*deg=calloc(n,4),*eu=malloc(8*m),*ev=malloc(8*m);
for(int i=0;i<m;i++){fscanf(f,"%d %d",&eu[i],&ev[i]);deg[eu[i]]++;deg[ev[i]]++;}
int*off=calloc(n+1,4);for(int i=0;i<n;i++)off[i+1]=off[i]+deg[i];int*pos=calloc(n,4),*adj=malloc(8*m);
for(int i=0;i<m;i++){adj[off[eu[i]]+pos[eu[i]]++]=ev[i];adj[off[ev[i]]+pos[ev[i]]++]=eu[i];}
int maxdeg=0;for(int i=0;i<n;i++)if(deg[i]>maxdeg)maxdeg=deg[i];
int*dist=malloc(4*n),*q=malloc(4*n);int diam=0,bip=1;
for(int s=0;s<n;s++){for(int i=0;i<n;i++)dist[i]=-1;dist[s]=0;int h=0,t=0;q[t++]=s;
 while(h<t){int u=q[h++];for(int k=off[u];k<off[u+1];k++){int w=adj[k];if(dist[w]<0){dist[w]=dist[u]+1;q[t++]=w;}else if(dist[w]==dist[u])bip=0;}}
 if(t<n){printf("disconnected\n");return 1;} if(dist[q[n-1]]>diam)diam=dist[q[n-1]];}
printf("n=%d m=%d maxdeg=%d bipartite=%d diameter=%d\n",n,m,maxdeg,bip,diam);return 0;}
