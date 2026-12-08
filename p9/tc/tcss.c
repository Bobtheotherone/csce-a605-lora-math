/* tcss.c - coset-enumeration-style construction of the free loop with the ★★ identity
 *          R_{λz} = L_z^{-2}   (equivalently (z(zx))·λz = x, λz·z = e)
 * on generators a, b, with optional extra relations.  Agent-derived tool (Claude, lab agent), 2026-12-02.
 *
 * Elements are integers (0 = e).  A partial loop is a set of entries x*y = z with the Latin property (x*y, x\z, z/y
 * each determined).  Every deduction is an instance of the loop axioms or of ★★, so a COINCIDENCE (two elements
 * merged) is a consequence of the axioms plus the seed relations:
 *   - if two seed terms become equal, that identity holds in the free ★★-loop with those relations (semi-decision);
 *   - if the enumeration closes (no gaps), the result is a finite ★★-loop satisfying the relations (re-check it!).
 * ★★ is the 3-cycle  x -L_z-> a -L_z-> b -R_{λz}-> x ; any two known edges (and λz) give the third.
 *
 * usage: tcss MODE [maxelem] [maxlevel]
 *   MODE = cip      : generators a, b; watch (ab)ρa = b (CIP), (aa)b = a(ab) (LA), (ba)a = b(aa) (RA)
 *          perJ     : generator a with λ^J(a) = a  (J = 1..64), watch a = e
 *          cipdual  : watch λz(xz) = x form with generators a,b (another CIP-equivalent in PL)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

typedef struct { int x, y, z, alive; } Entry;
typedef struct { uint64_t *keys; int *vals; uint64_t cap, cnt, tomb; } HMap;
#define EMPTY_KEY 0xFFFFFFFFFFFFFFFFULL
#define TOMB_KEY  0xFFFFFFFFFFFFFFFEULL
static inline uint64_t hash64(uint64_t k){ k^=k>>33; k*=0xff51afd7ed558ccdULL; k^=k>>33; k*=0xc4ceb9fe1a85ec53ULL; k^=k>>33; return k; }
static void hm_init(HMap*h, uint64_t cap){ h->cap=cap; h->cnt=0; h->tomb=0; h->keys=malloc(cap*8); h->vals=malloc(cap*4);
  if(!h->keys||!h->vals){ fprintf(stderr,"OOM hash\n"); exit(3);} memset(h->keys,0xFF,cap*8); }
static int hm_get(HMap*h, uint64_t k){ uint64_t m=h->cap-1, i=hash64(k)&m; for(;;){ uint64_t kk=h->keys[i];
  if(kk==EMPTY_KEY) return -1; if(kk==k) return h->vals[i]; i=(i+1)&m; } }
static void hm_put(HMap*h, uint64_t k, int v);
static void hm_rehash(HMap*h, uint64_t nc){ uint64_t *ok=h->keys; int *ov=h->vals; uint64_t oc=h->cap; hm_init(h,nc);
  for(uint64_t i=0;i<oc;i++) if(ok[i]!=EMPTY_KEY&&ok[i]!=TOMB_KEY) hm_put(h,ok[i],ov[i]); free(ok); free(ov); }
static void hm_put(HMap*h, uint64_t k, int v){
  if((h->cnt+h->tomb+1)*10 > h->cap*6) hm_rehash(h, (h->cnt*10 > h->cap*3)? h->cap*2 : h->cap);
  uint64_t m=h->cap-1, i=hash64(k)&m; int64_t ft=-1;
  for(;;){ uint64_t kk=h->keys[i];
    if(kk==EMPTY_KEY){ if(ft>=0){ i=(uint64_t)ft; h->tomb--; } h->keys[i]=k; h->vals[i]=v; h->cnt++; return; }
    if(kk==TOMB_KEY){ if(ft<0) ft=(int64_t)i; } else if(kk==k){ h->vals[i]=v; return; }
    i=(i+1)&m; } }
static void hm_del_if(HMap*h, uint64_t k, int v){ uint64_t m=h->cap-1, i=hash64(k)&m; for(;;){ uint64_t kk=h->keys[i];
  if(kk==EMPTY_KEY) return; if(kk==k){ if(h->vals[i]==v){ h->keys[i]=TOMB_KEY; h->cnt--; h->tomb++; } return; } i=(i+1)&m; } }

typedef struct { int *a; int n, cap; } IVec;
static void iv_push(IVec*v,int x){ if(v->n==v->cap){ v->cap=v->cap?v->cap*2:4; v->a=realloc(v->a,v->cap*sizeof(int));
  if(!v->a){fprintf(stderr,"OOM ivec\n");exit(3);} } v->a[v->n++]=x; }

static int *parent; static int nelem=0, capelem=0, nlive=0;
static IVec *occ;
static Entry *E; static long nent=0, capent=0;
static HMap HM, HL, HR;
static IVec CQ, DQ;           /* coincidence queue (pairs flattened), deduction queue (entry ids) */
static long ncoinc=0, nded=0, ndef=0;
static int maxelem=20000000;

static inline uint64_t K(int a,int b){ return ((uint64_t)(uint32_t)a<<32)|(uint32_t)b; }
static int find(int x){ while(parent[x]!=x){ parent[x]=parent[parent[x]]; x=parent[x]; } return x; }
static void push_coinc(int a,int b){ iv_push(&CQ,a); iv_push(&CQ,b); }

static void add_entry(int x,int y,int z);
static int new_elem(void){
  if(nelem>=maxelem){ fprintf(stderr,"element limit\n"); return -1; }
  if(nelem==capelem){ capelem=capelem?capelem*2:1<<16; parent=realloc(parent,capelem*sizeof(int));
    occ=realloc(occ,capelem*sizeof(IVec)); if(!parent||!occ){fprintf(stderr,"OOM elems\n");exit(3);} }
  int t=nelem++; parent[t]=t; occ[t]=(IVec){0}; nlive++;
  add_entry(0,t,t); add_entry(t,0,t);
  return t;
}
static void add_entry(int x,int y,int z){
  x=find(x); y=find(y); z=find(z); int i;
  if((i=hm_get(&HM,K(x,y)))>=0){ if(find(E[i].z)!=z) push_coinc(E[i].z,z); return; }
  if((i=hm_get(&HL,K(x,z)))>=0){ if(find(E[i].y)!=y) push_coinc(E[i].y,y); return; }
  if((i=hm_get(&HR,K(z,y)))>=0){ if(find(E[i].x)!=x) push_coinc(E[i].x,x); return; }
  if(nent==capent){ capent=capent?capent*2:1<<20; E=realloc(E,capent*sizeof(Entry)); if(!E){fprintf(stderr,"OOM entries\n");exit(3);} }
  long id=nent++; E[id]=(Entry){x,y,z,1};
  hm_put(&HM,K(x,y),(int)id); hm_put(&HL,K(x,z),(int)id); hm_put(&HR,K(z,y),(int)id);
  iv_push(&occ[x],(int)id); if(y!=x) iv_push(&occ[y],(int)id); if(z!=x&&z!=y) iv_push(&occ[z],(int)id);
  iv_push(&DQ,(int)id);
}
static int M_(int x,int y){ int i=hm_get(&HM,K(find(x),find(y))); return i<0?-1:find(E[i].z); }
static int LD(int x,int z){ int i=hm_get(&HL,K(find(x),find(z))); return i<0?-1:find(E[i].y); }  /* y: x*y=z */
static int RD(int z,int y){ int i=hm_get(&HR,K(find(z),find(y))); return i<0?-1:find(E[i].x); }  /* x: x*y=z */
static int lam(int z){ return RD(0,z); }     /* l with l*z = e */
static int rho(int z){ return LD(z,0); }     /* r with z*r = e */

static void process_coinc(void){
  while(CQ.n>0){
    int b=CQ.a[--CQ.n], a=CQ.a[--CQ.n]; a=find(a); b=find(b); if(a==b) continue;
    int l=a<b?a:b, d=a<b?b:a; parent[d]=l; nlive--; ncoinc++;
    IVec v=occ[d]; occ[d]=(IVec){0};
    for(int t=0;t<v.n;t++){ int id=v.a[t]; if(!E[id].alive) continue;
      E[id].alive=0; hm_del_if(&HM,K(E[id].x,E[id].y),id); hm_del_if(&HL,K(E[id].x,E[id].z),id); hm_del_if(&HR,K(E[id].z,E[id].y),id);
      add_entry(E[id].x,E[id].y,E[id].z); }
    free(v.a);
  }
}
/* the ★★ triangle for z (l = λz): (z,x)->a, (z,a)->b, (b,l)->x */
static void scanA(int p,int q,int r,int l){        /* entry p*q=r seen as an L_p edge */
  int b=M_(p,r); if(b>=0) add_entry(b,l,q); else { int b2=RD(q,l); if(b2>=0) add_entry(p,r,b2); }   /* first edge x=q,a=r */
  int x=LD(p,q); if(x>=0) add_entry(r,l,x); else { int x2=M_(r,l); if(x2>=0) add_entry(p,x2,q); }   /* second edge a=q,b=r */
}
static void scanB(int p,int q,int r,int z){        /* entry p*q=r seen as an R_q edge with q = λz: b=p, x=r */
  int a=M_(z,r); if(a>=0) add_entry(z,a,p); else { int a2=LD(z,p); if(a2>=0) add_entry(z,r,a2); }
}
static void scan(int id){
  if(!E[id].alive) return; nded++;
  int p=find(E[id].x), q=find(E[id].y), r=find(E[id].z);
  int l=lam(p); if(l>=0) scanA(p,q,r,l);
  int z=rho(q); if(z>=0) scanB(p,q,r,z);
  if(r==0){ /* p = λq: the relator for z=q becomes active: scan row q and column p */
    int zz=q, ll=p;
    for(int t=0;t<occ[zz].n;t++){ int j=occ[zz].a[t]; if(!E[j].alive) continue;
      if(find(E[j].x)==zz) scanA(zz,find(E[j].y),find(E[j].z),ll); }
    for(int t=0;t<occ[ll].n;t++){ int j=occ[ll].a[t]; if(!E[j].alive) continue;
      if(find(E[j].y)==ll) scanB(find(E[j].x),ll,find(E[j].z),zz); }
  }
}
static int stopflag=0;
static void settle(void){
  while(CQ.n>0||DQ.n>0){ if(CQ.n>0){ process_coinc(); continue; } int id=DQ.a[--DQ.n]; scan(id); }
}
/* define x*y fresh / x\z fresh / z/y fresh */
static int def_mul(int x,int y){ int t=new_elem(); if(t<0){stopflag=1;return -1;} ndef++; add_entry(x,y,t); settle(); return find(t); }
static int def_ld(int x,int z){ int t=new_elem(); if(t<0){stopflag=1;return -1;} ndef++; add_entry(x,t,z); settle(); return find(t); }
static int def_rd(int z,int y){ int t=new_elem(); if(t<0){stopflag=1;return -1;} ndef++; add_entry(t,y,z); settle(); return find(t); }
static int mul(int x,int y){ int r=M_(x,y); return r>=0?r:def_mul(find(x),find(y)); }
static int ldv(int x,int z){ int r=LD(x,z); return r>=0?r:def_ld(find(x),find(z)); }
static int rdv(int z,int y){ int r=RD(z,y); return r>=0?r:def_rd(find(z),find(y)); }

static double now(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec+1e-9*ts.tv_nsec; }

int main(int argc,char**argv){
  const char*mode=argc>1?argv[1]:"cip"; if(argc>2) maxelem=atoi(argv[2]); int maxlevel=argc>3?atoi(argv[3]):1000000;
  hm_init(&HM,1<<20); hm_init(&HL,1<<20); hm_init(&HR,1<<20);
  double t0=now();
  int e=new_elem(); (void)e; settle();
  int a=new_elem(); settle();
  int watch_n=0; int W1[8],W2[8]; const char*WN[8];
  if(!strcmp(mode,"cip")||!strcmp(mode,"cipdual")){
    int b=new_elem(); settle();
    int ab=mul(a,b), ra=rho(a)>=0?rho(a):ldv(a,0), t3=mul(ab,ra);
    W1[watch_n]=t3; W2[watch_n]=b; WN[watch_n++]="CIP (ab)ρa=b";
    int aa=mul(a,a), aab=mul(aa,b), a_ab=mul(a,ab);
    W1[watch_n]=aab; W2[watch_n]=a_ab; WN[watch_n++]="LA (aa)b=a(ab)";
    int ba=mul(b,a), baa=mul(ba,a), b_aa=mul(b,aa);
    W1[watch_n]=baa; W2[watch_n]=b_aa; WN[watch_n++]="RA (ba)a=b(aa)";
    int la=lam(a)>=0?lam(a):rdv(0,a), ba2=mul(b,a), lba=mul(la,ba2);
    W1[watch_n]=lba; W2[watch_n]=b; WN[watch_n++]="λa(ba)=b";
    W1[watch_n]=a; W2[watch_n]=0; WN[watch_n++]="a=e (collapse)";
  } else if(!strncmp(mode,"per",3)){
    int J=atoi(mode+3); int cur=a;
    for(int j=0;j<J;j++){ int l=lam(cur); if(l<0) l=rdv(0,cur); cur=l; }
    push_coinc(cur,a); settle();
    W1[watch_n]=a; W2[watch_n]=0; WN[watch_n++]="a=e (collapse)";
  } else { fprintf(stderr,"unknown mode\n"); return 2; }
  int found=0;
  printf("mode %s maxelem %d\n",mode,maxelem); fflush(stdout);
  double lastp=now();
  for(int c=0;c<nelem && !stopflag && c<=maxlevel;c++){
    if(find(c)!=c) continue;
    for(int y=0;y<=c && !stopflag;y++){
      if(find(y)!=y) continue; if(find(c)!=c) break;
      int xs[2][2]={{c,y},{y,c}};
      for(int s=0;s<2&&!stopflag;s++){ int x=find(xs[s][0]), yy=find(xs[s][1]);
        if(M_(x,yy)<0) def_mul(x,yy);
        x=find(xs[s][0]); yy=find(xs[s][1]); if(LD(x,yy)<0) def_ld(x,yy);
        x=find(xs[s][0]); yy=find(xs[s][1]); if(RD(x,yy)<0) def_rd(x,yy); }
    }
    for(int w=0;w<watch_n;w++) if(find(W1[w])==find(W2[w]) && !(found&(1<<w))){ found|=1<<w;
      printf("COINCIDENCE %s at level %d: live %d elems %d entries %ld defs %ld coinc %ld secs %.1f\n",WN[w],c,nlive,nelem,nent,ndef,ncoinc,now()-t0); fflush(stdout); }
    if(find(a)==0){ printf("COLLAPSE a=e at level %d\n",c); fflush(stdout); break; }
    if(now()-lastp>20){ lastp=now(); printf("level %d live %d elems %d entries %ld defs %ld coinc %ld ded %ld secs %.0f\n",c,nlive,nelem,nent,ndef,ncoinc,nded,now()-t0); fflush(stdout); }
  }
  /* closed? */
  int gaps=0;
  if(!stopflag){ for(int x=0;x<nelem;x++){ if(find(x)!=x) continue; for(int y=0;y<nelem;y++){ if(find(y)!=y) continue;
      if(M_(x,y)<0||LD(x,y)<0||RD(x,y)<0){ gaps=1; break; } } if(gaps) break; } }
  printf("END live %d elems %d entries %ld defs %ld coinc %ld secs %.1f stop=%d closed=%d found=%d\n",nlive,nelem,nent,ndef,ncoinc,now()-t0,stopflag,!stopflag&&!gaps,found);
  if(!stopflag&&!gaps&&nlive<=4096){ /* dump the finite table for an independent check */
    int *idx=calloc(nelem,sizeof(int)); int k=0; for(int x=0;x<nelem;x++) if(find(x)==x) idx[x]=k++;
    FILE*f=fopen("tcss_table.txt","w"); fprintf(f,"%d\n",k);
    for(int x=0;x<nelem;x++){ if(find(x)!=x) continue; for(int y=0;y<nelem;y++){ if(find(y)!=y) continue; fprintf(f,"%d ",idx[M_(x,y)]); } fprintf(f,"\n"); }
    fclose(f); printf("table written: tcss_table.txt (order %d)\n",k);
  }
  return 0;
}
