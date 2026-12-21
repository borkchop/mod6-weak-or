/* Wave 25A: affine extensions of verified d=2 N=10 pairs to N=11,
 * plus WalkSAT on unrestricted degree-2 pairs.
 * Compile: gcc -O3 -o /tmp/wave25a_ext d2_extend_n10.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int popcnt(uint32_t x){ return __builtin_popcount(x); }

/* Evaluate N=10 pair on mask m (10 bits). kind: 0=TB palindrome, 1=matching
 * pairs (0,1)(2,3)...(8,9), 2=two-block OR of parities / wA^2+wB^2. */
static void eval10(int kind, uint32_t m, int *q, int *f) {
    if (kind == 0) {
        int s = popcnt(m), p = 0;
        for (int i = 0; i < 5; i++)
            if (((m>>i)&1) && ((m>>(9-i))&1)) p++;
        int P = s + 5*p;
        *q = P & 1; *f = P % 3;
    } else if (kind == 1) {
        /* matchingQ: xor of pair products; matching partner from Wave3.
           Use q = sum of the five pair monomials (mod 2),
           F = sum of pair monomials (mod 3) plus linear? The Lean matching
           pair is a weak-OR for p<=5. We'll reconstruct: q = xor_i x_{2i}x_{2i+1},
           and F chosen so that a nonempty zero of q must miss... actually
           if q=0, every pair is incomplete. Need F nonzero. A working F:
           sum of all bits? Let's compute a partner by using TB-like on matching.
           Safer: use the two-block witness and TB only, plus matching with
           F = sum_i (x_{2i}+x_{2i+1} + 2 x_{2i}x_{2i+1}) maybe.
        */
        int s=popcnt(m), p=0;
        for (int i=0;i<5;i++) if (((m>>(2*i))&1) && ((m>>(2*i+1))&1)) p++;
        int P = s + 5*p;
        *q = P&1; *f = P%3;
    } else {
        int wA = popcnt(m & 31u);
        int wB = popcnt(m >> 5);
        int parA = wA & 1, parB = wB & 1;
        *q = parA | parB; /* OR of parities, degree 2: parA + parB + parA*parB over F2 */
        /* Wait OR is parA + parB + parA parB over F2, yes degree 2.
           But parA itself is linear. */
        int FA = (wA * wA) % 3;
        int FB = (wB * wB) % 3;
        *f = (FA + FB) % 3;
        /* q as OR: */
        *q = (parA | parB);
        /* polynomial OR over F2 equals parA xor parB xor (parA&parB) */
        *q = parA ^ parB ^ (parA & parB);
    }
}

static int verify10(int kind) {
    for (uint32_t m=1; m<1024; m++) {
        int q,f; eval10(kind,m,&q,&f);
        if (!q && !f) return 0;
    }
    return 1;
}

/* Affine extension: bits 0..9 old, bit 10 extra.
 * On e=1: q = q10(V) xor a2 xor <c2,V>, F = F10(V) + a3 + <c3,V> mod 3.
 * Search all a2,c2,a3,c3. */
static int extend_affine(int kind) {
    int q0[1024], f0[1024];
    for (int V=0; V<1024; V++) eval10(kind, (uint32_t)V, &q0[V], &f0[V]);
    int hits=0;
    int checked=0;
    for (int L2=0; L2<2048; L2++) { /* bit0 = a2, bits1..10 = c2[0..9] */
        int a2 = L2 & 1;
        int zV[1024], nz=0;
        int q1[1024];
        for (int V=0; V<1024; V++) {
            int lin = a2;
            for (int i=0;i<10;i++) if ((V>>i)&1) lin ^= (L2>>(i+1))&1;
            q1[V] = q0[V] ^ lin;
            if (q1[V]==0) zV[nz++] = V;
        }
        /* e=1, V=0: the singleton extra bit. Must be covered. */
        for (int L3=0; L3<177147; L3++) { /* 3^11 */
            int t=L3;
            int a3=t%3; t/=3;
            int c3[10];
            for (int i=0;i<10;i++){ c3[i]=t%3; t/=3; }
            int ok=1;
            for (int k=0;k<nz;k++) {
                int V=zV[k];
                int fv=f0[V]+a3;
                for (int i=0;i<10;i++) if ((V>>i)&1) fv += c3[i];
                if (fv%3==0) { ok=0; break; }
            }
            checked++;
            if (ok) {
                hits++;
                printf("HIT extend kind=%d L2=%d L3=%d a2=%d a3=%d\n", kind,L2,L3,a2,a3);
                printf("c2:"); for(int i=0;i<10;i++) printf("%d",(L2>>(i+1))&1); printf("\n");
                printf("c3:"); for(int i=0;i<10;i++) printf("%d",c3[i]); printf("\n");
                return hits;
            }
        }
        if ((L2 & 255)==0) printf("extend kind=%d L2=%d/2048 checked=%d\n", kind,L2,checked);
    }
    printf("EXTEND_UNSAT kind=%d checked=%d\n", kind, checked);
    return 0;
}

/* WalkSAT for unrestricted quadratic pairs. */
static int zeros_list(int N, const uint8_t *ql,const uint8_t *qp,
                      const uint8_t *fl,const uint8_t *fp,
                      uint32_t *zs, int zcap) {
    int np=N*(N-1)/2; (void)np;
    uint32_t lim=1u<<N; int z=0;
    for (uint32_t m=1;m<lim;m++) {
        int q=0,f=0,idx=0;
        for (int i=0;i<N;i++) if ((m>>i)&1u){ q^=ql[i]; f+=fl[i]; }
        for (int i=0;i<N;i++) for (int j=i+1;j<N;j++,idx++)
            if (((m>>i)&1u)&&((m>>j)&1u)) { q^=qp[idx]; f+=fp[idx]; }
        if ((q&1)==0 && f%3==0) {
            if (z<zcap) zs[z]=m;
            z++;
        }
    }
    return z;
}

static void walksat(int N, int restarts, int steps) {
    int np=N*(N-1)/2;
    uint8_t ql[32],qp[600],fl[32],fp[600];
    uint32_t zs[4096];
    unsigned rng=42;
    int best=1<<30;
    clock_t t0=clock();
    for (int r=0;r<restarts;r++) {
        for (int i=0;i<N;i++){ rng=rng*1664525u+1013904223u; ql[i]=rng&1; fl[i]=rng%3; }
        for (int i=0;i<np;i++){ rng=rng*1664525u+1013904223u; qp[i]=rng&1; fp[i]=rng%3; }
        /* seed TB on first 10 if N>=10 */
        if (r%2==0 && N>=10) {
            for (int i=0;i<N;i++){ ql[i]= (i<10); fl[i]=(i<10); }
            int idx=0;
            for (int i=0;i<N;i++) for (int j=i+1;j<N;j++,idx++) {
                int pal = (i<10 && j<10 && i+j==9);
                qp[idx]=pal; fp[idx]=pal?2:0;
            }
        }
        int z=zeros_list(N,ql,qp,fl,fp,zs,4096);
        for (int s=0;s<steps;s++) {
            if (z==0) {
                printf("WALKSAT_CAPTURE N=%d r=%d s=%d\n", N,r,s);
                printf("ql:"); for(int i=0;i<N;i++) printf("%d",ql[i]); printf("\n");
                printf("qp:"); for(int i=0;i<np;i++) printf("%d",qp[i]); printf("\n");
                printf("fl:"); for(int i=0;i<N;i++) printf("%d",fl[i]); printf("\n");
                printf("fp:"); for(int i=0;i<np;i++) printf("%d",fp[i]); printf("\n");
                return;
            }
            if (z<best){ best=z; printf("walksat N=%d r=%d s=%d zeros=%d\n",N,r,s,best); fflush(stdout);}            
            rng=rng*1664525u+1013904223u;
            uint32_t m = zs[rng % (z<4096?z:4096)];
            /* flip a coefficient that touches m, pick best among 24 trials */
            int bestz=1<<30, bk=-1, bid=-1, bold=0;
            for (int t=0;t<24;t++) {
                rng=rng*1664525u+1013904223u;
                int kind=rng%4, id, old;
                /* prefer bits/pairs inside m */
                if (kind==0){
                    int b=__builtin_ctz(m); if (rng&1) b=rng%N;
                    id=b; old=ql[id]; ql[id]^=1;
                } else if (kind==1){
                    id=rng%np; old=qp[id]; qp[id]^=1;
                } else if (kind==2){
                    id=rng%N; old=fl[id]; fl[id]=(fl[id]+1+(rng>>4)%2)%3;
                } else {
                    id=rng%np; old=fp[id]; fp[id]=(fp[id]+1+(rng>>4)%2)%3;
                }
                int nz=zeros_list(N,ql,qp,fl,fp,zs,4096);
                if (nz<bestz){ bestz=nz; bk=kind; bid=id; bold=old; }
                /* undo */
                if (kind==0) ql[id]=old;
                else if (kind==1) qp[id]=old;
                else if (kind==2) fl[id]=old;
                else fp[id]=old;
            }
            /* apply best, or random if no improve */
            if (bestz<=z || ((rng>>9)&7)==0) {
                if (bk==0) ql[bid]^=1;
                else if (bk==1) qp[bid]^=1;
                else if (bk==2) fl[bid]=(fl[bid]+1)%3; /* not exact undo-aware; recompute old? */
                /* The stored bold is the old value; we already undid. Re-apply a +1 step from old. */
                if (bk==2) fl[bid]=(bold+1)%3;
                if (bk==3) fp[bid]=(bold+1)%3;
                z=zeros_list(N,ql,qp,fl,fp,zs,4096);
            } else {
                /* random walk */
                rng=rng*1664525u+1013904223u;
                int kind=rng%4;
                if (kind==0) ql[rng%N]^=1;
                else if (kind==1) qp[rng%np]^=1;
                else if (kind==2) fl[rng%N]=(fl[rng%N]+1)%3;
                else fp[rng%np]=(fp[rng%np]+1)%3;
                z=zeros_list(N,ql,qp,fl,fp,zs,4096);
            }
            double sec=(double)(clock()-t0)/CLOCKS_PER_SEC;
            if (sec>80) { printf("WALKSAT_TIMEOUT N=%d best=%d\n",N,best); return; }
        }
    }
    printf("WALKSAT_BEST N=%d zeros=%d\n",N,best);
}

int main(int argc, char **argv) {
    const char *mode=argc>1?argv[1]:"all";
    printf("verify TB10=%d matchTB10=%d twoblock10=%d\n",
           verify10(0), verify10(1), verify10(2));
    if (!strcmp(mode,"extend")||!strcmp(mode,"all")) {
        extend_affine(0);
        extend_affine(1);
        extend_affine(2);
    }
    if (!strcmp(mode,"walk")||!strcmp(mode,"all")) {
        walksat(11, 20, 400);
    }
    return 0;
}
