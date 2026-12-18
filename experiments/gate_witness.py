"""Independent check of the 8-bit line. Emit the Lean separator certificates."""
from pathlib import Path
from itertools import combinations
from cubic_design import masks, rank3
from embedding_search import column_degree
from word_search import ternary

ANF=[5,6,12,20,44,52,65,67,68,69,72,73,74,76,80,81,82,84,96,97,133,140,148,192]
xrange=range(256)
G=[sum((x&t)==t for t in ANF)%2 for x in xrange]
assert G[0]==0 and max(t.bit_count() for t in ANF)==3


def derivative(a):
    return [G[x]^G[x^a]^G[a] for x in xrange]


def score(values):
    return column_degree(sum(1<<x for x in xrange if not values[x]),ternary(8))


def verify():
    gamma={}
    certs={}
    for a in range(1,256):
        q=derivative(a)
        assert not q[0] and not q[a]
        gamma[a]=score([0]+[1-v for v in q[1:]])
        o=score(q)
        assert gamma[a]+o==8
        if a not in (12,72,68):
            continue
        assert G[a] and gamma[a]==5
        cols=masks(8,3)
        _,_,c=rank3([x for x in range(1,256) if not q[x]]+[0],cols)
        assert c is not None
        certs[a]=[(t,v) for t,v in zip(cols,c) if v]
        val=[sum(v for t,v in certs[a] if x&t==t)%3 for x in xrange]
        assert val[0]==1 and not any(val[x] for x in range(1,256) if not q[x])
        w=[(y*(-1)**x.bit_count())%3 for x,y in enumerate(val)]
        assert all(sum(w[x] for x in xrange if x&t==t)%3==0 for t in masks(8,4))
        print('direction',a,'gamma',gamma[a],'separator',o,'dual weight',sum(bool(i) for i in w))
    e={a for a,v in gamma.items() if v>4}
    lines=[(a,b,a^b) for a,b in combinations(sorted(e),2) if b<a^b and a^b in e]
    fanos={tuple(sorted((*p,x,*(x^i for i in p)))) for p in lines for x in e
           if x not in p and all(x^i in e for i in p)}
    print('o(g)',score(G),'expensive',sorted(e),'lines',lines,'Fano planes',sorted(fanos))
    assert e=={12,20,68,72,80,92} and not fanos
    return certs


def digits(t):
    return [i for i in range(8) if t>>i&1]


def vec(t):
    return '!['+','.join(str(t>>i&1) for i in range(8))+']'


def generate(certs):
    s="""import Mod6WeakOR.CubicGate

open Finset

namespace Mod6Statements.Design.BadLine

/-! Explicit counterexample. Coordinates start at zero and the low bit
is coordinate zero. The three certificates are ordinary ternary ANFs. -/

abbrev X := Point 8

def pair (i j : Fin 8) (x : X) : ZMod 2 := x i * x j

def triple (i j k : Fin 8) (x : X) : ZMod 2 := x i * (x j * x k)

lemma pair_deg (i j : Fin 8) (h : i ≠ j) : DegLE 3 (pair i j) := by
  have he : pair i j = mono {i,j} := by funext x; simp [pair,mono,h]
  rw [he]
  exact degLE_mono 3 _ (by simp [h])

lemma triple_deg (i j k : Fin 8) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    DegLE 3 (triple i j k) := by
  have he : triple i j k = mono {i,j,k} := by
    funext x
    simp [triple,mono,h.1,h.2.1,h.2.2]
  rw [he]
  exact degLE_mono 3 _ (by simp [h.1,h.2.1,h.2.2])

def g (x : X) : ZMod 2 :=
"""
    def term(t):
        return ('pair ' if t.bit_count()==2 else 'triple ')+' '.join(map(str,digits(t)))+' x'
    s+='  '+' +\n  '.join(term(t) for t in ANF)+'\n'
    s+='\ntheorem cubic : DegLE 3 g := by\n'
    for i,t in enumerate(ANF):
        item=term(t)[:-2].replace('pair ','pair_deg ').replace('triple ','triple_deg ')+' (by decide)'
        if i:
            item=f'degLE_add 3 _ _ h{i-1} ({item})'
        s+=f'  have h{i} := {item}\n'
    s+=f'  exact h{len(ANF)-1}\n'
    s+="""

lemma g_zero : g 0 = 0 := by decide

def atom (i j k : Fin 8) (x : X) : ZMod 3 :=
  if x i = 0 ∨ x j = 0 ∨ x k = 0 then 0 else 1

lemma atom_low (i j k : Fin 8) : atom i j k ∈ low 8 3 := by
  refine Submodule.subset_span ⟨{i,j,k},?_,?_⟩
  · have h := card_insert_le i {j,k}
    have h' := card_insert_le j {k}
    rw [card_singleton] at h'
    omega
  intro x y h
  simp [atom,h i (by simp),h j (by simp),h k (by simp)]

lemma one_low : (1 : X → ZMod 3) ∈ low 8 3 :=
  Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

lemma all_points {p : X → Prop}
    (h : ∀ a b c d e f g h : ZMod 2, p ![a,b,c,d,e,f,g,h]) (x : X) : p x := by
  have he : ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] = x := by
    funext i; fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
"""
    for a,terms in certs.items():
        s+=f'\ndef v{a} : X := {vec(a)}\n\n'
        s+=f'def sep{a} : X → ZMod 3 :=\n  1'
        proof='  have h0 := one_low\n'
        for j,(t,v) in enumerate(terms[1:]):
            ids=digits(t)
            ids+=[ids[-1]]*(3-len(ids))
            if j%5==0:s+='\n   '
            atoms=' '.join(map(str,ids))
            s+=(' + ' if v==1 else ' - ')+'atom '+atoms
            operation='add_mem' if v==1 else 'sub_mem'
            proof+=f'  have h{j+1} := (low 8 3).{operation} h{j} (atom_low {atoms})\n'
        proof+=f'  exact h{len(terms)-1}'
        s+=f"""

lemma low{a} : sep{a} ∈ low 8 3 := by
{proof}

lemma vanish{a} (x : X) : x ≠ 0 → polarD g v{a} x = 0 → sep{a} x = 0 := by
  apply all_points (p := fun x => x ≠ 0 → polarD g v{a} x = 0 → sep{a} x = 0) _ x
  decide +kernel

theorem expensive{a} : Costly g v{a} := by
  refine ⟨fun he => ?_,?_⟩
  · exact (by decide : v{a} {digits(a)[0]} ≠ 0) (congrFun he _)
  apply (gate_duality (polarD_origin g_zero _) (k := gateBudget 8) (r := 3) (by decide)).mpr
  exact ⟨sep{a},low{a},polarD_origin g_zero _,by decide,fun x _ => vanish{a} x⟩
"""
    s+="""
lemma shift_sum : v12 + v72 = v68 := by funext i; fin_cases i <;> decide

theorem counterexample : DegLE 3 g ∧ g 0 = 0 ∧ ¬ NoCostlyLine g := by
  refine ⟨cubic,g_zero,fun h => h v12 v72 expensive12 expensive72 ?_⟩
  rw [shift_sum]
  exact expensive68

"""
    s+="""/-- A ternary linear factor enforcing equality of two bits. -/
def off (i : Fin 8) (x : X) : ZMod 3 := if x i = 0 then 1 else 0
def align (i j : Fin 8) := off i + off j - 1

lemma off_low (i : Fin 8) : off i ∈ low 8 1 := by
  refine Submodule.subset_span ⟨{i},by simp,fun x y h => ?_⟩
  simp [off,h i (by simp)]

lemma align_low (i j : Fin 8) : align i j ∈ low 8 1 := by
  have h1 : (1 : X → ZMod 3) ∈ low 8 1 :=
    Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩
  exact (low 8 1).sub_mem ((low 8 1).add_mem (off_low i) (off_low j)) h1

lemma five_low {a b c d e : X → ZMod 3}
    (ha : a ∈ low 8 1) (hb : b ∈ low 8 1) (hc : c ∈ low 8 1)
    (hd : d ∈ low 8 1) (he : e ∈ low 8 1) : a*b*c*d*e ∈ low 8 5 :=
  mixed_product (mixed_product (mixed_product (product ha hb) hc) hd) he

def gate12 := align 0 1 * align 2 3 * align 6 7 * off 4 * off 5
def gate68 := align 1 2 * align 3 4 * align 5 6 * off 0 * off 7
def gate72 := align 1 2 * align 3 4 * off 5 * off 6 * off 7

lemma upper12 : GateAt (polarD g v12) 5 := by
  refine ⟨gate12,five_low (align_low 0 1) (align_low 2 3) (align_low 6 7)
    (off_low 4) (off_low 5),by decide,?_⟩
  apply all_points (p := fun x => polarD g v12 x ≠ 0 → gate12 x = 0)
  decide +kernel

lemma upper68 : GateAt (polarD g v68) 5 := by
  refine ⟨gate68,five_low (align_low 1 2) (align_low 3 4) (align_low 5 6)
    (off_low 0) (off_low 7),by decide,?_⟩
  apply all_points (p := fun x => polarD g v68 x ≠ 0 → gate68 x = 0)
  decide +kernel

lemma upper72 : GateAt (polarD g v72) 5 := by
  refine ⟨gate72,five_low (align_low 1 2) (align_low 3 4) (off_low 5)
    (off_low 6) (off_low 7),by decide,?_⟩
  apply all_points (p := fun x => polarD g v72 x ≠ 0 → gate72 x = 0)
  decide +kernel

theorem exact_line :
    v12 + v72 = v68 ∧ ∀ a ∈ ({v12,v72,v68} : Finset X),
      g a = 1 ∧ GateAt (polarD g a) 5 ∧ ¬ GateAt (polarD g a) 4 := by
  refine ⟨shift_sum,?_⟩
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨by decide,upper12,expensive12.2⟩
  · exact ⟨by decide,upper72,expensive72.2⟩
  · exact ⟨by decide,upper68,expensive68.2⟩

end Mod6Statements.Design.BadLine
"""
    return s


if __name__=='__main__':
    src=generate(verify())
    (Path(__file__).resolve().parents[1]/'Mod6WeakOR'/'BadLine.lean').write_text(src)
