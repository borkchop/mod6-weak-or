import Mod6WeakOR.GateDual

open Finset

namespace Mod6Statements.Design

/-! Normalized derivatives, the radical, and a Fano-plane replacement
for the failed hypothesis that expensive shifts contain no line. -/

variable {N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

def polarD (q : Point N → ZMod 2) (a x : Point N) := q (x+a) + q x + q a

def gateBudget (N : ℕ) := N - 2*(N/4)

def Costly (q : Point N → ZMod 2) (a : Point N) :=
  a ≠ 0 ∧ ¬ GateAt (polarD q a) (gateBudget N)

def NoCostlyLine (q : Point N → ZMod 2) : Prop :=
  ∀ a b, Costly q a → Costly q b → Costly q (a+b) → False

lemma bit_cancel (x : Point N) : x+x = 0 := by
  funext i
  exact (by decide : ∀ u : ZMod 2, u+u=0) (x i)

lemma polarD_origin (h0 : q 0 = 0) (a : Point N) : polarD q a 0 = 0 := by
  simp [polarD,h0]
  exact (by decide : ∀ u : ZMod 2, u+u=0) _

lemma polarD_self (h0 : q 0 = 0) (a : Point N) : polarD q a a = 0 := by
  simp [polarD,bit_cancel,h0]
  exact (by decide : ∀ u : ZMod 2, u+u=0) _

lemma polarD_formula (q : Point N → ZMod 2) (a : Point N) :
    polarD q a = fun x => dd a q x + q a := by
  funext x
  unfold polarD dd
  rw [show ∀ b c : ZMod 2, b-c=b+c by decide]

lemma polarD_degree (h : DegLE 3 q) (a : Point N) : DegLE 2 (polarD q a) := by
  rw [polarD_formula]
  exact degLE_add _ _ _ (h a) (degLE_const _ _)

lemma polarD_second (h0 : q 0 = 0) (a b x : Point N) :
    polarD (polarD q a) b x = T3 q a b x := by
  simp only [polarD,T3,dd,zero_add,h0,show ∀ u v : ZMod 2, u-v = u+v by decide]
  ring_nf
  rw [show (3 : ZMod 2) = 1 by decide, mul_one]

theorem radical_shift (h0 : q 0 = 0) (a x : Point N) :
    polarD (polarD q a) a x = 0 := by
  rw [polarD_second h0,T3_self12]

theorem quadratic_part_add (h0 : q 0 = 0) (h : DegLE 3 q) (a b x y : Point N) :
    polarD (polarD q (a+b)) x y =
    polarD (polarD q a) x y + polarD (polarD q b) x y := by
  simp only [polarD_second h0,T3_add1 h]

theorem derivative_line (q : Point N → ZMod 2) (a b x : Point N) :
    polarD q (a+b) x = polarD q a x + polarD q b x + polarD (polarD q a) b x := by
  simp only [polarD]
  rw [add_assoc x b a,add_comm b a]
  generalize q (x+(a+b)) = u; generalize q (a+b) = v
  generalize q (x+b) = w; generalize q (x+a) = y
  generalize q x = z; generalize q a = s; generalize q b = t
  revert u v w y z s t
  decide

/-- A linear form times any function has cheap directions on its kernel. -/
lemma factor_cheap (T : Idx N) (u : Point N → ZMod 2) {a : Point N}
    (ha : ∑ i ∈ T, a i = 0) :
    GateAt (polarD (fun x => (∑ i ∈ T, x i)*u x) a) (gateBudget N) := by
  obtain ⟨g,hg,h0,hg0⟩ := parity_gate T
  have hb : (T.card+1)/2 ≤ gateBudget N := by
    have : T.card ≤ N := by simpa using card_le_univ T
    unfold gateBudget; omega
  have hm : low N ((T.card+1)/2) ≤ low N (gateBudget N) := by
    apply Submodule.span_mono
    rintro f ⟨U,hu,he⟩
    exact ⟨U,hu.trans hb,he⟩
  refine ⟨g,hm hg,h0,fun x hx => hg0 _ ?_⟩
  intro he
  apply hx
  simp [polarD,Pi.add_apply,sum_add_distrib,he,ha]

theorem factor_line (T : Idx N) (u : Point N → ZMod 2) :
    NoCostlyLine (fun x => (∑ i ∈ T, x i)*u x) := by
  intro a b ha hb hc
  have h1 : (∑ i ∈ T, a i) ≠ 0 := fun h => ha.2 (factor_cheap T u h)
  have h2 : (∑ i ∈ T, b i) ≠ 0 := fun h => hb.2 (factor_cheap T u h)
  apply hc.2
  apply factor_cheap
  simp only [Pi.add_apply,sum_add_distrib]
  exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x+y = 0) _ _ h1 h2

theorem star_line (i : Fin N) (u : Point N → ZMod 2) :
    NoCostlyLine (fun x => x i * u x) := by
  simpa using factor_line {i} u

/-- All seven points of a Fano plane, ordered for the two descents. -/
def Plane (p : Point N → Prop) (a b c : Point N) : Prop :=
  p a ∧ p b ∧ p (b+a) ∧ p c ∧ p (c+a) ∧ p (c+b) ∧ p (c+b+a)

def FanoAvoid (q : Point N → ZMod 2) := ∀ a b c, ¬ Plane (Costly q) a b c

def active (f : Point N → ZMod 3) (a : Point N) := a ≠ 0 ∧ f a ≠ 0

lemma plane_mono {p r : Point N → Prop} {a b c : Point N} (h : Plane p a b c)
    (hm : ∀ x, p x → r x) : Plane r a b c := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨hm _ h1,hm _ h2,hm _ h3,hm _ h4,hm _ h5,hm _ h6,hm _ h7⟩

lemma active_costly (hf : f ∈ low N k) (h : Isolates univ q f) (hk : k < N/4)
    (a : Point N) (ha : active f a) : Costly q a := by
  refine ⟨ha.1,?_⟩
  rintro ⟨g,hg,hg0,hgz⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha.1
  have hd := h.descend (a := a) (by simp [OnFace]) ha.1 ha.2 hi
  have hqa : q a = 1 := (zmod2_cases (q a)).resolve_left
    (fun he => ha.2 (h.vanishes a (by simp [OnFace]) ha.1 he))
  have hc := delta_bound (U := univ.erase i) (mixed_product (product hf (translate a hf)) hg)
    (mul_ne_zero hd.value hg0) (fun x hx hn => by
      rw [Pi.mul_apply]
      by_cases hz : polarD q a x = 0
      · apply mul_eq_zero_of_left
        apply hd.vanishes x hx hn
        rwa [polarD_formula,hqa] at hz
      exact mul_eq_zero_of_right _ (hgz x hz))
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,gateBudget] at hc
  omega

lemma erase_ne {x a : Point N} {i : Fin N}
    (hi : a i ≠ 0) (hx : x i = 0) : x+a ≠ 0 := by
  intro he
  apply hi
  simpa [hx] using congrFun he i

theorem active_plane (hf : f ∈ low N k) (h0 : f 0 ≠ 0) (hk : 4*k+2 < N) :
    ∃ a b c, Plane (active f) a b c := by
  obtain ⟨a,_,ha,hfa⟩ := next_point hf h0 (U := univ) (by simp; omega)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  let p := f * fun x => f (x+a)
  have hp : p ∈ low N (k+k) := product hf (translate a hf)
  have hp0 : p 0 ≠ 0 := by simpa [p] using mul_ne_zero h0 hfa
  obtain ⟨b,hb,hbn,hpb⟩ := next_point hp hp0 (U := univ.erase i) (by simp; omega)
  have hbi := hb i (notMem_erase _ _)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hbn
  have hji : j ≠ i := by rintro rfl; exact hj hbi
  have hu : ((univ.erase i).erase j).card = N-1-1 := by
    rw [card_erase_of_mem (by simp [hji])]
    simp
  have hv : (p * fun x => p (x+b)) 0 ≠ 0 := by simpa using mul_ne_zero hp0 hpb
  obtain ⟨c,hc,hcn,hfc⟩ := next_point (product hp (translate b hp)) hv
    (U := (univ.erase i).erase j) (by rw [hu]; omega)
  have hci := hc i (by simp)
  have hcj := hc j (notMem_erase _ _)
  have hcb : (c+b) i = 0 := by simp [hci,hbi]
  simp only [p,Pi.mul_apply,ne_eq,mul_eq_zero,not_or] at hpb hfc
  exact ⟨a,b,c,⟨ha,hfa⟩,⟨hbn,hpb.1⟩,⟨erase_ne hi hbi,hpb.2⟩,
    ⟨hcn,hfc.1.1⟩,⟨erase_ne hi hci,hfc.1.2⟩,
    ⟨erase_ne hj hcj,hfc.2.1⟩,⟨erase_ne hi hcb,hfc.2.2⟩⟩

theorem fano_separator (ha : FanoAvoid q) (hf : f ∈ low N k) (h : Isolates univ q f) :
    N / 4 ≤ k := by
  by_contra! hk
  obtain ⟨a,b,c,hp⟩ := active_plane hf h.value (by omega)
  exact ha a b c (plane_mono hp (active_costly hf h hk))
