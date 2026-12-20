import Mod6WeakOR.CutM6Cert.Ext7Dispatch
import Mod6WeakOR.CutM6Cert.A1Dispatch
import Mod6WeakOR.CutM6Cert.Keys7

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

def keys7Chunk00 : List Nat := [
  1460294512575,
  1460294774719,
  1460298182591,
  1460298969023,
  1460302114751,
  1460302639039,
  1460323348415,
  1460323872703,
  1460327018431,
  1460327804863,
  1460331212735,
  1460331474879
]
theorem keys7Chunk00_ext : ∀ k, k ∈ keys7Chunk00 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk00, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1460294512575 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460294512575 % 2 ^ 28 = 5631935 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_33
  · subst h
    have e1 : 1460294774719 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460294774719 % 2 ^ 28 = 5894079 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_29
  · subst h
    have e1 : 1460298182591 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460298182591 % 2 ^ 28 = 9301951 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_35
  · subst h
    have e1 : 1460298969023 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460298969023 % 2 ^ 28 = 10088383 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_27
  · subst h
    have e1 : 1460302114751 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460302114751 % 2 ^ 28 = 13234111 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_28
  · subst h
    have e1 : 1460302639039 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460302639039 % 2 ^ 28 = 13758399 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_25
  · subst h
    have e1 : 1460323348415 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460323348415 % 2 ^ 28 = 34467775 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_34
  · subst h
    have e1 : 1460323872703 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460323872703 % 2 ^ 28 = 34992063 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_31
  · subst h
    have e1 : 1460327018431 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460327018431 % 2 ^ 28 = 38137791 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_32
  · subst h
    have e1 : 1460327804863 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460327804863 % 2 ^ 28 = 38924223 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_24
  · subst h
    have e1 : 1460331212735 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460331212735 % 2 ^ 28 = 42332095 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_30
  · subst h
    have e1 : 1460331474879 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460331474879 % 2 ^ 28 = 42594239 := by decide
    have e3 : labAt 5440 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_26

theorem keys7Chunk00_a1 : ∀ k, k ∈ keys7Chunk00 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk00, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1460294512575 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460294512575 % 2 ^ 28 = 5631935 := by decide
    simpa [e1, e2] using a1_0
  · subst h
    have e1 : 1460294774719 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460294774719 % 2 ^ 28 = 5894079 := by decide
    simpa [e1, e2] using a1_1
  · subst h
    have e1 : 1460298182591 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460298182591 % 2 ^ 28 = 9301951 := by decide
    simpa [e1, e2] using a1_2
  · subst h
    have e1 : 1460298969023 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460298969023 % 2 ^ 28 = 10088383 := by decide
    simpa [e1, e2] using a1_3
  · subst h
    have e1 : 1460302114751 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460302114751 % 2 ^ 28 = 13234111 := by decide
    simpa [e1, e2] using a1_4
  · subst h
    have e1 : 1460302639039 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460302639039 % 2 ^ 28 = 13758399 := by decide
    simpa [e1, e2] using a1_5
  · subst h
    have e1 : 1460323348415 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460323348415 % 2 ^ 28 = 34467775 := by decide
    simpa [e1, e2] using a1_6
  · subst h
    have e1 : 1460323872703 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460323872703 % 2 ^ 28 = 34992063 := by decide
    simpa [e1, e2] using a1_7
  · subst h
    have e1 : 1460327018431 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460327018431 % 2 ^ 28 = 38137791 := by decide
    simpa [e1, e2] using a1_8
  · subst h
    have e1 : 1460327804863 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460327804863 % 2 ^ 28 = 38924223 := by decide
    simpa [e1, e2] using a1_9
  · subst h
    have e1 : 1460331212735 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460331212735 % 2 ^ 28 = 42332095 := by decide
    simpa [e1, e2] using a1_10
  · subst h
    have e1 : 1460331474879 / 2 ^ 28 = 5440 := by decide
    have e2 : 1460331474879 % 2 ^ 28 = 42594239 := by decide
    simpa [e1, e2] using a1_11

def keys7Chunk01 : List Nat := [
  1464589455295,
  1464589701055,
  1464593125311,
  1464593862591,
  1464597032895,
  1464597524415,
  1464618274751,
  1464618766271,
  1464621936575,
  1464622673855,
  1464626098111,
  1464626343871
]
theorem keys7Chunk01_ext : ∀ k, k ∈ keys7Chunk01 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk01, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1464589455295 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464589455295 % 2 ^ 28 = 5607359 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_36
  · subst h
    have e1 : 1464589701055 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464589701055 % 2 ^ 28 = 5853119 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_38
  · subst h
    have e1 : 1464593125311 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464593125311 % 2 ^ 28 = 9277375 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_37
  · subst h
    have e1 : 1464593862591 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464593862591 % 2 ^ 28 = 10014655 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_39
  · subst h
    have e1 : 1464597032895 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464597032895 % 2 ^ 28 = 13184959 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_42
  · subst h
    have e1 : 1464597524415 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464597524415 % 2 ^ 28 = 13676479 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_43
  · subst h
    have e1 : 1464618274751 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464618274751 % 2 ^ 28 = 34426815 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_40
  · subst h
    have e1 : 1464618766271 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464618766271 % 2 ^ 28 = 34918335 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_41
  · subst h
    have e1 : 1464621936575 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464621936575 % 2 ^ 28 = 38088639 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_44
  · subst h
    have e1 : 1464622673855 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464622673855 % 2 ^ 28 = 38825919 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_46
  · subst h
    have e1 : 1464626098111 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464626098111 % 2 ^ 28 = 42250175 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_45
  · subst h
    have e1 : 1464626343871 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464626343871 % 2 ^ 28 = 42495935 := by decide
    have e3 : labAt 5456 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_47

theorem keys7Chunk01_a1 : ∀ k, k ∈ keys7Chunk01 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk01, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1464589455295 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464589455295 % 2 ^ 28 = 5607359 := by decide
    simpa [e1, e2] using a1_12
  · subst h
    have e1 : 1464589701055 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464589701055 % 2 ^ 28 = 5853119 := by decide
    simpa [e1, e2] using a1_13
  · subst h
    have e1 : 1464593125311 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464593125311 % 2 ^ 28 = 9277375 := by decide
    simpa [e1, e2] using a1_14
  · subst h
    have e1 : 1464593862591 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464593862591 % 2 ^ 28 = 10014655 := by decide
    simpa [e1, e2] using a1_15
  · subst h
    have e1 : 1464597032895 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464597032895 % 2 ^ 28 = 13184959 := by decide
    simpa [e1, e2] using a1_16
  · subst h
    have e1 : 1464597524415 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464597524415 % 2 ^ 28 = 13676479 := by decide
    simpa [e1, e2] using a1_17
  · subst h
    have e1 : 1464618274751 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464618274751 % 2 ^ 28 = 34426815 := by decide
    simpa [e1, e2] using a1_18
  · subst h
    have e1 : 1464618766271 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464618766271 % 2 ^ 28 = 34918335 := by decide
    simpa [e1, e2] using a1_19
  · subst h
    have e1 : 1464621936575 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464621936575 % 2 ^ 28 = 38088639 := by decide
    simpa [e1, e2] using a1_20
  · subst h
    have e1 : 1464622673855 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464622673855 % 2 ^ 28 = 38825919 := by decide
    simpa [e1, e2] using a1_21
  · subst h
    have e1 : 1464626098111 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464626098111 % 2 ^ 28 = 42250175 := by decide
    simpa [e1, e2] using a1_22
  · subst h
    have e1 : 1464626343871 / 2 ^ 28 = 5456 := by decide
    have e2 : 1464626343871 % 2 ^ 28 = 42495935 := by decide
    simpa [e1, e2] using a1_23

def keys7Chunk02 : List Nat := [
  1465926029246,
  1465926148285,
  1465926151939,
  1465927868731,
  1465927872133,
  1465927975302,
  1465938887223,
  1465938890121,
  1465938977418,
  1465940206348,
  1465940282416,
  1465964332079
]
theorem keys7Chunk02_ext : ∀ k, k ∈ keys7Chunk02 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk02, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1465926029246 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926029246 % 2 ^ 28 = 4030 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_82
  · subst h
    have e1 : 1465926148285 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926148285 % 2 ^ 28 = 123069 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_104
  · subst h
    have e1 : 1465926151939 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926151939 % 2 ^ 28 = 126723 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_109
  · subst h
    have e1 : 1465927868731 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927868731 % 2 ^ 28 = 1843515 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_111
  · subst h
    have e1 : 1465927872133 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927872133 % 2 ^ 28 = 1846917 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_102
  · subst h
    have e1 : 1465927975302 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927975302 % 2 ^ 28 = 1950086 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_80
  · subst h
    have e1 : 1465938887223 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938887223 % 2 ^ 28 = 12862007 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_114
  · subst h
    have e1 : 1465938890121 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938890121 % 2 ^ 28 = 12864905 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_100
  · subst h
    have e1 : 1465938977418 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938977418 % 2 ^ 28 = 12952202 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_78
  · subst h
    have e1 : 1465940206348 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465940206348 % 2 ^ 28 = 14181132 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_70
  · subst h
    have e1 : 1465940282416 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465940282416 % 2 ^ 28 = 14257200 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_48
  · subst h
    have e1 : 1465964332079 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964332079 % 2 ^ 28 = 38306863 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_116

theorem keys7Chunk02_a1 : ∀ k, k ∈ keys7Chunk02 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk02, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1465926029246 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926029246 % 2 ^ 28 = 4030 := by decide
    simpa [e1, e2] using a1_24
  · subst h
    have e1 : 1465926148285 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926148285 % 2 ^ 28 = 123069 := by decide
    simpa [e1, e2] using a1_25
  · subst h
    have e1 : 1465926151939 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465926151939 % 2 ^ 28 = 126723 := by decide
    simpa [e1, e2] using a1_26
  · subst h
    have e1 : 1465927868731 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927868731 % 2 ^ 28 = 1843515 := by decide
    simpa [e1, e2] using a1_27
  · subst h
    have e1 : 1465927872133 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927872133 % 2 ^ 28 = 1846917 := by decide
    simpa [e1, e2] using a1_28
  · subst h
    have e1 : 1465927975302 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465927975302 % 2 ^ 28 = 1950086 := by decide
    simpa [e1, e2] using a1_29
  · subst h
    have e1 : 1465938887223 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938887223 % 2 ^ 28 = 12862007 := by decide
    simpa [e1, e2] using a1_30
  · subst h
    have e1 : 1465938890121 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938890121 % 2 ^ 28 = 12864905 := by decide
    simpa [e1, e2] using a1_31
  · subst h
    have e1 : 1465938977418 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465938977418 % 2 ^ 28 = 12952202 := by decide
    simpa [e1, e2] using a1_32
  · subst h
    have e1 : 1465940206348 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465940206348 % 2 ^ 28 = 14181132 := by decide
    simpa [e1, e2] using a1_33
  · subst h
    have e1 : 1465940282416 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465940282416 % 2 ^ 28 = 14257200 := by decide
    simpa [e1, e2] using a1_34
  · subst h
    have e1 : 1465964332079 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964332079 % 2 ^ 28 = 38306863 := by decide
    simpa [e1, e2] using a1_35

def keys7Chunk03 : List Nat := [
  1465964333969,
  1465964389522,
  1465965126932,
  1465965169192,
  1465968805400,
  1465968830756,
  1465969076386,
  1465969084321,
  1465969084447,
  2565437653055,
  2565437656961,
  2565437776002
]
theorem keys7Chunk03_ext : ∀ k, k ∈ keys7Chunk03 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk03, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1465964333969 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964333969 % 2 ^ 28 = 38308753 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_97
  · subst h
    have e1 : 1465964389522 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964389522 % 2 ^ 28 = 38364306 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_75
  · subst h
    have e1 : 1465965126932 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465965126932 % 2 ^ 28 = 39101716 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_67
  · subst h
    have e1 : 1465965169192 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465965169192 % 2 ^ 28 = 39143976 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_55
  · subst h
    have e1 : 1465968805400 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465968805400 % 2 ^ 28 = 42780184 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_58
  · subst h
    have e1 : 1465968830756 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465968830756 % 2 ^ 28 = 42805540 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_64
  · subst h
    have e1 : 1465969076386 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969076386 % 2 ^ 28 = 43051170 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_72
  · subst h
    have e1 : 1465969084321 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969084321 % 2 ^ 28 = 43059105 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_94
  · subst h
    have e1 : 1465969084447 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969084447 % 2 ^ 28 = 43059231 := by decide
    have e3 : labAt 5461 6 = 1 := by decide
    simpa [e1, e2, e3] using ext7_118
  · subst h
    have e1 : 2565437653055 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437653055 % 2 ^ 28 = 63 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_119
  · subst h
    have e1 : 2565437656961 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437656961 % 2 ^ 28 = 3969 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_95
  · subst h
    have e1 : 2565437776002 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437776002 % 2 ^ 28 = 123010 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_73

theorem keys7Chunk03_a1 : ∀ k, k ∈ keys7Chunk03 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk03, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 1465964333969 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964333969 % 2 ^ 28 = 38308753 := by decide
    simpa [e1, e2] using a1_36
  · subst h
    have e1 : 1465964389522 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465964389522 % 2 ^ 28 = 38364306 := by decide
    simpa [e1, e2] using a1_37
  · subst h
    have e1 : 1465965126932 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465965126932 % 2 ^ 28 = 39101716 := by decide
    simpa [e1, e2] using a1_38
  · subst h
    have e1 : 1465965169192 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465965169192 % 2 ^ 28 = 39143976 := by decide
    simpa [e1, e2] using a1_39
  · subst h
    have e1 : 1465968805400 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465968805400 % 2 ^ 28 = 42780184 := by decide
    simpa [e1, e2] using a1_40
  · subst h
    have e1 : 1465968830756 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465968830756 % 2 ^ 28 = 42805540 := by decide
    simpa [e1, e2] using a1_41
  · subst h
    have e1 : 1465969076386 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969076386 % 2 ^ 28 = 43051170 := by decide
    simpa [e1, e2] using a1_42
  · subst h
    have e1 : 1465969084321 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969084321 % 2 ^ 28 = 43059105 := by decide
    simpa [e1, e2] using a1_43
  · subst h
    have e1 : 1465969084447 / 2 ^ 28 = 5461 := by decide
    have e2 : 1465969084447 % 2 ^ 28 = 43059231 := by decide
    simpa [e1, e2] using a1_44
  · subst h
    have e1 : 2565437653055 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437653055 % 2 ^ 28 = 63 := by decide
    simpa [e1, e2] using a1_45
  · subst h
    have e1 : 2565437656961 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437656961 % 2 ^ 28 = 3969 := by decide
    simpa [e1, e2] using a1_46
  · subst h
    have e1 : 2565437776002 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565437776002 % 2 ^ 28 = 123010 := by decide
    simpa [e1, e2] using a1_47

def keys7Chunk04 : List Nat := [
  2565439496452,
  2565450514952,
  2565475959824,
  2565480712255,
  2565480714145,
  2565480714174,
  2565480769698,
  2565480769725,
  2565480771363,
  2565481507108,
  2565481507131,
  2565481508517
]
theorem keys7Chunk04_ext : ∀ k, k ∈ keys7Chunk04 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk04, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2565439496452 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565439496452 % 2 ^ 28 = 1843460 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_65
  · subst h
    have e1 : 2565450514952 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565450514952 % 2 ^ 28 = 12861960 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_56
  · subst h
    have e1 : 2565475959824 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565475959824 % 2 ^ 28 = 38306832 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_49
  · subst h
    have e1 : 2565480712255 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480712255 % 2 ^ 28 = 43059263 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_120
  · subst h
    have e1 : 2565480714145 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480714145 % 2 ^ 28 = 43061153 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_96
  · subst h
    have e1 : 2565480714174 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480714174 % 2 ^ 28 = 43061182 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_83
  · subst h
    have e1 : 2565480769698 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480769698 % 2 ^ 28 = 43116706 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_74
  · subst h
    have e1 : 2565480769725 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480769725 % 2 ^ 28 = 43116733 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_105
  · subst h
    have e1 : 2565480771363 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480771363 % 2 ^ 28 = 43118371 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_110
  · subst h
    have e1 : 2565481507108 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481507108 % 2 ^ 28 = 43854116 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_66
  · subst h
    have e1 : 2565481507131 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481507131 % 2 ^ 28 = 43854139 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_112
  · subst h
    have e1 : 2565481508517 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481508517 % 2 ^ 28 = 43855525 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_103

theorem keys7Chunk04_a1 : ∀ k, k ∈ keys7Chunk04 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk04, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2565439496452 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565439496452 % 2 ^ 28 = 1843460 := by decide
    simpa [e1, e2] using a1_48
  · subst h
    have e1 : 2565450514952 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565450514952 % 2 ^ 28 = 12861960 := by decide
    simpa [e1, e2] using a1_49
  · subst h
    have e1 : 2565475959824 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565475959824 % 2 ^ 28 = 38306832 := by decide
    simpa [e1, e2] using a1_50
  · subst h
    have e1 : 2565480712255 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480712255 % 2 ^ 28 = 43059263 := by decide
    simpa [e1, e2] using a1_51
  · subst h
    have e1 : 2565480714145 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480714145 % 2 ^ 28 = 43061153 := by decide
    simpa [e1, e2] using a1_52
  · subst h
    have e1 : 2565480714174 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480714174 % 2 ^ 28 = 43061182 := by decide
    simpa [e1, e2] using a1_53
  · subst h
    have e1 : 2565480769698 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480769698 % 2 ^ 28 = 43116706 := by decide
    simpa [e1, e2] using a1_54
  · subst h
    have e1 : 2565480769725 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480769725 % 2 ^ 28 = 43116733 := by decide
    simpa [e1, e2] using a1_55
  · subst h
    have e1 : 2565480771363 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565480771363 % 2 ^ 28 = 43118371 := by decide
    simpa [e1, e2] using a1_56
  · subst h
    have e1 : 2565481507108 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481507108 % 2 ^ 28 = 43854116 := by decide
    simpa [e1, e2] using a1_57
  · subst h
    have e1 : 2565481507131 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481507131 % 2 ^ 28 = 43854139 := by decide
    simpa [e1, e2] using a1_58
  · subst h
    have e1 : 2565481508517 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481508517 % 2 ^ 28 = 43855525 := by decide
    simpa [e1, e2] using a1_59

def keys7Chunk05 : List Nat := [
  2565481548198,
  2565481549368,
  2565485185576,
  2565485185591,
  2565485186473,
  2565485210282,
  2565485210932,
  2565485456172,
  2565485456562,
  2565485464497,
  2565485464623,
  2565485464624
]
theorem keys7Chunk05_ext : ∀ k, k ∈ keys7Chunk05 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk05, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2565481548198 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481548198 % 2 ^ 28 = 43895206 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_81
  · subst h
    have e1 : 2565481549368 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481549368 % 2 ^ 28 = 43896376 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_59
  · subst h
    have e1 : 2565485185576 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485185576 % 2 ^ 28 = 47532584 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_57
  · subst h
    have e1 : 2565485185591 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485185591 % 2 ^ 28 = 47532599 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_115
  · subst h
    have e1 : 2565485186473 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485186473 % 2 ^ 28 = 47533481 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_101
  · subst h
    have e1 : 2565485210282 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485210282 % 2 ^ 28 = 47557290 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_79
  · subst h
    have e1 : 2565485210932 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485210932 % 2 ^ 28 = 47557940 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_68
  · subst h
    have e1 : 2565485456172 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485456172 % 2 ^ 28 = 47803180 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_71
  · subst h
    have e1 : 2565485456562 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485456562 % 2 ^ 28 = 47803570 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_76
  · subst h
    have e1 : 2565485464497 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464497 % 2 ^ 28 = 47811505 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_98
  · subst h
    have e1 : 2565485464623 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464623 % 2 ^ 28 = 47811631 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_117
  · subst h
    have e1 : 2565485464624 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464624 % 2 ^ 28 = 47811632 := by decide
    have e3 : labAt 9557 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_50

theorem keys7Chunk05_a1 : ∀ k, k ∈ keys7Chunk05 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk05, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2565481548198 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481548198 % 2 ^ 28 = 43895206 := by decide
    simpa [e1, e2] using a1_60
  · subst h
    have e1 : 2565481549368 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565481549368 % 2 ^ 28 = 43896376 := by decide
    simpa [e1, e2] using a1_61
  · subst h
    have e1 : 2565485185576 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485185576 % 2 ^ 28 = 47532584 := by decide
    simpa [e1, e2] using a1_62
  · subst h
    have e1 : 2565485185591 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485185591 % 2 ^ 28 = 47532599 := by decide
    simpa [e1, e2] using a1_63
  · subst h
    have e1 : 2565485186473 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485186473 % 2 ^ 28 = 47533481 := by decide
    simpa [e1, e2] using a1_64
  · subst h
    have e1 : 2565485210282 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485210282 % 2 ^ 28 = 47557290 := by decide
    simpa [e1, e2] using a1_65
  · subst h
    have e1 : 2565485210932 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485210932 % 2 ^ 28 = 47557940 := by decide
    simpa [e1, e2] using a1_66
  · subst h
    have e1 : 2565485456172 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485456172 % 2 ^ 28 = 47803180 := by decide
    simpa [e1, e2] using a1_67
  · subst h
    have e1 : 2565485456562 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485456562 % 2 ^ 28 = 47803570 := by decide
    simpa [e1, e2] using a1_68
  · subst h
    have e1 : 2565485464497 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464497 % 2 ^ 28 = 47811505 := by decide
    simpa [e1, e2] using a1_69
  · subst h
    have e1 : 2565485464623 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464623 % 2 ^ 28 = 47811631 := by decide
    simpa [e1, e2] using a1_70
  · subst h
    have e1 : 2565485464624 / 2 ^ 28 = 9557 := by decide
    have e2 : 2565485464624 % 2 ^ 28 = 47811632 := by decide
    simpa [e1, e2] using a1_71

def keys7Chunk06 : List Nat := [
  2840320312336,
  2840325064736,
  2840349114368,
  2840349114431,
  2840349118337,
  2840349237378,
  2840350957828,
  2840361976328,
  2840363371568,
  2909036990398,
  2909036998333,
  2909036998459
]
theorem keys7Chunk06_ext : ∀ k, k ∈ keys7Chunk06 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk06, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2840320312336 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840320312336 % 2 ^ 28 = 4752400 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_53
  · subst h
    have e1 : 2840325064736 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840325064736 % 2 ^ 28 = 9504800 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_52
  · subst h
    have e1 : 2840349114368 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349114368 % 2 ^ 28 = 33554432 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_51
  · subst h
    have e1 : 2840349114431 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349114431 % 2 ^ 28 = 33554495 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_121
  · subst h
    have e1 : 2840349118337 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349118337 % 2 ^ 28 = 33558401 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_99
  · subst h
    have e1 : 2840349237378 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349237378 % 2 ^ 28 = 33677442 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_77
  · subst h
    have e1 : 2840350957828 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840350957828 % 2 ^ 28 = 35397892 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_69
  · subst h
    have e1 : 2840361976328 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840361976328 % 2 ^ 28 = 46416392 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_60
  · subst h
    have e1 : 2840363371568 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840363371568 % 2 ^ 28 = 47811632 := by decide
    have e3 : labAt 10581 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_54
  · subst h
    have e1 : 2909036990398 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036990398 % 2 ^ 28 = 1953726 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_84
  · subst h
    have e1 : 2909036998333 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036998333 % 2 ^ 28 = 1961661 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_106
  · subst h
    have e1 : 2909036998459 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036998459 % 2 ^ 28 = 1961787 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_113

theorem keys7Chunk06_a1 : ∀ k, k ∈ keys7Chunk06 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk06, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2840320312336 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840320312336 % 2 ^ 28 = 4752400 := by decide
    simpa [e1, e2] using a1_72
  · subst h
    have e1 : 2840325064736 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840325064736 % 2 ^ 28 = 9504800 := by decide
    simpa [e1, e2] using a1_73
  · subst h
    have e1 : 2840349114368 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349114368 % 2 ^ 28 = 33554432 := by decide
    simpa [e1, e2] using a1_74
  · subst h
    have e1 : 2840349114431 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349114431 % 2 ^ 28 = 33554495 := by decide
    simpa [e1, e2] using a1_75
  · subst h
    have e1 : 2840349118337 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349118337 % 2 ^ 28 = 33558401 := by decide
    simpa [e1, e2] using a1_76
  · subst h
    have e1 : 2840349237378 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840349237378 % 2 ^ 28 = 33677442 := by decide
    simpa [e1, e2] using a1_77
  · subst h
    have e1 : 2840350957828 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840350957828 % 2 ^ 28 = 35397892 := by decide
    simpa [e1, e2] using a1_78
  · subst h
    have e1 : 2840361976328 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840361976328 % 2 ^ 28 = 46416392 := by decide
    simpa [e1, e2] using a1_79
  · subst h
    have e1 : 2840363371568 / 2 ^ 28 = 10581 := by decide
    have e2 : 2840363371568 % 2 ^ 28 = 47811632 := by decide
    simpa [e1, e2] using a1_80
  · subst h
    have e1 : 2909036990398 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036990398 % 2 ^ 28 = 1953726 := by decide
    simpa [e1, e2] using a1_81
  · subst h
    have e1 : 2909036998333 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036998333 % 2 ^ 28 = 1961661 := by decide
    simpa [e1, e2] using a1_82
  · subst h
    have e1 : 2909036998459 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909036998459 % 2 ^ 28 = 1961787 := by decide
    simpa [e1, e2] using a1_83

def keys7Chunk07 : List Nat := [
  2909039239559,
  2909040068120,
  2909043433863,
  2909044820520,
  2909068599687,
  2909070265392,
  2920583266304,
  2920583528448,
  2920586936320,
  2920587722752,
  2920590868480,
  2920591392768
]
theorem keys7Chunk07_ext : ∀ k, k ∈ keys7Chunk07 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk07, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2909039239559 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909039239559 % 2 ^ 28 = 4202887 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_126
  · subst h
    have e1 : 2909040068120 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909040068120 % 2 ^ 28 = 5031448 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_63
  · subst h
    have e1 : 2909043433863 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909043433863 % 2 ^ 28 = 8397191 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_125
  · subst h
    have e1 : 2909044820520 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909044820520 % 2 ^ 28 = 9783848 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_62
  · subst h
    have e1 : 2909068599687 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909068599687 % 2 ^ 28 = 33563015 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_124
  · subst h
    have e1 : 2909070265392 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909070265392 % 2 ^ 28 = 35228720 := by decide
    have e3 : labAt 10837 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_61
  · subst h
    have e1 : 2920583266304 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920583266304 % 2 ^ 28 = 5505024 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_9
  · subst h
    have e1 : 2920583528448 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920583528448 % 2 ^ 28 = 5767168 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_5
  · subst h
    have e1 : 2920586936320 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920586936320 % 2 ^ 28 = 9175040 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_11
  · subst h
    have e1 : 2920587722752 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920587722752 % 2 ^ 28 = 9961472 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_3
  · subst h
    have e1 : 2920590868480 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920590868480 % 2 ^ 28 = 13107200 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_4
  · subst h
    have e1 : 2920591392768 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920591392768 % 2 ^ 28 = 13631488 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_1

theorem keys7Chunk07_a1 : ∀ k, k ∈ keys7Chunk07 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk07, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2909039239559 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909039239559 % 2 ^ 28 = 4202887 := by decide
    simpa [e1, e2] using a1_84
  · subst h
    have e1 : 2909040068120 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909040068120 % 2 ^ 28 = 5031448 := by decide
    simpa [e1, e2] using a1_85
  · subst h
    have e1 : 2909043433863 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909043433863 % 2 ^ 28 = 8397191 := by decide
    simpa [e1, e2] using a1_86
  · subst h
    have e1 : 2909044820520 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909044820520 % 2 ^ 28 = 9783848 := by decide
    simpa [e1, e2] using a1_87
  · subst h
    have e1 : 2909068599687 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909068599687 % 2 ^ 28 = 33563015 := by decide
    simpa [e1, e2] using a1_88
  · subst h
    have e1 : 2909070265392 / 2 ^ 28 = 10837 := by decide
    have e2 : 2909070265392 % 2 ^ 28 = 35228720 := by decide
    simpa [e1, e2] using a1_89
  · subst h
    have e1 : 2920583266304 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920583266304 % 2 ^ 28 = 5505024 := by decide
    simpa [e1, e2] using a1_90
  · subst h
    have e1 : 2920583528448 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920583528448 % 2 ^ 28 = 5767168 := by decide
    simpa [e1, e2] using a1_91
  · subst h
    have e1 : 2920586936320 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920586936320 % 2 ^ 28 = 9175040 := by decide
    simpa [e1, e2] using a1_92
  · subst h
    have e1 : 2920587722752 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920587722752 % 2 ^ 28 = 9961472 := by decide
    simpa [e1, e2] using a1_93
  · subst h
    have e1 : 2920590868480 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920590868480 % 2 ^ 28 = 13107200 := by decide
    simpa [e1, e2] using a1_94
  · subst h
    have e1 : 2920591392768 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920591392768 % 2 ^ 28 = 13631488 := by decide
    simpa [e1, e2] using a1_95

def keys7Chunk08 : List Nat := [
  2920612102144,
  2920612626432,
  2920615772160,
  2920616558592,
  2920619966464,
  2920620228608,
  2926215032639,
  2926215032765,
  2926215032766,
  2926220148867,
  2926223818883,
  2926248722563
]
theorem keys7Chunk08_ext : ∀ k, k ∈ keys7Chunk08 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk08, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2920612102144 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920612102144 % 2 ^ 28 = 34340864 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_10
  · subst h
    have e1 : 2920612626432 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920612626432 % 2 ^ 28 = 34865152 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_7
  · subst h
    have e1 : 2920615772160 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920615772160 % 2 ^ 28 = 38010880 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_8
  · subst h
    have e1 : 2920616558592 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920616558592 % 2 ^ 28 = 38797312 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_0
  · subst h
    have e1 : 2920619966464 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920619966464 % 2 ^ 28 = 42205184 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_6
  · subst h
    have e1 : 2920620228608 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920620228608 % 2 ^ 28 = 42467328 := by decide
    have e3 : labAt 10880 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_2
  · subst h
    have e1 : 2926215032639 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032639 % 2 ^ 28 = 126783 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_123
  · subst h
    have e1 : 2926215032765 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032765 % 2 ^ 28 = 126909 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_108
  · subst h
    have e1 : 2926215032766 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032766 % 2 ^ 28 = 126910 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_86
  · subst h
    have e1 : 2926220148867 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926220148867 % 2 ^ 28 = 5243011 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_127
  · subst h
    have e1 : 2926223818883 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926223818883 % 2 ^ 28 = 8913027 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_128
  · subst h
    have e1 : 2926248722563 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926248722563 % 2 ^ 28 = 33816707 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_129

theorem keys7Chunk08_a1 : ∀ k, k ∈ keys7Chunk08 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk08, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2920612102144 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920612102144 % 2 ^ 28 = 34340864 := by decide
    simpa [e1, e2] using a1_96
  · subst h
    have e1 : 2920612626432 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920612626432 % 2 ^ 28 = 34865152 := by decide
    simpa [e1, e2] using a1_97
  · subst h
    have e1 : 2920615772160 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920615772160 % 2 ^ 28 = 38010880 := by decide
    simpa [e1, e2] using a1_98
  · subst h
    have e1 : 2920616558592 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920616558592 % 2 ^ 28 = 38797312 := by decide
    simpa [e1, e2] using a1_99
  · subst h
    have e1 : 2920619966464 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920619966464 % 2 ^ 28 = 42205184 := by decide
    simpa [e1, e2] using a1_100
  · subst h
    have e1 : 2920620228608 / 2 ^ 28 = 10880 := by decide
    have e2 : 2920620228608 % 2 ^ 28 = 42467328 := by decide
    simpa [e1, e2] using a1_101
  · subst h
    have e1 : 2926215032639 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032639 % 2 ^ 28 = 126783 := by decide
    simpa [e1, e2] using a1_102
  · subst h
    have e1 : 2926215032765 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032765 % 2 ^ 28 = 126909 := by decide
    simpa [e1, e2] using a1_103
  · subst h
    have e1 : 2926215032766 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926215032766 % 2 ^ 28 = 126910 := by decide
    simpa [e1, e2] using a1_104
  · subst h
    have e1 : 2926220148867 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926220148867 % 2 ^ 28 = 5243011 := by decide
    simpa [e1, e2] using a1_105
  · subst h
    have e1 : 2926223818883 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926223818883 % 2 ^ 28 = 8913027 := by decide
    simpa [e1, e2] using a1_106
  · subst h
    have e1 : 2926248722563 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926248722563 % 2 ^ 28 = 33816707 := by decide
    simpa [e1, e2] using a1_107

def keys7Chunk09 : List Nat := [
  2926262878271,
  2926262882177,
  2926263001218,
  2929173299200,
  2929173544960,
  2929176969216,
  2929177706496,
  2929180876800,
  2929181368320,
  2929202118656,
  2929202610176,
  2929205780480
]
theorem keys7Chunk09_ext : ∀ k, k ∈ keys7Chunk09 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk09, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2926262878271 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926262878271 % 2 ^ 28 = 47972415 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_122
  · subst h
    have e1 : 2926262882177 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926262882177 % 2 ^ 28 = 47976321 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_107
  · subst h
    have e1 : 2926263001218 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926263001218 % 2 ^ 28 = 48095362 := by decide
    have e3 : labAt 10901 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_85
  · subst h
    have e1 : 2929173299200 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929173299200 % 2 ^ 28 = 5603328 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_12
  · subst h
    have e1 : 2929173544960 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929173544960 % 2 ^ 28 = 5849088 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_14
  · subst h
    have e1 : 2929176969216 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929176969216 % 2 ^ 28 = 9273344 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_13
  · subst h
    have e1 : 2929177706496 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929177706496 % 2 ^ 28 = 10010624 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_15
  · subst h
    have e1 : 2929180876800 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929180876800 % 2 ^ 28 = 13180928 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_18
  · subst h
    have e1 : 2929181368320 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929181368320 % 2 ^ 28 = 13672448 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_19
  · subst h
    have e1 : 2929202118656 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929202118656 % 2 ^ 28 = 34422784 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_16
  · subst h
    have e1 : 2929202610176 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929202610176 % 2 ^ 28 = 34914304 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_17
  · subst h
    have e1 : 2929205780480 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929205780480 % 2 ^ 28 = 38084608 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_20

theorem keys7Chunk09_a1 : ∀ k, k ∈ keys7Chunk09 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk09, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2926262878271 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926262878271 % 2 ^ 28 = 47972415 := by decide
    simpa [e1, e2] using a1_108
  · subst h
    have e1 : 2926262882177 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926262882177 % 2 ^ 28 = 47976321 := by decide
    simpa [e1, e2] using a1_109
  · subst h
    have e1 : 2926263001218 / 2 ^ 28 = 10901 := by decide
    have e2 : 2926263001218 % 2 ^ 28 = 48095362 := by decide
    simpa [e1, e2] using a1_110
  · subst h
    have e1 : 2929173299200 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929173299200 % 2 ^ 28 = 5603328 := by decide
    simpa [e1, e2] using a1_111
  · subst h
    have e1 : 2929173544960 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929173544960 % 2 ^ 28 = 5849088 := by decide
    simpa [e1, e2] using a1_112
  · subst h
    have e1 : 2929176969216 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929176969216 % 2 ^ 28 = 9273344 := by decide
    simpa [e1, e2] using a1_113
  · subst h
    have e1 : 2929177706496 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929177706496 % 2 ^ 28 = 10010624 := by decide
    simpa [e1, e2] using a1_114
  · subst h
    have e1 : 2929180876800 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929180876800 % 2 ^ 28 = 13180928 := by decide
    simpa [e1, e2] using a1_115
  · subst h
    have e1 : 2929181368320 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929181368320 % 2 ^ 28 = 13672448 := by decide
    simpa [e1, e2] using a1_116
  · subst h
    have e1 : 2929202118656 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929202118656 % 2 ^ 28 = 34422784 := by decide
    simpa [e1, e2] using a1_117
  · subst h
    have e1 : 2929202610176 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929202610176 % 2 ^ 28 = 34914304 := by decide
    simpa [e1, e2] using a1_118
  · subst h
    have e1 : 2929205780480 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929205780480 % 2 ^ 28 = 38084608 := by decide
    simpa [e1, e2] using a1_119

def keys7Chunk10 : List Nat := [
  2929206517760,
  2929209942016,
  2929210187776,
  2930514913182,
  2930519665582,
  2930545110454,
  2930556128954,
  2930557849404,
  2930557968384,
  2930557968447,
  2930557972353,
  2930557972414
]
theorem keys7Chunk10_ext : ∀ k, k ∈ keys7Chunk10 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2929206517760 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929206517760 % 2 ^ 28 = 38821888 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_22
  · subst h
    have e1 : 2929209942016 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929209942016 % 2 ^ 28 = 42246144 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_21
  · subst h
    have e1 : 2929210187776 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929210187776 % 2 ^ 28 = 42491904 := by decide
    have e3 : labAt 10912 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_23
  · subst h
    have e1 : 2930514913182 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930514913182 % 2 ^ 28 = 5040030 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_92
  · subst h
    have e1 : 2930519665582 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930519665582 % 2 ^ 28 = 9792430 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_91
  · subst h
    have e1 : 2930545110454 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930545110454 % 2 ^ 28 = 35237302 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_90
  · subst h
    have e1 : 2930556128954 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930556128954 % 2 ^ 28 = 46255802 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_89
  · subst h
    have e1 : 2930557849404 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557849404 % 2 ^ 28 = 47976252 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_88
  · subst h
    have e1 : 2930557968384 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557968384 % 2 ^ 28 = 48095232 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_87
  · subst h
    have e1 : 2930557968447 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557968447 % 2 ^ 28 = 48095295 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_131
  · subst h
    have e1 : 2930557972353 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557972353 % 2 ^ 28 = 48099201 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_130
  · subst h
    have e1 : 2930557972414 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557972414 % 2 ^ 28 = 48099262 := by decide
    have e3 : labAt 10917 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_93

theorem keys7Chunk10_a1 : ∀ k, k ∈ keys7Chunk10 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2929206517760 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929206517760 % 2 ^ 28 = 38821888 := by decide
    simpa [e1, e2] using a1_120
  · subst h
    have e1 : 2929209942016 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929209942016 % 2 ^ 28 = 42246144 := by decide
    simpa [e1, e2] using a1_121
  · subst h
    have e1 : 2929210187776 / 2 ^ 28 = 10912 := by decide
    have e2 : 2929210187776 % 2 ^ 28 = 42491904 := by decide
    simpa [e1, e2] using a1_122
  · subst h
    have e1 : 2930514913182 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930514913182 % 2 ^ 28 = 5040030 := by decide
    simpa [e1, e2] using a1_123
  · subst h
    have e1 : 2930519665582 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930519665582 % 2 ^ 28 = 9792430 := by decide
    simpa [e1, e2] using a1_124
  · subst h
    have e1 : 2930545110454 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930545110454 % 2 ^ 28 = 35237302 := by decide
    simpa [e1, e2] using a1_125
  · subst h
    have e1 : 2930556128954 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930556128954 % 2 ^ 28 = 46255802 := by decide
    simpa [e1, e2] using a1_126
  · subst h
    have e1 : 2930557849404 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557849404 % 2 ^ 28 = 47976252 := by decide
    simpa [e1, e2] using a1_127
  · subst h
    have e1 : 2930557968384 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557968384 % 2 ^ 28 = 48095232 := by decide
    simpa [e1, e2] using a1_128
  · subst h
    have e1 : 2930557968447 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557968447 % 2 ^ 28 = 48095295 := by decide
    simpa [e1, e2] using a1_129
  · subst h
    have e1 : 2930557972353 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557972353 % 2 ^ 28 = 48099201 := by decide
    simpa [e1, e2] using a1_130
  · subst h
    have e1 : 2930557972414 / 2 ^ 28 = 10917 := by decide
    have e2 : 2930557972414 % 2 ^ 28 = 48099262 := by decide
    simpa [e1, e2] using a1_131

def keys7Chunk11 : List Nat := [
  2931588654976,
  2931588655007,
  2931588655104,
  2931588663040,
  2931588908672,
  2931588934016,
  2931592570240,
  2931592612480,
  2931593349888,
  2931593405440,
  2931593407360,
  2931593407407
]
theorem keys7Chunk11_ext : ∀ k, k ∈ keys7Chunk11 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931588654976 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588654976 % 2 ^ 28 = 5040000 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_152
  · subst h
    have e1 : 2931588655007 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588655007 % 2 ^ 28 = 5040031 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_158
  · subst h
    have e1 : 2931588655104 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588655104 % 2 ^ 28 = 5040128 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_133
  · subst h
    have e1 : 2931588663040 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588663040 % 2 ^ 28 = 5048064 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_140
  · subst h
    have e1 : 2931588908672 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588908672 % 2 ^ 28 = 5293696 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_145
  · subst h
    have e1 : 2931588934016 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588934016 % 2 ^ 28 = 5319040 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_147
  · subst h
    have e1 : 2931592570240 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931592570240 % 2 ^ 28 = 8955264 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_148
  · subst h
    have e1 : 2931592612480 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931592612480 % 2 ^ 28 = 8997504 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_144
  · subst h
    have e1 : 2931593349888 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593349888 % 2 ^ 28 = 9734912 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_139
  · subst h
    have e1 : 2931593405440 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593405440 % 2 ^ 28 = 9790464 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_134
  · subst h
    have e1 : 2931593407360 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593407360 % 2 ^ 28 = 9792384 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_151
  · subst h
    have e1 : 2931593407407 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593407407 % 2 ^ 28 = 9792431 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_157

theorem keys7Chunk11_a1 : ∀ k, k ∈ keys7Chunk11 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931588654976 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588654976 % 2 ^ 28 = 5040000 := by decide
    simpa [e1, e2] using a1_132
  · subst h
    have e1 : 2931588655007 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588655007 % 2 ^ 28 = 5040031 := by decide
    simpa [e1, e2] using a1_133
  · subst h
    have e1 : 2931588655104 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588655104 % 2 ^ 28 = 5040128 := by decide
    simpa [e1, e2] using a1_134
  · subst h
    have e1 : 2931588663040 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588663040 % 2 ^ 28 = 5048064 := by decide
    simpa [e1, e2] using a1_135
  · subst h
    have e1 : 2931588908672 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588908672 % 2 ^ 28 = 5293696 := by decide
    simpa [e1, e2] using a1_136
  · subst h
    have e1 : 2931588934016 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931588934016 % 2 ^ 28 = 5319040 := by decide
    simpa [e1, e2] using a1_137
  · subst h
    have e1 : 2931592570240 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931592570240 % 2 ^ 28 = 8955264 := by decide
    simpa [e1, e2] using a1_138
  · subst h
    have e1 : 2931592612480 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931592612480 % 2 ^ 28 = 8997504 := by decide
    simpa [e1, e2] using a1_139
  · subst h
    have e1 : 2931593349888 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593349888 % 2 ^ 28 = 9734912 := by decide
    simpa [e1, e2] using a1_140
  · subst h
    have e1 : 2931593405440 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593405440 % 2 ^ 28 = 9790464 := by decide
    simpa [e1, e2] using a1_141
  · subst h
    have e1 : 2931593407360 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593407360 % 2 ^ 28 = 9792384 := by decide
    simpa [e1, e2] using a1_142
  · subst h
    have e1 : 2931593407407 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931593407407 % 2 ^ 28 = 9792431 := by decide
    simpa [e1, e2] using a1_143

def keys7Chunk12 : List Nat := [
  2931617457024,
  2931617533056,
  2931618761984,
  2931618849280,
  2931618852224,
  2931618852279,
  2931629764096,
  2931629867264,
  2931629870720,
  2931629870779,
  2931631587456,
  2931631591168
]
theorem keys7Chunk12_ext : ∀ k, k ∈ keys7Chunk12 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931617457024 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931617457024 % 2 ^ 28 = 33842048 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_150
  · subst h
    have e1 : 2931617533056 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931617533056 % 2 ^ 28 = 33918080 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_143
  · subst h
    have e1 : 2931618761984 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618761984 % 2 ^ 28 = 35147008 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_138
  · subst h
    have e1 : 2931618849280 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618849280 % 2 ^ 28 = 35234304 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_135
  · subst h
    have e1 : 2931618852224 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618852224 % 2 ^ 28 = 35237248 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_149
  · subst h
    have e1 : 2931618852279 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618852279 % 2 ^ 28 = 35237303 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_156
  · subst h
    have e1 : 2931629764096 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629764096 % 2 ^ 28 = 46149120 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_136
  · subst h
    have e1 : 2931629867264 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629867264 % 2 ^ 28 = 46252288 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_137
  · subst h
    have e1 : 2931629870720 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629870720 % 2 ^ 28 = 46255744 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_146
  · subst h
    have e1 : 2931629870779 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629870779 % 2 ^ 28 = 46255803 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_155
  · subst h
    have e1 : 2931631587456 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631587456 % 2 ^ 28 = 47972480 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_142
  · subst h
    have e1 : 2931631591168 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631591168 % 2 ^ 28 = 47976192 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_141

theorem keys7Chunk12_a1 : ∀ k, k ∈ keys7Chunk12 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931617457024 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931617457024 % 2 ^ 28 = 33842048 := by decide
    simpa [e1, e2] using a1_144
  · subst h
    have e1 : 2931617533056 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931617533056 % 2 ^ 28 = 33918080 := by decide
    simpa [e1, e2] using a1_145
  · subst h
    have e1 : 2931618761984 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618761984 % 2 ^ 28 = 35147008 := by decide
    simpa [e1, e2] using a1_146
  · subst h
    have e1 : 2931618849280 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618849280 % 2 ^ 28 = 35234304 := by decide
    simpa [e1, e2] using a1_147
  · subst h
    have e1 : 2931618852224 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618852224 % 2 ^ 28 = 35237248 := by decide
    simpa [e1, e2] using a1_148
  · subst h
    have e1 : 2931618852279 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931618852279 % 2 ^ 28 = 35237303 := by decide
    simpa [e1, e2] using a1_149
  · subst h
    have e1 : 2931629764096 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629764096 % 2 ^ 28 = 46149120 := by decide
    simpa [e1, e2] using a1_150
  · subst h
    have e1 : 2931629867264 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629867264 % 2 ^ 28 = 46252288 := by decide
    simpa [e1, e2] using a1_151
  · subst h
    have e1 : 2931629870720 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629870720 % 2 ^ 28 = 46255744 := by decide
    simpa [e1, e2] using a1_152
  · subst h
    have e1 : 2931629870779 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931629870779 % 2 ^ 28 = 46255803 := by decide
    simpa [e1, e2] using a1_153
  · subst h
    have e1 : 2931631587456 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631587456 % 2 ^ 28 = 47972480 := by decide
    simpa [e1, e2] using a1_154
  · subst h
    have e1 : 2931631591168 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631591168 % 2 ^ 28 = 47976192 := by decide
    simpa [e1, e2] using a1_155

def keys7Chunk13 : List Nat := [
  2931631591229,
  2931631710208,
  2931631710270,
  2931857090464,
  2931857090590,
  2931857098525,
  2931857344155,
  2931857369511,
  2931861005719,
  2931861047979,
  2931861785389,
  2931861840942
]
theorem keys7Chunk13_ext : ∀ k, k ∈ keys7Chunk13 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931631591229 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631591229 % 2 ^ 28 = 47976253 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_154
  · subst h
    have e1 : 2931631710208 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631710208 % 2 ^ 28 = 48095232 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_132
  · subst h
    have e1 : 2931631710270 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631710270 % 2 ^ 28 = 48095294 := by decide
    have e3 : labAt 10921 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_153
  · subst h
    have e1 : 2931857090464 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857090464 % 2 ^ 28 = 5040032 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_159
  · subst h
    have e1 : 2931857090590 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857090590 % 2 ^ 28 = 5040158 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_168
  · subst h
    have e1 : 2931857098525 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857098525 % 2 ^ 28 = 5048093 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_173
  · subst h
    have e1 : 2931857344155 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857344155 % 2 ^ 28 = 5293723 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_176
  · subst h
    have e1 : 2931857369511 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857369511 % 2 ^ 28 = 5319079 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_177
  · subst h
    have e1 : 2931861005719 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861005719 % 2 ^ 28 = 8955287 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_178
  · subst h
    have e1 : 2931861047979 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861047979 % 2 ^ 28 = 8997547 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_175
  · subst h
    have e1 : 2931861785389 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861785389 % 2 ^ 28 = 9734957 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_172
  · subst h
    have e1 : 2931861840942 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861840942 % 2 ^ 28 = 9790510 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_167

theorem keys7Chunk13_a1 : ∀ k, k ∈ keys7Chunk13 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931631591229 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631591229 % 2 ^ 28 = 47976253 := by decide
    simpa [e1, e2] using a1_156
  · subst h
    have e1 : 2931631710208 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631710208 % 2 ^ 28 = 48095232 := by decide
    simpa [e1, e2] using a1_157
  · subst h
    have e1 : 2931631710270 / 2 ^ 28 = 10921 := by decide
    have e2 : 2931631710270 % 2 ^ 28 = 48095294 := by decide
    simpa [e1, e2] using a1_158
  · subst h
    have e1 : 2931857090464 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857090464 % 2 ^ 28 = 5040032 := by decide
    simpa [e1, e2] using a1_159
  · subst h
    have e1 : 2931857090590 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857090590 % 2 ^ 28 = 5040158 := by decide
    simpa [e1, e2] using a1_160
  · subst h
    have e1 : 2931857098525 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857098525 % 2 ^ 28 = 5048093 := by decide
    simpa [e1, e2] using a1_161
  · subst h
    have e1 : 2931857344155 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857344155 % 2 ^ 28 = 5293723 := by decide
    simpa [e1, e2] using a1_162
  · subst h
    have e1 : 2931857369511 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931857369511 % 2 ^ 28 = 5319079 := by decide
    simpa [e1, e2] using a1_163
  · subst h
    have e1 : 2931861005719 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861005719 % 2 ^ 28 = 8955287 := by decide
    simpa [e1, e2] using a1_164
  · subst h
    have e1 : 2931861047979 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861047979 % 2 ^ 28 = 8997547 := by decide
    simpa [e1, e2] using a1_165
  · subst h
    have e1 : 2931861785389 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861785389 % 2 ^ 28 = 9734957 := by decide
    simpa [e1, e2] using a1_166
  · subst h
    have e1 : 2931861840942 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861840942 % 2 ^ 28 = 9790510 := by decide
    simpa [e1, e2] using a1_167

def keys7Chunk14 : List Nat := [
  2931861842832,
  2931885892495,
  2931885968563,
  2931887197493,
  2931887284790,
  2931887287688,
  2931898199609,
  2931898302778,
  2931898306180,
  2931900022972,
  2931900026626,
  2931900145665
]
theorem keys7Chunk14_ext : ∀ k, k ∈ keys7Chunk14 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  simp only [keys7Chunk14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931861842832 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861842832 % 2 ^ 28 = 9792400 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_160
  · subst h
    have e1 : 2931885892495 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931885892495 % 2 ^ 28 = 33842063 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_179
  · subst h
    have e1 : 2931885968563 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931885968563 % 2 ^ 28 = 33918131 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_174
  · subst h
    have e1 : 2931887197493 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887197493 % 2 ^ 28 = 35147061 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_171
  · subst h
    have e1 : 2931887284790 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887284790 % 2 ^ 28 = 35234358 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_166
  · subst h
    have e1 : 2931887287688 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887287688 % 2 ^ 28 = 35237256 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_161
  · subst h
    have e1 : 2931898199609 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898199609 % 2 ^ 28 = 46149177 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_170
  · subst h
    have e1 : 2931898302778 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898302778 % 2 ^ 28 = 46252346 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_165
  · subst h
    have e1 : 2931898306180 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898306180 % 2 ^ 28 = 46255748 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_162
  · subst h
    have e1 : 2931900022972 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900022972 % 2 ^ 28 = 47972540 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_163
  · subst h
    have e1 : 2931900026626 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900026626 % 2 ^ 28 = 47976194 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_164
  · subst h
    have e1 : 2931900145665 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900145665 % 2 ^ 28 = 48095233 := by decide
    have e3 : labAt 10922 6 = 2 := by decide
    simpa [e1, e2, e3] using ext7_169

theorem keys7Chunk14_a1 : ∀ k, k ∈ keys7Chunk14 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  simp only [keys7Chunk14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h
    have e1 : 2931861842832 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931861842832 % 2 ^ 28 = 9792400 := by decide
    simpa [e1, e2] using a1_168
  · subst h
    have e1 : 2931885892495 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931885892495 % 2 ^ 28 = 33842063 := by decide
    simpa [e1, e2] using a1_169
  · subst h
    have e1 : 2931885968563 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931885968563 % 2 ^ 28 = 33918131 := by decide
    simpa [e1, e2] using a1_170
  · subst h
    have e1 : 2931887197493 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887197493 % 2 ^ 28 = 35147061 := by decide
    simpa [e1, e2] using a1_171
  · subst h
    have e1 : 2931887284790 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887284790 % 2 ^ 28 = 35234358 := by decide
    simpa [e1, e2] using a1_172
  · subst h
    have e1 : 2931887287688 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931887287688 % 2 ^ 28 = 35237256 := by decide
    simpa [e1, e2] using a1_173
  · subst h
    have e1 : 2931898199609 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898199609 % 2 ^ 28 = 46149177 := by decide
    simpa [e1, e2] using a1_174
  · subst h
    have e1 : 2931898302778 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898302778 % 2 ^ 28 = 46252346 := by decide
    simpa [e1, e2] using a1_175
  · subst h
    have e1 : 2931898306180 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931898306180 % 2 ^ 28 = 46255748 := by decide
    simpa [e1, e2] using a1_176
  · subst h
    have e1 : 2931900022972 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900022972 % 2 ^ 28 = 47972540 := by decide
    simpa [e1, e2] using a1_177
  · subst h
    have e1 : 2931900026626 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900026626 % 2 ^ 28 = 47976194 := by decide
    simpa [e1, e2] using a1_178
  · subst h
    have e1 : 2931900145665 / 2 ^ 28 = 10922 := by decide
    have e2 : 2931900145665 % 2 ^ 28 = 48095233 := by decide
    simpa [e1, e2] using a1_179

theorem keys7_eq_chunks :
    keys7 = keys7Chunk00 ++ keys7Chunk01 ++ keys7Chunk02 ++ keys7Chunk03 ++ keys7Chunk04 ++ keys7Chunk05 ++ keys7Chunk06 ++ keys7Chunk07 ++ keys7Chunk08 ++ keys7Chunk09 ++ keys7Chunk10 ++ keys7Chunk11 ++ keys7Chunk12 ++ keys7Chunk13 ++ keys7Chunk14 := by
  decide +kernel

theorem keys7_ext : ∀ k, k ∈ keys7 →
    extendB8 (k / 2 ^ 28) (k % 2 ^ 28) (labAt (k / 2 ^ 28) 6) = false := by
  intro k h
  rw [keys7_eq_chunks] at h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk14_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk13_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk12_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk11_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk10_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk09_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk08_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk07_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk06_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk05_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk04_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk03_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk02_ext k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk01_ext k h
  exact keys7Chunk00_ext k h

theorem keys7_a1 : ∀ k, k ∈ keys7 →
    extendA1 (k / 2 ^ 28) (k % 2 ^ 28) = false := by
  intro k h
  rw [keys7_eq_chunks] at h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk14_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk13_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk12_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk11_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk10_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk09_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk08_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk07_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk06_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk05_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk04_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk03_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk02_a1 k h
  rw [List.mem_append] at h
  rcases h with h | h
  swap
  · exact keys7Chunk01_a1 k h
  exact keys7Chunk00_a1 k h

end Mod6Statements.CutM6Exact
