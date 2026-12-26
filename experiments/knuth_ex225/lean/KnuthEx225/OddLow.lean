/-
  Odd middle-row returns on columns `2 ≤ z ≤ k - 2`.
  These walks never meet the odd bump exception, so the even block proof applies.
-/
import KnuthEx225.OddHalfHi
import KnuthEx225.EvenMidReturn

namespace KnuthEx225

theorem return_odd_mid_low (m : Nat) (hm : m > 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    firstReturn m hm y z hy hz =
      if y ≤ z then sectionPoint m (m - y) (m - z) (by omega) (by omega) hm
      else sectionPoint m (m - y + 1) (m - z + 1) (by omega) (by omega) hm :=
  return_even_mid_low m hm (by omega) y z hy hz hy2 hyk hz2 hzlo

end KnuthEx225
