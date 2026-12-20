import Mod6WeakOR.CutM6Cert.Ext7Dispatch
import Mod6WeakOR.CutM6Cert.A1Dispatch
import Mod6WeakOR.CutM6Cert.Keys7

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

theorem keys7_decode :
    keys7.all (fun k =>
      decide ((k / 2 ^ 28, k % 2 ^ 28, labAt (k / 2 ^ 28) 6) ∈ ext7States)) = true := by
  decide +kernel

theorem keys7_decode_a1 :
    keys7.all (fun k =>
      decide ((k / 2 ^ 28, k % 2 ^ 28) ∈ a1States)) = true := by
  decide +kernel

end Mod6Statements.CutM6Exact