import Mod6WeakOR.CutM6Cert.Keys5

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Mod6Statements.CutM6Exact

theorem cover_root5 : coverUntil 5 keys5 6 0 0 0 0 = true := by
  decide +kernel

end Mod6Statements.CutM6Exact
