import SszAsm.Common
import SszAsm.Sha.Lanes

/-!
# Reading and writing xmm registers

`RegZmms.get`/`setLegacy` on the 128-bit views, so that symbolic execution of SSE code keeps
one value per register instead of a nest of record updates.
-/

open Kraken.X64

namespace SszAsm.Sha

theorem take_replaceLow (old : BitVec 512) (v : BitVec 128) :
    (old.replaceLow v).take 128 = v := by
  simp only [BitVec.replaceLow, BitVec.take]
  bv_decide

theorem get512_set512 (z : RegZmms) (r r' : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 r' = if r = r' then v else z.get512 r' := by
  cases r <;> cases r' <;> rfl

/-- An SSE write to one xmm register changes that register's low 128 bits and nothing else. -/
theorem get_setLegacy (z : RegZmms) (r r' : RegMm) (v : BitVec 128) :
    (z.setLegacy (.xmm r) v).get (.xmm r') = if r = r' then v else z.get (.xmm r') := by
  simp only [RegZmms.setLegacy, RegZmms.get, AvxReg.base, get512_set512]
  split
  · next h => subst h; exact take_replaceLow _ _
  · rfl

end SszAsm.Sha
