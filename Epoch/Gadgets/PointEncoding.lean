import Epoch.Gadgets.ExpandSeed
import Epoch.Gadgets.ChordAddition

/-!
# A point's bytes

The 32 bytes of a point, as parts of a hash's message: its `x` in 255 bits, then the lowest bit
of its `y`. It is wiring: the parts are the point's own values.
-/

namespace Gadgets.PointEncoding

open Arithmetization Gadgets.FieldProduct Gadgets.ChordAddition Gadgets.Blake2b

/-- A point's 32 bytes, as parts of a message. -/
def pointParts (point : PointValue) : List Part :=
  [Part.of point.x.low[0], Part.of point.x.low[1], Part.of point.x.low[2], Part.of point.x.top[0],
    Part.of (point.y.low[0].slice 0 1)]

end Gadgets.PointEncoding
