module

public import ComplexGrothendieckUB.RealRhoCert9CovData
import ComplexGrothendieckUB.RealRhoCert8_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover9_c0_ok :
    checkDyCosCover realRhoCosTermsDy9 realRhoB9Lo 0 piHiQ realRhoCover9_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
