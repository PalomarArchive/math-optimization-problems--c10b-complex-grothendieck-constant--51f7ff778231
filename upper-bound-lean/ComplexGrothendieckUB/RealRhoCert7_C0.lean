module

public import ComplexGrothendieckUB.RealRhoCert7CovData
import ComplexGrothendieckUB.RealRhoCert7_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover7_c0_ok :
    checkDyCosCover realRhoCosTermsDy7 realRhoB7Lo 0 (mkRat 616539 320000) realRhoCover7_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
