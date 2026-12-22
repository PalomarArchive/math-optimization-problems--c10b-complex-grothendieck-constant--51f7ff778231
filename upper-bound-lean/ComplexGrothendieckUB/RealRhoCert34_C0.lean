module

public import ComplexGrothendieckUB.RealRhoCert34CovData
import ComplexGrothendieckUB.RealRhoCert38_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover34_c0_ok :
    checkDyCosCover realRhoCosTermsDy34 realRhoB34Lo 0 (mkRat 74613 80000) realRhoCover34_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
