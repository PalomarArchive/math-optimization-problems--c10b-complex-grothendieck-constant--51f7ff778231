module

public import ComplexGrothendieckUB.RealRhoCert0CovData
import ComplexGrothendieckUB.RealRhoCert38_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c0_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo 0 (mkRat 74613 128000) realRhoCover0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
