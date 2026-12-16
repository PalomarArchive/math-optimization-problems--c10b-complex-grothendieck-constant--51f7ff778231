module

public import ComplexGrothendieckUB.RealRhoCert0CovData
import ComplexGrothendieckUB.RealRhoCert5_C3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c0_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo 0 (mkRat 3927 32000) realRhoCover0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
