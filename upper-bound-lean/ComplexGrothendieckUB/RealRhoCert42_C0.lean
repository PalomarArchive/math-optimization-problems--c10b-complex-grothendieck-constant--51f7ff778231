module

public import ComplexGrothendieckUB.RealRhoCert42CovData
import ComplexGrothendieckUB.RealRhoCert41_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover42_c0_ok :
    checkDyCosCover realRhoCosTermsDy42 realRhoB42Lo 0 (mkRat 3927 5000) realRhoCover42_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
