module

public import ComplexGrothendieckUB.RealRhoCert33CovData
import ComplexGrothendieckUB.RealRhoCert34_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover33_c0_ok :
    checkDyCosCover realRhoCosTermsDy33 realRhoB33Lo 0 (mkRat 3927 4000) realRhoCover33_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
