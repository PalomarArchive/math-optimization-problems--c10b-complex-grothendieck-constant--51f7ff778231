module

public import ComplexGrothendieckUB.RealRhoCert33CovData
import ComplexGrothendieckUB.RealRhoCert42_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover33_c1_ok :
    checkDyCosCover realRhoCosTermsDy33 realRhoB33Lo (mkRat 3927 4000) piHiQ realRhoCover33_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
