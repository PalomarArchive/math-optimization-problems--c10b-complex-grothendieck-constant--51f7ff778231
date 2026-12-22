module

public import ComplexGrothendieckUB.RealRhoCert42CovData
import ComplexGrothendieckUB.RealRhoCert3_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover42_c1_ok :
    checkDyCosCover realRhoCosTermsDy42 realRhoB42Lo (mkRat 3927 5000) piHiQ realRhoCover42_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
