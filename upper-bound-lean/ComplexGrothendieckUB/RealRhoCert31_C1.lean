module

public import ComplexGrothendieckUB.RealRhoCert31CovData
import ComplexGrothendieckUB.RealRhoCert33_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover31_c1_ok :
    checkDyCosCover realRhoCosTermsDy31 realRhoB31Lo (mkRat 3927 4000) piHiQ realRhoCover31_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
