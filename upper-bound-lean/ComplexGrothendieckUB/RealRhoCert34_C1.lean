module

public import ComplexGrothendieckUB.RealRhoCert34CovData
import ComplexGrothendieckUB.RealRhoCert42_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover34_c1_ok :
    checkDyCosCover realRhoCosTermsDy34 realRhoB34Lo (mkRat 74613 80000) piHiQ realRhoCover34_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
