module

public import ComplexGrothendieckUB.RealRhoCert0CovData
import ComplexGrothendieckUB.RealRhoCert16_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c1_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo (mkRat 74613 128000) piHiQ realRhoCover0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
