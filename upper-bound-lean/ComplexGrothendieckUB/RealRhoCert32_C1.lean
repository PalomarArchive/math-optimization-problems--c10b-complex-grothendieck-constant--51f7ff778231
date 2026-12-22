module

public import ComplexGrothendieckUB.RealRhoCert32CovData
import ComplexGrothendieckUB.RealRhoCert33_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover32_c1_ok :
    checkDyCosCover realRhoCosTermsDy32 realRhoB32Lo (mkRat 11781 10000) piHiQ realRhoCover32_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
