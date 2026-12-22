module

public import ComplexGrothendieckUB.RealRhoCert25CovData
import ComplexGrothendieckUB.RealRhoCert32_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover25_c1_ok :
    checkDyCosCover realRhoCosTermsDy25 realRhoB25Lo (mkRat 43197 40000) piHiQ realRhoCover25_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
