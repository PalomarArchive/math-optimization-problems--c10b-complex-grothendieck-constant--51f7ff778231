module

public import ComplexGrothendieckUB.RealRhoCert25CovData
import ComplexGrothendieckUB.RealRhoCert10_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover25_c0_ok :
    checkDyCosCover realRhoCosTermsDy25 realRhoB25Lo 0 (mkRat 43197 40000) realRhoCover25_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
