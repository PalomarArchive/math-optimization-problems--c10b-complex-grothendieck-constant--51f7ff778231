module

public import ComplexGrothendieckUB.RealRhoCert32CovData
import ComplexGrothendieckUB.RealRhoCert25_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover32_c0_ok :
    checkDyCosCover realRhoCosTermsDy32 realRhoB32Lo 0 (mkRat 11781 10000) realRhoCover32_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
