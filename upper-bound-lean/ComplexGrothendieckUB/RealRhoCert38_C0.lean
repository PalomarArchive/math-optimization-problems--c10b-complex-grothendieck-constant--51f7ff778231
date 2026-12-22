module

public import ComplexGrothendieckUB.RealRhoCert38CovData
import ComplexGrothendieckUB.RealRhoCert32_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover38_c0_ok :
    checkDyCosCover realRhoCosTermsDy38 realRhoB38Lo 0 (mkRat 113883 160000) realRhoCover38_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
