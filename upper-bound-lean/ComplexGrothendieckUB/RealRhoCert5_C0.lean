module

public import ComplexGrothendieckUB.RealRhoCert5CovData
import ComplexGrothendieckUB.RealRhoCert9_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c0_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo 0 (mkRat 106029 320000) realRhoCover5_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
