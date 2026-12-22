module

public import ComplexGrothendieckUB.RealRhoCert31CovData
import ComplexGrothendieckUB.RealRhoCert25_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover31_c0_ok :
    checkDyCosCover realRhoCosTermsDy31 realRhoB31Lo 0 (mkRat 3927 4000) realRhoCover31_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
