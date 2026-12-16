module

public import ComplexGrothendieckUB.RealRhoCert0CovData
import ComplexGrothendieckUB.RealRhoCert0_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c2_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo (mkRat 145299 640000) (mkRat 113883 320000) realRhoCover0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
