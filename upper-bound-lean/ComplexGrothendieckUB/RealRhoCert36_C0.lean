module

public import ComplexGrothendieckUB.RealRhoCert36CovData
import ComplexGrothendieckUB.CauchyTail

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover36_c0_ok :
    checkDyCosCover realRhoCosTermsDy36 realRhoB36Lo 0 piHiQ realRhoCover36_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
