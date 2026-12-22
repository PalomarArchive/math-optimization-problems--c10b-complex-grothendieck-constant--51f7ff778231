module

public import ComplexGrothendieckUB.RealRhoCert26CovData
import ComplexGrothendieckUB.RealRhoCert40_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover26_c0_ok :
    checkDyCosCover realRhoCosTermsDy26 realRhoB26Lo 0 piHiQ realRhoCover26_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
