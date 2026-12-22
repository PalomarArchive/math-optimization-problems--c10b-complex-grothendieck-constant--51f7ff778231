module

public import ComplexGrothendieckUB.RealRhoCert22CovData
import ComplexGrothendieckUB.RealRhoCert37_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover22_c0_ok :
    checkDyCosCover realRhoCosTermsDy22 realRhoB22Lo 0 piHiQ realRhoCover22_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
