module

public import ComplexGrothendieckUB.RealRhoCert3CovData
import ComplexGrothendieckUB.RealRhoCert31_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover3_c0_ok :
    checkDyCosCover realRhoCosTermsDy3 realRhoB3Lo 0 piHiQ realRhoCover3_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
