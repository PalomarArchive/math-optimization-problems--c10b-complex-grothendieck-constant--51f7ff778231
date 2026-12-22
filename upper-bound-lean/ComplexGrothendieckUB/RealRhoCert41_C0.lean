module

public import ComplexGrothendieckUB.RealRhoCert41CovData
import ComplexGrothendieckUB.RealRhoCert1_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover41_c0_ok :
    checkDyCosCover realRhoCosTermsDy41 realRhoB41Lo 0 piHiQ realRhoCover41_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
