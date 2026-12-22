module

public import ComplexGrothendieckUB.RealRhoCert24CovData
import ComplexGrothendieckUB.RealRhoCert23_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover24_c0_ok :
    checkDyCosCover realRhoCosTermsDy24 realRhoB24Lo 0 piHiQ realRhoCover24_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
