module

public import ComplexGrothendieckUB.RealRhoCert30CovData
import ComplexGrothendieckUB.RealRhoCert29_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover30_c0_ok :
    checkDyCosCover realRhoCosTermsDy30 realRhoB30Lo 0 piHiQ realRhoCover30_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
