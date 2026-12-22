module

public import ComplexGrothendieckUB.RealRhoCert17CovData
import ComplexGrothendieckUB.RealRhoCert13_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover17_c0_ok :
    checkDyCosCover realRhoCosTermsDy17 realRhoB17Lo 0 piHiQ realRhoCover17_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
