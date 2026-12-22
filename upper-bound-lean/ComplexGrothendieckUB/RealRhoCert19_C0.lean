module

public import ComplexGrothendieckUB.RealRhoCert19CovData
import ComplexGrothendieckUB.RealRhoCert22_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover19_c0_ok :
    checkDyCosCover realRhoCosTermsDy19 realRhoB19Lo 0 piHiQ realRhoCover19_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
