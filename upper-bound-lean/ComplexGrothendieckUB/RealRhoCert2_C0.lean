module

public import ComplexGrothendieckUB.RealRhoCert2CovData
import ComplexGrothendieckUB.RealRhoCert11_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover2_c0_ok :
    checkDyCosCover realRhoCosTermsDy2 realRhoB2Lo 0 piHiQ realRhoCover2_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
