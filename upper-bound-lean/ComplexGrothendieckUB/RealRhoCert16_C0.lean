module

public import ComplexGrothendieckUB.RealRhoCert16CovData
import ComplexGrothendieckUB.RealRhoCert2_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover16_c0_ok :
    checkDyCosCover realRhoCosTermsDy16 realRhoB16Lo 0 piHiQ realRhoCover16_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
