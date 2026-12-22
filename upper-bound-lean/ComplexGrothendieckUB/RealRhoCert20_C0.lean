module

public import ComplexGrothendieckUB.RealRhoCert20CovData
import ComplexGrothendieckUB.RealRhoCert39_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover20_c0_ok :
    checkDyCosCover realRhoCosTermsDy20 realRhoB20Lo 0 piHiQ realRhoCover20_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
