module

public import ComplexGrothendieckUB.RealRhoCert18CovData
import ComplexGrothendieckUB.RealRhoCert20_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover18_c0_ok :
    checkDyCosCover realRhoCosTermsDy18 realRhoB18Lo 0 piHiQ realRhoCover18_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
