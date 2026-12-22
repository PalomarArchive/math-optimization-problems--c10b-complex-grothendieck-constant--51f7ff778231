module

public import ComplexGrothendieckUB.RealRhoCert40CovData
import ComplexGrothendieckUB.RealRhoCert18_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover40_c0_ok :
    checkDyCosCover realRhoCosTermsDy40 realRhoB40Lo 0 piHiQ realRhoCover40_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
