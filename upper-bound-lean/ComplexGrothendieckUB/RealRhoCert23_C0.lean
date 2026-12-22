module

public import ComplexGrothendieckUB.RealRhoCert23CovData
import ComplexGrothendieckUB.RealRhoCert19_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover23_c0_ok :
    checkDyCosCover realRhoCosTermsDy23 realRhoB23Lo 0 piHiQ realRhoCover23_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
