module

public import ComplexGrothendieckUB.RealRhoCert15CovData
import ComplexGrothendieckUB.RealRhoCert4_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover15_c0_ok :
    checkDyCosCover realRhoCosTermsDy15 realRhoB15Lo 0 piHiQ realRhoCover15_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
