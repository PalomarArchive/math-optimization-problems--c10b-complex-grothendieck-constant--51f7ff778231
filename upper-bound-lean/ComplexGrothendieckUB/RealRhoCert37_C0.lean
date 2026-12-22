module

public import ComplexGrothendieckUB.RealRhoCert37CovData
import ComplexGrothendieckUB.RealRhoCert30_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover37_c0_ok :
    checkDyCosCover realRhoCosTermsDy37 realRhoB37Lo 0 piHiQ realRhoCover37_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
