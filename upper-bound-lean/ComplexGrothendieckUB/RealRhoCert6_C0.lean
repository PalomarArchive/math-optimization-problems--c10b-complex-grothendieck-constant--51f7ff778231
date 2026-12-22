module

public import ComplexGrothendieckUB.RealRhoCert6CovData
import ComplexGrothendieckUB.RealRhoCert34_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover6_c0_ok :
    checkDyCosCover realRhoCosTermsDy6 realRhoB6Lo 0 piHiQ realRhoCover6_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
