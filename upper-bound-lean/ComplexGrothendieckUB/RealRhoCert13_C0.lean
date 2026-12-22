module

public import ComplexGrothendieckUB.RealRhoCert13CovData
import ComplexGrothendieckUB.RealRhoCert14_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover13_c0_ok :
    checkDyCosCover realRhoCosTermsDy13 realRhoB13Lo 0 piHiQ realRhoCover13_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
