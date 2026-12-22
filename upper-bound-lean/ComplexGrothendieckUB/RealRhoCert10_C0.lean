module

public import ComplexGrothendieckUB.RealRhoCert10CovData
import ComplexGrothendieckUB.RealRhoCert6_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover10_c0_ok :
    checkDyCosCover realRhoCosTermsDy10 realRhoB10Lo 0 piHiQ realRhoCover10_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
