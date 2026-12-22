module

public import ComplexGrothendieckUB.RealRhoCert14CovData
import ComplexGrothendieckUB.RealRhoCert15_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover14_c0_ok :
    checkDyCosCover realRhoCosTermsDy14 realRhoB14Lo 0 piHiQ realRhoCover14_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
