module

public import ComplexGrothendieckUB.RealRhoCert1CovData
import ComplexGrothendieckUB.RealRhoCert27_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover1_c0_ok :
    checkDyCosCover realRhoCosTermsDy1 realRhoB1Lo 0 piHiQ realRhoCover1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
