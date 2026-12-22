module

public import ComplexGrothendieckUB.RealRhoCert8CovData
import ComplexGrothendieckUB.RealRhoCert31_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover8_c0_ok :
    checkDyCosCover realRhoCosTermsDy8 realRhoB8Lo 0 piHiQ realRhoCover8_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
