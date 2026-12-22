module

public import ComplexGrothendieckUB.RealRhoCert29CovData
import ComplexGrothendieckUB.RealRhoCert36_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover29_c0_ok :
    checkDyCosCover realRhoCosTermsDy29 realRhoB29Lo 0 piHiQ realRhoCover29_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
