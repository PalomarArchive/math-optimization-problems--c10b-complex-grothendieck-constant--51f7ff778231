module

public import ComplexGrothendieckUB.RealRhoCert39CovData
import ComplexGrothendieckUB.RealRhoCert24_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover39_c0_ok :
    checkDyCosCover realRhoCosTermsDy39 realRhoB39Lo 0 piHiQ realRhoCover39_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
