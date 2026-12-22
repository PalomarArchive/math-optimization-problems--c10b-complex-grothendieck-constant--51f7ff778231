module

public import ComplexGrothendieckUB.RealRhoCert11CovData
import ComplexGrothendieckUB.RealRhoCert17_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover11_c0_ok :
    checkDyCosCover realRhoCosTermsDy11 realRhoB11Lo 0 piHiQ realRhoCover11_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
