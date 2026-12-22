module

public import ComplexGrothendieckUB.RealRhoCert21CovData
import ComplexGrothendieckUB.RealRhoCert26_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover21_c0_ok :
    checkDyCosCover realRhoCosTermsDy21 realRhoB21Lo 0 piHiQ realRhoCover21_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
