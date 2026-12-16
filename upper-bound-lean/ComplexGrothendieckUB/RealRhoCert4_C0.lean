module

public import ComplexGrothendieckUB.RealRhoCert4CovData
import ComplexGrothendieckUB.RealRhoCert0_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover4_c0_ok :
    checkDyCosCover realRhoCosTermsDy4 realRhoB4Lo 0 (mkRat 51051 320000) realRhoCover4_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
