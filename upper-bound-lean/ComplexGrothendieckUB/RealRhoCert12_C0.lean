module

public import ComplexGrothendieckUB.RealRhoCert12CovData
import ComplexGrothendieckUB.RealRhoCert12_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover12_c0_ok :
    checkDyCosCover realRhoCosTermsDy12 realRhoB12Lo 0 (mkRat 11781 10000) realRhoCover12_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
