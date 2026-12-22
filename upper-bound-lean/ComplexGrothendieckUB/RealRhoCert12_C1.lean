module

public import ComplexGrothendieckUB.RealRhoCert12CovData
import ComplexGrothendieckUB.RealRhoCert8CovData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover12_c1_ok :
    checkDyCosCover realRhoCosTermsDy12 realRhoB12Lo (mkRat 11781 10000) piHiQ realRhoCover12_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
