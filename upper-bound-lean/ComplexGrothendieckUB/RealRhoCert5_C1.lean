module

public import ComplexGrothendieckUB.RealRhoCert5CovData
import ComplexGrothendieckUB.RealRhoCert5_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c1_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo (mkRat 106029 320000) piHiQ realRhoCover5_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
