module

public import ComplexGrothendieckUB.RealRhoCert5CovData
import ComplexGrothendieckUB.RealRhoCert0_C2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c1_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo (mkRat 74613 40000) (mkRat 1990989 1024000) realRhoCover5_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
