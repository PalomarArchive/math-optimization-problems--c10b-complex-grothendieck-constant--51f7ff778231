module

public import ComplexGrothendieckUB.RealRhoCert5CovData
import ComplexGrothendieckUB.RealRhoCert2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c2_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo (mkRat 1990989 1024000) (mkRat 5721639 2560000) realRhoCover5_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
