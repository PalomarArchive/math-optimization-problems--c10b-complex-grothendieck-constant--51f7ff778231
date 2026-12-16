module

public import ComplexGrothendieckUB.RealRhoCert5CovData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c1_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo (mkRat 74613 40000) (mkRat 1990989 1024000) realRhoCover5_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
