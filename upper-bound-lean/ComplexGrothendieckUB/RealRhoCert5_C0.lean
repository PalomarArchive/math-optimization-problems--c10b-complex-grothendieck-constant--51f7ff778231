module

public import ComplexGrothendieckUB.RealRhoCert5CovData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c0_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo 0 (mkRat 74613 40000) realRhoCover5_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
