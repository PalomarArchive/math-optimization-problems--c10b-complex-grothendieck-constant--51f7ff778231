module

public import ComplexGrothendieckUB.RealRhoCert0CovData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c1_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo (mkRat 3927 32000) (mkRat 145299 640000) realRhoCover0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
