module

public import ComplexGrothendieckUB.RealRhoCert4CovData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover4_c1_ok :
    checkDyCosCover realRhoCosTermsDy4 realRhoB4Lo (mkRat 51051 320000) piHiQ realRhoCover4_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
