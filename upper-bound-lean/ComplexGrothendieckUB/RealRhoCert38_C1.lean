module

public import ComplexGrothendieckUB.RealRhoCert38CovData
import ComplexGrothendieckUB.RealRhoCert0_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover38_c1_ok :
    checkDyCosCover realRhoCosTermsDy38 realRhoB38Lo (mkRat 113883 160000) piHiQ realRhoCover38_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
