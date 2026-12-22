module

public import ComplexGrothendieckUB.RealRhoCert7CovData
import ComplexGrothendieckUB.RealRhoCert12_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover7_c1_ok :
    checkDyCosCover realRhoCosTermsDy7 realRhoB7Lo (mkRat 616539 320000) piHiQ realRhoCover7_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
