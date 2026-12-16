module

public import ComplexGrothendieckUB.RealRhoCert0CovData
import ComplexGrothendieckUB.RealRhoCert5_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover0_c3_ok :
    checkDyCosCover realRhoCosTermsDy0 realRhoB0Lo (mkRat 113883 320000) piHiQ realRhoCover0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
