module

public import ComplexGrothendieckUB.RealRhoCert5CovData
import ComplexGrothendieckUB.RealRhoCert4_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_c3_ok :
    checkDyCosCover realRhoCosTermsDy5 realRhoB5Lo (mkRat 5721639 2560000) piHiQ realRhoCover5_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
