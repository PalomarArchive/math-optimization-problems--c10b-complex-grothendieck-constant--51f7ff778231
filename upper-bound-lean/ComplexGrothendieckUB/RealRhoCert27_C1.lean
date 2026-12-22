module

public import ComplexGrothendieckUB.RealRhoCert27CovData
import ComplexGrothendieckUB.RealRhoCert27_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover27_c1_ok :
    checkDyCosCover realRhoCosTermsDy27 realRhoB27Lo (mkRat 200277 320000) piHiQ realRhoCover27_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
