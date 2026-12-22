module

public import ComplexGrothendieckUB.RealRhoCert27CovData
import ComplexGrothendieckUB.RealRhoCert0_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover27_c0_ok :
    checkDyCosCover realRhoCosTermsDy27 realRhoB27Lo 0 (mkRat 200277 320000) realRhoCover27_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
