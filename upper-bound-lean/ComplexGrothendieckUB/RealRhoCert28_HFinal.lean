module

public import ComplexGrothendieckUB.RealRhoCert28IntData
import ComplexGrothendieckUB.RealRhoCert27_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable28_final_ok :
    (dyMulSparse 170 realRhoP28Dy realRhoH28_2).map (dyMul dyPi) = realRhoTable28 := by
  decide +kernel

end ComplexGrothendieckUB
