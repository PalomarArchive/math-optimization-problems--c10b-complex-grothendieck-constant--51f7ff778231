module

public import ComplexGrothendieckUB.RealRhoCert32IntData
import ComplexGrothendieckUB.RealRhoCert31_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable32_final_ok :
    (dyMulSparse 190 realRhoP32Dy realRhoH32_3).map (dyMul dyPi) = realRhoTable32 := by
  decide +kernel

end ComplexGrothendieckUB
