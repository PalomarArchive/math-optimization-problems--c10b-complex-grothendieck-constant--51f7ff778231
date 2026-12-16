module

public import ComplexGrothendieckUB.RealRhoCert6IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoTable6_final_ok :
    (dyMulSparse 176 realRhoP6Dy realRhoH6_6).map (dyMul dyPi) = realRhoTable6 := by
  decide +kernel

end ComplexGrothendieckUB
