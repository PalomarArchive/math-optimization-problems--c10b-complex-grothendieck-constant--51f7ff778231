module

public import ComplexGrothendieckUB.RealRhoCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH2_0_ok :
    dyRealRhoHornerAux realRhoP2Dy 1 realRhoAlpha2_0 [realRhoA2K] = realRhoH2_1 := by
  decide +kernel

end ComplexGrothendieckUB
