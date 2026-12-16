module

public import ComplexGrothendieckUB.RealRhoCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH2_1_ok :
    dyRealRhoHornerAux realRhoP2Dy 72 realRhoAlpha2_1 realRhoH2_1 = realRhoH2_2 := by
  decide +kernel

end ComplexGrothendieckUB
