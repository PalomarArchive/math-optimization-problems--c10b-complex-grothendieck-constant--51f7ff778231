module

public import ComplexGrothendieckUB.RealRhoCert3IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH3_0_ok :
    dyRealRhoHornerAux realRhoP3Dy 1 realRhoAlpha3_0 [realRhoA3K] = realRhoH3_1 := by
  decide +kernel

end ComplexGrothendieckUB
