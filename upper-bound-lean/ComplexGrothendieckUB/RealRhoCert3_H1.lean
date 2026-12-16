module

public import ComplexGrothendieckUB.RealRhoCert3IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH3_1_ok :
    dyRealRhoHornerAux realRhoP3Dy 72 realRhoAlpha3_1 realRhoH3_1 = realRhoH3_2 := by
  decide +kernel

end ComplexGrothendieckUB
