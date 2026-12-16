module

public import ComplexGrothendieckUB.RealRhoCert3IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH3_2_ok :
    dyRealRhoHornerAux realRhoP3Dy 102 realRhoAlpha3_2 realRhoH3_2 = realRhoH3_3 := by
  decide +kernel

end ComplexGrothendieckUB
