module

public import ComplexGrothendieckUB.RealRhoCert5IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_2_ok :
    dyRealRhoHornerAux realRhoP5Dy 102 realRhoAlpha5_2 realRhoH5_2 = realRhoH5_3 := by
  decide +kernel

end ComplexGrothendieckUB
