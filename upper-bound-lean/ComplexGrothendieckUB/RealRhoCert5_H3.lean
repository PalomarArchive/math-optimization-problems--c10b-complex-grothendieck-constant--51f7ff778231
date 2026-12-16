module

public import ComplexGrothendieckUB.RealRhoCert5IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_3_ok :
    dyRealRhoHornerAux realRhoP5Dy 125 realRhoAlpha5_3 realRhoH5_3 = realRhoH5_4 := by
  decide +kernel

end ComplexGrothendieckUB
