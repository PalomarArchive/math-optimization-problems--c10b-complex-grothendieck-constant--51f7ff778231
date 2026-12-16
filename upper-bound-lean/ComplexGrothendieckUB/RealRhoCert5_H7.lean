module

public import ComplexGrothendieckUB.RealRhoCert5IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_7_ok :
    dyRealRhoHornerAux realRhoP5Dy 190 realRhoAlpha5_7 realRhoH5_7 = realRhoH5_8 := by
  decide +kernel

end ComplexGrothendieckUB
