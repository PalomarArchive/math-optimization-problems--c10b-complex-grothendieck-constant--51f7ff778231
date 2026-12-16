module

public import ComplexGrothendieckUB.RealRhoCert5IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_9_ok :
    dyRealRhoHornerAux realRhoP5Dy 215 realRhoAlpha5_9 realRhoH5_9 = realRhoH5_10 := by
  decide +kernel

end ComplexGrothendieckUB
