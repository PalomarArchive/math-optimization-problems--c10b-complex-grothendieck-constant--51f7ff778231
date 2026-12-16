module

public import ComplexGrothendieckUB.RealRhoCert5IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH5_0_ok :
    dyRealRhoHornerAux realRhoP5Dy 1 realRhoAlpha5_0 [realRhoA5K] = realRhoH5_1 := by
  decide +kernel

end ComplexGrothendieckUB
