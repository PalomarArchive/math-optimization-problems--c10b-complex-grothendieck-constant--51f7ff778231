module

public import ComplexGrothendieckUB.RealRhoCert6IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_3_ok :
    dyRealRhoHornerAux realRhoP6Dy 125 realRhoAlpha6_3 realRhoH6_3 = realRhoH6_4 := by
  decide +kernel

end ComplexGrothendieckUB
