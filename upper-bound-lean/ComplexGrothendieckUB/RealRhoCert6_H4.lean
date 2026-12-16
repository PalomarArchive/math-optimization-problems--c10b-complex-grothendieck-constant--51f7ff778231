module

public import ComplexGrothendieckUB.RealRhoCert6IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_4_ok :
    dyRealRhoHornerAux realRhoP6Dy 144 realRhoAlpha6_4 realRhoH6_4 = realRhoH6_5 := by
  decide +kernel

end ComplexGrothendieckUB
