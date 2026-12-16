module

public import ComplexGrothendieckUB.RealRhoCert6IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH6_5_ok :
    dyRealRhoHornerAux realRhoP6Dy 161 realRhoAlpha6_5 realRhoH6_5 = realRhoH6_6 := by
  decide +kernel

end ComplexGrothendieckUB
