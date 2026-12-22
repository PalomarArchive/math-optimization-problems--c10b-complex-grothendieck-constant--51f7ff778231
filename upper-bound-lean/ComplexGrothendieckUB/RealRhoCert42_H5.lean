module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert30_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_5_ok :
    dyRealRhoHornerAux realRhoP42Dy 282 realRhoAlpha42_5 realRhoH42_5 = realRhoH42_6 := by
  decide +kernel

end ComplexGrothendieckUB
