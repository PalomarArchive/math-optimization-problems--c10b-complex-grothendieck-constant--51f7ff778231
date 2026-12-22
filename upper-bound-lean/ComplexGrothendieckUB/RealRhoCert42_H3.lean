module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert7_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_3_ok :
    dyRealRhoHornerAux realRhoP42Dy 218 realRhoAlpha42_3 realRhoH42_3 = realRhoH42_4 := by
  decide +kernel

end ComplexGrothendieckUB
