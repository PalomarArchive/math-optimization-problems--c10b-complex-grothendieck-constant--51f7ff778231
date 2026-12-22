module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert38_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_1_ok :
    dyRealRhoHornerAux realRhoP42Dy 126 realRhoAlpha42_1 realRhoH42_1 = realRhoH42_2 := by
  decide +kernel

end ComplexGrothendieckUB
