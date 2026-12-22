module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert29_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_2_ok :
    dyRealRhoHornerAux realRhoP42Dy 178 realRhoAlpha42_2 realRhoH42_2 = realRhoH42_3 := by
  decide +kernel

end ComplexGrothendieckUB
