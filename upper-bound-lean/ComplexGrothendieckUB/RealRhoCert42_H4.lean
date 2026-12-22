module

public import ComplexGrothendieckUB.RealRhoCert42IntData
import ComplexGrothendieckUB.RealRhoCert27_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH42_4_ok :
    dyRealRhoHornerAux realRhoP42Dy 252 realRhoAlpha42_4 realRhoH42_4 = realRhoH42_5 := by
  decide +kernel

end ComplexGrothendieckUB
