module

public import ComplexGrothendieckUB.RealRhoCert30IntData
import ComplexGrothendieckUB.RealRhoCert42_H3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH30_1_ok :
    dyRealRhoHornerAux realRhoP30Dy 126 realRhoAlpha30_1 realRhoH30_1 = realRhoH30_2 := by
  decide +kernel

end ComplexGrothendieckUB
