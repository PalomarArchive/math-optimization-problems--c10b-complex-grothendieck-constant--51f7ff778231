module

public import ComplexGrothendieckUB.RealRhoCert19IntData
import ComplexGrothendieckUB.RealRhoCert42_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH19_0_ok :
    dyRealRhoHornerAux realRhoP19Dy 1 realRhoAlpha19_0 [realRhoA19K] = realRhoH19_1 := by
  decide +kernel

end ComplexGrothendieckUB
