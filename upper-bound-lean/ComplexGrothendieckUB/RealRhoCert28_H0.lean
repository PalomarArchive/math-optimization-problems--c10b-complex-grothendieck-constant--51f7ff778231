module

public import ComplexGrothendieckUB.RealRhoCert28IntData
import ComplexGrothendieckUB.RealRhoCert26_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH28_0_ok :
    dyRealRhoHornerAux realRhoP28Dy 1 realRhoAlpha28_0 [realRhoA28K] = realRhoH28_1 := by
  decide +kernel

end ComplexGrothendieckUB
