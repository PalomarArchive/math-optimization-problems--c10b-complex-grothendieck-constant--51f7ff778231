module

public import ComplexGrothendieckUB.RealRhoCert28IntData
import ComplexGrothendieckUB.RealRhoCert34_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH28_1_ok :
    dyRealRhoHornerAux realRhoP28Dy 126 realRhoAlpha28_1 realRhoH28_1 = realRhoH28_2 := by
  decide +kernel

end ComplexGrothendieckUB
