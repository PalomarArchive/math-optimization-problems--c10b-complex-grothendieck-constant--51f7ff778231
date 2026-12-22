module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert28_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_1_ok :
    dyRealRhoHornerAux realRhoP27Dy 126 realRhoAlpha27_1 realRhoH27_1 = realRhoH27_2 := by
  decide +kernel

end ComplexGrothendieckUB
