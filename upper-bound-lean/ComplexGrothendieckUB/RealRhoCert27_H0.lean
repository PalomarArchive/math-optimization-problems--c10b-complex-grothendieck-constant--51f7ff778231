module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert30_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_0_ok :
    dyRealRhoHornerAux realRhoP27Dy 1 realRhoAlpha27_0 [realRhoA27K] = realRhoH27_1 := by
  decide +kernel

end ComplexGrothendieckUB
