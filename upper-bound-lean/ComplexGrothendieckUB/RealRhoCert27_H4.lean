module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert11_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_4_ok :
    dyRealRhoHornerAux realRhoP27Dy 252 realRhoAlpha27_4 realRhoH27_4 = realRhoH27_5 := by
  decide +kernel

end ComplexGrothendieckUB
