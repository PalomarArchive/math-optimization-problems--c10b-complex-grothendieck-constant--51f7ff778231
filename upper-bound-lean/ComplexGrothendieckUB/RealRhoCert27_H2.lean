module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert23_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_2_ok :
    dyRealRhoHornerAux realRhoP27Dy 178 realRhoAlpha27_2 realRhoH27_2 = realRhoH27_3 := by
  decide +kernel

end ComplexGrothendieckUB
