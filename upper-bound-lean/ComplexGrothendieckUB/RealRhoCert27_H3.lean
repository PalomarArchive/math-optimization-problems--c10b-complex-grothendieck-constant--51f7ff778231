module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.RealRhoCert34_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_3_ok :
    dyRealRhoHornerAux realRhoP27Dy 218 realRhoAlpha27_3 realRhoH27_3 = realRhoH27_4 := by
  decide +kernel

end ComplexGrothendieckUB
