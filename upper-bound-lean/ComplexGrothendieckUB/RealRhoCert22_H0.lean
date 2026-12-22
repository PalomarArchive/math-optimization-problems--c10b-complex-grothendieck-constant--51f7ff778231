module

public import ComplexGrothendieckUB.RealRhoCert22IntData
import ComplexGrothendieckUB.RealRhoCert34_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH22_0_ok :
    dyRealRhoHornerAux realRhoP22Dy 1 realRhoAlpha22_0 [realRhoA22K] = realRhoH22_1 := by
  decide +kernel

end ComplexGrothendieckUB
