module

public import ComplexGrothendieckUB.RealRhoCert32IntData
import ComplexGrothendieckUB.RealRhoCert34_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH32_0_ok :
    dyRealRhoHornerAux realRhoP32Dy 1 realRhoAlpha32_0 [realRhoA32K] = realRhoH32_1 := by
  decide +kernel

end ComplexGrothendieckUB
