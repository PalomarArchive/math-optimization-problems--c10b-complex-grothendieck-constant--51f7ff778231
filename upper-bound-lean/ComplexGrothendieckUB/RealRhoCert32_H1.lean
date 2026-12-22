module

public import ComplexGrothendieckUB.RealRhoCert32IntData
import ComplexGrothendieckUB.RealRhoCert19_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH32_1_ok :
    dyRealRhoHornerAux realRhoP32Dy 126 realRhoAlpha32_1 realRhoH32_1 = realRhoH32_2 := by
  decide +kernel

end ComplexGrothendieckUB
