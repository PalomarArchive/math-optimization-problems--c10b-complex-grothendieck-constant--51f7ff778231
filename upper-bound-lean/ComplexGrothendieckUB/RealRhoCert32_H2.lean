module

public import ComplexGrothendieckUB.RealRhoCert32IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH32_2_ok :
    dyRealRhoHornerAux realRhoP32Dy 178 realRhoAlpha32_2 realRhoH32_2 = realRhoH32_3 := by
  decide +kernel

end ComplexGrothendieckUB
