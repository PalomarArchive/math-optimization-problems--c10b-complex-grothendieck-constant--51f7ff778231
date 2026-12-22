module

public import ComplexGrothendieckUB.RealRhoCert19IntData
import ComplexGrothendieckUB.ZeroQuadCert0_T3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH19_1_ok :
    dyRealRhoHornerAux realRhoP19Dy 126 realRhoAlpha19_1 realRhoH19_1 = realRhoH19_2 := by
  decide +kernel

end ComplexGrothendieckUB
