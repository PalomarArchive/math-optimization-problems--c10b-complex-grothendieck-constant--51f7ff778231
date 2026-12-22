module

public import ComplexGrothendieckUB.RealRhoCert18IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH18_1_ok :
    dyRealRhoHornerAux realRhoP18Dy 126 realRhoAlpha18_1 realRhoH18_1 = realRhoH18_2 := by
  decide +kernel

end ComplexGrothendieckUB
