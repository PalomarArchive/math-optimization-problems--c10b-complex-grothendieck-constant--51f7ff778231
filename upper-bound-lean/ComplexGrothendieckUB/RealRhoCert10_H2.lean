module

public import ComplexGrothendieckUB.RealRhoCert10IntData
import ComplexGrothendieckUB.ZeroQuadCert0_T2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH10_2_ok :
    dyRealRhoHornerAux realRhoP10Dy 178 realRhoAlpha10_2 realRhoH10_2 = realRhoH10_3 := by
  decide +kernel

end ComplexGrothendieckUB
