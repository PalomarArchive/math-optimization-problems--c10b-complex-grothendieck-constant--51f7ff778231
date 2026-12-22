module

public import ComplexGrothendieckUB.RealRhoCert30IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH30_0_ok :
    dyRealRhoHornerAux realRhoP30Dy 1 realRhoAlpha30_0 [realRhoA30K] = realRhoH30_1 := by
  decide +kernel

end ComplexGrothendieckUB
