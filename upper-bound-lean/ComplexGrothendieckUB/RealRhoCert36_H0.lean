module

public import ComplexGrothendieckUB.RealRhoCert36IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH36_0_ok :
    dyRealRhoHornerAux realRhoP36Dy 1 realRhoAlpha36_0 [realRhoA36K] = realRhoH36_1 := by
  decide +kernel

end ComplexGrothendieckUB
