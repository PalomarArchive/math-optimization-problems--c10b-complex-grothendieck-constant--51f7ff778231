module

public import ComplexGrothendieckUB.RealRhoCert20IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH20_0_ok :
    dyRealRhoHornerAux realRhoP20Dy 1 realRhoAlpha20_0 [realRhoA20K] = realRhoH20_1 := by
  decide +kernel

end ComplexGrothendieckUB
