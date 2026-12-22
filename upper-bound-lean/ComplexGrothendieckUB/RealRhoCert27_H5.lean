module

public import ComplexGrothendieckUB.RealRhoCert27IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH27_5_ok :
    dyRealRhoHornerAux realRhoP27Dy 282 realRhoAlpha27_5 realRhoH27_5 = realRhoH27_6 := by
  decide +kernel

end ComplexGrothendieckUB
