module

public import ComplexGrothendieckUB.RealRhoCert22IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH22_1_ok :
    dyRealRhoHornerAux realRhoP22Dy 126 realRhoAlpha22_1 realRhoH22_1 = realRhoH22_2 := by
  decide +kernel

end ComplexGrothendieckUB
