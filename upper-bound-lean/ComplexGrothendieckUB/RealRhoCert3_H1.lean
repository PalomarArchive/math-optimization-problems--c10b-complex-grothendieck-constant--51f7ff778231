module

public import ComplexGrothendieckUB.RealRhoCert3IntData
import ComplexGrothendieckUB.ZeroQuadCert2G1_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH3_1_ok :
    dyRealRhoHornerAux realRhoP3Dy 72 realRhoAlpha3_1 realRhoH3_1 = realRhoH3_2 := by
  decide +kernel

end ComplexGrothendieckUB
