module

public import ComplexGrothendieckUB.RealRhoCert29IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH29_1_ok :
    dyRealRhoHornerAux realRhoP29Dy 126 realRhoAlpha29_1 realRhoH29_1 = realRhoH29_2 := by
  decide +kernel

end ComplexGrothendieckUB
