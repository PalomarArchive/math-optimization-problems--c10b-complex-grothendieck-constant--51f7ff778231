module

public import ComplexGrothendieckUB.RealRhoCert10IntData
import ComplexGrothendieckUB.RealRhoCert38_H4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH10_0_ok :
    dyRealRhoHornerAux realRhoP10Dy 1 realRhoAlpha10_0 [realRhoA10K] = realRhoH10_1 := by
  decide +kernel

end ComplexGrothendieckUB
