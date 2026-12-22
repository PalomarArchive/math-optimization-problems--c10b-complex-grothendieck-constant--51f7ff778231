module

public import ComplexGrothendieckUB.RealRhoCert10IntData
import ComplexGrothendieckUB.RealRhoCert7_H12

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH10_1_ok :
    dyRealRhoHornerAux realRhoP10Dy 126 realRhoAlpha10_1 realRhoH10_1 = realRhoH10_2 := by
  decide +kernel

end ComplexGrothendieckUB
