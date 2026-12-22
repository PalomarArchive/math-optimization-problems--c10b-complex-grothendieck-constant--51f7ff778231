module

public import ComplexGrothendieckUB.RealRhoCert20IntData
import ComplexGrothendieckUB.RealRhoCert31_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH20_1_ok :
    dyRealRhoHornerAux realRhoP20Dy 126 realRhoAlpha20_1 realRhoH20_1 = realRhoH20_2 := by
  decide +kernel

end ComplexGrothendieckUB
