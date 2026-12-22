module

public import ComplexGrothendieckUB.RealRhoCert18IntData
import ComplexGrothendieckUB.RealRhoCert36_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH18_0_ok :
    dyRealRhoHornerAux realRhoP18Dy 1 realRhoAlpha18_0 [realRhoA18K] = realRhoH18_1 := by
  decide +kernel

end ComplexGrothendieckUB
