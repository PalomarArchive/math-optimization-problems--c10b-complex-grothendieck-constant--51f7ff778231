module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert12_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_5_ok :
    dyRealRhoHornerAux realRhoP7Dy 218 realRhoAlpha7_5 realRhoH7_5 = realRhoH7_6 := by
  decide +kernel

end ComplexGrothendieckUB
