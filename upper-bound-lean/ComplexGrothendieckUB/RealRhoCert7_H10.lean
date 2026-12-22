module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert12_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_10_ok :
    dyRealRhoHornerAux realRhoP7Dy 308 realRhoAlpha7_10 realRhoH7_10 = realRhoH7_11 := by
  decide +kernel

end ComplexGrothendieckUB
