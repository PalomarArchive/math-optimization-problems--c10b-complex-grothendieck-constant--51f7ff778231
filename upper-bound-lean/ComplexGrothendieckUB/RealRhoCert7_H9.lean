module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert12_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_9_ok :
    dyRealRhoHornerAux realRhoP7Dy 292 realRhoAlpha7_9 realRhoH7_9 = realRhoH7_10 := by
  decide +kernel

end ComplexGrothendieckUB
