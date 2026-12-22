module

public import ComplexGrothendieckUB.RealRhoCert7IntData
import ComplexGrothendieckUB.RealRhoCert7_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH7_6_ok :
    dyRealRhoHornerAux realRhoP7Dy 239 realRhoAlpha7_6 realRhoH7_6 = realRhoH7_7 := by
  decide +kernel

end ComplexGrothendieckUB
