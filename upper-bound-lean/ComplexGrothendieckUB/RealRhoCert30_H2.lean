module

public import ComplexGrothendieckUB.RealRhoCert30IntData
import ComplexGrothendieckUB.RealRhoCert18_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH30_2_ok :
    dyRealRhoHornerAux realRhoP30Dy 178 realRhoAlpha30_2 realRhoH30_2 = realRhoH30_3 := by
  decide +kernel

end ComplexGrothendieckUB
