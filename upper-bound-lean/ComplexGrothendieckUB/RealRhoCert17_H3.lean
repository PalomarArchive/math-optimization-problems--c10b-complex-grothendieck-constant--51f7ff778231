module

public import ComplexGrothendieckUB.RealRhoCert17IntData
import ComplexGrothendieckUB.RealRhoCert27_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH17_3_ok :
    dyRealRhoHornerAux realRhoP17Dy 218 realRhoAlpha17_3 realRhoH17_3 = realRhoH17_4 := by
  decide +kernel

end ComplexGrothendieckUB
