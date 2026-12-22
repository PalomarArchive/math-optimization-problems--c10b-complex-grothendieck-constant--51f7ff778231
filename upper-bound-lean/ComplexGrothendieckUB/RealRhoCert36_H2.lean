module

public import ComplexGrothendieckUB.RealRhoCert36IntData
import ComplexGrothendieckUB.RealRhoCert33_H5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH36_2_ok :
    dyRealRhoHornerAux realRhoP36Dy 178 realRhoAlpha36_2 realRhoH36_2 = realRhoH36_3 := by
  decide +kernel

end ComplexGrothendieckUB
