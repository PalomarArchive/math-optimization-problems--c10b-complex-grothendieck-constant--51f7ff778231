module

public import ComplexGrothendieckUB.RealRhoCert4IntData
import ComplexGrothendieckUB.RealRhoCert42_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoH4_2_ok :
    dyRealRhoHornerAux realRhoP4Dy 138 realRhoAlpha4_2 realRhoH4_2 = realRhoH4_3 := by
  decide +kernel

end ComplexGrothendieckUB
