module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1484 2328 zqGrid512_F2_0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
