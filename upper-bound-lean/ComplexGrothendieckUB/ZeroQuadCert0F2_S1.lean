module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert2_T3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1350 1584 zqGrid512_F2_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
