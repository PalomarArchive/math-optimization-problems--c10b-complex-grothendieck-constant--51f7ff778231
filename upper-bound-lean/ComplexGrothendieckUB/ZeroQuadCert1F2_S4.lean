module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 2468 3616 zqGrid512_F2_1_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
