module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s5_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 973 1134 zqGrid512_F1_1_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
