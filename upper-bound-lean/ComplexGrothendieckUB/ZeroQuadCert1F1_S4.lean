module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 878 973 zqGrid512_F1_1_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
