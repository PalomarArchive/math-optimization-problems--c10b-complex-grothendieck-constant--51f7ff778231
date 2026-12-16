module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 288 514 zqGrid512_F1_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
