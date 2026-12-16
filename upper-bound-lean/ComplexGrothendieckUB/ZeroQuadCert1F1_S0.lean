module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 0 288 zqGrid512_F1_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
