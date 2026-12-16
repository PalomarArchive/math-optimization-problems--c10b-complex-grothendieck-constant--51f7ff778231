module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1134 1316 zqGrid512_F2_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
