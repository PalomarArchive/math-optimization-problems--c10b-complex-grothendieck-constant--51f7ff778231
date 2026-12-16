module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 514 696 zqGrid512_F1_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
