module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 880 1021 zqGrid512_F1_2_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
