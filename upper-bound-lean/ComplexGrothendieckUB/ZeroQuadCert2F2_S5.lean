module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s5_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 3328 12288 zqGrid512_F2_2_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
