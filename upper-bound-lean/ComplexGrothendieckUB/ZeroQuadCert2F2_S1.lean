module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1314 1544 zqGrid512_F2_2_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
