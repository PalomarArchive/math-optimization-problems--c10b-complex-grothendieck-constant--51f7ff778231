module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1544 1816 zqGrid512_F2_2_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
