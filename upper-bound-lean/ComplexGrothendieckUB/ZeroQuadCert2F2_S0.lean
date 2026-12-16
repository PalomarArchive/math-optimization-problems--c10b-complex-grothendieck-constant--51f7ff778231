module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1138 1314 zqGrid512_F2_2_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
