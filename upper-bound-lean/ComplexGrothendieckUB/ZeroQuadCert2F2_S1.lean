module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1314 1544 zqGrid512_F2_2_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
