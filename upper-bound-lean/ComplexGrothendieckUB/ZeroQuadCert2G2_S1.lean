module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1315 1560 zqGrid512_G2_2_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
