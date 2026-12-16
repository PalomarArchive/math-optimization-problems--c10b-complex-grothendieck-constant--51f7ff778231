module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F2_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1168 1315 zqGrid512_G2_2_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
