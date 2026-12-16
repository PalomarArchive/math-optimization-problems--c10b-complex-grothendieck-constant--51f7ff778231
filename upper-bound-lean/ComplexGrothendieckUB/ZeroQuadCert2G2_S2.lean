module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2G1_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1560 1796 zqGrid512_G2_2_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
