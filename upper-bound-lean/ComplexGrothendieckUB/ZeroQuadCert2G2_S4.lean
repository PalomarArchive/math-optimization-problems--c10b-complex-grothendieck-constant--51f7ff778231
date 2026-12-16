module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2G2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 2480 3520 zqGrid512_G2_2_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
