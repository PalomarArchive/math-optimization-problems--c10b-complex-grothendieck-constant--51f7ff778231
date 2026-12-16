module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 2464 3328 zqGrid512_F2_2_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
