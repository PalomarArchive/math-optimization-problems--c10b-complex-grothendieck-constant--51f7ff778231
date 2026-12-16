module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 0 316 zqGrid512_F1_2_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
