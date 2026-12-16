module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 0 320 zqGrid512_G1_2_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
