module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 0 340 zqGrid512_G1_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
