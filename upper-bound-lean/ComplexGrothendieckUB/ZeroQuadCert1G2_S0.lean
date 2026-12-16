module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1204 1328 zqGrid512_G2_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
