module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1600 1848 zqGrid512_G2_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
