module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1328 1600 zqGrid512_G2_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
