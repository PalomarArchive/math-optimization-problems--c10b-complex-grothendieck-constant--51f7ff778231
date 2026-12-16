module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 3584 12288 zqGrid512_G2_1_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
