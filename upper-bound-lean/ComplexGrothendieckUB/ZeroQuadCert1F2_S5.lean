module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s5_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 3616 12288 zqGrid512_F2_1_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
