module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 625 837 zqGrid512_F1_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
