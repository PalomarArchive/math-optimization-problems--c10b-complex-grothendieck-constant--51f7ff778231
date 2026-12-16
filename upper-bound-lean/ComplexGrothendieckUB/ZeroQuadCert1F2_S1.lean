module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1316 1512 zqGrid512_F2_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
