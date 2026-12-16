module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1512 1752 zqGrid512_F2_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
