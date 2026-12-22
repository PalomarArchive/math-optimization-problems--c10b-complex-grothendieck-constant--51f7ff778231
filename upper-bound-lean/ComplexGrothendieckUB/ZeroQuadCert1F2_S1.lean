module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert26_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1261 1555 zqGrid512_F2_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
