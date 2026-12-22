module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert20_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1555 2312 zqGrid512_F2_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
