module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert7_H13

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 357 661 zqGrid512_F1_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
