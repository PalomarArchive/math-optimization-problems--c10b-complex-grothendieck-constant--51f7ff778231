module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert32_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 0 357 zqGrid512_F1_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
