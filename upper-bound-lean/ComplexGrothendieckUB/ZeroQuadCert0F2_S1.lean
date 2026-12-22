module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1273 1484 zqGrid512_F2_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
