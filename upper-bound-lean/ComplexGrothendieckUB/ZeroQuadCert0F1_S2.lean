module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 661 852 zqGrid512_F1_0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
