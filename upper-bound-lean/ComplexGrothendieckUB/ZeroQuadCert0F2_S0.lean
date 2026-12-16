module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1190 1350 zqGrid512_F2_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
