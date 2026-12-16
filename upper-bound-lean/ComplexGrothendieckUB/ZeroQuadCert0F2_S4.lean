module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 2368 3456 zqGrid512_F2_0_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
