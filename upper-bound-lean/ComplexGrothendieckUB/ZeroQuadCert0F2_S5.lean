module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s5_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 3456 12288 zqGrid512_F2_0_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
