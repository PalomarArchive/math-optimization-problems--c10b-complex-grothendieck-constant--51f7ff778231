module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0_T3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s5_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1018 1190 zqGrid512_F1_0_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
