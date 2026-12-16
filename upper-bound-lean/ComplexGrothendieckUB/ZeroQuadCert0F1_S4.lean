module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert2_T1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s4_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 846 1018 zqGrid512_F1_0_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
