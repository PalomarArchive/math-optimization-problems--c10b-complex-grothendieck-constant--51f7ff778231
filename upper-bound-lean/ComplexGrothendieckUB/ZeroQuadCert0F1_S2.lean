module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert5_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 500 674 zqGrid512_F1_0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
