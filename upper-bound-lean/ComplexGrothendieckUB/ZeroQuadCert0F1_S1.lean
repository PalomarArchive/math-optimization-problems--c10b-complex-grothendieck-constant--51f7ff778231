module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert3_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 304 500 zqGrid512_F1_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
