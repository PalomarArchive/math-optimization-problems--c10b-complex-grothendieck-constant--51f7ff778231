module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert6_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 674 846 zqGrid512_F1_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
