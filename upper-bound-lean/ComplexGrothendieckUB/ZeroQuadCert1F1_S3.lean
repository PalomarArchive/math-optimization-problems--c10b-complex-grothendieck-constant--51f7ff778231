module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert37_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 837 1048 zqGrid512_F1_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
