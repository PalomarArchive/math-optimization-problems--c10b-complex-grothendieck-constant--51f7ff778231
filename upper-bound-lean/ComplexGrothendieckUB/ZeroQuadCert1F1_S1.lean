module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 406 625 zqGrid512_F1_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
