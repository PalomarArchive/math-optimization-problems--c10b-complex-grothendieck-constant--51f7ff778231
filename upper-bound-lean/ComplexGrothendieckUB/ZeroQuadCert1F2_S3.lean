module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 2312 12288 zqGrid512_F2_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
