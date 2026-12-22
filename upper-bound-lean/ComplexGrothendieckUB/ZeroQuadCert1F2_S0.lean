module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1048 1261 zqGrid512_F2_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
