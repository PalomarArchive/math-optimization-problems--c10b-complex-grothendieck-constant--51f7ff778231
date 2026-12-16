module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1820 2368 zqGrid512_F2_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
