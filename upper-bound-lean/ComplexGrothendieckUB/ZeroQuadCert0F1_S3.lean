module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 852 997 zqGrid512_F1_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
