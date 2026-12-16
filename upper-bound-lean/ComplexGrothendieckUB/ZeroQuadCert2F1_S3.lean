module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 704 880 zqGrid512_F1_2_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
