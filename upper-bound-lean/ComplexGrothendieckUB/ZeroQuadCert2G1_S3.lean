module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 688 860 zqGrid512_G1_2_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
