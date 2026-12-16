module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 748 907 zqGrid512_G1_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
