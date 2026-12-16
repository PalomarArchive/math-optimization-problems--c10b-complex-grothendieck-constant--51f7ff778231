module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 578 748 zqGrid512_G1_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
