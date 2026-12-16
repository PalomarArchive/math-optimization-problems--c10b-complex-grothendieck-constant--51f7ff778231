module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1036 1204 zqGrid512_G1_1_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
