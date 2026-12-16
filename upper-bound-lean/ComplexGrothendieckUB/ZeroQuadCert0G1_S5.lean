module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S3

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1014 1196 zqGrid512_G1_0_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
