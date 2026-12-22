module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert1F2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 778 946 zqGrid512_G1_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
