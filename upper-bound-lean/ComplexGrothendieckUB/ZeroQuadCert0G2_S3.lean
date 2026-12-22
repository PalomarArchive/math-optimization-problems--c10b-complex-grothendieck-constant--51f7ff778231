module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 2305 12288 zqGrid512_G2_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
