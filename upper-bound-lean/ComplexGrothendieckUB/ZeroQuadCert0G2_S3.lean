module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 2024 2528 zqGrid512_G2_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
