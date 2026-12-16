module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1752 2468 zqGrid512_F2_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
