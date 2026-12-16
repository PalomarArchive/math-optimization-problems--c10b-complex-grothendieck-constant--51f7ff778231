module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 748 907 zqGrid512_G1_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
