module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 718 866 zqGrid512_G1_0_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
