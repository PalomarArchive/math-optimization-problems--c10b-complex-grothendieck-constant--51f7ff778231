module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1796 2480 zqGrid512_G2_2_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
