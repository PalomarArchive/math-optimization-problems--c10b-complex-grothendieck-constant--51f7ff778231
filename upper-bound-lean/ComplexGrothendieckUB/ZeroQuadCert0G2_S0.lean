module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1196 1390 zqGrid512_G2_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
