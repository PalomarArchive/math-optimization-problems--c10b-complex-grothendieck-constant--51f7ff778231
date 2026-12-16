module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 907 1036 zqGrid512_G1_1_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
