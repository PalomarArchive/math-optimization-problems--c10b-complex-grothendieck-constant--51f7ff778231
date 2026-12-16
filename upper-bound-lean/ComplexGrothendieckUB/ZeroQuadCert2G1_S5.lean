module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1013 1168 zqGrid512_G1_2_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
