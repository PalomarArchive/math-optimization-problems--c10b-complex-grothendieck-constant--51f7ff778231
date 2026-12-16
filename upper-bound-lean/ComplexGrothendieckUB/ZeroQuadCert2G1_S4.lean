module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 860 1013 zqGrid512_G1_2_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
