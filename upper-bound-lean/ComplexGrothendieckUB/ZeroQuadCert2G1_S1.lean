module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 320 492 zqGrid512_G1_2_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
