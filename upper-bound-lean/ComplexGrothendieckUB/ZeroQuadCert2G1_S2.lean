module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 492 688 zqGrid512_G1_2_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
