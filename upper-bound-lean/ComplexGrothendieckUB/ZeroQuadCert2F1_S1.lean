module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_s1_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 316 528 zqGrid512_F1_2_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
