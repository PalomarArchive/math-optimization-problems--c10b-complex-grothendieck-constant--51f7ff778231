module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_s2_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 528 704 zqGrid512_F1_2_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
