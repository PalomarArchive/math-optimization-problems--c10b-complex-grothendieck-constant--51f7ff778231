module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1F1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 340 578 zqGrid512_G1_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
