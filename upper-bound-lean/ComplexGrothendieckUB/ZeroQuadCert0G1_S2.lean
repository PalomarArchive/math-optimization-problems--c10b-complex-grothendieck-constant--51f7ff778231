module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 518 718 zqGrid512_G1_0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
