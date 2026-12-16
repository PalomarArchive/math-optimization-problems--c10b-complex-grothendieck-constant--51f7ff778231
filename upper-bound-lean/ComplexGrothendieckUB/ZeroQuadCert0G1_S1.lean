module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 294 518 zqGrid512_G1_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
