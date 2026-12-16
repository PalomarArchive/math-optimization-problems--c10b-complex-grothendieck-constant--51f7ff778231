module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 866 1014 zqGrid512_G1_0_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
