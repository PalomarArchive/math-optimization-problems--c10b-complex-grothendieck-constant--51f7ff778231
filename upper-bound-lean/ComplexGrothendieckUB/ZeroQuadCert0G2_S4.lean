module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 2528 3776 zqGrid512_G2_0_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
