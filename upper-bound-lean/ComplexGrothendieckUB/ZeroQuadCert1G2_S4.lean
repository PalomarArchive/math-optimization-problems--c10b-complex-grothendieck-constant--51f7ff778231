module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1G2_S0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s4_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 2416 3584 zqGrid512_G2_1_s4 = true := by
  decide +kernel

end ComplexGrothendieckUB
