module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1260 1537 zqGrid512_G2_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
