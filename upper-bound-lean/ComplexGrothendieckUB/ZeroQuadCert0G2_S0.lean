module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 946 1260 zqGrid512_G2_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
