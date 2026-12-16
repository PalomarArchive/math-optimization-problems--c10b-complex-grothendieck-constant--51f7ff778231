module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G1_S4

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1668 2024 zqGrid512_G2_0_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
