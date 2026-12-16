module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1390 1668 zqGrid512_G2_0_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
