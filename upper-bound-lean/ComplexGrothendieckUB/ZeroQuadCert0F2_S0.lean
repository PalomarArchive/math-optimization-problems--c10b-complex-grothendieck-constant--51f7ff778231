module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert42_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 997 1273 zqGrid512_F2_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
