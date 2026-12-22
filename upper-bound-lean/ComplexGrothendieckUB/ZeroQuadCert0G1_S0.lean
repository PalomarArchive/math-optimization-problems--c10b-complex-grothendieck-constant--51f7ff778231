module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert28_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 0 358 zqGrid512_G1_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
