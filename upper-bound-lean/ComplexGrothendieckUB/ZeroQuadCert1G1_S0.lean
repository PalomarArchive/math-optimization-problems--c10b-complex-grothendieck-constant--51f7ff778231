module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert24_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s0_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 0 520 zqGrid512_G1_1_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
