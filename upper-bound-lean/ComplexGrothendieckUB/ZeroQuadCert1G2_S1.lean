module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert20_H0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1345 1995 zqGrid512_G2_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
