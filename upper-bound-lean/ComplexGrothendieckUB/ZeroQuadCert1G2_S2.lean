module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert33_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1995 12288 zqGrid512_G2_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
