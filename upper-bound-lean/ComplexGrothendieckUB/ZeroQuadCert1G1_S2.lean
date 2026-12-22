module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert25_H1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s2_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 788 1047 zqGrid512_G1_1_s2 = true := by
  decide +kernel

end ComplexGrothendieckUB
