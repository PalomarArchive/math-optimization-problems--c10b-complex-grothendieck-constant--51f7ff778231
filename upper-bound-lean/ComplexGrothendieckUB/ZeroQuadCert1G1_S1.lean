module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert27_H2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_s1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 520 788 zqGrid512_G1_1_s1 = true := by
  decide +kernel

end ComplexGrothendieckUB
