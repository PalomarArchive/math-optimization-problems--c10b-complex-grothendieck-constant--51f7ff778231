module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2G2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 3520 12288 zqGrid512_G2_2_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
