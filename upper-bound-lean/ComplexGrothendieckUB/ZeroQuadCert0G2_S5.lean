module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert0G2_S1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_s5_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 3776 12288 zqGrid512_G2_0_s5 = true := by
  decide +kernel

end ComplexGrothendieckUB
