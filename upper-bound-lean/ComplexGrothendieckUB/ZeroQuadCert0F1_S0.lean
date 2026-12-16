module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert2_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_s0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 0 304 zqGrid512_F1_0_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
