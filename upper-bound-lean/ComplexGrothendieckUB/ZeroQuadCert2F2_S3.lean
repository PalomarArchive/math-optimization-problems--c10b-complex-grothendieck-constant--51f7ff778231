module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert2F1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_s3_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1816 2464 zqGrid512_F2_2_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
