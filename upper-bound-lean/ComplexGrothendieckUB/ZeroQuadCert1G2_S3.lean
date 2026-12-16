module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert1G1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_s3_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1848 2416 zqGrid512_G2_1_s3 = true := by
  decide +kernel

end ComplexGrothendieckUB
