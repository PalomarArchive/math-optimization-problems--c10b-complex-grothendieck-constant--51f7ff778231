module

public import ComplexGrothendieckUB.ZeroQuadCert0G1_S0
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S1
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S2
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S3
import ComplexGrothendieckUB.ZeroQuadCert0G2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 0 946 zqGrid512_G1_0 = true := by
  unfold zqGrid512_G1_0
  refine checkDyZqChordGridIntRange_append _ _ 0 358 946 _ _ (by decide) (by decide) zqGrid512_G1_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 358 597 946 _ _ (by decide) (by decide) zqGrid512_G1_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 597 778 946 _ _ (by decide) (by decide) zqGrid512_G1_0_s2_ok ?_
  exact zqGrid512_G1_0_s3_ok

end ComplexGrothendieckUB
