module

public import ComplexGrothendieckUB.ZeroQuadCert0F2_S0
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S1
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S2
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S3
import ComplexGrothendieckUB.RealRhoCert24_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 997 12288 zqGrid512_F2_0 = true := by
  unfold zqGrid512_F2_0
  refine checkDyZqChordGridIntRange_append _ _ 997 1273 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1273 1484 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1484 2328 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s2_ok ?_
  exact zqGrid512_F2_0_s3_ok

end ComplexGrothendieckUB
