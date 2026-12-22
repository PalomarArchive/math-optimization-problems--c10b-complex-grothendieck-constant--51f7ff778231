module

public import ComplexGrothendieckUB.ZeroQuadCert0F1_S0
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S1
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S2
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S3
import ComplexGrothendieckUB.RealRhoCert37_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 0 997 zqGrid512_F1_0 = true := by
  unfold zqGrid512_F1_0
  refine checkDyZqChordGridIntRange_append _ _ 0 357 997 _ _ (by decide) (by decide) zqGrid512_F1_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 357 661 997 _ _ (by decide) (by decide) zqGrid512_F1_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 661 852 997 _ _ (by decide) (by decide) zqGrid512_F1_0_s2_ok ?_
  exact zqGrid512_F1_0_s3_ok

end ComplexGrothendieckUB
