module

public import ComplexGrothendieckUB.ZeroQuadCert1F1_S0
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S1
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S2
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S3
import ComplexGrothendieckUB.ZeroQuadCert1F2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 0 1048 zqGrid512_F1_1 = true := by
  unfold zqGrid512_F1_1
  refine checkDyZqChordGridIntRange_append _ _ 0 406 1048 _ _ (by decide) (by decide) zqGrid512_F1_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 406 625 1048 _ _ (by decide) (by decide) zqGrid512_F1_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 625 837 1048 _ _ (by decide) (by decide) zqGrid512_F1_1_s2_ok ?_
  exact zqGrid512_F1_1_s3_ok

end ComplexGrothendieckUB
