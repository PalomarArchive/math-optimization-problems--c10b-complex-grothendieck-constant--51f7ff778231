module

public import ComplexGrothendieckUB.ZeroQuadCert1F2_S0
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S1
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S2
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S3
import ComplexGrothendieckUB.RealRhoCert30_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1048 12288 zqGrid512_F2_1 = true := by
  unfold zqGrid512_F2_1
  refine checkDyZqChordGridIntRange_append _ _ 1048 1261 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1261 1555 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1555 2312 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s2_ok ?_
  exact zqGrid512_F2_1_s3_ok

end ComplexGrothendieckUB
