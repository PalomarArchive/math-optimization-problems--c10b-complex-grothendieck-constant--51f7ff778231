module

public import ComplexGrothendieckUB.ZeroQuadCert1F2_S0
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S1
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S2
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S3
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S4
public import ComplexGrothendieckUB.ZeroQuadCert1F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 1134 12288 zqGrid512_F2_1 = true := by
  unfold zqGrid512_F2_1
  refine checkDyZqChordGridIntRange_append _ _ 1134 1316 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1316 1512 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1512 1752 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1752 2468 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2468 3616 12288 _ _ (by decide) (by decide) zqGrid512_F2_1_s4_ok ?_
  exact zqGrid512_F2_1_s5_ok

end ComplexGrothendieckUB
