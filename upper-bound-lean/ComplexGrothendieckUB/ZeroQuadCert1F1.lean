module

public import ComplexGrothendieckUB.ZeroQuadCert1F1_S0
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S1
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S2
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S3
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S4
public import ComplexGrothendieckUB.ZeroQuadCert1F1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_1_ok :
    checkDyZqChordGridIntRange zqCfReDy1 zqCfImDy1 0 1134 zqGrid512_F1_1 = true := by
  unfold zqGrid512_F1_1
  refine checkDyZqChordGridIntRange_append _ _ 0 288 1134 _ _ (by decide) (by decide) zqGrid512_F1_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 288 514 1134 _ _ (by decide) (by decide) zqGrid512_F1_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 514 696 1134 _ _ (by decide) (by decide) zqGrid512_F1_1_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 696 878 1134 _ _ (by decide) (by decide) zqGrid512_F1_1_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 878 973 1134 _ _ (by decide) (by decide) zqGrid512_F1_1_s4_ok ?_
  exact zqGrid512_F1_1_s5_ok

end ComplexGrothendieckUB
