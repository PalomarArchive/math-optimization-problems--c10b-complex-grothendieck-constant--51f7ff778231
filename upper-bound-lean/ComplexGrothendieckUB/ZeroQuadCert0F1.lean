module

public import ComplexGrothendieckUB.ZeroQuadCert0F1_S0
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S1
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S2
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S3
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S4
public import ComplexGrothendieckUB.ZeroQuadCert0F1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 0 1190 zqGrid512_F1_0 = true := by
  unfold zqGrid512_F1_0
  refine checkDyZqChordGridIntRange_append _ _ 0 304 1190 _ _ (by decide) (by decide) zqGrid512_F1_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 304 500 1190 _ _ (by decide) (by decide) zqGrid512_F1_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 500 674 1190 _ _ (by decide) (by decide) zqGrid512_F1_0_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 674 846 1190 _ _ (by decide) (by decide) zqGrid512_F1_0_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 846 1018 1190 _ _ (by decide) (by decide) zqGrid512_F1_0_s4_ok ?_
  exact zqGrid512_F1_0_s5_ok

end ComplexGrothendieckUB
