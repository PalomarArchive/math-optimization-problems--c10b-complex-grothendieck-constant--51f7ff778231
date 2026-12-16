module

public import ComplexGrothendieckUB.ZeroQuadCert0F2_S0
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S1
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S2
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S3
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S4
public import ComplexGrothendieckUB.ZeroQuadCert0F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_0_ok :
    checkDyZqChordGridIntRange zqCfReDy0 zqCfImDy0 1190 12288 zqGrid512_F2_0 = true := by
  unfold zqGrid512_F2_0
  refine checkDyZqChordGridIntRange_append _ _ 1190 1350 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1350 1584 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1584 1820 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1820 2368 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2368 3456 12288 _ _ (by decide) (by decide) zqGrid512_F2_0_s4_ok ?_
  exact zqGrid512_F2_0_s5_ok

end ComplexGrothendieckUB
