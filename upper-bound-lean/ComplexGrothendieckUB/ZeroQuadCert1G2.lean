module

public import ComplexGrothendieckUB.ZeroQuadCert1G2_S0
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S1
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S2
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S3
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S4
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1204 12288 zqGrid512_G2_1 = true := by
  unfold zqGrid512_G2_1
  refine checkDyZqChordGridIntRange_append _ _ 1204 1328 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1328 1600 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1600 1848 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1848 2416 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2416 3584 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s4_ok ?_
  exact zqGrid512_G2_1_s5_ok

end ComplexGrothendieckUB
