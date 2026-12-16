module

public import ComplexGrothendieckUB.ZeroQuadCert2G2_S0
public import ComplexGrothendieckUB.ZeroQuadCert2G2_S1
public import ComplexGrothendieckUB.ZeroQuadCert2G2_S2
public import ComplexGrothendieckUB.ZeroQuadCert2G2_S3
public import ComplexGrothendieckUB.ZeroQuadCert2G2_S4
public import ComplexGrothendieckUB.ZeroQuadCert2G2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_2_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 1168 12288 zqGrid512_G2_2 = true := by
  unfold zqGrid512_G2_2
  refine checkDyZqChordGridIntRange_append _ _ 1168 1315 12288 _ _ (by decide) (by decide) zqGrid512_G2_2_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1315 1560 12288 _ _ (by decide) (by decide) zqGrid512_G2_2_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1560 1796 12288 _ _ (by decide) (by decide) zqGrid512_G2_2_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1796 2480 12288 _ _ (by decide) (by decide) zqGrid512_G2_2_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2480 3520 12288 _ _ (by decide) (by decide) zqGrid512_G2_2_s4_ok ?_
  exact zqGrid512_G2_2_s5_ok

end ComplexGrothendieckUB
