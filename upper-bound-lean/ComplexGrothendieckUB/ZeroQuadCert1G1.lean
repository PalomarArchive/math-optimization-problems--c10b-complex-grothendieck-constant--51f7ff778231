module

public import ComplexGrothendieckUB.ZeroQuadCert1G1_S0
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S1
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S2
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S3
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S4
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 0 1204 zqGrid512_G1_1 = true := by
  unfold zqGrid512_G1_1
  refine checkDyZqChordGridIntRange_append _ _ 0 340 1204 _ _ (by decide) (by decide) zqGrid512_G1_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 340 578 1204 _ _ (by decide) (by decide) zqGrid512_G1_1_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 578 748 1204 _ _ (by decide) (by decide) zqGrid512_G1_1_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 748 907 1204 _ _ (by decide) (by decide) zqGrid512_G1_1_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 907 1036 1204 _ _ (by decide) (by decide) zqGrid512_G1_1_s4_ok ?_
  exact zqGrid512_G1_1_s5_ok

end ComplexGrothendieckUB
