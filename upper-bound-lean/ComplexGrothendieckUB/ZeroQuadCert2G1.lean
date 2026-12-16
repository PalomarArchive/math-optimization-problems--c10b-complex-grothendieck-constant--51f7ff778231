module

public import ComplexGrothendieckUB.ZeroQuadCert2G1_S0
public import ComplexGrothendieckUB.ZeroQuadCert2G1_S1
public import ComplexGrothendieckUB.ZeroQuadCert2G1_S2
public import ComplexGrothendieckUB.ZeroQuadCert2G1_S3
public import ComplexGrothendieckUB.ZeroQuadCert2G1_S4
public import ComplexGrothendieckUB.ZeroQuadCert2G1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_2_ok :
    checkDyZqChordGridIntRange zqCgReDy2 zqCgImDy2 0 1168 zqGrid512_G1_2 = true := by
  unfold zqGrid512_G1_2
  refine checkDyZqChordGridIntRange_append _ _ 0 320 1168 _ _ (by decide) (by decide) zqGrid512_G1_2_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 320 492 1168 _ _ (by decide) (by decide) zqGrid512_G1_2_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 492 688 1168 _ _ (by decide) (by decide) zqGrid512_G1_2_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 688 860 1168 _ _ (by decide) (by decide) zqGrid512_G1_2_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 860 1013 1168 _ _ (by decide) (by decide) zqGrid512_G1_2_s4_ok ?_
  exact zqGrid512_G1_2_s5_ok

end ComplexGrothendieckUB
