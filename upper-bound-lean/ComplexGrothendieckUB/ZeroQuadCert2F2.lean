module

public import ComplexGrothendieckUB.ZeroQuadCert2F2_S0
public import ComplexGrothendieckUB.ZeroQuadCert2F2_S1
public import ComplexGrothendieckUB.ZeroQuadCert2F2_S2
public import ComplexGrothendieckUB.ZeroQuadCert2F2_S3
public import ComplexGrothendieckUB.ZeroQuadCert2F2_S4
public import ComplexGrothendieckUB.ZeroQuadCert2F2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F2_2_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 1138 12288 zqGrid512_F2_2 = true := by
  unfold zqGrid512_F2_2
  refine checkDyZqChordGridIntRange_append _ _ 1138 1314 12288 _ _ (by decide) (by decide) zqGrid512_F2_2_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1314 1544 12288 _ _ (by decide) (by decide) zqGrid512_F2_2_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1544 1816 12288 _ _ (by decide) (by decide) zqGrid512_F2_2_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1816 2464 12288 _ _ (by decide) (by decide) zqGrid512_F2_2_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2464 3328 12288 _ _ (by decide) (by decide) zqGrid512_F2_2_s4_ok ?_
  exact zqGrid512_F2_2_s5_ok

end ComplexGrothendieckUB
