module

public import ComplexGrothendieckUB.ZeroQuadCert2F1_S0
public import ComplexGrothendieckUB.ZeroQuadCert2F1_S1
public import ComplexGrothendieckUB.ZeroQuadCert2F1_S2
public import ComplexGrothendieckUB.ZeroQuadCert2F1_S3
public import ComplexGrothendieckUB.ZeroQuadCert2F1_S4
public import ComplexGrothendieckUB.ZeroQuadCert2F1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_F1_2_ok :
    checkDyZqChordGridIntRange zqCfReDy2 zqCfImDy2 0 1138 zqGrid512_F1_2 = true := by
  unfold zqGrid512_F1_2
  refine checkDyZqChordGridIntRange_append _ _ 0 316 1138 _ _ (by decide) (by decide) zqGrid512_F1_2_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 316 528 1138 _ _ (by decide) (by decide) zqGrid512_F1_2_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 528 704 1138 _ _ (by decide) (by decide) zqGrid512_F1_2_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 704 880 1138 _ _ (by decide) (by decide) zqGrid512_F1_2_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 880 1021 1138 _ _ (by decide) (by decide) zqGrid512_F1_2_s4_ok ?_
  exact zqGrid512_F1_2_s5_ok

end ComplexGrothendieckUB
