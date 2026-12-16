module

public import ComplexGrothendieckUB.ZeroQuadCert0G2_S0
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S1
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S2
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S3
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S4
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 1196 12288 zqGrid512_G2_0 = true := by
  unfold zqGrid512_G2_0
  refine checkDyZqChordGridIntRange_append _ _ 1196 1390 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1390 1668 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1668 2024 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2024 2528 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 2528 3776 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s4_ok ?_
  exact zqGrid512_G2_0_s5_ok

end ComplexGrothendieckUB
