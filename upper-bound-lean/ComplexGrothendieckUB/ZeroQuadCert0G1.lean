module

public import ComplexGrothendieckUB.ZeroQuadCert0G1_S0
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S1
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S2
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S3
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S4
public import ComplexGrothendieckUB.ZeroQuadCert0G1_S5

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 0 1196 zqGrid512_G1_0 = true := by
  unfold zqGrid512_G1_0
  refine checkDyZqChordGridIntRange_append _ _ 0 294 1196 _ _ (by decide) (by decide) zqGrid512_G1_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 294 518 1196 _ _ (by decide) (by decide) zqGrid512_G1_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 518 718 1196 _ _ (by decide) (by decide) zqGrid512_G1_0_s2_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 718 866 1196 _ _ (by decide) (by decide) zqGrid512_G1_0_s3_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 866 1014 1196 _ _ (by decide) (by decide) zqGrid512_G1_0_s4_ok ?_
  exact zqGrid512_G1_0_s5_ok

end ComplexGrothendieckUB
