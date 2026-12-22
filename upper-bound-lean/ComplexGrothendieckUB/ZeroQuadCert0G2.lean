module

public import ComplexGrothendieckUB.ZeroQuadCert0G2_S0
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S1
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S2
public import ComplexGrothendieckUB.ZeroQuadCert0G2_S3
import ComplexGrothendieckUB.RealRhoCert36_HFinal

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_0_ok :
    checkDyZqChordGridIntRange zqCgReDy0 zqCgImDy0 946 12288 zqGrid512_G2_0 = true := by
  unfold zqGrid512_G2_0
  refine checkDyZqChordGridIntRange_append _ _ 946 1260 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1260 1537 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s1_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1537 2305 12288 _ _ (by decide) (by decide) zqGrid512_G2_0_s2_ok ?_
  exact zqGrid512_G2_0_s3_ok

end ComplexGrothendieckUB
