module

public import ComplexGrothendieckUB.ZeroQuadCert1G2_S0
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S1
public import ComplexGrothendieckUB.ZeroQuadCert1G2_S2
import ComplexGrothendieckUB.ZeroQuadCert0F2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G2_1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 1047 12288 zqGrid512_G2_1 = true := by
  unfold zqGrid512_G2_1
  refine checkDyZqChordGridIntRange_append _ _ 1047 1345 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 1345 1995 12288 _ _ (by decide) (by decide) zqGrid512_G2_1_s1_ok ?_
  exact zqGrid512_G2_1_s2_ok

end ComplexGrothendieckUB
