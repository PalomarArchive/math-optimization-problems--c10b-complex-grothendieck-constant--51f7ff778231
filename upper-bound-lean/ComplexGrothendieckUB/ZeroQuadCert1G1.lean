module

public import ComplexGrothendieckUB.ZeroQuadCert1G1_S0
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S1
public import ComplexGrothendieckUB.ZeroQuadCert1G1_S2
import ComplexGrothendieckUB.ZeroQuadCert0F1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqGrid512_G1_1_ok :
    checkDyZqChordGridIntRange zqCgReDy1 zqCgImDy1 0 1047 zqGrid512_G1_1 = true := by
  unfold zqGrid512_G1_1
  refine checkDyZqChordGridIntRange_append _ _ 0 520 1047 _ _ (by decide) (by decide) zqGrid512_G1_1_s0_ok ?_
  refine checkDyZqChordGridIntRange_append _ _ 520 788 1047 _ _ (by decide) (by decide) zqGrid512_G1_1_s1_ok ?_
  exact zqGrid512_G1_1_s2_ok

end ComplexGrothendieckUB
