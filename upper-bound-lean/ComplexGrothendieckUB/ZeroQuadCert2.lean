module

public import ComplexGrothendieckUB.ZeroQuadCert2Data
public import ComplexGrothendieckUB.ZeroQuadCert2_T0
public import ComplexGrothendieckUB.ZeroQuadCert2_T1
public import ComplexGrothendieckUB.ZeroQuadCert2_T2
public import ComplexGrothendieckUB.ZeroQuadCert2_T3
public import ComplexGrothendieckUB.ZeroQuadCert2F1
public import ComplexGrothendieckUB.ZeroQuadCert2F2
public import ComplexGrothendieckUB.ZeroQuadCert2G1
public import ComplexGrothendieckUB.ZeroQuadCert2G2
import ComplexGrothendieckUB.ZeroQuadCert1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable2_eq :
    dyZqSeriesCoeffsDy zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 360 = zqTable2 := by
  unfold dyZqSeriesCoeffsDy zqTable2
  rw [dyHalf_eq]
  change dyZqSeriesAux zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 0 dyHalf
    (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale))
    (List.replicate 9 (dyScale, dyScale)) (90 + 270) = _
  rw [dyZqSeriesAux_split, zqTable2_t0_ok]
  dsimp only
  apply congrArg (zqTable2_s0 ++ ·)
  change dyZqSeriesAux zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 90
    zqPsi2_90 zqRP2_2_90 zqRP1_2_90 zqRC_2_90 (90 + 180) = _
  rw [dyZqSeriesAux_split, zqTable2_t1_ok]
  dsimp only
  apply congrArg (zqTable2_s1 ++ ·)
  change dyZqSeriesAux zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 180
    zqPsi2_180 zqRP2_2_180 zqRP1_2_180 zqRC_2_180 (90 + 90) = _
  rw [dyZqSeriesAux_split, zqTable2_t2_ok]
  dsimp only
  apply congrArg (zqTable2_s2 ++ ·)
  exact zqTable2_t3_ok

end ComplexGrothendieckUB
