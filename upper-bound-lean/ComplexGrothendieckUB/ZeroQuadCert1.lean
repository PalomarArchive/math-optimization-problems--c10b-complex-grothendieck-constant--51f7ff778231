module

public import ComplexGrothendieckUB.ZeroQuadCert1Data
public import ComplexGrothendieckUB.ZeroQuadCert1_T0
public import ComplexGrothendieckUB.ZeroQuadCert1_T1
public import ComplexGrothendieckUB.ZeroQuadCert1_T2
public import ComplexGrothendieckUB.ZeroQuadCert1_T3
public import ComplexGrothendieckUB.ZeroQuadCert1F1
public import ComplexGrothendieckUB.ZeroQuadCert1F2
public import ComplexGrothendieckUB.ZeroQuadCert1G1
public import ComplexGrothendieckUB.ZeroQuadCert1G2
import ComplexGrothendieckUB.ZeroQuadCert0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable1_eq :
    dyZqSeriesCoeffsDy zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 360 = zqTable1 := by
  unfold dyZqSeriesCoeffsDy zqTable1
  rw [dyHalf_eq]
  change dyZqSeriesAux zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 0 dyHalf
    (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale))
    (List.replicate 9 (dyScale, dyScale)) (90 + 270) = _
  rw [dyZqSeriesAux_split, zqTable1_t0_ok]
  dsimp only
  apply congrArg (zqTable1_s0 ++ ·)
  change dyZqSeriesAux zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 90
    zqPsi1_90 zqRP2_1_90 zqRP1_1_90 zqRC_1_90 (90 + 180) = _
  rw [dyZqSeriesAux_split, zqTable1_t1_ok]
  dsimp only
  apply congrArg (zqTable1_s1 ++ ·)
  change dyZqSeriesAux zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 180
    zqPsi1_180 zqRP2_1_180 zqRP1_1_180 zqRC_1_180 (90 + 90) = _
  rw [dyZqSeriesAux_split, zqTable1_t2_ok]
  dsimp only
  apply congrArg (zqTable1_s2 ++ ·)
  exact zqTable1_t3_ok

end ComplexGrothendieckUB
