module

public import ComplexGrothendieckUB.ZeroQuadCert0Data
public import ComplexGrothendieckUB.ZeroQuadCert0_T0
public import ComplexGrothendieckUB.ZeroQuadCert0_T1
public import ComplexGrothendieckUB.ZeroQuadCert0_T2
public import ComplexGrothendieckUB.ZeroQuadCert0_T3
public import ComplexGrothendieckUB.ZeroQuadCert0F1
public import ComplexGrothendieckUB.ZeroQuadCert0F2
public import ComplexGrothendieckUB.ZeroQuadCert0G1
public import ComplexGrothendieckUB.ZeroQuadCert0G2
import ComplexGrothendieckUB.RealRhoCert5_C1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable0_eq :
    dyZqSeriesCoeffsDy zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 360 = zqTable0 := by
  unfold dyZqSeriesCoeffsDy zqTable0
  rw [dyHalf_eq]
  change dyZqSeriesAux zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 0 dyHalf
    (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale))
    (List.replicate 9 (dyScale, dyScale)) (90 + 270) = _
  rw [dyZqSeriesAux_split, zqTable0_t0_ok]
  dsimp only
  apply congrArg (zqTable0_s0 ++ ·)
  change dyZqSeriesAux zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 90
    zqPsi0_90 zqRP2_0_90 zqRP1_0_90 zqRC_0_90 (90 + 180) = _
  rw [dyZqSeriesAux_split, zqTable0_t1_ok]
  dsimp only
  apply congrArg (zqTable0_s1 ++ ·)
  change dyZqSeriesAux zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 180
    zqPsi0_180 zqRP2_0_180 zqRP1_0_180 zqRC_0_180 (90 + 90) = _
  rw [dyZqSeriesAux_split, zqTable0_t2_ok]
  dsimp only
  apply congrArg (zqTable0_s2 ++ ·)
  exact zqTable0_t3_ok

end ComplexGrothendieckUB
