module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.RealRhoCert2IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable2_t0_ok :
    dyZqSeriesChunk zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 0
      dyHalf (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) 90 =
      (zqTable2_s0, zqPsi2_90, zqRP2_2_90, zqRP1_2_90, zqRC_2_90) := by
  decide +kernel

end ComplexGrothendieckUB
