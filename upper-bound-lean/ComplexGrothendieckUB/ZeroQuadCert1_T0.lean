module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.RealRhoCert3IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable1_t0_ok :
    dyZqSeriesChunk zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 0
      dyHalf (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) 90 =
      (zqTable1_s0, zqPsi1_90, zqRP2_1_90, zqRP1_1_90, zqRC_1_90) := by
  decide +kernel

end ComplexGrothendieckUB
