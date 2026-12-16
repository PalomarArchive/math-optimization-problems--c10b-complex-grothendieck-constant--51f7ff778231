module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.RealRhoCert6IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable0_t0_ok :
    dyZqSeriesChunk zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 0
      dyHalf (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) (List.replicate 9 (dyScale, dyScale)) 90 =
      (zqTable0_s0, zqPsi0_90, zqRP2_0_90, zqRP1_0_90, zqRC_0_90) := by
  decide +kernel

end ComplexGrothendieckUB
