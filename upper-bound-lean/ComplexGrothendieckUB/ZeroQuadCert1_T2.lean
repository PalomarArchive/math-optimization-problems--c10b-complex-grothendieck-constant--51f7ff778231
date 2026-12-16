module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0_T0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable1_t2_ok :
    dyZqSeriesChunk zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 180
      zqPsi1_180 (zqRP2_1_180) (zqRP1_1_180) (zqRC_1_180) 90 =
      (zqTable1_s2, zqPsi1_270, zqRP2_1_270, zqRP1_1_270, zqRC_1_270) := by
  decide +kernel

end ComplexGrothendieckUB
