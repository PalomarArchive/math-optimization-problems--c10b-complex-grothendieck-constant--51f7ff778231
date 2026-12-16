module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData
import ComplexGrothendieckUB.ZeroQuadCert0_T2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable1_t1_ok :
    dyZqSeriesChunk zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 90
      zqPsi1_90 (zqRP2_1_90) (zqRP1_1_90) (zqRC_1_90) 90 =
      (zqTable1_s1, zqPsi1_180, zqRP2_1_180, zqRP1_1_180, zqRC_1_180) := by
  decide +kernel

end ComplexGrothendieckUB
