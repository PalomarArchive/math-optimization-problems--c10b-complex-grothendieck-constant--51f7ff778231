module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert2_T0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable0_t1_ok :
    dyZqSeriesChunk zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 90
      zqPsi0_90 (zqRP2_0_90) (zqRP1_0_90) (zqRC_0_90) 90 =
      (zqTable0_s1, zqPsi0_180, zqRP2_0_180, zqRP1_0_180, zqRC_0_180) := by
  decide +kernel

end ComplexGrothendieckUB
