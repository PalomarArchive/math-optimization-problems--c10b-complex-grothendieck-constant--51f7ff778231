module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable0_t2_ok :
    dyZqSeriesChunk zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 180
      zqPsi0_180 zqRP2_0_180 zqRP1_0_180 zqRC_0_180 90 =
      (zqTable0_s2, zqPsi0_270, zqRP2_0_270, zqRP1_0_270, zqRC_0_270) := by
  decide +kernel

end ComplexGrothendieckUB
