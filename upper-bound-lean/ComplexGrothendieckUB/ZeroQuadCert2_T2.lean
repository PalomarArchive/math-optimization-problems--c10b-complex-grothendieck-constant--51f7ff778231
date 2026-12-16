module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T0

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable2_t2_ok :
    dyZqSeriesChunk zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 180
      zqPsi2_180 (zqRP2_2_180) (zqRP1_2_180) (zqRC_2_180) 90 =
      (zqTable2_s2, zqPsi2_270, zqRP2_2_270, zqRP1_2_270, zqRC_2_270) := by
  decide +kernel

end ComplexGrothendieckUB
