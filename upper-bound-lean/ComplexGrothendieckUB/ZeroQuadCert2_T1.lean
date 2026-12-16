module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable2_t1_ok :
    dyZqSeriesChunk zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 90
      zqPsi2_90 (zqRP2_2_90) (zqRP1_2_90) (zqRC_2_90) 90 =
      (zqTable2_s1, zqPsi2_180, zqRP2_2_180, zqRP1_2_180, zqRC_2_180) := by
  decide +kernel

end ComplexGrothendieckUB
