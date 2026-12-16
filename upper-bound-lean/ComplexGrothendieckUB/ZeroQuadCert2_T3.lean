module

public import ComplexGrothendieckUB.ZeroQuadCert2IntData
import ComplexGrothendieckUB.ZeroQuadCert1_T1

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable2_t3_ok :
    dyZqSeriesAux zqCfReDy2 zqCfImDy2 zqCgReDy2 zqCgImDy2 dyZqRList 270
      zqPsi2_270 zqRP2_2_270 zqRP1_2_270 zqRC_2_270 90 = zqTable2_s3 := by
  decide +kernel

end ComplexGrothendieckUB
