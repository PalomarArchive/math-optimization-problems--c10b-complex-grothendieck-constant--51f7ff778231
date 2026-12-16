module

public import ComplexGrothendieckUB.ZeroQuadCert1IntData

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable1_t3_ok :
    dyZqSeriesAux zqCfReDy1 zqCfImDy1 zqCgReDy1 zqCgImDy1 dyZqRList 270
      zqPsi1_270 zqRP2_1_270 zqRP1_1_270 zqRC_1_270 90 = zqTable1_s3 := by
  decide +kernel

end ComplexGrothendieckUB
