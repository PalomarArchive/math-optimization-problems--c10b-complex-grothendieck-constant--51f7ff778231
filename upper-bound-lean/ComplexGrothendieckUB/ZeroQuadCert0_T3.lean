module

public import ComplexGrothendieckUB.ZeroQuadCert0IntData
import ComplexGrothendieckUB.ZeroQuadCert2_T2

@[expose] public section

namespace ComplexGrothendieckUB

theorem zqTable0_t3_ok :
    dyZqSeriesAux zqCfReDy0 zqCfImDy0 zqCgReDy0 zqCgImDy0 dyZqRList 270
      zqPsi0_270 zqRP2_0_270 zqRP1_0_270 zqRC_0_270 90 = zqTable0_s3 := by
  decide +kernel

end ComplexGrothendieckUB
