module

public import ComplexGrothendieckUB.RealRhoCert35CovData
import ComplexGrothendieckUB.RealRhoCert28_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover35_c0_ok :
    checkDyCosCover realRhoCosTermsDy35 realRhoB35Lo 0 piHiQ realRhoCover35_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
