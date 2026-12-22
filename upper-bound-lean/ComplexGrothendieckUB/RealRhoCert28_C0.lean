module

public import ComplexGrothendieckUB.RealRhoCert28CovData
import ComplexGrothendieckUB.RealRhoCert21_C0

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover28_c0_ok :
    checkDyCosCover realRhoCosTermsDy28 realRhoB28Lo 0 piHiQ realRhoCover28_s0 = true := by
  decide +kernel

end ComplexGrothendieckUB
