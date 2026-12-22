module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert35CovData
public import ComplexGrothendieckUB.RealRhoCert35_C0
public import ComplexGrothendieckUB.RealRhoCert35IntData
public import ComplexGrothendieckUB.RealRhoCert35_H0
public import ComplexGrothendieckUB.RealRhoCert35_H1
public import ComplexGrothendieckUB.RealRhoCert35_HFinal
import ComplexGrothendieckUB.RealRhoCert29

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover35_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq35 realRhoR35)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB35).1 0 piHiQ realRhoCover35 = true := by
  rw [realRhoCosTermsDy35_eq, realRhoB35Lo_eq]
  unfold realRhoCover35
  exact realRhoCover35_c0_ok

private theorem realRhoP35Dy_eq : dySparseOfQ realRhoPq35 = realRhoP35Dy := by decide +kernel

private theorem realRhoAlphaRev35_eq :
    (dyAlphaSeq realRhoK35).reverse = realRhoA35K :: (realRhoAlpha35_0 ++ (realRhoAlpha35_1)) := by
  decide +kernel

theorem realRhoTable35_ok :
    (dyRealRhoCoeffs realRhoK35 realRhoPq35).map (dyMul dyPi) = realRhoTable35 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP35Dy_eq, realRhoAlphaRev35_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH35_0_ok]
  have hlen0 : 1 + realRhoAlpha35_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH35_1_ok]
  exact realRhoTable35_final_ok

theorem realRhoTable35_len : realRhoK35 < realRhoTable35.length := by decide +kernel

end ComplexGrothendieckUB
