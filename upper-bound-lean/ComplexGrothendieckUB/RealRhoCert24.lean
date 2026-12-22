module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert24CovData
public import ComplexGrothendieckUB.RealRhoCert24_C0
public import ComplexGrothendieckUB.RealRhoCert24IntData
public import ComplexGrothendieckUB.RealRhoCert24_H0
public import ComplexGrothendieckUB.RealRhoCert24_H1
public import ComplexGrothendieckUB.RealRhoCert24_HFinal
import ComplexGrothendieckUB.RealRhoCert23

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover24_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq24 realRhoR24)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB24).1 0 piHiQ realRhoCover24 = true := by
  rw [realRhoCosTermsDy24_eq, realRhoB24Lo_eq]
  unfold realRhoCover24
  exact realRhoCover24_c0_ok

private theorem realRhoP24Dy_eq : dySparseOfQ realRhoPq24 = realRhoP24Dy := by decide +kernel

private theorem realRhoAlphaRev24_eq :
    (dyAlphaSeq realRhoK24).reverse = realRhoA24K :: (realRhoAlpha24_0 ++ (realRhoAlpha24_1)) := by
  decide +kernel

theorem realRhoTable24_ok :
    (dyRealRhoCoeffs realRhoK24 realRhoPq24).map (dyMul dyPi) = realRhoTable24 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP24Dy_eq, realRhoAlphaRev24_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH24_0_ok]
  have hlen0 : 1 + realRhoAlpha24_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH24_1_ok]
  exact realRhoTable24_final_ok

theorem realRhoTable24_len : realRhoK24 < realRhoTable24.length := by decide +kernel

end ComplexGrothendieckUB
