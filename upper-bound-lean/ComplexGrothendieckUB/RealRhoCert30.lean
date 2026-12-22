module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert30CovData
public import ComplexGrothendieckUB.RealRhoCert30_C0
public import ComplexGrothendieckUB.RealRhoCert30IntData
public import ComplexGrothendieckUB.RealRhoCert30_H0
public import ComplexGrothendieckUB.RealRhoCert30_H1
public import ComplexGrothendieckUB.RealRhoCert30_H2
public import ComplexGrothendieckUB.RealRhoCert30_HFinal
import ComplexGrothendieckUB.RealRhoCert16

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover30_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq30 realRhoR30)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB30).1 0 piHiQ realRhoCover30 = true := by
  rw [realRhoCosTermsDy30_eq, realRhoB30Lo_eq]
  unfold realRhoCover30
  exact realRhoCover30_c0_ok

private theorem realRhoP30Dy_eq : dySparseOfQ realRhoPq30 = realRhoP30Dy := by decide +kernel

private theorem realRhoAlphaRev30_eq :
    (dyAlphaSeq realRhoK30).reverse = realRhoA30K :: (realRhoAlpha30_0 ++ (realRhoAlpha30_1 ++ (realRhoAlpha30_2))) := by
  decide +kernel

theorem realRhoTable30_ok :
    (dyRealRhoCoeffs realRhoK30 realRhoPq30).map (dyMul dyPi) = realRhoTable30 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP30Dy_eq, realRhoAlphaRev30_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH30_0_ok]
  have hlen0 : 1 + realRhoAlpha30_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH30_1_ok]
  have hlen1 : 126 + realRhoAlpha30_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH30_2_ok]
  exact realRhoTable30_final_ok

theorem realRhoTable30_len : realRhoK30 < realRhoTable30.length := by decide +kernel

end ComplexGrothendieckUB
