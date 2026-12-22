module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert4CovData
public import ComplexGrothendieckUB.RealRhoCert4_C0
public import ComplexGrothendieckUB.RealRhoCert4IntData
public import ComplexGrothendieckUB.RealRhoCert4_H0
public import ComplexGrothendieckUB.RealRhoCert4_H1
public import ComplexGrothendieckUB.RealRhoCert4_H2
public import ComplexGrothendieckUB.RealRhoCert4_HFinal
import ComplexGrothendieckUB.RealRhoCert36

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover4_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq4 realRhoR4)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB4).1 0 piHiQ realRhoCover4 = true := by
  rw [realRhoCosTermsDy4_eq, realRhoB4Lo_eq]
  unfold realRhoCover4
  exact realRhoCover4_c0_ok

private theorem realRhoP4Dy_eq : dySparseOfQ realRhoPq4 = realRhoP4Dy := by decide +kernel

private theorem realRhoAlphaRev4_eq :
    (dyAlphaSeq realRhoK4).reverse = realRhoA4K :: (realRhoAlpha4_0 ++ (realRhoAlpha4_1 ++ (realRhoAlpha4_2))) := by
  decide +kernel

theorem realRhoTable4_ok :
    (dyRealRhoCoeffs realRhoK4 realRhoPq4).map (dyMul dyPi) = realRhoTable4 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP4Dy_eq, realRhoAlphaRev4_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH4_0_ok]
  have hlen0 : 1 + realRhoAlpha4_0.length = 98 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH4_1_ok]
  have hlen1 : 98 + realRhoAlpha4_1.length = 138 := by decide +kernel
  rw [hlen1]
  rw [realRhoH4_2_ok]
  exact realRhoTable4_final_ok

theorem realRhoTable4_len : realRhoK4 < realRhoTable4.length := by decide +kernel

end ComplexGrothendieckUB
