module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert36CovData
public import ComplexGrothendieckUB.RealRhoCert36_C0
public import ComplexGrothendieckUB.RealRhoCert36IntData
public import ComplexGrothendieckUB.RealRhoCert36_H0
public import ComplexGrothendieckUB.RealRhoCert36_H1
public import ComplexGrothendieckUB.RealRhoCert36_H2
public import ComplexGrothendieckUB.RealRhoCert36_HFinal
import ComplexGrothendieckUB.RealRhoCert30

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover36_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq36 realRhoR36)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB36).1 0 piHiQ realRhoCover36 = true := by
  rw [realRhoCosTermsDy36_eq, realRhoB36Lo_eq]
  unfold realRhoCover36
  exact realRhoCover36_c0_ok

private theorem realRhoP36Dy_eq : dySparseOfQ realRhoPq36 = realRhoP36Dy := by decide +kernel

private theorem realRhoAlphaRev36_eq :
    (dyAlphaSeq realRhoK36).reverse = realRhoA36K :: (realRhoAlpha36_0 ++ (realRhoAlpha36_1 ++ (realRhoAlpha36_2))) := by
  decide +kernel

theorem realRhoTable36_ok :
    (dyRealRhoCoeffs realRhoK36 realRhoPq36).map (dyMul dyPi) = realRhoTable36 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP36Dy_eq, realRhoAlphaRev36_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH36_0_ok]
  have hlen0 : 1 + realRhoAlpha36_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH36_1_ok]
  have hlen1 : 126 + realRhoAlpha36_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH36_2_ok]
  exact realRhoTable36_final_ok

theorem realRhoTable36_len : realRhoK36 < realRhoTable36.length := by decide +kernel

end ComplexGrothendieckUB
