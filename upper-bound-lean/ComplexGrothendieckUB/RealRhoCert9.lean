module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert9CovData
public import ComplexGrothendieckUB.RealRhoCert9_C0
public import ComplexGrothendieckUB.RealRhoCert9IntData
public import ComplexGrothendieckUB.RealRhoCert9_H0
public import ComplexGrothendieckUB.RealRhoCert9_H1
public import ComplexGrothendieckUB.RealRhoCert9_H2
public import ComplexGrothendieckUB.RealRhoCert9_H3
public import ComplexGrothendieckUB.RealRhoCert9_H4
public import ComplexGrothendieckUB.RealRhoCert9_HFinal
import ComplexGrothendieckUB.RealRhoCert8

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover9_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq9 realRhoR9)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB9).1 0 piHiQ realRhoCover9 = true := by
  rw [realRhoCosTermsDy9_eq, realRhoB9Lo_eq]
  unfold realRhoCover9
  exact realRhoCover9_c0_ok

private theorem realRhoP9Dy_eq : dySparseOfQ realRhoPq9 = realRhoP9Dy := by decide +kernel

private theorem realRhoAlphaRev9_eq :
    (dyAlphaSeq realRhoK9).reverse = realRhoA9K :: (realRhoAlpha9_0 ++ (realRhoAlpha9_1 ++ (realRhoAlpha9_2 ++ (realRhoAlpha9_3 ++ (realRhoAlpha9_4))))) := by
  decide +kernel

theorem realRhoTable9_ok :
    (dyRealRhoCoeffs realRhoK9 realRhoPq9).map (dyMul dyPi) = realRhoTable9 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP9Dy_eq, realRhoAlphaRev9_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH9_0_ok]
  have hlen0 : 1 + realRhoAlpha9_0.length = 155 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH9_1_ok]
  have hlen1 : 155 + realRhoAlpha9_1.length = 219 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH9_2_ok]
  have hlen2 : 219 + realRhoAlpha9_2.length = 268 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH9_3_ok]
  have hlen3 : 268 + realRhoAlpha9_3.length = 309 := by decide +kernel
  rw [hlen3]
  rw [realRhoH9_4_ok]
  exact realRhoTable9_final_ok

theorem realRhoTable9_len : realRhoK9 < realRhoTable9.length := by decide +kernel

end ComplexGrothendieckUB
