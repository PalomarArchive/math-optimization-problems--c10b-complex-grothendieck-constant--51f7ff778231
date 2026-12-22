module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert33CovData
public import ComplexGrothendieckUB.RealRhoCert33_C0
public import ComplexGrothendieckUB.RealRhoCert33_C1
public import ComplexGrothendieckUB.RealRhoCert33IntData
public import ComplexGrothendieckUB.RealRhoCert33_H0
public import ComplexGrothendieckUB.RealRhoCert33_H1
public import ComplexGrothendieckUB.RealRhoCert33_H2
public import ComplexGrothendieckUB.RealRhoCert33_H3
public import ComplexGrothendieckUB.RealRhoCert33_H4
public import ComplexGrothendieckUB.RealRhoCert33_H5
public import ComplexGrothendieckUB.RealRhoCert33_HFinal
import ComplexGrothendieckUB.RealRhoCert38

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover33_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq33 realRhoR33)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB33).1 0 piHiQ realRhoCover33 = true := by
  rw [realRhoCosTermsDy33_eq, realRhoB33Lo_eq]
  unfold realRhoCover33
  refine checkDyCosCover_append _ _ _ (mkRat 3927 4000) _ _ _ ?_ realRhoCover33_c1_ok
  exact realRhoCover33_c0_ok

private theorem realRhoP33Dy_eq : dySparseOfQ realRhoPq33 = realRhoP33Dy := by decide +kernel

private theorem realRhoAlphaRev33_eq :
    (dyAlphaSeq realRhoK33).reverse = realRhoA33K :: (realRhoAlpha33_0 ++ (realRhoAlpha33_1 ++ (realRhoAlpha33_2 ++ (realRhoAlpha33_3 ++ (realRhoAlpha33_4 ++ (realRhoAlpha33_5)))))) := by
  decide +kernel

theorem realRhoTable33_ok :
    (dyRealRhoCoeffs realRhoK33 realRhoPq33).map (dyMul dyPi) = realRhoTable33 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP33Dy_eq, realRhoAlphaRev33_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH33_0_ok]
  have hlen0 : 1 + realRhoAlpha33_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH33_1_ok]
  have hlen1 : 126 + realRhoAlpha33_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH33_2_ok]
  have hlen2 : 178 + realRhoAlpha33_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH33_3_ok]
  have hlen3 : 218 + realRhoAlpha33_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH33_4_ok]
  have hlen4 : 252 + realRhoAlpha33_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH33_5_ok]
  exact realRhoTable33_final_ok

theorem realRhoTable33_len : realRhoK33 < realRhoTable33.length := by decide +kernel

end ComplexGrothendieckUB
