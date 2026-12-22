module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert13CovData
public import ComplexGrothendieckUB.RealRhoCert13_C0
public import ComplexGrothendieckUB.RealRhoCert13IntData
public import ComplexGrothendieckUB.RealRhoCert13_H0
public import ComplexGrothendieckUB.RealRhoCert13_H1
public import ComplexGrothendieckUB.RealRhoCert13_H2
public import ComplexGrothendieckUB.RealRhoCert13_H3
public import ComplexGrothendieckUB.RealRhoCert13_HFinal
import ComplexGrothendieckUB.RealRhoCert9

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover13_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq13 realRhoR13)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB13).1 0 piHiQ realRhoCover13 = true := by
  rw [realRhoCosTermsDy13_eq, realRhoB13Lo_eq]
  unfold realRhoCover13
  exact realRhoCover13_c0_ok

private theorem realRhoP13Dy_eq : dySparseOfQ realRhoPq13 = realRhoP13Dy := by decide +kernel

private theorem realRhoAlphaRev13_eq :
    (dyAlphaSeq realRhoK13).reverse = realRhoA13K :: (realRhoAlpha13_0 ++ (realRhoAlpha13_1 ++ (realRhoAlpha13_2 ++ (realRhoAlpha13_3)))) := by
  decide +kernel

theorem realRhoTable13_ok :
    (dyRealRhoCoeffs realRhoK13 realRhoPq13).map (dyMul dyPi) = realRhoTable13 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP13Dy_eq, realRhoAlphaRev13_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH13_0_ok]
  have hlen0 : 1 + realRhoAlpha13_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH13_1_ok]
  have hlen1 : 126 + realRhoAlpha13_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH13_2_ok]
  have hlen2 : 178 + realRhoAlpha13_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [realRhoH13_3_ok]
  exact realRhoTable13_final_ok

theorem realRhoTable13_len : realRhoK13 < realRhoTable13.length := by decide +kernel

end ComplexGrothendieckUB
