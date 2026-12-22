module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert17CovData
public import ComplexGrothendieckUB.RealRhoCert17_C0
public import ComplexGrothendieckUB.RealRhoCert17IntData
public import ComplexGrothendieckUB.RealRhoCert17_H0
public import ComplexGrothendieckUB.RealRhoCert17_H1
public import ComplexGrothendieckUB.RealRhoCert17_H2
public import ComplexGrothendieckUB.RealRhoCert17_H3
public import ComplexGrothendieckUB.RealRhoCert17_HFinal
import ComplexGrothendieckUB.RealRhoCert14

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover17_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq17 realRhoR17)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB17).1 0 piHiQ realRhoCover17 = true := by
  rw [realRhoCosTermsDy17_eq, realRhoB17Lo_eq]
  unfold realRhoCover17
  exact realRhoCover17_c0_ok

private theorem realRhoP17Dy_eq : dySparseOfQ realRhoPq17 = realRhoP17Dy := by decide +kernel

private theorem realRhoAlphaRev17_eq :
    (dyAlphaSeq realRhoK17).reverse = realRhoA17K :: (realRhoAlpha17_0 ++ (realRhoAlpha17_1 ++ (realRhoAlpha17_2 ++ (realRhoAlpha17_3)))) := by
  decide +kernel

theorem realRhoTable17_ok :
    (dyRealRhoCoeffs realRhoK17 realRhoPq17).map (dyMul dyPi) = realRhoTable17 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP17Dy_eq, realRhoAlphaRev17_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH17_0_ok]
  have hlen0 : 1 + realRhoAlpha17_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH17_1_ok]
  have hlen1 : 126 + realRhoAlpha17_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH17_2_ok]
  have hlen2 : 178 + realRhoAlpha17_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [realRhoH17_3_ok]
  exact realRhoTable17_final_ok

theorem realRhoTable17_len : realRhoK17 < realRhoTable17.length := by decide +kernel

end ComplexGrothendieckUB
