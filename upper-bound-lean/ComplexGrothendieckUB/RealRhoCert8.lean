module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert8CovData
public import ComplexGrothendieckUB.RealRhoCert8_C0
public import ComplexGrothendieckUB.RealRhoCert8IntData
public import ComplexGrothendieckUB.RealRhoCert8_H0
public import ComplexGrothendieckUB.RealRhoCert8_H1
public import ComplexGrothendieckUB.RealRhoCert8_H2
public import ComplexGrothendieckUB.RealRhoCert8_H3
public import ComplexGrothendieckUB.RealRhoCert8_H4
public import ComplexGrothendieckUB.RealRhoCert8_HFinal
import ComplexGrothendieckUB.RealRhoCert42

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover8_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq8 realRhoR8)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB8).1 0 piHiQ realRhoCover8 = true := by
  rw [realRhoCosTermsDy8_eq, realRhoB8Lo_eq]
  unfold realRhoCover8
  exact realRhoCover8_c0_ok

private theorem realRhoP8Dy_eq : dySparseOfQ realRhoPq8 = realRhoP8Dy := by decide +kernel

private theorem realRhoAlphaRev8_eq :
    (dyAlphaSeq realRhoK8).reverse = realRhoA8K :: (realRhoAlpha8_0 ++ (realRhoAlpha8_1 ++ (realRhoAlpha8_2 ++ (realRhoAlpha8_3 ++ (realRhoAlpha8_4))))) := by
  decide +kernel

theorem realRhoTable8_ok :
    (dyRealRhoCoeffs realRhoK8 realRhoPq8).map (dyMul dyPi) = realRhoTable8 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP8Dy_eq, realRhoAlphaRev8_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH8_0_ok]
  have hlen0 : 1 + realRhoAlpha8_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH8_1_ok]
  have hlen1 : 126 + realRhoAlpha8_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH8_2_ok]
  have hlen2 : 178 + realRhoAlpha8_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH8_3_ok]
  have hlen3 : 218 + realRhoAlpha8_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [realRhoH8_4_ok]
  exact realRhoTable8_final_ok

theorem realRhoTable8_len : realRhoK8 < realRhoTable8.length := by decide +kernel

end ComplexGrothendieckUB
