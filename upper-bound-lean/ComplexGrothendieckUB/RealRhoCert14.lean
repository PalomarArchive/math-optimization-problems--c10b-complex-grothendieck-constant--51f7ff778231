module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert14CovData
public import ComplexGrothendieckUB.RealRhoCert14_C0
public import ComplexGrothendieckUB.RealRhoCert14IntData
public import ComplexGrothendieckUB.RealRhoCert14_H0
public import ComplexGrothendieckUB.RealRhoCert14_H1
public import ComplexGrothendieckUB.RealRhoCert14_H2
public import ComplexGrothendieckUB.RealRhoCert14_H3
public import ComplexGrothendieckUB.RealRhoCert14_HFinal
import ComplexGrothendieckUB.RealRhoCert13

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover14_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq14 realRhoR14)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB14).1 0 piHiQ realRhoCover14 = true := by
  rw [realRhoCosTermsDy14_eq, realRhoB14Lo_eq]
  unfold realRhoCover14
  exact realRhoCover14_c0_ok

private theorem realRhoP14Dy_eq : dySparseOfQ realRhoPq14 = realRhoP14Dy := by decide +kernel

private theorem realRhoAlphaRev14_eq :
    (dyAlphaSeq realRhoK14).reverse = realRhoA14K :: (realRhoAlpha14_0 ++ (realRhoAlpha14_1 ++ (realRhoAlpha14_2 ++ (realRhoAlpha14_3)))) := by
  decide +kernel

theorem realRhoTable14_ok :
    (dyRealRhoCoeffs realRhoK14 realRhoPq14).map (dyMul dyPi) = realRhoTable14 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP14Dy_eq, realRhoAlphaRev14_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH14_0_ok]
  have hlen0 : 1 + realRhoAlpha14_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH14_1_ok]
  have hlen1 : 126 + realRhoAlpha14_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH14_2_ok]
  have hlen2 : 178 + realRhoAlpha14_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [realRhoH14_3_ok]
  exact realRhoTable14_final_ok

theorem realRhoTable14_len : realRhoK14 < realRhoTable14.length := by decide +kernel

end ComplexGrothendieckUB
