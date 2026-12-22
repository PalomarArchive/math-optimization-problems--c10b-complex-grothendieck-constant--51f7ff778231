module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert32CovData
public import ComplexGrothendieckUB.RealRhoCert32_C0
public import ComplexGrothendieckUB.RealRhoCert32_C1
public import ComplexGrothendieckUB.RealRhoCert32IntData
public import ComplexGrothendieckUB.RealRhoCert32_H0
public import ComplexGrothendieckUB.RealRhoCert32_H1
public import ComplexGrothendieckUB.RealRhoCert32_H2
public import ComplexGrothendieckUB.RealRhoCert32_HFinal
import ComplexGrothendieckUB.RealRhoCert17

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover32_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq32 realRhoR32)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB32).1 0 piHiQ realRhoCover32 = true := by
  rw [realRhoCosTermsDy32_eq, realRhoB32Lo_eq]
  unfold realRhoCover32
  refine checkDyCosCover_append _ _ _ (mkRat 11781 10000) _ _ _ ?_ realRhoCover32_c1_ok
  exact realRhoCover32_c0_ok

private theorem realRhoP32Dy_eq : dySparseOfQ realRhoPq32 = realRhoP32Dy := by decide +kernel

private theorem realRhoAlphaRev32_eq :
    (dyAlphaSeq realRhoK32).reverse = realRhoA32K :: (realRhoAlpha32_0 ++ (realRhoAlpha32_1 ++ (realRhoAlpha32_2))) := by
  decide +kernel

theorem realRhoTable32_ok :
    (dyRealRhoCoeffs realRhoK32 realRhoPq32).map (dyMul dyPi) = realRhoTable32 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP32Dy_eq, realRhoAlphaRev32_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH32_0_ok]
  have hlen0 : 1 + realRhoAlpha32_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH32_1_ok]
  have hlen1 : 126 + realRhoAlpha32_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH32_2_ok]
  exact realRhoTable32_final_ok

theorem realRhoTable32_len : realRhoK32 < realRhoTable32.length := by decide +kernel

end ComplexGrothendieckUB
