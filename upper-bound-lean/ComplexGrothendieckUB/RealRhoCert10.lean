module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert10CovData
public import ComplexGrothendieckUB.RealRhoCert10_C0
public import ComplexGrothendieckUB.RealRhoCert10IntData
public import ComplexGrothendieckUB.RealRhoCert10_H0
public import ComplexGrothendieckUB.RealRhoCert10_H1
public import ComplexGrothendieckUB.RealRhoCert10_H2
public import ComplexGrothendieckUB.RealRhoCert10_HFinal
import ComplexGrothendieckUB.RealRhoCert32

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover10_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq10 realRhoR10)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB10).1 0 piHiQ realRhoCover10 = true := by
  rw [realRhoCosTermsDy10_eq, realRhoB10Lo_eq]
  unfold realRhoCover10
  exact realRhoCover10_c0_ok

private theorem realRhoP10Dy_eq : dySparseOfQ realRhoPq10 = realRhoP10Dy := by decide +kernel

private theorem realRhoAlphaRev10_eq :
    (dyAlphaSeq realRhoK10).reverse = realRhoA10K :: (realRhoAlpha10_0 ++ (realRhoAlpha10_1 ++ (realRhoAlpha10_2))) := by
  decide +kernel

theorem realRhoTable10_ok :
    (dyRealRhoCoeffs realRhoK10 realRhoPq10).map (dyMul dyPi) = realRhoTable10 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP10Dy_eq, realRhoAlphaRev10_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH10_0_ok]
  have hlen0 : 1 + realRhoAlpha10_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH10_1_ok]
  have hlen1 : 126 + realRhoAlpha10_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH10_2_ok]
  exact realRhoTable10_final_ok

theorem realRhoTable10_len : realRhoK10 < realRhoTable10.length := by decide +kernel

end ComplexGrothendieckUB
