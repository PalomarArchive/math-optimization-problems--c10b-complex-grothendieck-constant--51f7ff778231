module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert37CovData
public import ComplexGrothendieckUB.RealRhoCert37_C0
public import ComplexGrothendieckUB.RealRhoCert37IntData
public import ComplexGrothendieckUB.RealRhoCert37_H0
public import ComplexGrothendieckUB.RealRhoCert37_H1
public import ComplexGrothendieckUB.RealRhoCert37_HFinal
import ComplexGrothendieckUB.RealRhoCert35

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover37_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq37 realRhoR37)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB37).1 0 piHiQ realRhoCover37 = true := by
  rw [realRhoCosTermsDy37_eq, realRhoB37Lo_eq]
  unfold realRhoCover37
  exact realRhoCover37_c0_ok

private theorem realRhoP37Dy_eq : dySparseOfQ realRhoPq37 = realRhoP37Dy := by decide +kernel

private theorem realRhoAlphaRev37_eq :
    (dyAlphaSeq realRhoK37).reverse = realRhoA37K :: (realRhoAlpha37_0 ++ (realRhoAlpha37_1)) := by
  decide +kernel

theorem realRhoTable37_ok :
    (dyRealRhoCoeffs realRhoK37 realRhoPq37).map (dyMul dyPi) = realRhoTable37 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP37Dy_eq, realRhoAlphaRev37_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH37_0_ok]
  have hlen0 : 1 + realRhoAlpha37_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH37_1_ok]
  exact realRhoTable37_final_ok

theorem realRhoTable37_len : realRhoK37 < realRhoTable37.length := by decide +kernel

end ComplexGrothendieckUB
