module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert26CovData
public import ComplexGrothendieckUB.RealRhoCert26_C0
public import ComplexGrothendieckUB.RealRhoCert26IntData
public import ComplexGrothendieckUB.RealRhoCert26_H0
public import ComplexGrothendieckUB.RealRhoCert26_H1
public import ComplexGrothendieckUB.RealRhoCert26_HFinal
import ComplexGrothendieckUB.RealRhoCert24

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover26_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq26 realRhoR26)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB26).1 0 piHiQ realRhoCover26 = true := by
  rw [realRhoCosTermsDy26_eq, realRhoB26Lo_eq]
  unfold realRhoCover26
  exact realRhoCover26_c0_ok

private theorem realRhoP26Dy_eq : dySparseOfQ realRhoPq26 = realRhoP26Dy := by decide +kernel

private theorem realRhoAlphaRev26_eq :
    (dyAlphaSeq realRhoK26).reverse = realRhoA26K :: (realRhoAlpha26_0 ++ (realRhoAlpha26_1)) := by
  decide +kernel

theorem realRhoTable26_ok :
    (dyRealRhoCoeffs realRhoK26 realRhoPq26).map (dyMul dyPi) = realRhoTable26 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP26Dy_eq, realRhoAlphaRev26_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH26_0_ok]
  have hlen0 : 1 + realRhoAlpha26_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH26_1_ok]
  exact realRhoTable26_final_ok

theorem realRhoTable26_len : realRhoK26 < realRhoTable26.length := by decide +kernel

end ComplexGrothendieckUB
