module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert18CovData
public import ComplexGrothendieckUB.RealRhoCert18_C0
public import ComplexGrothendieckUB.RealRhoCert18IntData
public import ComplexGrothendieckUB.RealRhoCert18_H0
public import ComplexGrothendieckUB.RealRhoCert18_H1
public import ComplexGrothendieckUB.RealRhoCert18_HFinal
import ComplexGrothendieckUB.RealRhoCert25

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover18_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq18 realRhoR18)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB18).1 0 piHiQ realRhoCover18 = true := by
  rw [realRhoCosTermsDy18_eq, realRhoB18Lo_eq]
  unfold realRhoCover18
  exact realRhoCover18_c0_ok

private theorem realRhoP18Dy_eq : dySparseOfQ realRhoPq18 = realRhoP18Dy := by decide +kernel

private theorem realRhoAlphaRev18_eq :
    (dyAlphaSeq realRhoK18).reverse = realRhoA18K :: (realRhoAlpha18_0 ++ (realRhoAlpha18_1)) := by
  decide +kernel

theorem realRhoTable18_ok :
    (dyRealRhoCoeffs realRhoK18 realRhoPq18).map (dyMul dyPi) = realRhoTable18 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP18Dy_eq, realRhoAlphaRev18_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH18_0_ok]
  have hlen0 : 1 + realRhoAlpha18_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH18_1_ok]
  exact realRhoTable18_final_ok

theorem realRhoTable18_len : realRhoK18 < realRhoTable18.length := by decide +kernel

end ComplexGrothendieckUB
