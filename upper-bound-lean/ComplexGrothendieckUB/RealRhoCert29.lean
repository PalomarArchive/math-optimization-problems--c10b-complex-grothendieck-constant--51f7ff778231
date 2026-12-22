module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert29CovData
public import ComplexGrothendieckUB.RealRhoCert29_C0
public import ComplexGrothendieckUB.RealRhoCert29IntData
public import ComplexGrothendieckUB.RealRhoCert29_H0
public import ComplexGrothendieckUB.RealRhoCert29_H1
public import ComplexGrothendieckUB.RealRhoCert29_HFinal
import ComplexGrothendieckUB.RealRhoCert28

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover29_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq29 realRhoR29)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB29).1 0 piHiQ realRhoCover29 = true := by
  rw [realRhoCosTermsDy29_eq, realRhoB29Lo_eq]
  unfold realRhoCover29
  exact realRhoCover29_c0_ok

private theorem realRhoP29Dy_eq : dySparseOfQ realRhoPq29 = realRhoP29Dy := by decide +kernel

private theorem realRhoAlphaRev29_eq :
    (dyAlphaSeq realRhoK29).reverse = realRhoA29K :: (realRhoAlpha29_0 ++ (realRhoAlpha29_1)) := by
  decide +kernel

theorem realRhoTable29_ok :
    (dyRealRhoCoeffs realRhoK29 realRhoPq29).map (dyMul dyPi) = realRhoTable29 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP29Dy_eq, realRhoAlphaRev29_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH29_0_ok]
  have hlen0 : 1 + realRhoAlpha29_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH29_1_ok]
  exact realRhoTable29_final_ok

theorem realRhoTable29_len : realRhoK29 < realRhoTable29.length := by decide +kernel

end ComplexGrothendieckUB
