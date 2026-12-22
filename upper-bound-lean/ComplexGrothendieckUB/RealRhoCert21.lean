module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert21CovData
public import ComplexGrothendieckUB.RealRhoCert21_C0
public import ComplexGrothendieckUB.RealRhoCert21IntData
public import ComplexGrothendieckUB.RealRhoCert21_H0
public import ComplexGrothendieckUB.RealRhoCert21_H1
public import ComplexGrothendieckUB.RealRhoCert21_HFinal
import ComplexGrothendieckUB.RealRhoCert20

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover21_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq21 realRhoR21)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB21).1 0 piHiQ realRhoCover21 = true := by
  rw [realRhoCosTermsDy21_eq, realRhoB21Lo_eq]
  unfold realRhoCover21
  exact realRhoCover21_c0_ok

private theorem realRhoP21Dy_eq : dySparseOfQ realRhoPq21 = realRhoP21Dy := by decide +kernel

private theorem realRhoAlphaRev21_eq :
    (dyAlphaSeq realRhoK21).reverse = realRhoA21K :: (realRhoAlpha21_0 ++ (realRhoAlpha21_1)) := by
  decide +kernel

theorem realRhoTable21_ok :
    (dyRealRhoCoeffs realRhoK21 realRhoPq21).map (dyMul dyPi) = realRhoTable21 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP21Dy_eq, realRhoAlphaRev21_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH21_0_ok]
  have hlen0 : 1 + realRhoAlpha21_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH21_1_ok]
  exact realRhoTable21_final_ok

theorem realRhoTable21_len : realRhoK21 < realRhoTable21.length := by decide +kernel

end ComplexGrothendieckUB
