module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert23CovData
public import ComplexGrothendieckUB.RealRhoCert23_C0
public import ComplexGrothendieckUB.RealRhoCert23IntData
public import ComplexGrothendieckUB.RealRhoCert23_H0
public import ComplexGrothendieckUB.RealRhoCert23_H1
public import ComplexGrothendieckUB.RealRhoCert23_HFinal
import ComplexGrothendieckUB.RealRhoCert22

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover23_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq23 realRhoR23)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB23).1 0 piHiQ realRhoCover23 = true := by
  rw [realRhoCosTermsDy23_eq, realRhoB23Lo_eq]
  unfold realRhoCover23
  exact realRhoCover23_c0_ok

private theorem realRhoP23Dy_eq : dySparseOfQ realRhoPq23 = realRhoP23Dy := by decide +kernel

private theorem realRhoAlphaRev23_eq :
    (dyAlphaSeq realRhoK23).reverse = realRhoA23K :: (realRhoAlpha23_0 ++ (realRhoAlpha23_1)) := by
  decide +kernel

theorem realRhoTable23_ok :
    (dyRealRhoCoeffs realRhoK23 realRhoPq23).map (dyMul dyPi) = realRhoTable23 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP23Dy_eq, realRhoAlphaRev23_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH23_0_ok]
  have hlen0 : 1 + realRhoAlpha23_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH23_1_ok]
  exact realRhoTable23_final_ok

theorem realRhoTable23_len : realRhoK23 < realRhoTable23.length := by decide +kernel

end ComplexGrothendieckUB
