module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert19CovData
public import ComplexGrothendieckUB.RealRhoCert19_C0
public import ComplexGrothendieckUB.RealRhoCert19IntData
public import ComplexGrothendieckUB.RealRhoCert19_H0
public import ComplexGrothendieckUB.RealRhoCert19_H1
public import ComplexGrothendieckUB.RealRhoCert19_HFinal
import ComplexGrothendieckUB.RealRhoCert18

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover19_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq19 realRhoR19)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB19).1 0 piHiQ realRhoCover19 = true := by
  rw [realRhoCosTermsDy19_eq, realRhoB19Lo_eq]
  unfold realRhoCover19
  exact realRhoCover19_c0_ok

private theorem realRhoP19Dy_eq : dySparseOfQ realRhoPq19 = realRhoP19Dy := by decide +kernel

private theorem realRhoAlphaRev19_eq :
    (dyAlphaSeq realRhoK19).reverse = realRhoA19K :: (realRhoAlpha19_0 ++ (realRhoAlpha19_1)) := by
  decide +kernel

theorem realRhoTable19_ok :
    (dyRealRhoCoeffs realRhoK19 realRhoPq19).map (dyMul dyPi) = realRhoTable19 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP19Dy_eq, realRhoAlphaRev19_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH19_0_ok]
  have hlen0 : 1 + realRhoAlpha19_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH19_1_ok]
  exact realRhoTable19_final_ok

theorem realRhoTable19_len : realRhoK19 < realRhoTable19.length := by decide +kernel

end ComplexGrothendieckUB
