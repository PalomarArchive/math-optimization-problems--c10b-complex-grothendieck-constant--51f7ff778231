module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert11CovData
public import ComplexGrothendieckUB.RealRhoCert11_C0
public import ComplexGrothendieckUB.RealRhoCert11IntData
public import ComplexGrothendieckUB.RealRhoCert11_H0
public import ComplexGrothendieckUB.RealRhoCert11_H1
public import ComplexGrothendieckUB.RealRhoCert11_H2
public import ComplexGrothendieckUB.RealRhoCert11_HFinal
import ComplexGrothendieckUB.RealRhoCert10

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover11_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq11 realRhoR11)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB11).1 0 piHiQ realRhoCover11 = true := by
  rw [realRhoCosTermsDy11_eq, realRhoB11Lo_eq]
  unfold realRhoCover11
  exact realRhoCover11_c0_ok

private theorem realRhoP11Dy_eq : dySparseOfQ realRhoPq11 = realRhoP11Dy := by decide +kernel

private theorem realRhoAlphaRev11_eq :
    (dyAlphaSeq realRhoK11).reverse = realRhoA11K :: (realRhoAlpha11_0 ++ (realRhoAlpha11_1 ++ (realRhoAlpha11_2))) := by
  decide +kernel

theorem realRhoTable11_ok :
    (dyRealRhoCoeffs realRhoK11 realRhoPq11).map (dyMul dyPi) = realRhoTable11 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP11Dy_eq, realRhoAlphaRev11_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH11_0_ok]
  have hlen0 : 1 + realRhoAlpha11_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH11_1_ok]
  have hlen1 : 126 + realRhoAlpha11_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH11_2_ok]
  exact realRhoTable11_final_ok

theorem realRhoTable11_len : realRhoK11 < realRhoTable11.length := by decide +kernel

end ComplexGrothendieckUB
