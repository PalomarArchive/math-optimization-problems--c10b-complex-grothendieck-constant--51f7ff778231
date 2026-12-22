module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert25CovData
public import ComplexGrothendieckUB.RealRhoCert25_C0
public import ComplexGrothendieckUB.RealRhoCert25_C1
public import ComplexGrothendieckUB.RealRhoCert25IntData
public import ComplexGrothendieckUB.RealRhoCert25_H0
public import ComplexGrothendieckUB.RealRhoCert25_H1
public import ComplexGrothendieckUB.RealRhoCert25_HFinal
import ComplexGrothendieckUB.RealRhoCert4

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover25_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq25 realRhoR25)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB25).1 0 piHiQ realRhoCover25 = true := by
  rw [realRhoCosTermsDy25_eq, realRhoB25Lo_eq]
  unfold realRhoCover25
  refine checkDyCosCover_append _ _ _ (mkRat 43197 40000) _ _ _ ?_ realRhoCover25_c1_ok
  exact realRhoCover25_c0_ok

private theorem realRhoP25Dy_eq : dySparseOfQ realRhoPq25 = realRhoP25Dy := by decide +kernel

private theorem realRhoAlphaRev25_eq :
    (dyAlphaSeq realRhoK25).reverse = realRhoA25K :: (realRhoAlpha25_0 ++ (realRhoAlpha25_1)) := by
  decide +kernel

theorem realRhoTable25_ok :
    (dyRealRhoCoeffs realRhoK25 realRhoPq25).map (dyMul dyPi) = realRhoTable25 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP25Dy_eq, realRhoAlphaRev25_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH25_0_ok]
  have hlen0 : 1 + realRhoAlpha25_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH25_1_ok]
  exact realRhoTable25_final_ok

theorem realRhoTable25_len : realRhoK25 < realRhoTable25.length := by decide +kernel

end ComplexGrothendieckUB
