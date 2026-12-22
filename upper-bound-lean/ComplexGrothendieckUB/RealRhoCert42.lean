module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert42CovData
public import ComplexGrothendieckUB.RealRhoCert42_C0
public import ComplexGrothendieckUB.RealRhoCert42_C1
public import ComplexGrothendieckUB.RealRhoCert42IntData
public import ComplexGrothendieckUB.RealRhoCert42_H0
public import ComplexGrothendieckUB.RealRhoCert42_H1
public import ComplexGrothendieckUB.RealRhoCert42_H2
public import ComplexGrothendieckUB.RealRhoCert42_H3
public import ComplexGrothendieckUB.RealRhoCert42_H4
public import ComplexGrothendieckUB.RealRhoCert42_H5
public import ComplexGrothendieckUB.RealRhoCert42_HFinal
import ComplexGrothendieckUB.RealRhoCert33

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover42_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq42 realRhoR42)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB42).1 0 piHiQ realRhoCover42 = true := by
  rw [realRhoCosTermsDy42_eq, realRhoB42Lo_eq]
  unfold realRhoCover42
  refine checkDyCosCover_append _ _ _ (mkRat 3927 5000) _ _ _ ?_ realRhoCover42_c1_ok
  exact realRhoCover42_c0_ok

private theorem realRhoP42Dy_eq : dySparseOfQ realRhoPq42 = realRhoP42Dy := by decide +kernel

private theorem realRhoAlphaRev42_eq :
    (dyAlphaSeq realRhoK42).reverse = realRhoA42K :: (realRhoAlpha42_0 ++ (realRhoAlpha42_1 ++ (realRhoAlpha42_2 ++ (realRhoAlpha42_3 ++ (realRhoAlpha42_4 ++ (realRhoAlpha42_5)))))) := by
  decide +kernel

theorem realRhoTable42_ok :
    (dyRealRhoCoeffs realRhoK42 realRhoPq42).map (dyMul dyPi) = realRhoTable42 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP42Dy_eq, realRhoAlphaRev42_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH42_0_ok]
  have hlen0 : 1 + realRhoAlpha42_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH42_1_ok]
  have hlen1 : 126 + realRhoAlpha42_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH42_2_ok]
  have hlen2 : 178 + realRhoAlpha42_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH42_3_ok]
  have hlen3 : 218 + realRhoAlpha42_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH42_4_ok]
  have hlen4 : 252 + realRhoAlpha42_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH42_5_ok]
  exact realRhoTable42_final_ok

theorem realRhoTable42_len : realRhoK42 < realRhoTable42.length := by decide +kernel

end ComplexGrothendieckUB
