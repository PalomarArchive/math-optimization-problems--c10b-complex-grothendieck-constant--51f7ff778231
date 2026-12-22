module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert31CovData
public import ComplexGrothendieckUB.RealRhoCert31_C0
public import ComplexGrothendieckUB.RealRhoCert31_C1
public import ComplexGrothendieckUB.RealRhoCert31IntData
public import ComplexGrothendieckUB.RealRhoCert31_H0
public import ComplexGrothendieckUB.RealRhoCert31_H1
public import ComplexGrothendieckUB.RealRhoCert31_H2
public import ComplexGrothendieckUB.RealRhoCert31_H3
public import ComplexGrothendieckUB.RealRhoCert31_H4
public import ComplexGrothendieckUB.RealRhoCert31_H5
public import ComplexGrothendieckUB.RealRhoCert31_HFinal
import ComplexGrothendieckUB.RealRhoCert27

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover31_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq31 realRhoR31)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB31).1 0 piHiQ realRhoCover31 = true := by
  rw [realRhoCosTermsDy31_eq, realRhoB31Lo_eq]
  unfold realRhoCover31
  refine checkDyCosCover_append _ _ _ (mkRat 3927 4000) _ _ _ ?_ realRhoCover31_c1_ok
  exact realRhoCover31_c0_ok

private theorem realRhoP31Dy_eq : dySparseOfQ realRhoPq31 = realRhoP31Dy := by decide +kernel

private theorem realRhoAlphaRev31_eq :
    (dyAlphaSeq realRhoK31).reverse = realRhoA31K :: (realRhoAlpha31_0 ++ (realRhoAlpha31_1 ++ (realRhoAlpha31_2 ++ (realRhoAlpha31_3 ++ (realRhoAlpha31_4 ++ (realRhoAlpha31_5)))))) := by
  decide +kernel

theorem realRhoTable31_ok :
    (dyRealRhoCoeffs realRhoK31 realRhoPq31).map (dyMul dyPi) = realRhoTable31 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP31Dy_eq, realRhoAlphaRev31_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH31_0_ok]
  have hlen0 : 1 + realRhoAlpha31_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH31_1_ok]
  have hlen1 : 126 + realRhoAlpha31_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH31_2_ok]
  have hlen2 : 178 + realRhoAlpha31_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH31_3_ok]
  have hlen3 : 218 + realRhoAlpha31_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH31_4_ok]
  have hlen4 : 252 + realRhoAlpha31_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH31_5_ok]
  exact realRhoTable31_final_ok

theorem realRhoTable31_len : realRhoK31 < realRhoTable31.length := by decide +kernel

end ComplexGrothendieckUB
