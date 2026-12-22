module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert34CovData
public import ComplexGrothendieckUB.RealRhoCert34_C0
public import ComplexGrothendieckUB.RealRhoCert34_C1
public import ComplexGrothendieckUB.RealRhoCert34IntData
public import ComplexGrothendieckUB.RealRhoCert34_H0
public import ComplexGrothendieckUB.RealRhoCert34_H1
public import ComplexGrothendieckUB.RealRhoCert34_H2
public import ComplexGrothendieckUB.RealRhoCert34_H3
public import ComplexGrothendieckUB.RealRhoCert34_H4
public import ComplexGrothendieckUB.RealRhoCert34_H5
public import ComplexGrothendieckUB.RealRhoCert34_HFinal
import ComplexGrothendieckUB.RealRhoCert41

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover34_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq34 realRhoR34)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB34).1 0 piHiQ realRhoCover34 = true := by
  rw [realRhoCosTermsDy34_eq, realRhoB34Lo_eq]
  unfold realRhoCover34
  refine checkDyCosCover_append _ _ _ (mkRat 74613 80000) _ _ _ ?_ realRhoCover34_c1_ok
  exact realRhoCover34_c0_ok

private theorem realRhoP34Dy_eq : dySparseOfQ realRhoPq34 = realRhoP34Dy := by decide +kernel

private theorem realRhoAlphaRev34_eq :
    (dyAlphaSeq realRhoK34).reverse = realRhoA34K :: (realRhoAlpha34_0 ++ (realRhoAlpha34_1 ++ (realRhoAlpha34_2 ++ (realRhoAlpha34_3 ++ (realRhoAlpha34_4 ++ (realRhoAlpha34_5)))))) := by
  decide +kernel

theorem realRhoTable34_ok :
    (dyRealRhoCoeffs realRhoK34 realRhoPq34).map (dyMul dyPi) = realRhoTable34 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP34Dy_eq, realRhoAlphaRev34_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH34_0_ok]
  have hlen0 : 1 + realRhoAlpha34_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH34_1_ok]
  have hlen1 : 126 + realRhoAlpha34_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH34_2_ok]
  have hlen2 : 178 + realRhoAlpha34_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH34_3_ok]
  have hlen3 : 218 + realRhoAlpha34_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH34_4_ok]
  have hlen4 : 252 + realRhoAlpha34_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH34_5_ok]
  exact realRhoTable34_final_ok

theorem realRhoTable34_len : realRhoK34 < realRhoTable34.length := by decide +kernel

end ComplexGrothendieckUB
