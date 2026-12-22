module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert12CovData
public import ComplexGrothendieckUB.RealRhoCert12_C0
public import ComplexGrothendieckUB.RealRhoCert12_C1
public import ComplexGrothendieckUB.RealRhoCert12IntData
public import ComplexGrothendieckUB.RealRhoCert12_H0
public import ComplexGrothendieckUB.RealRhoCert12_H1
public import ComplexGrothendieckUB.RealRhoCert12_H2
public import ComplexGrothendieckUB.RealRhoCert12_H3
public import ComplexGrothendieckUB.RealRhoCert12_H4
public import ComplexGrothendieckUB.RealRhoCert12_H5
public import ComplexGrothendieckUB.RealRhoCert12_H6
public import ComplexGrothendieckUB.RealRhoCert12_H7
public import ComplexGrothendieckUB.RealRhoCert12_H8
public import ComplexGrothendieckUB.RealRhoCert12_H9
public import ComplexGrothendieckUB.RealRhoCert12_H10
public import ComplexGrothendieckUB.RealRhoCert12_HFinal
import ComplexGrothendieckUB.RealRhoCert3

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover12_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq12 realRhoR12)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB12).1 0 piHiQ realRhoCover12 = true := by
  rw [realRhoCosTermsDy12_eq, realRhoB12Lo_eq]
  unfold realRhoCover12
  refine checkDyCosCover_append _ _ _ (mkRat 11781 10000) _ _ _ ?_ realRhoCover12_c1_ok
  exact realRhoCover12_c0_ok

private theorem realRhoP12Dy_eq : dySparseOfQ realRhoPq12 = realRhoP12Dy := by decide +kernel

private theorem realRhoAlphaRev12_eq :
    (dyAlphaSeq realRhoK12).reverse = realRhoA12K :: (realRhoAlpha12_0 ++ (realRhoAlpha12_1 ++ (realRhoAlpha12_2 ++ (realRhoAlpha12_3 ++ (realRhoAlpha12_4 ++ (realRhoAlpha12_5 ++ (realRhoAlpha12_6 ++ (realRhoAlpha12_7 ++ (realRhoAlpha12_8 ++ (realRhoAlpha12_9 ++ (realRhoAlpha12_10))))))))))) := by
  decide +kernel

theorem realRhoTable12_ok :
    (dyRealRhoCoeffs realRhoK12 realRhoPq12).map (dyMul dyPi) = realRhoTable12 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP12Dy_eq, realRhoAlphaRev12_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH12_0_ok]
  have hlen0 : 1 + realRhoAlpha12_0.length = 57 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH12_1_ok]
  have hlen1 : 57 + realRhoAlpha12_1.length = 80 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH12_2_ok]
  have hlen2 : 80 + realRhoAlpha12_2.length = 98 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH12_3_ok]
  have hlen3 : 98 + realRhoAlpha12_3.length = 113 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH12_4_ok]
  have hlen4 : 113 + realRhoAlpha12_4.length = 126 := by decide +kernel
  rw [hlen4]
  rw [dyRealRhoHornerAux_append, realRhoH12_5_ok]
  have hlen5 : 126 + realRhoAlpha12_5.length = 138 := by decide +kernel
  rw [hlen5]
  rw [dyRealRhoHornerAux_append, realRhoH12_6_ok]
  have hlen6 : 138 + realRhoAlpha12_6.length = 149 := by decide +kernel
  rw [hlen6]
  rw [dyRealRhoHornerAux_append, realRhoH12_7_ok]
  have hlen7 : 149 + realRhoAlpha12_7.length = 159 := by decide +kernel
  rw [hlen7]
  rw [dyRealRhoHornerAux_append, realRhoH12_8_ok]
  have hlen8 : 159 + realRhoAlpha12_8.length = 168 := by decide +kernel
  rw [hlen8]
  rw [dyRealRhoHornerAux_append, realRhoH12_9_ok]
  have hlen9 : 168 + realRhoAlpha12_9.length = 177 := by decide +kernel
  rw [hlen9]
  rw [realRhoH12_10_ok]
  exact realRhoTable12_final_ok

theorem realRhoTable12_len : realRhoK12 < realRhoTable12.length := by decide +kernel

end ComplexGrothendieckUB
