module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert7CovData
public import ComplexGrothendieckUB.RealRhoCert7_C0
public import ComplexGrothendieckUB.RealRhoCert7_C1
public import ComplexGrothendieckUB.RealRhoCert7IntData
public import ComplexGrothendieckUB.RealRhoCert7_H0
public import ComplexGrothendieckUB.RealRhoCert7_H1
public import ComplexGrothendieckUB.RealRhoCert7_H2
public import ComplexGrothendieckUB.RealRhoCert7_H3
public import ComplexGrothendieckUB.RealRhoCert7_H4
public import ComplexGrothendieckUB.RealRhoCert7_H5
public import ComplexGrothendieckUB.RealRhoCert7_H6
public import ComplexGrothendieckUB.RealRhoCert7_H7
public import ComplexGrothendieckUB.RealRhoCert7_H8
public import ComplexGrothendieckUB.RealRhoCert7_H9
public import ComplexGrothendieckUB.RealRhoCert7_H10
public import ComplexGrothendieckUB.RealRhoCert7_H11
public import ComplexGrothendieckUB.RealRhoCert7_H12
public import ComplexGrothendieckUB.RealRhoCert7_H13
public import ComplexGrothendieckUB.RealRhoCert7_HFinal
import ComplexGrothendieckUB.RealRhoCert1

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover7_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq7 realRhoR7)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB7).1 0 piHiQ realRhoCover7 = true := by
  rw [realRhoCosTermsDy7_eq, realRhoB7Lo_eq]
  unfold realRhoCover7
  refine checkDyCosCover_append _ _ _ (mkRat 616539 320000) _ _ _ ?_ realRhoCover7_c1_ok
  exact realRhoCover7_c0_ok

private theorem realRhoP7Dy_eq : dySparseOfQ realRhoPq7 = realRhoP7Dy := by decide +kernel

private theorem realRhoAlphaRev7_eq :
    (dyAlphaSeq realRhoK7).reverse = realRhoA7K :: (realRhoAlpha7_0 ++ (realRhoAlpha7_1 ++ (realRhoAlpha7_2 ++ (realRhoAlpha7_3 ++ (realRhoAlpha7_4 ++ (realRhoAlpha7_5 ++ (realRhoAlpha7_6 ++ (realRhoAlpha7_7 ++ (realRhoAlpha7_8 ++ (realRhoAlpha7_9 ++ (realRhoAlpha7_10 ++ (realRhoAlpha7_11 ++ (realRhoAlpha7_12 ++ (realRhoAlpha7_13)))))))))))))) := by
  decide +kernel

theorem realRhoTable7_ok :
    (dyRealRhoCoeffs realRhoK7 realRhoPq7).map (dyMul dyPi) = realRhoTable7 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP7Dy_eq, realRhoAlphaRev7_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH7_0_ok]
  have hlen0 : 1 + realRhoAlpha7_0.length = 98 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH7_1_ok]
  have hlen1 : 98 + realRhoAlpha7_1.length = 138 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH7_2_ok]
  have hlen2 : 138 + realRhoAlpha7_2.length = 169 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH7_3_ok]
  have hlen3 : 169 + realRhoAlpha7_3.length = 195 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH7_4_ok]
  have hlen4 : 195 + realRhoAlpha7_4.length = 218 := by decide +kernel
  rw [hlen4]
  rw [dyRealRhoHornerAux_append, realRhoH7_5_ok]
  have hlen5 : 218 + realRhoAlpha7_5.length = 239 := by decide +kernel
  rw [hlen5]
  rw [dyRealRhoHornerAux_append, realRhoH7_6_ok]
  have hlen6 : 239 + realRhoAlpha7_6.length = 258 := by decide +kernel
  rw [hlen6]
  rw [dyRealRhoHornerAux_append, realRhoH7_7_ok]
  have hlen7 : 258 + realRhoAlpha7_7.length = 276 := by decide +kernel
  rw [hlen7]
  rw [dyRealRhoHornerAux_append, realRhoH7_8_ok]
  have hlen8 : 276 + realRhoAlpha7_8.length = 292 := by decide +kernel
  rw [hlen8]
  rw [dyRealRhoHornerAux_append, realRhoH7_9_ok]
  have hlen9 : 292 + realRhoAlpha7_9.length = 308 := by decide +kernel
  rw [hlen9]
  rw [dyRealRhoHornerAux_append, realRhoH7_10_ok]
  have hlen10 : 308 + realRhoAlpha7_10.length = 323 := by decide +kernel
  rw [hlen10]
  rw [dyRealRhoHornerAux_append, realRhoH7_11_ok]
  have hlen11 : 323 + realRhoAlpha7_11.length = 337 := by decide +kernel
  rw [hlen11]
  rw [dyRealRhoHornerAux_append, realRhoH7_12_ok]
  have hlen12 : 337 + realRhoAlpha7_12.length = 350 := by decide +kernel
  rw [hlen12]
  rw [realRhoH7_13_ok]
  exact realRhoTable7_final_ok

theorem realRhoTable7_len : realRhoK7 < realRhoTable7.length := by decide +kernel

end ComplexGrothendieckUB
