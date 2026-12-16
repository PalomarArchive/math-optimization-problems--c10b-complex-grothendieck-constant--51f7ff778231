module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert5CovData
public import ComplexGrothendieckUB.RealRhoCert5_C0
public import ComplexGrothendieckUB.RealRhoCert5_C1
public import ComplexGrothendieckUB.RealRhoCert5_C2
public import ComplexGrothendieckUB.RealRhoCert5_C3
public import ComplexGrothendieckUB.RealRhoCert5IntData
public import ComplexGrothendieckUB.RealRhoCert5_H0
public import ComplexGrothendieckUB.RealRhoCert5_H1
public import ComplexGrothendieckUB.RealRhoCert5_H2
public import ComplexGrothendieckUB.RealRhoCert5_H3
public import ComplexGrothendieckUB.RealRhoCert5_H4
public import ComplexGrothendieckUB.RealRhoCert5_H5
public import ComplexGrothendieckUB.RealRhoCert5_H6
public import ComplexGrothendieckUB.RealRhoCert5_H7
public import ComplexGrothendieckUB.RealRhoCert5_H8
public import ComplexGrothendieckUB.RealRhoCert5_H9
public import ComplexGrothendieckUB.RealRhoCert5_HFinal
import ComplexGrothendieckUB.GaussianBridge

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover5_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq5 realRhoR5)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB5).1 0 piHiQ realRhoCover5 = true := by
  rw [realRhoCosTermsDy5_eq, realRhoB5Lo_eq]
  unfold realRhoCover5
  refine checkDyCosCover_append _ _ _ (mkRat 5721639 2560000) _ _ _ ?_ realRhoCover5_c3_ok
  refine checkDyCosCover_append _ _ _ (mkRat 1990989 1024000) _ _ _ ?_ realRhoCover5_c2_ok
  refine checkDyCosCover_append _ _ _ (mkRat 74613 40000) _ _ _ ?_ realRhoCover5_c1_ok
  exact realRhoCover5_c0_ok

private theorem realRhoP5Dy_eq : dySparseOfQ realRhoPq5 = realRhoP5Dy := by decide +kernel

private theorem realRhoAlphaRev5_eq :
    (dyAlphaSeq realRhoK5).reverse = realRhoA5K :: (realRhoAlpha5_0 ++ (realRhoAlpha5_1 ++ (realRhoAlpha5_2 ++ (realRhoAlpha5_3 ++ (realRhoAlpha5_4 ++ (realRhoAlpha5_5 ++ (realRhoAlpha5_6 ++ (realRhoAlpha5_7 ++ (realRhoAlpha5_8 ++ (realRhoAlpha5_9)))))))))) := by
  decide +kernel

theorem realRhoTable5_ok :
    (dyRealRhoCoeffs realRhoK5 realRhoPq5).map (dyMul dyPi) = realRhoTable5 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP5Dy_eq, realRhoAlphaRev5_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH5_0_ok]
  have hlen0 : 1 + realRhoAlpha5_0.length = 72 := rfl
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH5_1_ok]
  have hlen1 : 72 + realRhoAlpha5_1.length = 102 := rfl
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH5_2_ok]
  have hlen2 : 102 + realRhoAlpha5_2.length = 125 := rfl
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH5_3_ok]
  have hlen3 : 125 + realRhoAlpha5_3.length = 144 := rfl
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH5_4_ok]
  have hlen4 : 144 + realRhoAlpha5_4.length = 161 := rfl
  rw [hlen4]
  rw [dyRealRhoHornerAux_append, realRhoH5_5_ok]
  have hlen5 : 161 + realRhoAlpha5_5.length = 176 := rfl
  rw [hlen5]
  rw [dyRealRhoHornerAux_append, realRhoH5_6_ok]
  have hlen6 : 176 + realRhoAlpha5_6.length = 190 := rfl
  rw [hlen6]
  rw [dyRealRhoHornerAux_append, realRhoH5_7_ok]
  have hlen7 : 190 + realRhoAlpha5_7.length = 203 := rfl
  rw [hlen7]
  rw [dyRealRhoHornerAux_append, realRhoH5_8_ok]
  have hlen8 : 203 + realRhoAlpha5_8.length = 215 := rfl
  rw [hlen8]
  rw [realRhoH5_9_ok]
  exact realRhoTable5_final_ok

theorem realRhoTable5_len : realRhoK5 < realRhoTable5.length := by decide +kernel

end ComplexGrothendieckUB
