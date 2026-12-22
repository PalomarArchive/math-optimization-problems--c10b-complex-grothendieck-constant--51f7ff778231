module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert38CovData
public import ComplexGrothendieckUB.RealRhoCert38_C0
public import ComplexGrothendieckUB.RealRhoCert38_C1
public import ComplexGrothendieckUB.RealRhoCert38IntData
public import ComplexGrothendieckUB.RealRhoCert38_H0
public import ComplexGrothendieckUB.RealRhoCert38_H1
public import ComplexGrothendieckUB.RealRhoCert38_H2
public import ComplexGrothendieckUB.RealRhoCert38_H3
public import ComplexGrothendieckUB.RealRhoCert38_H4
public import ComplexGrothendieckUB.RealRhoCert38_H5
public import ComplexGrothendieckUB.RealRhoCert38_HFinal
import ComplexGrothendieckUB.RealRhoCert5

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover38_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq38 realRhoR38)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB38).1 0 piHiQ realRhoCover38 = true := by
  rw [realRhoCosTermsDy38_eq, realRhoB38Lo_eq]
  unfold realRhoCover38
  refine checkDyCosCover_append _ _ _ (mkRat 113883 160000) _ _ _ ?_ realRhoCover38_c1_ok
  exact realRhoCover38_c0_ok

private theorem realRhoP38Dy_eq : dySparseOfQ realRhoPq38 = realRhoP38Dy := by decide +kernel

private theorem realRhoAlphaRev38_eq :
    (dyAlphaSeq realRhoK38).reverse = realRhoA38K :: (realRhoAlpha38_0 ++ (realRhoAlpha38_1 ++ (realRhoAlpha38_2 ++ (realRhoAlpha38_3 ++ (realRhoAlpha38_4 ++ (realRhoAlpha38_5)))))) := by
  decide +kernel

theorem realRhoTable38_ok :
    (dyRealRhoCoeffs realRhoK38 realRhoPq38).map (dyMul dyPi) = realRhoTable38 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP38Dy_eq, realRhoAlphaRev38_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH38_0_ok]
  have hlen0 : 1 + realRhoAlpha38_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH38_1_ok]
  have hlen1 : 126 + realRhoAlpha38_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH38_2_ok]
  have hlen2 : 178 + realRhoAlpha38_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH38_3_ok]
  have hlen3 : 218 + realRhoAlpha38_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH38_4_ok]
  have hlen4 : 252 + realRhoAlpha38_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH38_5_ok]
  exact realRhoTable38_final_ok

theorem realRhoTable38_len : realRhoK38 < realRhoTable38.length := by decide +kernel

end ComplexGrothendieckUB
