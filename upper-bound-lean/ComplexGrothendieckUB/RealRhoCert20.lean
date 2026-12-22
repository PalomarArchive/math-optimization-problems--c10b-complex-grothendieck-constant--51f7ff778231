module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert20CovData
public import ComplexGrothendieckUB.RealRhoCert20_C0
public import ComplexGrothendieckUB.RealRhoCert20IntData
public import ComplexGrothendieckUB.RealRhoCert20_H0
public import ComplexGrothendieckUB.RealRhoCert20_H1
public import ComplexGrothendieckUB.RealRhoCert20_HFinal
import ComplexGrothendieckUB.RealRhoCert19

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover20_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq20 realRhoR20)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB20).1 0 piHiQ realRhoCover20 = true := by
  rw [realRhoCosTermsDy20_eq, realRhoB20Lo_eq]
  unfold realRhoCover20
  exact realRhoCover20_c0_ok

private theorem realRhoP20Dy_eq : dySparseOfQ realRhoPq20 = realRhoP20Dy := by decide +kernel

private theorem realRhoAlphaRev20_eq :
    (dyAlphaSeq realRhoK20).reverse = realRhoA20K :: (realRhoAlpha20_0 ++ (realRhoAlpha20_1)) := by
  decide +kernel

theorem realRhoTable20_ok :
    (dyRealRhoCoeffs realRhoK20 realRhoPq20).map (dyMul dyPi) = realRhoTable20 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP20Dy_eq, realRhoAlphaRev20_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH20_0_ok]
  have hlen0 : 1 + realRhoAlpha20_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH20_1_ok]
  exact realRhoTable20_final_ok

theorem realRhoTable20_len : realRhoK20 < realRhoTable20.length := by decide +kernel

end ComplexGrothendieckUB
