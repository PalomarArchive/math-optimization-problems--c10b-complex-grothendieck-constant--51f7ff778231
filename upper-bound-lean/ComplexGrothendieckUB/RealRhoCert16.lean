module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert16CovData
public import ComplexGrothendieckUB.RealRhoCert16_C0
public import ComplexGrothendieckUB.RealRhoCert16IntData
public import ComplexGrothendieckUB.RealRhoCert16_H0
public import ComplexGrothendieckUB.RealRhoCert16_H1
public import ComplexGrothendieckUB.RealRhoCert16_H2
public import ComplexGrothendieckUB.RealRhoCert16_HFinal
import ComplexGrothendieckUB.RealRhoCert11

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover16_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq16 realRhoR16)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB16).1 0 piHiQ realRhoCover16 = true := by
  rw [realRhoCosTermsDy16_eq, realRhoB16Lo_eq]
  unfold realRhoCover16
  exact realRhoCover16_c0_ok

private theorem realRhoP16Dy_eq : dySparseOfQ realRhoPq16 = realRhoP16Dy := by decide +kernel

private theorem realRhoAlphaRev16_eq :
    (dyAlphaSeq realRhoK16).reverse = realRhoA16K :: (realRhoAlpha16_0 ++ (realRhoAlpha16_1 ++ (realRhoAlpha16_2))) := by
  decide +kernel

theorem realRhoTable16_ok :
    (dyRealRhoCoeffs realRhoK16 realRhoPq16).map (dyMul dyPi) = realRhoTable16 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP16Dy_eq, realRhoAlphaRev16_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH16_0_ok]
  have hlen0 : 1 + realRhoAlpha16_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH16_1_ok]
  have hlen1 : 126 + realRhoAlpha16_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [realRhoH16_2_ok]
  exact realRhoTable16_final_ok

theorem realRhoTable16_len : realRhoK16 < realRhoTable16.length := by decide +kernel

end ComplexGrothendieckUB
