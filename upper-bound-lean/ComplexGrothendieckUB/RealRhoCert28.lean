module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert28CovData
public import ComplexGrothendieckUB.RealRhoCert28_C0
public import ComplexGrothendieckUB.RealRhoCert28IntData
public import ComplexGrothendieckUB.RealRhoCert28_H0
public import ComplexGrothendieckUB.RealRhoCert28_H1
public import ComplexGrothendieckUB.RealRhoCert28_HFinal
import ComplexGrothendieckUB.RealRhoCert26

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover28_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq28 realRhoR28)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB28).1 0 piHiQ realRhoCover28 = true := by
  rw [realRhoCosTermsDy28_eq, realRhoB28Lo_eq]
  unfold realRhoCover28
  exact realRhoCover28_c0_ok

private theorem realRhoP28Dy_eq : dySparseOfQ realRhoPq28 = realRhoP28Dy := by decide +kernel

private theorem realRhoAlphaRev28_eq :
    (dyAlphaSeq realRhoK28).reverse = realRhoA28K :: (realRhoAlpha28_0 ++ (realRhoAlpha28_1)) := by
  decide +kernel

theorem realRhoTable28_ok :
    (dyRealRhoCoeffs realRhoK28 realRhoPq28).map (dyMul dyPi) = realRhoTable28 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP28Dy_eq, realRhoAlphaRev28_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH28_0_ok]
  have hlen0 : 1 + realRhoAlpha28_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH28_1_ok]
  exact realRhoTable28_final_ok

theorem realRhoTable28_len : realRhoK28 < realRhoTable28.length := by decide +kernel

end ComplexGrothendieckUB
