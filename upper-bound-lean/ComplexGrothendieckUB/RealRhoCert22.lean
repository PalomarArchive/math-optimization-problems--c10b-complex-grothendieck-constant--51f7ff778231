module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert22CovData
public import ComplexGrothendieckUB.RealRhoCert22_C0
public import ComplexGrothendieckUB.RealRhoCert22IntData
public import ComplexGrothendieckUB.RealRhoCert22_H0
public import ComplexGrothendieckUB.RealRhoCert22_H1
public import ComplexGrothendieckUB.RealRhoCert22_HFinal
import ComplexGrothendieckUB.RealRhoCert21

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover22_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq22 realRhoR22)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB22).1 0 piHiQ realRhoCover22 = true := by
  rw [realRhoCosTermsDy22_eq, realRhoB22Lo_eq]
  unfold realRhoCover22
  exact realRhoCover22_c0_ok

private theorem realRhoP22Dy_eq : dySparseOfQ realRhoPq22 = realRhoP22Dy := by decide +kernel

private theorem realRhoAlphaRev22_eq :
    (dyAlphaSeq realRhoK22).reverse = realRhoA22K :: (realRhoAlpha22_0 ++ (realRhoAlpha22_1)) := by
  decide +kernel

theorem realRhoTable22_ok :
    (dyRealRhoCoeffs realRhoK22 realRhoPq22).map (dyMul dyPi) = realRhoTable22 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP22Dy_eq, realRhoAlphaRev22_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH22_0_ok]
  have hlen0 : 1 + realRhoAlpha22_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [realRhoH22_1_ok]
  exact realRhoTable22_final_ok

theorem realRhoTable22_len : realRhoK22 < realRhoTable22.length := by decide +kernel

end ComplexGrothendieckUB
