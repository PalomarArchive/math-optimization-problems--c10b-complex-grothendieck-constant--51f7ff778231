module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert27CovData
public import ComplexGrothendieckUB.RealRhoCert27_C0
public import ComplexGrothendieckUB.RealRhoCert27_C1
public import ComplexGrothendieckUB.RealRhoCert27IntData
public import ComplexGrothendieckUB.RealRhoCert27_H0
public import ComplexGrothendieckUB.RealRhoCert27_H1
public import ComplexGrothendieckUB.RealRhoCert27_H2
public import ComplexGrothendieckUB.RealRhoCert27_H3
public import ComplexGrothendieckUB.RealRhoCert27_H4
public import ComplexGrothendieckUB.RealRhoCert27_H5
public import ComplexGrothendieckUB.RealRhoCert27_HFinal
import ComplexGrothendieckUB.RealRhoCert34

@[expose] public section

namespace ComplexGrothendieckUB

theorem realRhoCover27_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq27 realRhoR27)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB27).1 0 piHiQ realRhoCover27 = true := by
  rw [realRhoCosTermsDy27_eq, realRhoB27Lo_eq]
  unfold realRhoCover27
  refine checkDyCosCover_append _ _ _ (mkRat 200277 320000) _ _ _ ?_ realRhoCover27_c1_ok
  exact realRhoCover27_c0_ok

private theorem realRhoP27Dy_eq : dySparseOfQ realRhoPq27 = realRhoP27Dy := by decide +kernel

private theorem realRhoAlphaRev27_eq :
    (dyAlphaSeq realRhoK27).reverse = realRhoA27K :: (realRhoAlpha27_0 ++ (realRhoAlpha27_1 ++ (realRhoAlpha27_2 ++ (realRhoAlpha27_3 ++ (realRhoAlpha27_4 ++ (realRhoAlpha27_5)))))) := by
  decide +kernel

theorem realRhoTable27_ok :
    (dyRealRhoCoeffs realRhoK27 realRhoPq27).map (dyMul dyPi) = realRhoTable27 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP27Dy_eq, realRhoAlphaRev27_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH27_0_ok]
  have hlen0 : 1 + realRhoAlpha27_0.length = 126 := by decide +kernel
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH27_1_ok]
  have hlen1 : 126 + realRhoAlpha27_1.length = 178 := by decide +kernel
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH27_2_ok]
  have hlen2 : 178 + realRhoAlpha27_2.length = 218 := by decide +kernel
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH27_3_ok]
  have hlen3 : 218 + realRhoAlpha27_3.length = 252 := by decide +kernel
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH27_4_ok]
  have hlen4 : 252 + realRhoAlpha27_4.length = 282 := by decide +kernel
  rw [hlen4]
  rw [realRhoH27_5_ok]
  exact realRhoTable27_final_ok

theorem realRhoTable27_len : realRhoK27 < realRhoTable27.length := by decide +kernel

end ComplexGrothendieckUB
