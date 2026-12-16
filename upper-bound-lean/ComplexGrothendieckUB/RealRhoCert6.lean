module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert6IntData
public import ComplexGrothendieckUB.RealRhoCert6_H0
public import ComplexGrothendieckUB.RealRhoCert6_H1
public import ComplexGrothendieckUB.RealRhoCert6_H2
public import ComplexGrothendieckUB.RealRhoCert6_H3
public import ComplexGrothendieckUB.RealRhoCert6_H4
public import ComplexGrothendieckUB.RealRhoCert6_H5
public import ComplexGrothendieckUB.RealRhoCert6_HFinal
import ComplexGrothendieckUB.RealRhoCert3

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq6 : List (Nat × ℚ) := [
  (0, mkRat 2775256829 3125000000),
  (1, mkRat (-530251517) 500000000000),
  (4, mkRat (-105768048481) 1000000000000),
  (5, mkRat (-63637983) 250000000000),
  (17, mkRat 966557923 200000000000)
]
def realRhoK6 : Nat := 175
def realRhoR6 : ℚ := mkRat 134 125
def realRhoB6 : ℚ := mkRat 195659 200000
def realRhoMP6 : ℚ := mkRat 23204050248428766365156893810925810945963524703 22204460492503130808472633361816406250000000000
def realRhoTail6 : ℚ := mkRat 10056657 25000000000

def realRhoCosTermsDy6 : List (Nat × (Int × Int)) := [
  (35, (321819917798636275487, 321819917798636275488)),
  (23, (-14719192973098505447, -14719192973098505446)),
  (22, (-5705153152968076266055, -5705153152968076266054)),
  (19, (-46434457433855666038, -46434457433855666037)),
  (18, (36273280391880253031735, 36273280391880253031736)),
  (11, (168304251692458873, 168304251692458874)),
  (10, (130469317707305590739, 130469317707305590740)),
  (7, (1061894714667263274, 1061894714667263275)),
  (6, (-417932060358962545840, -417932060358962545839)),
  (9, (25284926987635558743800, 25284926987635558743801)),
  (5, (-321522392727905386604221, -321522392727905386604220)),
  (3, (1674973112234206882, 1674973112234206883)),
  (2, (-2616882923009391802653, -2616882923009391802652)),
  (1, (1022117337693214081126229, 1022117337693214081126230))
]
def realRhoB6Lo : Int := 1182686084699893648469178

private theorem realRhoCosTermsDy6_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq6 realRhoR6)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy6 := by
  decide +kernel

private theorem realRhoB6Lo_eq : (dyOfRat realRhoB6).1 = realRhoB6Lo := by decide +kernel

def realRhoCover6 : List (ℚ × ℚ × List Int) :=
[
  (mkRat 0 1, mkRat 3927 20000, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 3927 10000, [2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 35343 80000, [2, 2, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 74613 160000, [3, 2, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 74613 160000, mkRat 3927 8000, [3, 2, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 82467 160000, [3, 2, 2, 2, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 82467 160000, mkRat 43197 80000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 43197 80000, mkRat 35343 64000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 35343 64000, mkRat 90321 160000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 90321 160000, mkRat 184569 320000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 184569 320000, mkRat 11781 20000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 192423 320000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 192423 320000, mkRat 388773 640000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 388773 640000, mkRat 3927 6400, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 3927 6400, mkRat 396627 640000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 396627 640000, mkRat 200277 320000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 200277 320000, mkRat 161007 256000, [3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 161007 256000, mkRat 404481 640000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 404481 640000, mkRat 812889 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 812889 1280000, mkRat 325941 512000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 325941 512000, mkRat 51051 80000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 51051 80000, mkRat 1637559 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1637559 2560000, mkRat 820743 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 820743 1280000, mkRat 1645413 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1645413 2560000, mkRat 3294753 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3294753 5120000, mkRat 82467 128000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 82467 128000, mkRat 3302607 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3302607 5120000, mkRat 1653267 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1653267 2560000, mkRat 3310461 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3310461 5120000, mkRat 828597 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 828597 1280000, mkRat 663663 1024000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 663663 1024000, mkRat 1661121 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1661121 2560000, mkRat 3326169 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3326169 5120000, mkRat 208131 320000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 208131 320000, mkRat 3334023 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3334023 5120000, mkRat 66759 102400, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 66759 102400, mkRat 3341877 5120000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3341877 5120000, mkRat 836451 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 836451 1280000, mkRat 1676829 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1676829 2560000, mkRat 420189 640000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 420189 640000, mkRat 1684683 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1684683 2560000, mkRat 168861 256000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 168861 256000, mkRat 1692537 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1692537 2560000, mkRat 106029 160000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 106029 160000, mkRat 1700391 2560000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 1700391 2560000, mkRat 852159 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 852159 1280000, mkRat 428043 640000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 428043 640000, mkRat 860013 1280000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 860013 1280000, mkRat 43197 64000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 43197 64000, mkRat 435897 640000, [4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 435897 640000, mkRat 27489 40000, [4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 223839 320000, [4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 223839 320000, mkRat 113883 160000, [4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 113883 160000, mkRat 11781 16000, [4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 11781 16000, mkRat 3927 5000, [4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 11781 10000, [5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 11781 10000, mkRat 3927 2500, [8, 5, 5, 4, 4, 2, 2, 2, 1, 2, 1, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 3927 1250, [13, 9, 8, 7, 7, 4, 4, 3, 2, 3, 2, 1, 1, 0])
]

private theorem realRhoCover6_lit_ok :
    checkDyCosCover realRhoCosTermsDy6 realRhoB6Lo 0 piHiQ realRhoCover6 = true := by
  decide +kernel

theorem realRhoCover6_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq6 realRhoR6)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB6).1 0 piHiQ realRhoCover6 = true := by
  rw [realRhoCosTermsDy6_eq, realRhoB6Lo_eq]
  exact realRhoCover6_lit_ok

private theorem realRhoP6Dy_eq : dySparseOfQ realRhoPq6 = realRhoP6Dy := by decide +kernel

private theorem realRhoAlphaRev6_eq :
    (dyAlphaSeq realRhoK6).reverse = realRhoA6K :: (realRhoAlpha6_0 ++ (realRhoAlpha6_1 ++ (realRhoAlpha6_2 ++ (realRhoAlpha6_3 ++ (realRhoAlpha6_4 ++ (realRhoAlpha6_5)))))) := by
  decide +kernel

theorem realRhoTable6_ok :
    (dyRealRhoCoeffs realRhoK6 realRhoPq6).map (dyMul dyPi) = realRhoTable6 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP6Dy_eq, realRhoAlphaRev6_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH6_0_ok]
  have hlen0 : 1 + realRhoAlpha6_0.length = 72 := rfl
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH6_1_ok]
  have hlen1 : 72 + realRhoAlpha6_1.length = 102 := rfl
  rw [hlen1]
  rw [dyRealRhoHornerAux_append, realRhoH6_2_ok]
  have hlen2 : 102 + realRhoAlpha6_2.length = 125 := rfl
  rw [hlen2]
  rw [dyRealRhoHornerAux_append, realRhoH6_3_ok]
  have hlen3 : 125 + realRhoAlpha6_3.length = 144 := rfl
  rw [hlen3]
  rw [dyRealRhoHornerAux_append, realRhoH6_4_ok]
  have hlen4 : 144 + realRhoAlpha6_4.length = 161 := rfl
  rw [hlen4]
  rw [realRhoH6_5_ok]
  exact realRhoTable6_final_ok

theorem realRhoTable6_len : realRhoK6 < realRhoTable6.length := by decide +kernel

end ComplexGrothendieckUB
