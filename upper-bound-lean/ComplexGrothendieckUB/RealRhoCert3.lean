module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert3IntData
public import ComplexGrothendieckUB.RealRhoCert3_H0
public import ComplexGrothendieckUB.RealRhoCert3_H1
public import ComplexGrothendieckUB.RealRhoCert3_H2
public import ComplexGrothendieckUB.RealRhoCert3_HFinal
import ComplexGrothendieckUB.CauchyTail

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq3 : List (Nat × ℚ) := [
  (0, mkRat 450956933677 500000000000),
  (1, mkRat (-3711189601) 100000000000),
  (3, mkRat (-5278249813) 200000000000),
  (5, mkRat (-16710314759) 500000000000),
  (7, mkRat (-1162358049) 1000000000000)
]
def realRhoK3 : Nat := 118
def realRhoR3 : ℚ := mkRat 29 25
def realRhoB3 : ℚ := mkRat 96203 100000
def realRhoMP3 : ℚ := mkRat 1616878481266225735129 1525878906250000000000
def realRhoTail3 : ℚ := mkRat 2583 3906250000

def realRhoCosTermsDy3 : List (Nat × (Int × Int)) := [
  (15, (15133847248968157440, 15133847248968157441)),
  (13, (646752419600468914234, 646752419600468914235)),
  (11, (7289369444943053501686, 7289369444943053501687)),
  (9, (8506745803387329084225, 8506745803387329084226)),
  (8, (-8309952749443928320681, -8309952749443928320680)),
  (7, (10855179089955648411887, 10855179089955648411888)),
  (6, (-177564962796716083631396, -177564962796716083631395)),
  (5, (4973849988934605006980, 4973849988934605006981)),
  (4, (-104204533926772919447486, -104204533926772919447485)),
  (3, (2598961858462074062736, 2598961858462074062737)),
  (2, (-108898985597476859980108, -108898985597476859980107)),
  (1, (1140742891776890572248646, 1140742891776890572248647))
]
def realRhoB3Lo : Int := 1163022906243861704942582

private theorem realRhoCosTermsDy3_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq3 realRhoR3)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy3 := by
  decide +kernel

private theorem realRhoB3Lo_eq : (dyOfRat realRhoB3).1 = realRhoB3Lo := by decide +kernel

def realRhoCover3 : List (ℚ × ℚ × List Int) :=
[
  (mkRat 0 1, mkRat 3927 20000, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 27489 80000, [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 27489 80000, mkRat 3927 10000, [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 66759 160000, [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 66759 160000, mkRat 35343 80000, [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 145299 320000, [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 145299 320000, mkRat 74613 160000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 74613 160000, mkRat 302379 640000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 302379 640000, mkRat 153153 320000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 153153 320000, mkRat 310233 640000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 310233 640000, mkRat 3927 8000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 632247 1280000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 632247 1280000, mkRat 318087 640000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 318087 640000, mkRat 640101 1280000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 640101 1280000, mkRat 161007 320000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 161007 320000, mkRat 129591 256000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 129591 256000, mkRat 325941 640000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 325941 640000, mkRat 655809 1280000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 655809 1280000, mkRat 263109 512000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 263109 512000, mkRat 82467 160000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 82467 160000, mkRat 1323399 2560000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 1323399 2560000, mkRat 663663 1280000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 663663 1280000, mkRat 1331253 2560000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 1331253 2560000, mkRat 66759 128000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 66759 128000, mkRat 1339107 2560000, [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]),
  (mkRat 1339107 2560000, mkRat 671517 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 671517 1280000, mkRat 1346961 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1346961 2560000, mkRat 168861 320000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 168861 320000, mkRat 270963 512000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 270963 512000, mkRat 679371 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 679371 1280000, mkRat 1362669 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1362669 2560000, mkRat 341649 640000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 341649 640000, mkRat 1370523 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1370523 2560000, mkRat 27489 51200, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 27489 51200, mkRat 1378377 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1378377 2560000, mkRat 43197 80000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 43197 80000, mkRat 1386231 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1386231 2560000, mkRat 695079 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 695079 1280000, mkRat 278817 512000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 278817 512000, mkRat 349503 640000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 349503 640000, mkRat 1401939 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1401939 2560000, mkRat 702933 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 702933 1280000, mkRat 1409793 2560000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 1409793 2560000, mkRat 35343 64000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 35343 64000, mkRat 710787 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 710787 1280000, mkRat 357357 640000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 357357 640000, mkRat 718641 1280000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 718641 1280000, mkRat 90321 160000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 90321 160000, mkRat 145299 256000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 145299 256000, mkRat 365211 640000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 365211 640000, mkRat 184569 320000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 184569 320000, mkRat 74613 128000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 74613 128000, mkRat 11781 20000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 192423 320000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 192423 320000, mkRat 3927 6400, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 3927 6400, mkRat 51051 80000, [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]),
  (mkRat 51051 80000, mkRat 27489 40000, [2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 3927 5000, [2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 11781 10000, [2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 11781 10000, mkRat 3927 2500, [3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 3927 1250, [6, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 0])
]

private theorem realRhoCover3_lit_ok :
    checkDyCosCover realRhoCosTermsDy3 realRhoB3Lo 0 piHiQ realRhoCover3 = true := by
  decide +kernel

theorem realRhoCover3_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq3 realRhoR3)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB3).1 0 piHiQ realRhoCover3 = true := by
  rw [realRhoCosTermsDy3_eq, realRhoB3Lo_eq]
  exact realRhoCover3_lit_ok

private theorem realRhoP3Dy_eq : dySparseOfQ realRhoPq3 = realRhoP3Dy := by decide +kernel

private theorem realRhoAlphaRev3_eq :
    (dyAlphaSeq realRhoK3).reverse = realRhoA3K :: (realRhoAlpha3_0 ++ (realRhoAlpha3_1 ++ (realRhoAlpha3_2))) := by
  decide +kernel

theorem realRhoTable3_ok :
    (dyRealRhoCoeffs realRhoK3 realRhoPq3).map (dyMul dyPi) = realRhoTable3 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP3Dy_eq, realRhoAlphaRev3_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH3_0_ok]
  have hlen0 : 1 + realRhoAlpha3_0.length = 72 := rfl
  rw [hlen0]
  rw [dyRealRhoHornerAux_append, realRhoH3_1_ok]
  have hlen1 : 72 + realRhoAlpha3_1.length = 102 := rfl
  rw [hlen1]
  rw [realRhoH3_2_ok]
  exact realRhoTable3_final_ok

theorem realRhoTable3_len : realRhoK3 < realRhoTable3.length := by decide +kernel

end ComplexGrothendieckUB
