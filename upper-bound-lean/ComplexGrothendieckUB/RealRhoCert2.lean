module

public import ComplexGrothendieckUB.DyadicCoreRat
public import ComplexGrothendieckUB.RealRhoCert2IntData
public import ComplexGrothendieckUB.RealRhoCert2_H0
public import ComplexGrothendieckUB.RealRhoCert2_H1
public import ComplexGrothendieckUB.RealRhoCert2_HFinal
import ComplexGrothendieckUB.RealRhoCert6

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq2 : List (Nat × ℚ) := [
  (0, mkRat 114064122273 125000000000),
  (1, mkRat (-35570362029) 1000000000000),
  (3, mkRat (-50646289677) 1000000000000),
  (4, mkRat (-1270370107) 1000000000000)
]
def realRhoK2 : Nat := 90
def realRhoR2 : ℚ := mkRat 61 50
def realRhoB2 : ℚ := mkRat 95509 100000
def realRhoMP2 : ℚ := mkRat 6566806740492556837 6250000000000000000
def realRhoTail2 : ℚ := mkRat 298941 1000000000000

def realRhoCosTermsDy2 : List (Nat × (Int × Int)) := [
  (9, (11681501279505826080, 11681501279505826081)),
  (8, (763459835998566979347, 763459835998566979348)),
  (6, (360252649929131737699, 360252649929131737700)),
  (5, (4197122176237365728532, 4197122176237365728533)),
  (7, (12474229708076027033443, 12474229708076027033444)),
  (4, (-247545853465279505170720, -247545853465279505170719)),
  (3, (2777510541574238360565, 2777510541574238360566)),
  (2, (-116809091303662069911129, -116809091303662069911128)),
  (1, (1228110893456222914025263, 1228110893456222914025264))
]
def realRhoB2Lo : Int := 1154632961055736178470121

private theorem realRhoCosTermsDy2_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq2 realRhoR2)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy2 := by
  decide +kernel

private theorem realRhoB2Lo_eq : (dyOfRat realRhoB2).1 = realRhoB2Lo := by decide +kernel

def realRhoCover2 : List (ℚ × ℚ × List Int) :=
[
  (mkRat 0 1, mkRat 3927 20000, [0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 3927 10000, [0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 35343 80000, [1, 1, 0, 0, 0, 0, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 3927 8000, [1, 1, 0, 0, 1, 0, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 82467 160000, [1, 1, 0, 0, 1, 0, 0, 0, 0]),
  (mkRat 82467 160000, mkRat 43197 80000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 43197 80000, mkRat 35343 64000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 35343 64000, mkRat 90321 160000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 90321 160000, mkRat 184569 320000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 184569 320000, mkRat 11781 20000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 380919 640000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 380919 640000, mkRat 192423 320000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 192423 320000, mkRat 388773 640000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 388773 640000, mkRat 3927 6400, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 3927 6400, mkRat 396627 640000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 396627 640000, mkRat 797181 1280000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 797181 1280000, mkRat 200277 320000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 200277 320000, mkRat 161007 256000, [1, 1, 1, 0, 1, 0, 0, 0, 0]),
  (mkRat 161007 256000, mkRat 404481 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 404481 640000, mkRat 812889 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 812889 1280000, mkRat 51051 80000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 51051 80000, mkRat 820743 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 820743 1280000, mkRat 1645413 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1645413 2560000, mkRat 82467 128000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 82467 128000, mkRat 1653267 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1653267 2560000, mkRat 828597 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 828597 1280000, mkRat 1661121 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1661121 2560000, mkRat 208131 320000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 208131 320000, mkRat 66759 102400, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 66759 102400, mkRat 836451 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 836451 1280000, mkRat 1676829 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1676829 2560000, mkRat 420189 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 420189 640000, mkRat 1684683 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1684683 2560000, mkRat 168861 256000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 168861 256000, mkRat 1692537 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1692537 2560000, mkRat 106029 160000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 106029 160000, mkRat 1700391 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1700391 2560000, mkRat 852159 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 852159 1280000, mkRat 341649 512000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 341649 512000, mkRat 428043 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 428043 640000, mkRat 1716099 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1716099 2560000, mkRat 860013 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 860013 1280000, mkRat 1723953 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1723953 2560000, mkRat 43197 64000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 43197 64000, mkRat 1731807 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1731807 2560000, mkRat 867867 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 867867 1280000, mkRat 1739661 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1739661 2560000, mkRat 435897 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 435897 640000, mkRat 349503 512000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 349503 512000, mkRat 875721 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 875721 1280000, mkRat 1755369 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1755369 2560000, mkRat 27489 40000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 1763223 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1763223 2560000, mkRat 35343 51200, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 35343 51200, mkRat 1771077 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1771077 2560000, mkRat 443751 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 443751 640000, mkRat 1778931 2560000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 1778931 2560000, mkRat 891429 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 891429 1280000, mkRat 223839 320000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 223839 320000, mkRat 899283 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 899283 1280000, mkRat 90321 128000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 90321 128000, mkRat 907137 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 907137 1280000, mkRat 113883 160000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 113883 160000, mkRat 914991 1280000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 914991 1280000, mkRat 459459 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 459459 640000, mkRat 231693 320000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 231693 320000, mkRat 467313 640000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 467313 640000, mkRat 11781 16000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 11781 16000, mkRat 239547 320000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 239547 320000, mkRat 121737 160000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 121737 160000, mkRat 3927 5000, [1, 1, 1, 1, 1, 0, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 66759 80000, [1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 66759 80000, mkRat 35343 40000, [1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 35343 40000, mkRat 3927 4000, [1, 1, 1, 1, 1, 1, 0, 0, 0]),
  (mkRat 3927 4000, mkRat 11781 10000, [2, 1, 1, 1, 1, 1, 1, 0, 0]),
  (mkRat 11781 10000, mkRat 3927 2500, [2, 2, 1, 1, 2, 1, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 3927 1250, [3, 3, 2, 2, 3, 2, 1, 1, 0])
]

private theorem realRhoCover2_lit_ok :
    checkDyCosCover realRhoCosTermsDy2 realRhoB2Lo 0 piHiQ realRhoCover2 = true := by
  decide +kernel

theorem realRhoCover2_ok :
    checkDyCosCover ((mergeCosTerms (cosTermsRaw realRhoPq2 realRhoR2)).map fun t => (t.1, dyOfRat t.2))
      (dyOfRat realRhoB2).1 0 piHiQ realRhoCover2 = true := by
  rw [realRhoCosTermsDy2_eq, realRhoB2Lo_eq]
  exact realRhoCover2_lit_ok

private theorem realRhoP2Dy_eq : dySparseOfQ realRhoPq2 = realRhoP2Dy := by decide +kernel

private theorem realRhoAlphaRev2_eq :
    (dyAlphaSeq realRhoK2).reverse = realRhoA2K :: (realRhoAlpha2_0 ++ (realRhoAlpha2_1)) := by
  decide +kernel

theorem realRhoTable2_ok :
    (dyRealRhoCoeffs realRhoK2 realRhoPq2).map (dyMul dyPi) = realRhoTable2 := by
  unfold dyRealRhoCoeffs
  rw [realRhoP2Dy_eq, realRhoAlphaRev2_eq]
  dsimp only
  rw [dyRealRhoHornerAux_append, realRhoH2_0_ok]
  have hlen0 : 1 + realRhoAlpha2_0.length = 72 := rfl
  rw [hlen0]
  rw [realRhoH2_1_ok]
  exact realRhoTable2_final_ok

theorem realRhoTable2_len : realRhoK2 < realRhoTable2.length := by decide +kernel

end ComplexGrothendieckUB
