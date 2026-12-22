module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert11CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq5 : List (Nat × ℚ) := [
  (0, mkRat 114364135407 125000000000),
  (1, mkRat (-85086916743) 1000000000000)
]
def realRhoK5 : Nat := 41
def realRhoR5 : ℚ := mkRat 157 100
def realRhoB5 : ℚ := mkRat 9689 10000
def realRhoMP5 : ℚ := mkRat 131062443 125000000
def realRhoTail5 : ℚ := mkRat 380617 5000000000000

def realRhoCosTermsDy5 : List (Nat × (Int × Int)) := [
  (3, (33870700883469937202578, 33870700883469937202579)),
  (2, (-463950426455633277443098, -463950426455633277443097)),
  (1, (1588762504125013238212211, 1588762504125013238212212))
]
def realRhoB5Lo : Int := 1171328226624614207372813

theorem realRhoCosTermsDy5_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq5 realRhoR5)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy5 := by
  decide +kernel

theorem realRhoB5Lo_eq : (dyOfRat realRhoB5).1 = realRhoB5Lo := by decide +kernel

def realRhoCover5_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 160000, [0, 0, 0]),
  (mkRat 3927 160000, mkRat 3927 80000, [0, 0, 0]),
  (mkRat 3927 80000, mkRat 3927 64000, [0, 0, 0]),
  (mkRat 3927 64000, mkRat 11781 160000, [0, 0, 0]),
  (mkRat 11781 160000, mkRat 27489 320000, [0, 0, 0]),
  (mkRat 27489 320000, mkRat 11781 128000, [0, 0, 0]),
  (mkRat 11781 128000, mkRat 3927 40000, [0, 0, 0]),
  (mkRat 3927 40000, mkRat 66759 640000, [0, 0, 0]),
  (mkRat 66759 640000, mkRat 35343 320000, [0, 0, 0]),
  (mkRat 35343 320000, mkRat 74613 640000, [0, 0, 0]),
  (mkRat 74613 640000, mkRat 3927 32000, [0, 0, 0]),
  (mkRat 3927 32000, mkRat 82467 640000, [0, 0, 0]),
  (mkRat 82467 640000, mkRat 43197 320000, [0, 0, 0]),
  (mkRat 43197 320000, mkRat 90321 640000, [0, 0, 0]),
  (mkRat 90321 640000, mkRat 11781 80000, [0, 0, 0]),
  (mkRat 11781 80000, mkRat 3927 25600, [0, 0, 0]),
  (mkRat 3927 25600, mkRat 51051 320000, [0, 0, 0]),
  (mkRat 51051 320000, mkRat 106029 640000, [0, 0, 0]),
  (mkRat 106029 640000, mkRat 27489 160000, [0, 0, 0]),
  (mkRat 27489 160000, mkRat 113883 640000, [0, 0, 0]),
  (mkRat 113883 640000, mkRat 11781 64000, [0, 0, 0]),
  (mkRat 11781 64000, mkRat 121737 640000, [0, 0, 0]),
  (mkRat 121737 640000, mkRat 3927 20000, [0, 0, 0]),
  (mkRat 3927 20000, mkRat 129591 640000, [0, 0, 0]),
  (mkRat 129591 640000, mkRat 66759 320000, [0, 0, 0]),
  (mkRat 66759 320000, mkRat 27489 128000, [0, 0, 0]),
  (mkRat 27489 128000, mkRat 35343 160000, [0, 0, 0]),
  (mkRat 35343 160000, mkRat 145299 640000, [0, 0, 0]),
  (mkRat 145299 640000, mkRat 74613 320000, [0, 0, 0]),
  (mkRat 74613 320000, mkRat 153153 640000, [0, 0, 0]),
  (mkRat 153153 640000, mkRat 3927 16000, [0, 0, 0]),
  (mkRat 3927 16000, mkRat 161007 640000, [0, 0, 0]),
  (mkRat 161007 640000, mkRat 82467 320000, [0, 0, 0]),
  (mkRat 82467 320000, mkRat 168861 640000, [0, 0, 0]),
  (mkRat 168861 640000, mkRat 43197 160000, [0, 0, 0]),
  (mkRat 43197 160000, mkRat 35343 128000, [0, 0, 0]),
  (mkRat 35343 128000, mkRat 90321 320000, [0, 0, 0]),
  (mkRat 90321 320000, mkRat 184569 640000, [0, 0, 0]),
  (mkRat 184569 640000, mkRat 11781 40000, [0, 0, 0]),
  (mkRat 11781 40000, mkRat 192423 640000, [0, 0, 0]),
  (mkRat 192423 640000, mkRat 3927 12800, [0, 0, 0]),
  (mkRat 3927 12800, mkRat 200277 640000, [0, 0, 0]),
  (mkRat 200277 640000, mkRat 51051 160000, [0, 0, 0]),
  (mkRat 51051 160000, mkRat 106029 320000, [0, 0, 0])
]

def realRhoCover5_s1 : List (ℚ × ℚ × List Int) := [
  (mkRat 106029 320000, mkRat 27489 80000, [0, 0, 0]),
  (mkRat 27489 80000, mkRat 113883 320000, [0, 0, 0]),
  (mkRat 113883 320000, mkRat 11781 32000, [0, 0, 0]),
  (mkRat 11781 32000, mkRat 121737 320000, [0, 0, 0]),
  (mkRat 121737 320000, mkRat 3927 10000, [0, 0, 0]),
  (mkRat 3927 10000, mkRat 129591 320000, [0, 0, 0]),
  (mkRat 129591 320000, mkRat 66759 160000, [0, 0, 0]),
  (mkRat 66759 160000, mkRat 27489 64000, [0, 0, 0]),
  (mkRat 27489 64000, mkRat 35343 80000, [0, 0, 0]),
  (mkRat 35343 80000, mkRat 145299 320000, [0, 0, 0]),
  (mkRat 145299 320000, mkRat 74613 160000, [0, 0, 0]),
  (mkRat 74613 160000, mkRat 153153 320000, [0, 0, 0]),
  (mkRat 153153 320000, mkRat 3927 8000, [0, 0, 0]),
  (mkRat 3927 8000, mkRat 161007 320000, [0, 0, 0]),
  (mkRat 161007 320000, mkRat 82467 160000, [0, 0, 0]),
  (mkRat 82467 160000, mkRat 168861 320000, [0, 0, 0]),
  (mkRat 168861 320000, mkRat 43197 80000, [0, 0, 0]),
  (mkRat 43197 80000, mkRat 35343 64000, [0, 0, 0]),
  (mkRat 35343 64000, mkRat 90321 160000, [0, 0, 0]),
  (mkRat 90321 160000, mkRat 11781 20000, [0, 0, 0]),
  (mkRat 11781 20000, mkRat 3927 6400, [0, 0, 0]),
  (mkRat 3927 6400, mkRat 51051 80000, [0, 0, 0]),
  (mkRat 51051 80000, mkRat 106029 160000, [0, 0, 0]),
  (mkRat 106029 160000, mkRat 27489 40000, [0, 0, 0]),
  (mkRat 27489 40000, mkRat 113883 160000, [0, 0, 0]),
  (mkRat 113883 160000, mkRat 11781 16000, [0, 0, 0]),
  (mkRat 11781 16000, mkRat 3927 5000, [0, 0, 0]),
  (mkRat 3927 5000, mkRat 66759 80000, [0, 0, 0]),
  (mkRat 66759 80000, mkRat 35343 40000, [0, 0, 0]),
  (mkRat 35343 40000, mkRat 74613 80000, [0, 0, 0]),
  (mkRat 74613 80000, mkRat 3927 4000, [0, 0, 0]),
  (mkRat 3927 4000, mkRat 43197 40000, [0, 0, 0]),
  (mkRat 43197 40000, mkRat 11781 10000, [1, 0, 0]),
  (mkRat 11781 10000, mkRat 27489 20000, [1, 0, 0]),
  (mkRat 27489 20000, mkRat 3927 2500, [1, 0, 0]),
  (mkRat 3927 2500, mkRat 35343 20000, [1, 1, 0]),
  (mkRat 35343 20000, mkRat 3927 2000, [1, 1, 0]),
  (mkRat 3927 2000, mkRat 43197 20000, [1, 1, 0]),
  (mkRat 43197 20000, mkRat 11781 5000, [1, 1, 0]),
  (mkRat 11781 5000, mkRat 51051 20000, [1, 1, 0]),
  (mkRat 51051 20000, mkRat 27489 10000, [1, 1, 0]),
  (mkRat 27489 10000, mkRat 11781 4000, [1, 1, 0]),
  (mkRat 11781 4000, mkRat 1570796326794897 500000000000000, [1, 1, 0])
]

def realRhoCover5 : List (ℚ × ℚ × List Int) :=
  realRhoCover5_s0 ++ realRhoCover5_s1

end ComplexGrothendieckUB
