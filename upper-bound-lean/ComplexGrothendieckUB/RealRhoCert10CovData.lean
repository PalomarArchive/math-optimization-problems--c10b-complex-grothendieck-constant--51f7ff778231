module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert6CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq10 : List (Nat × ℚ) := [
  (0, mkRat 9299999 10000000),
  (1, mkRat (-1) 20),
  (14, mkRat 1 50)
]
def realRhoK10 : Nat := 188
def realRhoR10 : ℚ := mkRat 217 200
def realRhoB10 : ℚ := mkRat 9667 10000
def realRhoMP10 : ℚ := mkRat 1046917973 1000000000
def realRhoTail10 : ℚ := mkRat 11576327 1000000000000

def realRhoCosTermsDy10 : List (Nat × (Int × Int)) := [
  (29, (5151361784232876175407, 5151361784232876175408)),
  (16, (-8918780173379455225766, -8918780173379455225765)),
  (15, (152893357960642875981862, 152893357960642875981863)),
  (3, (3860369505813693839399, 3860369505813693839400)),
  (2, (-132355511681835380249676, -132355511681835380249675)),
  (1, (1134475692429085119342487, 1134475692429085119342488))
]
def realRhoB10Lo : Int := 1168668589821462023188460

theorem realRhoCosTermsDy10_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq10 realRhoR10)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy10 := by
  decide +kernel

theorem realRhoB10Lo_eq : (dyOfRat realRhoB10).1 = realRhoB10Lo := by decide +kernel

def realRhoCover10_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 80000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 80000, mkRat 3927 40000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 40000, mkRat 3927 20000, [1, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [1, 1, 1, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 27489 80000, [1, 1, 1, 0, 0, 0]),
  (mkRat 27489 80000, mkRat 3927 10000, [2, 1, 1, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 35343 80000, [2, 1, 1, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 3927 8000, [2, 1, 1, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 11781 20000, [2, 1, 1, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 27489 40000, [3, 2, 2, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 3927 5000, [3, 2, 2, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 35343 40000, [4, 2, 2, 0, 0, 0]),
  (mkRat 35343 40000, mkRat 3927 4000, [4, 2, 2, 0, 0, 0]),
  (mkRat 3927 4000, mkRat 43197 40000, [5, 3, 2, 0, 0, 0]),
  (mkRat 43197 40000, mkRat 11781 10000, [5, 3, 3, 1, 0, 0]),
  (mkRat 11781 10000, mkRat 51051 40000, [6, 3, 3, 1, 0, 0]),
  (mkRat 51051 40000, mkRat 27489 20000, [6, 3, 3, 1, 0, 0]),
  (mkRat 27489 20000, mkRat 11781 8000, [7, 4, 3, 1, 0, 0]),
  (mkRat 11781 8000, mkRat 3927 2500, [7, 4, 4, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 66759 40000, [7, 4, 4, 1, 1, 0]),
  (mkRat 66759 40000, mkRat 35343 20000, [8, 4, 4, 1, 1, 0]),
  (mkRat 35343 20000, mkRat 74613 40000, [8, 5, 4, 1, 1, 0]),
  (mkRat 74613 40000, mkRat 3927 2000, [9, 5, 5, 1, 1, 0]),
  (mkRat 3927 2000, mkRat 82467 40000, [9, 5, 5, 1, 1, 0]),
  (mkRat 82467 40000, mkRat 43197 20000, [10, 5, 5, 1, 1, 0]),
  (mkRat 43197 20000, mkRat 90321 40000, [10, 6, 5, 1, 1, 0]),
  (mkRat 90321 40000, mkRat 11781 5000, [11, 6, 6, 1, 1, 0]),
  (mkRat 11781 5000, mkRat 3927 1600, [11, 6, 6, 1, 1, 0]),
  (mkRat 3927 1600, mkRat 51051 20000, [12, 6, 6, 1, 1, 0]),
  (mkRat 51051 20000, mkRat 106029 40000, [12, 7, 6, 1, 1, 0]),
  (mkRat 106029 40000, mkRat 27489 10000, [12, 7, 6, 1, 1, 0]),
  (mkRat 27489 10000, mkRat 113883 40000, [13, 7, 7, 1, 1, 0]),
  (mkRat 113883 40000, mkRat 11781 4000, [13, 7, 7, 1, 1, 0]),
  (mkRat 11781 4000, mkRat 121737 40000, [14, 8, 7, 1, 1, 0]),
  (mkRat 121737 40000, mkRat 1570796326794897 500000000000000, [14, 8, 7, 1, 1, 0])
]

def realRhoCover10 : List (ℚ × ℚ × List Int) :=
  realRhoCover10_s0

end ComplexGrothendieckUB
