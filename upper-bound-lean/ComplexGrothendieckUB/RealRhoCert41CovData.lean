module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert34CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq41 : List (Nat × ℚ) := [
  (0, mkRat 9019999 10000000),
  (1, mkRat (-9) 100),
  (11, mkRat (-1) 125)
]
def realRhoK41 : Nat := 49
def realRhoR41 : ℚ := mkRat 249 200
def realRhoB41 : ℚ := mkRat 9681 10000
def realRhoMP41 : ℚ := mkRat 27579133 25000000
def realRhoTail41 : ℚ := mkRat 214951679 500000000000

def realRhoCosTermsDy41 : List (Nat × (Int × Int)) := [
  (23, (11952939189310825167622, 11952939189310825167623)),
  (13, (30058251494271844633737, 30058251494271844633738)),
  (12, (-241968227059420387616664, -241968227059420387616663)),
  (3, (18896994048561475857300, 18896994048561475857301)),
  (2, (-304240727212905780761047, -304240727212905780761046)),
  (1, (1224565397242161057366737, 1224565397242161057366738))
]
def realRhoB41Lo : Int := 1170361085968922504033048

theorem realRhoCosTermsDy41_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq41 realRhoR41)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy41 := by
  decide +kernel

theorem realRhoB41Lo_eq : (dyOfRat realRhoB41).1 = realRhoB41Lo := by decide +kernel

def realRhoCover41_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 40000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 40000, mkRat 11781 80000, [0, 0, 0, 0, 0, 0]),
  (mkRat 11781 80000, mkRat 3927 20000, [1, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 35343 160000, [1, 0, 0, 0, 0, 0]),
  (mkRat 35343 160000, mkRat 74613 320000, [1, 0, 0, 0, 0, 0]),
  (mkRat 74613 320000, mkRat 3927 16000, [1, 0, 0, 0, 0, 0]),
  (mkRat 3927 16000, mkRat 161007 640000, [1, 1, 0, 0, 0, 0]),
  (mkRat 161007 640000, mkRat 82467 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 82467 320000, mkRat 168861 640000, [1, 1, 0, 0, 0, 0]),
  (mkRat 168861 640000, mkRat 43197 160000, [1, 1, 1, 0, 0, 0]),
  (mkRat 43197 160000, mkRat 35343 128000, [1, 1, 1, 0, 0, 0]),
  (mkRat 35343 128000, mkRat 90321 320000, [1, 1, 1, 0, 0, 0]),
  (mkRat 90321 320000, mkRat 184569 640000, [1, 1, 1, 0, 0, 0]),
  (mkRat 184569 640000, mkRat 11781 40000, [1, 1, 1, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 3927 12800, [1, 1, 1, 0, 0, 0]),
  (mkRat 3927 12800, mkRat 51051 160000, [1, 1, 1, 0, 0, 0]),
  (mkRat 51051 160000, mkRat 27489 80000, [1, 1, 1, 0, 0, 0]),
  (mkRat 27489 80000, mkRat 3927 10000, [1, 1, 1, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 3927 8000, [2, 1, 1, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 11781 20000, [2, 1, 1, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 27489 40000, [2, 1, 1, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 11781 16000, [3, 1, 1, 0, 0, 0]),
  (mkRat 11781 16000, mkRat 3927 5000, [3, 2, 1, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 66759 80000, [3, 2, 2, 0, 0, 0]),
  (mkRat 66759 80000, mkRat 35343 40000, [3, 2, 2, 0, 0, 0]),
  (mkRat 35343 40000, mkRat 3927 4000, [3, 2, 2, 0, 0, 0]),
  (mkRat 3927 4000, mkRat 43197 40000, [4, 2, 2, 0, 0, 0]),
  (mkRat 43197 40000, mkRat 11781 10000, [4, 2, 2, 1, 0, 0]),
  (mkRat 11781 10000, mkRat 51051 40000, [4, 3, 2, 1, 0, 0]),
  (mkRat 51051 40000, mkRat 27489 20000, [5, 3, 3, 1, 0, 0]),
  (mkRat 27489 20000, mkRat 11781 8000, [5, 3, 3, 1, 0, 0]),
  (mkRat 11781 8000, mkRat 3927 2500, [6, 3, 3, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 66759 40000, [6, 3, 3, 1, 1, 0]),
  (mkRat 66759 40000, mkRat 35343 20000, [6, 4, 3, 1, 1, 0]),
  (mkRat 35343 20000, mkRat 74613 40000, [7, 4, 3, 1, 1, 0]),
  (mkRat 74613 40000, mkRat 3927 2000, [7, 4, 4, 1, 1, 0]),
  (mkRat 3927 2000, mkRat 82467 40000, [7, 4, 4, 1, 1, 0]),
  (mkRat 82467 40000, mkRat 43197 20000, [8, 4, 4, 1, 1, 0]),
  (mkRat 43197 20000, mkRat 90321 40000, [8, 5, 4, 1, 1, 0]),
  (mkRat 90321 40000, mkRat 11781 5000, [8, 5, 4, 1, 1, 0]),
  (mkRat 11781 5000, mkRat 3927 1600, [9, 5, 5, 1, 1, 0]),
  (mkRat 3927 1600, mkRat 51051 20000, [9, 5, 5, 1, 1, 0]),
  (mkRat 51051 20000, mkRat 106029 40000, [10, 5, 5, 1, 1, 0]),
  (mkRat 106029 40000, mkRat 27489 10000, [10, 6, 5, 1, 1, 0]),
  (mkRat 27489 10000, mkRat 113883 40000, [10, 6, 5, 1, 1, 0]),
  (mkRat 113883 40000, mkRat 11781 4000, [11, 6, 6, 1, 1, 0]),
  (mkRat 11781 4000, mkRat 121737 40000, [11, 6, 6, 1, 1, 0]),
  (mkRat 121737 40000, mkRat 1570796326794897 500000000000000, [11, 6, 6, 1, 1, 0])
]

def realRhoCover41 : List (ℚ × ℚ × List Int) :=
  realRhoCover41_s0

end ComplexGrothendieckUB
