module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert29CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq8 : List (Nat × ℚ) := [
  (0, mkRat 8299999 10000000),
  (1, mkRat (-1) 20),
  (7, mkRat (-3) 25)
]
def realRhoK8 : Nat := 260
def realRhoR8 : ℚ := mkRat 213 200
def realRhoB8 : ℚ := mkRat 9679 10000
def realRhoMP8 : ℚ := mkRat 1069728287 1000000000
def realRhoTail8 : ℚ := mkRat 1397139 250000000000

def realRhoCosTermsDy8 : List (Nat × (Int × Int)) := [
  (15, (44771975953604991131391, 44771975953604991131392)),
  (9, (25569802239212266760634, 25569802239212266760635)),
  (8, (-398552738057576666480751, -398552738057576666480750)),
  (3, (3650803726140772390250, 3650803726140772390251)),
  (2, (-113809078971510552857505, -113809078971510552857504)),
  (1, (886962668220148936344352, 886962668220148936344353))
]
def realRhoB8Lo : Int := 1170119300804999578198107

theorem realRhoCosTermsDy8_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq8 realRhoR8)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy8 := by
  decide +kernel

theorem realRhoB8Lo_eq : (dyOfRat realRhoB8).1 = realRhoB8Lo := by decide +kernel

def realRhoCover8_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 20000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [1, 0, 0, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 51051 160000, [1, 0, 0, 0, 0, 0]),
  (mkRat 51051 160000, mkRat 27489 80000, [1, 0, 0, 0, 0, 0]),
  (mkRat 27489 80000, mkRat 113883 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 113883 320000, mkRat 11781 32000, [1, 1, 0, 0, 0, 0]),
  (mkRat 11781 32000, mkRat 121737 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 121737 320000, mkRat 3927 10000, [1, 1, 0, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 129591 320000, [1, 1, 1, 0, 0, 0]),
  (mkRat 129591 320000, mkRat 66759 160000, [1, 1, 1, 0, 0, 0]),
  (mkRat 66759 160000, mkRat 27489 64000, [1, 1, 1, 0, 0, 0]),
  (mkRat 27489 64000, mkRat 35343 80000, [1, 1, 1, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 74613 160000, [1, 1, 1, 0, 0, 0]),
  (mkRat 74613 160000, mkRat 3927 8000, [1, 1, 1, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 11781 20000, [1, 1, 1, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 3927 5000, [2, 1, 1, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 3927 4000, [2, 1, 1, 0, 0, 0]),
  (mkRat 3927 4000, mkRat 11781 10000, [3, 2, 1, 1, 0, 0]),
  (mkRat 11781 10000, mkRat 27489 20000, [3, 2, 2, 1, 0, 0]),
  (mkRat 27489 20000, mkRat 3927 2500, [4, 2, 2, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 35343 20000, [4, 2, 2, 1, 1, 0]),
  (mkRat 35343 20000, mkRat 3927 2000, [4, 3, 2, 1, 1, 0]),
  (mkRat 3927 2000, mkRat 43197 20000, [5, 3, 3, 1, 1, 0]),
  (mkRat 43197 20000, mkRat 11781 5000, [5, 3, 3, 1, 1, 0]),
  (mkRat 11781 5000, mkRat 51051 20000, [6, 4, 3, 1, 1, 0]),
  (mkRat 51051 20000, mkRat 27489 10000, [6, 4, 3, 1, 1, 0]),
  (mkRat 27489 10000, mkRat 11781 4000, [7, 4, 4, 1, 1, 0]),
  (mkRat 11781 4000, mkRat 1570796326794897 500000000000000, [7, 4, 4, 1, 1, 0])
]

def realRhoCover8 : List (ℚ × ℚ × List Int) :=
  realRhoCover8_s0

end ComplexGrothendieckUB
