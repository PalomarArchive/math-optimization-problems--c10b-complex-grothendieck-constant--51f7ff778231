module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert1CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq6 : List (Nat × ℚ) := [
  (0, mkRat 8999999 10000000),
  (1, mkRat (-1) 20),
  (4, mkRat (-1) 20)
]
def realRhoK6 : Nat := 98
def realRhoR6 : ℚ := mkRat 119 100
def realRhoB6 : ℚ := mkRat 9671 10000
def realRhoMP6 : ℚ := mkRat 529883431 500000000
def realRhoTail6 : ℚ := mkRat 476779 500000000000

def realRhoCosTermsDy6 : List (Nat × (Int × Int)) := [
  (9, (14463130815997262628017, 14463130815997262628018)),
  (6, (17165301097400616354916, 17165301097400616354917)),
  (5, (-259643181027402436627951, -259643181027402436627950)),
  (3, (5093080563139922213546, 5093080563139922213547)),
  (2, (-154076369664466342124364, -154076369664466342124363)),
  (1, (1165283338574644886262967, 1165283338574644886262968))
]
def realRhoB6Lo : Int := 1169152160149307874858342

theorem realRhoCosTermsDy6_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq6 realRhoR6)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy6 := by
  decide +kernel

theorem realRhoB6Lo_eq : (dyOfRat realRhoB6).1 = realRhoB6Lo := by decide +kernel

def realRhoCover6_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 20000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 20000, mkRat 11781 40000, [0, 0, 0, 0, 0, 0]),
  (mkRat 11781 40000, mkRat 3927 10000, [0, 0, 0, 0, 0, 0]),
  (mkRat 3927 10000, mkRat 35343 80000, [1, 0, 0, 0, 0, 0]),
  (mkRat 35343 80000, mkRat 74613 160000, [1, 0, 0, 0, 0, 0]),
  (mkRat 74613 160000, mkRat 3927 8000, [1, 0, 0, 0, 0, 0]),
  (mkRat 3927 8000, mkRat 82467 160000, [1, 0, 0, 0, 0, 0]),
  (mkRat 82467 160000, mkRat 168861 320000, [1, 0, 0, 0, 0, 0]),
  (mkRat 168861 320000, mkRat 43197 80000, [1, 1, 0, 0, 0, 0]),
  (mkRat 43197 80000, mkRat 35343 64000, [1, 1, 0, 0, 0, 0]),
  (mkRat 35343 64000, mkRat 357357 640000, [1, 1, 0, 0, 0, 0]),
  (mkRat 357357 640000, mkRat 90321 160000, [1, 1, 0, 0, 0, 0]),
  (mkRat 90321 160000, mkRat 365211 640000, [1, 1, 0, 0, 0, 0]),
  (mkRat 365211 640000, mkRat 184569 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 184569 320000, mkRat 74613 128000, [1, 1, 0, 0, 0, 0]),
  (mkRat 74613 128000, mkRat 11781 20000, [1, 1, 0, 0, 0, 0]),
  (mkRat 11781 20000, mkRat 380919 640000, [1, 1, 0, 0, 0, 0]),
  (mkRat 380919 640000, mkRat 192423 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 192423 320000, mkRat 3927 6400, [1, 1, 0, 0, 0, 0]),
  (mkRat 3927 6400, mkRat 200277 320000, [1, 1, 0, 0, 0, 0]),
  (mkRat 200277 320000, mkRat 51051 80000, [1, 1, 1, 0, 0, 0]),
  (mkRat 51051 80000, mkRat 106029 160000, [1, 1, 1, 0, 0, 0]),
  (mkRat 106029 160000, mkRat 27489 40000, [1, 1, 1, 0, 0, 0]),
  (mkRat 27489 40000, mkRat 11781 16000, [1, 1, 1, 0, 0, 0]),
  (mkRat 11781 16000, mkRat 3927 5000, [1, 1, 1, 0, 0, 0]),
  (mkRat 3927 5000, mkRat 3927 4000, [1, 1, 1, 0, 0, 0]),
  (mkRat 3927 4000, mkRat 11781 10000, [2, 1, 1, 1, 0, 0]),
  (mkRat 11781 10000, mkRat 27489 20000, [2, 1, 1, 1, 0, 0]),
  (mkRat 27489 20000, mkRat 3927 2500, [2, 1, 1, 1, 0, 0]),
  (mkRat 3927 2500, mkRat 35343 20000, [2, 2, 1, 1, 1, 0]),
  (mkRat 35343 20000, mkRat 3927 2000, [3, 2, 1, 1, 1, 0]),
  (mkRat 3927 2000, mkRat 43197 20000, [3, 2, 2, 1, 1, 0]),
  (mkRat 43197 20000, mkRat 11781 5000, [3, 2, 2, 1, 1, 0]),
  (mkRat 11781 5000, mkRat 51051 20000, [4, 2, 2, 1, 1, 0]),
  (mkRat 51051 20000, mkRat 27489 10000, [4, 3, 2, 1, 1, 0]),
  (mkRat 27489 10000, mkRat 11781 4000, [4, 3, 2, 1, 1, 0]),
  (mkRat 11781 4000, mkRat 1570796326794897 500000000000000, [4, 3, 2, 1, 1, 0])
]

def realRhoCover6 : List (ℚ × ℚ × List Int) :=
  realRhoCover6_s0

end ComplexGrothendieckUB
