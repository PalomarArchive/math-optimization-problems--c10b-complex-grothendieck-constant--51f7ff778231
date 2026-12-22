module

public import ComplexGrothendieckUB.DyadicCoreRat
import ComplexGrothendieckUB.RealRhoCert2CovData

@[expose] public section

namespace ComplexGrothendieckUB

def realRhoPq9 : List (Nat × ℚ) := [
  (0, mkRat 33333333 200000000),
  (1, mkRat (-33333333) 40000000)
]
def realRhoK9 : Nat := 312
def realRhoR9 : ℚ := mkRat 211 200
def realRhoB9 : ℚ := mkRat 4907 5000
def realRhoMP9 : ℚ := mkRat 261458331 250000000
def realRhoTail9 : ℚ := mkRat 3045341 500000000000

def realRhoCosTermsDy9 : List (Nat × (Int × Int)) := [
  (3, (985812977990187458495475, 985812977990187458495476)),
  (2, (-373767953740355434500655, -373767953740355434500654)),
  (1, (35428242060697197583000, 35428242060697197583001))
]
def realRhoB9Lo : Int := 1186439799369797072056641

theorem realRhoCosTermsDy9_eq :
    ((mergeCosTerms (cosTermsRaw realRhoPq9 realRhoR9)).map fun t => (t.1, dyOfRat t.2)) = realRhoCosTermsDy9 := by
  decide +kernel

theorem realRhoB9Lo_eq : (dyOfRat realRhoB9).1 = realRhoB9Lo := by decide +kernel

def realRhoCover9_s0 : List (ℚ × ℚ × List Int) := [
  (mkRat 0 1, mkRat 3927 20000, [0, 0, 0]),
  (mkRat 3927 20000, mkRat 3927 10000, [0, 0, 0]),
  (mkRat 3927 10000, mkRat 11781 20000, [0, 0, 0]),
  (mkRat 11781 20000, mkRat 3927 5000, [0, 0, 0]),
  (mkRat 3927 5000, mkRat 3927 4000, [0, 0, 0]),
  (mkRat 3927 4000, mkRat 11781 10000, [1, 0, 0]),
  (mkRat 11781 10000, mkRat 27489 20000, [1, 0, 0]),
  (mkRat 27489 20000, mkRat 3927 2500, [1, 0, 0]),
  (mkRat 3927 2500, mkRat 35343 20000, [1, 1, 0]),
  (mkRat 35343 20000, mkRat 74613 40000, [1, 1, 0]),
  (mkRat 74613 40000, mkRat 302379 160000, [1, 1, 0]),
  (mkRat 302379 160000, mkRat 153153 80000, [1, 1, 0]),
  (mkRat 153153 80000, mkRat 310233 160000, [1, 1, 0]),
  (mkRat 310233 160000, mkRat 624393 320000, [1, 1, 0]),
  (mkRat 624393 320000, mkRat 3927 2000, [1, 1, 0]),
  (mkRat 3927 2000, mkRat 1260567 640000, [1, 1, 0]),
  (mkRat 1260567 640000, mkRat 632247 320000, [1, 1, 0]),
  (mkRat 632247 320000, mkRat 1268421 640000, [1, 1, 0]),
  (mkRat 1268421 640000, mkRat 318087 160000, [1, 1, 0]),
  (mkRat 318087 160000, mkRat 51051 25600, [1, 1, 0]),
  (mkRat 51051 25600, mkRat 2556477 1280000, [1, 1, 0]),
  (mkRat 2556477 1280000, mkRat 640101 320000, [1, 1, 0]),
  (mkRat 640101 320000, mkRat 2564331 1280000, [1, 1, 0]),
  (mkRat 2564331 1280000, mkRat 1284129 640000, [1, 1, 0]),
  (mkRat 1284129 640000, mkRat 514437 256000, [1, 1, 0]),
  (mkRat 514437 256000, mkRat 161007 80000, [1, 1, 0]),
  (mkRat 161007 80000, mkRat 2580039 1280000, [1, 1, 0]),
  (mkRat 2580039 1280000, mkRat 1291983 640000, [1, 1, 0]),
  (mkRat 1291983 640000, mkRat 2587893 1280000, [1, 1, 0]),
  (mkRat 2587893 1280000, mkRat 129591 64000, [1, 1, 0]),
  (mkRat 129591 64000, mkRat 2595747 1280000, [1, 1, 0]),
  (mkRat 2595747 1280000, mkRat 1299837 640000, [1, 1, 0]),
  (mkRat 1299837 640000, mkRat 2603601 1280000, [1, 1, 0]),
  (mkRat 2603601 1280000, mkRat 325941 160000, [1, 1, 0]),
  (mkRat 325941 160000, mkRat 522291 256000, [1, 1, 0]),
  (mkRat 522291 256000, mkRat 1307691 640000, [1, 1, 0]),
  (mkRat 1307691 640000, mkRat 2619309 1280000, [1, 1, 0]),
  (mkRat 2619309 1280000, mkRat 655809 320000, [1, 1, 0]),
  (mkRat 655809 320000, mkRat 82467 40000, [1, 1, 0]),
  (mkRat 82467 40000, mkRat 43197 20000, [1, 1, 0]),
  (mkRat 43197 20000, mkRat 11781 5000, [1, 1, 0]),
  (mkRat 11781 5000, mkRat 51051 20000, [1, 1, 0]),
  (mkRat 51051 20000, mkRat 27489 10000, [1, 1, 0]),
  (mkRat 27489 10000, mkRat 11781 4000, [1, 1, 0]),
  (mkRat 11781 4000, mkRat 1570796326794897 500000000000000, [1, 1, 0])
]

def realRhoCover9 : List (ℚ × ℚ × List Int) :=
  realRhoCover9_s0

end ComplexGrothendieckUB
