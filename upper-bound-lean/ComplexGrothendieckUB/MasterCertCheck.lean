module

public import ComplexGrothendieckUB.RealRhoCert0
public import ComplexGrothendieckUB.RealRhoCert1
public import ComplexGrothendieckUB.RealRhoCert2
public import ComplexGrothendieckUB.RealRhoCert3
public import ComplexGrothendieckUB.RealRhoCert4
public import ComplexGrothendieckUB.RealRhoCert5
public import ComplexGrothendieckUB.RealRhoCert6
public import ComplexGrothendieckUB.ZeroQuadCert0
public import ComplexGrothendieckUB.ZeroQuadCert1
public import ComplexGrothendieckUB.ZeroQuadCert2

@[expose] public section

namespace ComplexGrothendieckUB

def mixW (b : Fin 10) : ℚ :=
  match b.val with
  | 0 => mkRat 196914824569 200000000000
  | 1 => mkRat 1269327049 125000000000
  | 2 => mkRat 844578223 200000000000
  | 3 => mkRat 124293611 200000000000
  | 4 => mkRat 118569367 1000000000000
  | 5 => mkRat 2381327 250000000000
  | 6 => mkRat 7886489 500000000000
  | 7 => mkRat 8480493 1000000000000
  | 8 => mkRat 206406767 1000000000000
  | _ => mkRat 2725867 40000000000

def mixWDy (b : Fin 10) : Int × Int :=
  match b.val with
  | 0 => (1190277078431746215616279, 1190277078431746215616280)
  | 1 => (12276177944570748540472, 12276177944570748540473)
  | 2 => (5105162102344710265886, 5105162102344710265887)
  | 3 => (751308777755184442750, 751308777755184442751)
  | 4 => (143341569181662765184, 143341569181662765185)
  | 5 => (11515390780981784194, 11515390780981784195)
  | 6 => (19068360356413514450, 19068360356413514451)
  | 7 => (10252286950761125413, 10252286950761125414)
  | 8 => (249530469969480793854, 249530469969480793855)
  | _ => (82384274928386759614, 82384274928386759615)

theorem mixWDy_eq : ∀ b : Fin 10, dyOfRat (mixW b) = mixWDy b := by decide +kernel

def mixK (b : Fin 10) : Nat :=
  match b.val with
  | 0 => realRhoK0
  | 1 => realRhoK1
  | 2 => realRhoK2
  | 3 => realRhoK3
  | 4 => realRhoK4
  | 5 => realRhoK5
  | 6 => realRhoK6
  | _ => 360

def mixTbl (b : Fin 10) : List (Int × Int) :=
  match b.val with
  | 0 => realRhoTable0
  | 1 => realRhoTable1
  | 2 => realRhoTable2
  | 3 => realRhoTable3
  | 4 => realRhoTable4
  | 5 => realRhoTable5
  | 6 => realRhoTable6
  | 7 => zqTable0
  | 8 => zqTable1
  | _ => zqTable2

def mixTail (b : Fin 10) : ℚ :=
  match b.val with
  | 0 => realRhoTail0
  | 1 => realRhoTail1
  | 2 => realRhoTail2
  | 3 => realRhoTail3
  | 4 => realRhoTail4
  | 5 => realRhoTail5
  | 6 => realRhoTail6
  | 7 => zqTail0
  | 8 => zqTail1
  | _ => zqTail2

def mixQMixIvlList (r : Nat) : Int × Int :=
  (List.finRange 10).foldl (fun acc b =>
    if r ≤ mixK b then dyAdd acc (dyMul (mixWDy b) ((mixTbl b).getD r (0, 0))) else acc) (0, 0)

def mixHeadAbsHiList : Int :=
  ((List.range 360).map fun k => dyAbsHi (mixQMixIvlList (k + 1))).foldl (· + ·) 0

def mixTailHiList : Int :=
  ((List.finRange 10).map fun b => (dyOfRat (mixW b * mixTail b)).2).foldl (· + ·) 0

theorem mixW_nonneg : ∀ b : Fin 10, 0 ≤ mixW b := by decide +kernel
theorem mixK_le_360 : ∀ b : Fin 10, mixK b ≤ 360 := by decide +kernel
theorem mixTail_nonneg : ∀ b : Fin 10, 0 ≤ mixTail b := by decide +kernel

theorem mixMasterList_ok :
    let denomLo : Int := (mixQMixIvlList 0).1 - mixHeadAbsHiList - mixTailHiList
    (0 : Int) < denomLo ∧ (500000 : ℚ) * (dyScale : ℚ) ≤ (702449 : ℚ) * (denomLo : ℚ) := by
  decide +kernel

end ComplexGrothendieckUB
