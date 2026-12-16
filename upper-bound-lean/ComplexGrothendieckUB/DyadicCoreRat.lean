module

public import ComplexGrothendieckUB.DyadicCoreInt
public import Mathlib.Data.Rat.Defs
import ComplexGrothendieckUB.DiskInterval


@[expose] public section

namespace ComplexGrothendieckUB

def piLoQ : ℚ := 3141592653589793 / 1000000000000000
def piHiQ : ℚ := 3141592653589794 / 1000000000000000
def sqrtPiLoQ : ℚ := 1772453850905515 / 1000000000000000
def sqrtPiHiQ : ℚ := 1772453850905517 / 1000000000000000

def dyOfRat (q : ℚ) : Int × Int :=
  let n : Int := q.num * dyScale
  let d : Int := (q.den : Int)
  (n / d, (n + (d - 1)) / d)

theorem dyHalf_eq : dyOfRat (1 / 2) = dyHalf := by decide +kernel

def dyPsiConstSeq (K : Nat) : List (Int × Int) :=
  dyPsiConstSeqAux 0 (dyOfRat (1 / 2)) K

def dyAlphaSeq (K : Nat) : List (Int × Int) :=
  dyAlphaSeqAux 0 (dyPsiConstSeq K)

def dySparseOfQ (Pq : List (Nat × ℚ)) : List (Nat × (Int × Int)) :=
  Pq.map fun t => (t.1, dyOfRat t.2)

def dyRealRhoCoeffs (K : Nat) (Pq : List (Nat × ℚ)) : List (Int × Int) :=
  let P := dySparseOfQ Pq
  match (dyAlphaSeq K).reverse with
  | [] => []
  | aK :: rest =>
      let H := dyRealRhoHornerAux P 1 rest [aK]
      dyMulSparse (K + 1) P H

def dyCosC2 : Int × Int := dyOfRat (-1 / 2)
def dyCosC4 : Int × Int := dyOfRat (1 / 24)
def dyCosC6 : Int × Int := dyOfRat (-1 / 720)
def dyCosC8 : Int × Int := dyOfRat (1 / 40320)
def dyCosC10 : Int × Int := dyOfRat (-1 / 3628800)
def dyCosC12 : Int × Int := dyOfRat (1 / 479001600)
def dyCosC14 : Int × Int := dyOfRat (-1 / 87178291200)
def dyCosC16 : Int × Int := dyOfRat (1 / 20922789888000)

def dyCosIvlAt (k : Nat) (a b : ℚ) (q : Int) : Int × Int :=
  let m : ℚ := (a + b) / 2
  let h : ℚ := (b - a) / 2
  let r := dySub (dyOfRat ((k : ℚ) * m)) (dyScaleInt (2 * q) dyPi)
  let s1 := dySq r
  let s2 := dySqNonneg s1
  let s3 := dyMul s1 s2
  let s4 := dySqNonneg s2
  let s5 := dyMul s1 s4
  let s6 := dyMul s2 s4
  let s7 := dyMul s3 s4
  let s8 := dySqNonneg s4
  let base :=
    dyAdd (dyScale, dyScale)
    (dyAdd (dyMul dyCosC2 s1)
    (dyAdd (dyMul dyCosC4 s2)
    (dyAdd (dyMul dyCosC6 s3)
    (dyAdd (dyMul dyCosC8 s4)
    (dyAdd (dyMul dyCosC10 s5)
    (dyAdd (dyMul dyCosC12 s6)
      (dyMul dyCosC14 s7)))))))
  let err16 := dyMul dyCosC16 s8
  let lip := (dyOfRat ((k : ℚ) * h)).2
  let lo := max (-dyScale) (base.1 - lip)
  let hi := min dyScale (base.2 + err16.2 + lip)
  (lo, hi)

def dyEvalCosSum : List (Nat × (Int × Int)) → List Int → ℚ → ℚ → Int × Int
  | [], _, _, _ => (0, 0)
  | (k, val) :: rest, q :: qrest, a, b =>
      dyAdd (dyMul val (dyCosIvlAt k a b q)) (dyEvalCosSum rest qrest a b)
  | (k, val) :: rest, [], a, b =>
      dyAdd (dyMul val (dyCosIvlAt k a b 0)) (dyEvalCosSum rest [] a b)

def checkDyCosCover (csDy : List (Nat × (Int × Int))) (Bhi : Int) (cur target : ℚ) :
    List (ℚ × ℚ × List Int) → Bool
  | [] => decide (target ≤ cur)
  | (a, b, qs) :: rest =>
      decide (a ≤ cur) && decide (a ≤ b) &&
        decide ((dyEvalCosSum csDy qs a b).2 ≤ Bhi) &&
        checkDyCosCover csDy Bhi b target rest

theorem checkDyCosCover_append (csDy : List (Nat × (Int × Int))) (Bhi : Int)
    (cur mid target : ℚ) (l1 l2 : List (ℚ × ℚ × List Int))
    (h1 : checkDyCosCover csDy Bhi cur mid l1 = true)
    (h2 : checkDyCosCover csDy Bhi mid target l2 = true) :
    checkDyCosCover csDy Bhi cur target (l1 ++ l2) = true := by
  induction l1 generalizing cur with
  | nil =>
    simp only [List.nil_append]
    simp only [checkDyCosCover, decide_eq_true_eq] at h1
    cases l2 with
    | nil =>
      simp only [checkDyCosCover, decide_eq_true_eq] at h2 ⊢
      exact Rat.le_trans h2 h1
    | cons hd tl =>
      rcases hd with ⟨a, b, qs⟩
      simp only [checkDyCosCover, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
      exact ⟨⟨⟨Rat.le_trans h2.1.1.1 h1, h2.1.1.2⟩, h2.1.2⟩, h2.2⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b, qs⟩
    simp only [List.cons_append, checkDyCosCover, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih b h1.2⟩

def cosTermsRaw (Pq : List (Nat × ℚ)) (R : ℚ) : List (Nat × ℚ) :=
  Pq.flatMap fun t1 => Pq.map fun t2 => (t1.1 + t2.1 + 1, t1.2 * t2.2 * R ^ (t1.1 + t2.1 + 1))

def insertCosTerm (k : Nat) (v : ℚ) : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => [(k, v)]
  | (k', v') :: rest => if k = k' then (k', v + v') :: rest else (k', v') :: insertCosTerm k v rest

def mergeCosTerms : List (Nat × ℚ) → List (Nat × ℚ)
  | [] => []
  | (k, v) :: rest => insertCosTerm k v (mergeCosTerms rest)

def checkDyZqChordGridAux (cRe cIm : Fin 28 → Int × Int) (tEnd : ℚ)
    (cur : ℚ) (curDy : Int × Int) (eCur : List (Int × Int)) (nCurHi : Int) : List ℚ → Bool
  | [] => decide (tEnd ≤ cur)
  | b :: rest =>
      let bDy := dyOfRat b
      let eB := dyZqExpPtList bDy
      let nbHi := dyZqNormSqAt cRe cIm bDy eB
      let eIvl := dyZipExpIvl eB eCur
      let d2 := dyZqRadialD2With cRe cIm (curDy.1, bDy.2) eIvl
      let n2Lo := 2 * (dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1
      let K := intMax 0 (-n2Lo)
      let h2 := (dyDivPosInt 8 (dySqNonneg (dySub bDy curDy))).2
      let corr := dyHi (K * h2)
      decide (cur ≤ b) && intLe (intMax nCurHi nbHi + corr) dyScale &&
        checkDyZqChordGridAux cRe cIm tEnd b bDy eB nbHi rest

def checkDyZqChordGridRange (cRe cIm : Fin 28 → Int × Int) (tStart tEnd : ℚ) (grid : List ℚ) : Bool :=
  let sDy := dyOfRat tStart
  let eS := dyZqExpPtList sDy
  checkDyZqChordGridAux cRe cIm tEnd tStart sDy eS (dyZqNormSqAt cRe cIm sDy eS) grid

def dyZqTail24Step (cN : Fin 28 → ℚ) (acc : Int × Int) (k : Fin 9) : Int × Int :=
  let lam : ℚ := (2 : ℚ) ^ k.val / 16
  let inv64 := dyPow64 (dyOfRat (1 / (1 + 9 * lam)))
  let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
  let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
  let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
  let lin := dyOfRat (cN i1 * 24 + cN i2 * 24 ^ 3 + cN i3 * 24 ^ 5)
  dyAdd acc (dyMul lin inv64)

def checkDyZqTail24 (cre cim cN : Fin 28 → ℚ) : Bool :=
  let hNorms := (List.finRange 28).all fun i =>
    decide (0 ≤ cN i) && decide (cre i * cre i + cim i * cim i ≤ cN i * cN i)
  let tailSum : Int × Int := (List.finRange 9).foldl (dyZqTail24Step cN) (dyOfRat (cN 0))
  hNorms && decide (tailSum.2 ≤ dyScale)

def dyZqExpBound361Step (cN : Fin 28 → ℚ) (acc : Int × Int) (k : Fin 9) : Int × Int :=
  let lam : ℚ := (2 : ℚ) ^ k.val / 16
  let rDy := dyOfRat (lam / (1 + lam))
  let r359 := dyPow rDy 359
  let r360 := dyMul r359 rDy
  let r361 := dyMul r360 rDy
  let i12 := dyOfRat ((1 / (1 + lam)) ^ 2)
  let i14 := dyOfRat ((1 / (1 + lam)) ^ 4)
  let i16 := dyOfRat ((1 / (1 + lam)) ^ 6)
  let t0 := dyMul (dyOfRat (cN ⟨1 + k.val, by omega⟩)) (dyMul r361 i12)
  let t1 := dyScaleInt 361 (dyMul (dyOfRat (cN ⟨10 + k.val, by omega⟩)) (dyMul r360 i14))
  let t2 := dyScaleInt 130321 (dyMul (dyOfRat (cN ⟨19 + k.val, by omega⟩)) (dyMul r359 i16))
  dyAdd acc (dyAdd t0 (dyAdd t1 t2))

def dyZqExpBound361 (cN : Fin 28 → ℚ) : Int × Int :=
  (List.finRange 9).foldl (dyZqExpBound361Step cN) (0, 0)

def dyZqTailBound361Q (cfN cgN : Fin 28 → ℚ) : ℚ :=
  let ef := dyZqExpBound361 cfN
  let eg := dyZqExpBound361 cgN
  let tot := dyScaleInt 25
    (dyAdd (dyAdd (dyMul (dyOfRat (cfN 0)) eg) (dyMul (dyOfRat (cgN 0)) ef))
      (dyScaleInt 362 (dyMul ef eg)))
  (max 0 tot.2 : ℚ) / (dyScale : ℚ)

def dyZqSeriesCoeffsDy (cfRe cfIm cgRe cgIm : Fin 28 → Int × Int) (N : Nat) : List (Int × Int) :=
  let ones : List (Int × Int) := List.replicate 9 (dyScale, dyScale)
  dyZqSeriesAux cfRe cfIm cgRe cgIm dyZqRList 0 (dyOfRat (1 / 2)) ones ones ones N

end ComplexGrothendieckUB
