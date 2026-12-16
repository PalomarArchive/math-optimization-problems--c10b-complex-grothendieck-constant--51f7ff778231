module


@[expose] public section

namespace ComplexGrothendieckUB

def dyScaleNat : Nat := 1208925819614629174706176
def dyScale : Int := 1208925819614629174706176
def dyScaleM1 : Int := 1208925819614629174706175
def dyHalf : Int × Int := (604462909807314587353088, 604462909807314587353088)
def dyGrid512Unit : Int := 2361183241434822606848

def dyOfGrid512 (k : Int) : Int × Int :=
  let v := k * dyGrid512Unit
  (v, v)

def dyLo : Int → Int
  | Int.ofNat n => Int.ofNat (n / dyScaleNat)
  | Int.negSucc n => Int.negSucc (n / dyScaleNat)

def dyHi (x : Int) : Int := dyLo (x + dyScaleM1)

def dyAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)

def dySub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)

def dyNeg (a : Int × Int) : Int × Int := (-a.2, -a.1)

def intNonneg : Int → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intNonpos : Int → Bool
  | Int.ofNat 0 => true
  | Int.negSucc _ => true
  | Int.ofNat (_ + 1) => false

def intLe (x y : Int) : Bool := intNonneg (y - x)
def intMin (x y : Int) : Int := if intLe x y then x else y
def intMax (x y : Int) : Int := if intLe x y then y else x

def dyMul (a b : Int × Int) : Int × Int :=
  match a, b with
  | (a1, a2), (b1, b2) =>
    if intNonneg a1 then
      if intNonneg b1 then (dyLo (a1 * b1), dyHi (a2 * b2))
      else if intNonpos b2 then (dyLo (a2 * b1), dyHi (a1 * b2))
      else (dyLo (a2 * b1), dyHi (a2 * b2))
    else if intNonpos a2 then
      if intNonneg b1 then (dyLo (a1 * b2), dyHi (a2 * b1))
      else if intNonpos b2 then (dyLo (a2 * b2), dyHi (a1 * b1))
      else (dyLo (a1 * b2), dyHi (a1 * b1))
    else
      if intNonneg b1 then (dyLo (a1 * b2), dyHi (a2 * b2))
      else if intNonpos b2 then (dyLo (a2 * b1), dyHi (a1 * b1))
      else (dyLo (intMin (a1 * b2) (a2 * b1)), dyHi (intMax (a1 * b1) (a2 * b2)))

def dySq (a : Int × Int) : Int × Int :=
  match a with
  | (a1, a2) =>
    if intNonneg a1 then (dyLo (a1 * a1), dyHi (a2 * a2))
    else if intNonpos a2 then (dyLo (a2 * a2), dyHi (a1 * a1))
    else (0, dyHi (intMax (a1 * a1) (a2 * a2)))

def dySqNonneg (a : Int × Int) : Int × Int :=
  match a with
  | (a1, a2) =>
    let lo := if intNonneg a1 then dyLo (a1 * a1) else 0
    (lo, dyHi (a2 * a2))

def dyPow (a : Int × Int) : Nat → Int × Int
  | 0 => (dyScale, dyScale)
  | n + 1 =>
      let h := dyPow a ((n + 1) / 2)
      let sq := dyMul h h
      if (n + 1) % 2 = 0 then sq else dyMul a sq

def dyPow64 (a : Int × Int) : Int × Int :=
  let a2 := dySqNonneg a
  let a4 := dySqNonneg a2
  let a8 := dySqNonneg a4
  let a16 := dySqNonneg a8
  let a32 := dySqNonneg a16
  dySqNonneg a32

def dyScaleInt (c : Int) (a : Int × Int) : Int × Int :=
  if intNonneg c then (c * a.1, c * a.2) else (c * a.2, c * a.1)

def dyDivPosInt (d : Int) (a : Int × Int) : Int × Int :=
  (a.1 / d, (a.2 + (d - 1)) / d)

def dyAbsHi (I : Int × Int) : Int := intMax (-I.1) I.2

def dyPi : Int × Int := (3797952473636338292504346, 3797952473636339501430167)
def dySqrtPi : Int × Int := (2142765224435055460578625, 2142765224435057878430265)

def dyPsiConstSeqAux (n : Nat) (cur : Int × Int) : Nat → List (Int × Int)
  | 0 => [cur]
  | rem + 1 =>
      let nxt := dyDivPosInt (2 * ((n + 2 : Nat) : Int)) (dyScaleInt (2 * (n : Int) + 1) cur)
      cur :: dyPsiConstSeqAux (n + 1) nxt rem

def dyAlphaSeqAux (n : Nat) : List (Int × Int) → List (Int × Int)
  | [] => []
  | p :: ps => dyScaleInt ((n + 1 : Nat) : Int) (dyMul p p) :: dyAlphaSeqAux (n + 1) ps

def dyAddScaled : Nat → (Int × Int) → List (Int × Int) → List (Int × Int) → List (Int × Int)
  | 0, _, _, _ => []
  | _, _, [], acc => acc
  | L + 1, c, h :: hs, [] => dyMul c h :: dyAddScaled L c hs []
  | L + 1, c, h :: hs, a :: as => dyAdd a (dyMul c h) :: dyAddScaled L c hs as

def dyAddShifted : Nat → Nat → (Int × Int) → List (Int × Int) → List (Int × Int) → List (Int × Int)
  | 0, _, _, _, _ => []
  | L + 1, 0, c, H, acc => dyAddScaled (L + 1) c H acc
  | L + 1, d + 1, c, H, [] => (0, 0) :: dyAddShifted L d c H []
  | L + 1, d + 1, c, H, a :: as => a :: dyAddShifted L d c H as

def dyMulSparse (L : Nat) (P : List (Nat × (Int × Int))) (H : List (Int × Int)) : List (Int × Int) :=
  P.foldl (fun acc term => dyAddShifted L term.1 term.2 H acc) []

def dyRealRhoHornerAux (P : List (Nat × (Int × Int))) : Nat → List (Int × Int) → List (Int × Int) → List (Int × Int)
  | _, [], H => H
  | m, a :: rest, H =>
      let H1 := dyMulSparse m P H
      let H2 := dyMulSparse m P H1
      dyRealRhoHornerAux P (m + 1) rest (a :: H2)

theorem dyRealRhoHornerAux_append (P : List (Nat × (Int × Int))) :
    ∀ (m : Nat) (l1 l2 H : List (Int × Int)),
      dyRealRhoHornerAux P m (l1 ++ l2) H =
        dyRealRhoHornerAux P (m + l1.length) l2 (dyRealRhoHornerAux P m l1 H)
  | m, [], l2, H => by simp [dyRealRhoHornerAux]
  | m, a :: tl, l2, H => by
      simp only [List.cons_append, List.length_cons, dyRealRhoHornerAux]
      rw [dyRealRhoHornerAux_append P (m + 1) tl l2]
      have h : m + 1 + tl.length = m + (tl.length + 1) := by omega
      rw [h]

def dyZqLamLit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (75557863725914323419136, 75557863725914323419136)
  | 1 => (151115727451828646838272, 151115727451828646838272)
  | 2 => (302231454903657293676544, 302231454903657293676544)
  | 3 => (604462909807314587353088, 604462909807314587353088)
  | 4 => (1208925819614629174706176, 1208925819614629174706176)
  | 5 => (2417851639229258349412352, 2417851639229258349412352)
  | 6 => (4835703278458516698824704, 4835703278458516698824704)
  | 7 => (9671406556917033397649408, 9671406556917033397649408)
  | _ => (19342813113834066795298816, 19342813113834066795298816)

def dyZq4Lam2Lit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (18889465931478580854784, 18889465931478580854784)
  | 1 => (75557863725914323419136, 75557863725914323419136)
  | 2 => (302231454903657293676544, 302231454903657293676544)
  | 3 => (1208925819614629174706176, 1208925819614629174706176)
  | 4 => (4835703278458516698824704, 4835703278458516698824704)
  | 5 => (19342813113834066795298816, 19342813113834066795298816)
  | 6 => (77371252455336267181195264, 77371252455336267181195264)
  | 7 => (309485009821345068724781056, 309485009821345068724781056)
  | _ => (1237940039285380274899124224, 1237940039285380274899124224)

def dyExpNegUnit (y : Int × Int) : Int × Int :=
  let y2 := dySqNonneg y
  let y3 := dyMul y y2
  let y4 := dySqNonneg y2
  let y5 := dyMul y y4
  let y6 := dyMul y2 y4
  let y7 := dyMul y y6
  let t6 := dyAdd (dySub (dyAdd (dySub (dyAdd (dySub (dyScale, dyScale) y) (dyDivPosInt 2 y2))
    (dyDivPosInt 6 y3)) (dyDivPosInt 24 y4)) (dyDivPosInt 120 y5)) (dyDivPosInt 720 y6)
  let t7 := dySub t6 (dyDivPosInt 5040 y7)
  (intMax 0 t7.1, t6.2)

def dyZqExpPtList (tDy : Int × Int) : List (Int × Int) :=
  let y := dyDivPosInt 1024 (dySqNonneg tDy)
  let e0 := dyExpNegUnit y
  let u0 := dyPow64 e0
  let u1 := dySqNonneg u0
  let u2 := dySqNonneg u1
  let u3 := dySqNonneg u2
  let u4 := dySqNonneg u3
  let u5 := dySqNonneg u4
  let u6 := dySqNonneg u5
  let u7 := dySqNonneg u6
  let u8 := dySqNonneg u7
  [u0, u1, u2, u3, u4, u5, u6, u7, u8]

def dyZipExpIvl : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], _ => []
  | _, [] => []
  | p :: ps, q :: qs => (p.1, q.2) :: dyZipExpIvl ps qs

def dyZqRadialReImAt (cRe cIm : Fin 28 → Int × Int) (t1 : Int × Int) (eList : List (Int × Int)) : (Int × Int) × (Int × Int) :=
  let t2 := dySqNonneg t1
  let t3 := dyMul t1 t2
  let t5 := dyMul t3 t2
  let step : (Int × Int) × (Int × Int) → Fin 9 → (Int × Int) × (Int × Int) := fun acc k =>
    let uk := eList.getD k.val (0, 0)
    let b1 := dyMul t1 uk
    let b3 := dyMul t3 uk
    let b5 := dyMul t5 uk
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let rAcc := dyAdd acc.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5)))
    let iAcc := dyAdd acc.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5)))
    (rAcc, iAcc)
  (List.finRange 9).foldl step (cRe 0, cIm 0)

def dyZqRadialD2With (cRe cIm : Fin 28 → Int × Int) (t1 : Int × Int) (eList : List (Int × Int)) :
    ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) :=
  let t2 := dySqNonneg t1
  let t3 := dyMul t1 t2
  let t5 := dyMul t3 t2
  let t7 := dyMul t5 t2
  let step : ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) → Fin 9 →
      ((Int × Int) × (Int × Int)) × ((Int × Int) × (Int × Int)) := fun acc k =>
    let lam := dyZqLamLit k
    let lam2 := dyZq4Lam2Lit k
    let uk := eList.getD k.val (0, 0)
    let b1 := dyMul t1 uk
    let b3 := dyMul t3 uk
    let b5 := dyMul t5 uk
    let b7 := dyMul t7 uk
    let d2_1 := dySub (dyMul lam2 b3) (dyScaleInt 6 (dyMul lam b1))
    let d2_3 := dyAdd (dySub (dyScaleInt 6 b1) (dyScaleInt 14 (dyMul lam b3))) (dyMul lam2 b5)
    let d2_5 := dyAdd (dySub (dyScaleInt 20 b3) (dyScaleInt 22 (dyMul lam b5))) (dyMul lam2 b7)
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let r0 := dyAdd acc.1.1 (dyAdd (dyMul (cRe i1) b1) (dyAdd (dyMul (cRe i2) b3) (dyMul (cRe i3) b5)))
    let i0 := dyAdd acc.1.2 (dyAdd (dyMul (cIm i1) b1) (dyAdd (dyMul (cIm i2) b3) (dyMul (cIm i3) b5)))
    let r2 := dyAdd acc.2.1 (dyAdd (dyMul (cRe i1) d2_1) (dyAdd (dyMul (cRe i2) d2_3) (dyMul (cRe i3) d2_5)))
    let i2' := dyAdd acc.2.2 (dyAdd (dyMul (cIm i1) d2_1) (dyAdd (dyMul (cIm i2) d2_3) (dyMul (cIm i3) d2_5)))
    ((r0, i0), (r2, i2'))
  (List.finRange 9).foldl step ((cRe 0, cIm 0), ((0, 0), (0, 0)))

def dyZqNormSqAt (cRe cIm : Fin 28 → Int × Int) (tDy : Int × Int) (eList : List (Int × Int)) : Int :=
  let res := dyZqRadialReImAt cRe cIm tDy eList
  (dyAdd (dySq res.1) (dySq res.2)).2

def checkDyZqChordGridIntAux (cRe cIm : Fin 28 → Int × Int) (tEnd512 : Int)
    (cur512 : Int) (curDy : Int × Int) (eCur : List (Int × Int)) (nCurHi : Int) : List Int → Bool
  | [] => intLe tEnd512 cur512
  | b512 :: rest =>
      let bDy := dyOfGrid512 b512
      let eB := dyZqExpPtList bDy
      let nbHi := dyZqNormSqAt cRe cIm bDy eB
      let eIvl := dyZipExpIvl eB eCur
      let d2 := dyZqRadialD2With cRe cIm (curDy.1, bDy.2) eIvl
      let n2Lo := 2 * (dyAdd (dyMul d2.1.1 d2.2.1) (dyMul d2.1.2 d2.2.2)).1
      let K := intMax 0 (-n2Lo)
      let h2 := (dyDivPosInt 8 (dySqNonneg (dySub bDy curDy))).2
      let corr := dyHi (K * h2)
      intLe cur512 b512 && intLe (intMax nCurHi nbHi + corr) dyScale &&
        checkDyZqChordGridIntAux cRe cIm tEnd512 b512 bDy eB nbHi rest

def checkDyZqChordGridIntRange (cRe cIm : Fin 28 → Int × Int) (tStart512 tEnd512 : Int) (grid512 : List Int) : Bool :=
  let sDy := dyOfGrid512 tStart512
  let eS := dyZqExpPtList sDy
  checkDyZqChordGridIntAux cRe cIm tEnd512 tStart512 sDy eS (dyZqNormSqAt cRe cIm sDy eS) grid512

private theorem getLastD_cons_eq (x y : Int) (xs : List Int) :
    (y :: xs).getLastD x = xs.getLastD y := by
  cases xs <;> rfl

theorem checkDyZqChordGridIntAux_append (cRe cIm : Fin 28 → Int × Int) (tMid512 tEnd512 : Int) :
    ∀ (g1 g2 : List Int) (cur512 : Int) (curDy : Int × Int) (eCur : List (Int × Int)) (nCurHi : Int),
      (g1 = [] → cur512 = tMid512 ∧ curDy = dyOfGrid512 tMid512 ∧
        eCur = dyZqExpPtList (dyOfGrid512 tMid512) ∧
        nCurHi = dyZqNormSqAt cRe cIm (dyOfGrid512 tMid512) (dyZqExpPtList (dyOfGrid512 tMid512))) →
      (∀ b rest, g1 = b :: rest → rest.getLastD b = tMid512) →
      checkDyZqChordGridIntAux cRe cIm tMid512 cur512 curDy eCur nCurHi g1 = true →
      checkDyZqChordGridIntRange cRe cIm tMid512 tEnd512 g2 = true →
      checkDyZqChordGridIntAux cRe cIm tEnd512 cur512 curDy eCur nCurHi (g1 ++ g2) = true
  | [], g2, cur512, curDy, eCur, nCurHi, hnil, _, _, h2 => by
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hnil rfl
      exact h2
  | b512 :: rest, g2, cur512, curDy, eCur, nCurHi, _, hcons, h1, h2 => by
      simp only [List.cons_append, checkDyZqChordGridIntAux, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have hlast : rest.getLastD b512 = tMid512 := hcons b512 rest rfl
      refine checkDyZqChordGridIntAux_append cRe cIm tMid512 tEnd512 rest g2 b512
        (dyOfGrid512 b512) (dyZqExpPtList (dyOfGrid512 b512))
        (dyZqNormSqAt cRe cIm (dyOfGrid512 b512) (dyZqExpPtList (dyOfGrid512 b512))) ?_ ?_ h1.2 h2
      · intro hrest
        subst hrest
        simp only [List.getLastD_nil] at hlast
        subst hlast
        exact ⟨rfl, rfl, rfl, rfl⟩
      · intro b' rest' hrest
        subst hrest
        rw [getLastD_cons_eq] at hlast
        exact hlast

theorem checkDyZqChordGridIntRange_append (cRe cIm : Fin 28 → Int × Int)
    (tStart512 tMid512 tEnd512 : Int) (g1 g2 : List Int)
    (hne : g1 ≠ []) (hlast : g1.getLastD tStart512 = tMid512)
    (h1 : checkDyZqChordGridIntRange cRe cIm tStart512 tMid512 g1 = true)
    (h2 : checkDyZqChordGridIntRange cRe cIm tMid512 tEnd512 g2 = true) :
    checkDyZqChordGridIntRange cRe cIm tStart512 tEnd512 (g1 ++ g2) = true := by
  unfold checkDyZqChordGridIntRange at h1 ⊢
  refine checkDyZqChordGridIntAux_append cRe cIm tMid512 tEnd512 g1 g2 _ _ _ _ ?_ ?_ h1 h2
  · intro h; exact absurd h hne
  · intro b rest h; subst h; rw [getLastD_cons_eq] at hlast; exact hlast

def dyZqRLit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (71113283506742892629775, 71113283506742892629776)
  | 1 => (134325091068292130522908, 134325091068292130522909)
  | 2 => (241785163922925834941235, 241785163922925834941236)
  | 3 => (402975273204876391568725, 402975273204876391568726)
  | 4 => (604462909807314587353088, 604462909807314587353088)
  | 5 => (805950546409752783137450, 805950546409752783137451)
  | 6 => (967140655691703339764940, 967140655691703339764941)
  | 7 => (1074600728546337044183267, 1074600728546337044183268)
  | _ => (1137812536107886282076400, 1137812536107886282076401)

def dyZqRList : List (Int × Int) :=
  [dyZqRLit 0, dyZqRLit 1, dyZqRLit 2, dyZqRLit 3, dyZqRLit 4,
   dyZqRLit 5, dyZqRLit 6, dyZqRLit 7, dyZqRLit 8]

def dyZqI1Pow2Lit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (1070882386925069441954259, 1070882386925069441954260)
  | 1 => (955200647596744039274015, 955200647596744039274016)
  | 2 => (773712524553362671811952, 773712524553362671811953)
  | 3 => (537300364273168522091633, 537300364273168522091634)
  | 4 => (302231454903657293676544, 302231454903657293676544)
  | 5 => (134325091068292130522908, 134325091068292130522909)
  | 6 => (48357032784585166988247, 48357032784585166988248)
  | 7 => (14925010118699125613656, 14925010118699125613657)
  | _ => (4183134323926052507633, 4183134323926052507634)

def dyZqI1Pow4Lit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (948601699144698190796852, 948601699144698190796853)
  | 1 => (754726437607303932265888, 754726437607303932265889)
  | 2 => (495176015714152109959649, 495176015714152109959650)
  | 3 => (238800161899186009818503, 238800161899186009818504)
  | 4 => (75557863725914323419136, 75557863725914323419136)
  | 5 => (14925010118699125613656, 14925010118699125613657)
  | 6 => (1934281311383406679529, 1934281311383406679530)
  | 7 => (184259384181470686588, 184259384181470686589)
  | _ => (14474513231578036358, 14474513231578036359)

def dyZqI1Pow6Lit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (840283858065891822989599, 840283858065891822989600)
  | 1 => (596327061813178415617492, 596327061813178415617493)
  | 2 => (316912650057057350374175, 316912650057057350374176)
  | 3 => (106133405288527115474890, 106133405288527115474891)
  | 4 => (18889465931478580854784, 18889465931478580854784)
  | 5 => (1658334457633236179295, 1658334457633236179296)
  | 6 => (77371252455336267181, 77371252455336267182)
  | 7 => (2274807212116922056, 2274807212116922057)
  | _ => (50084820870512236, 50084820870512237)

def dyZqPsi1ZeroLit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (2015778610682483655443312, 2015778610682483655443313)
  | 1 => (1698134484616433847598249, 1698134484616433847598250)
  | 2 => (1237940039285380274899124, 1237940039285380274899125)
  | 3 => (716400485697558029455511, 716400485697558029455512)
  | 4 => (302231454903657293676544, 302231454903657293676544)
  | 5 => (89550060712194753681938, 89550060712194753681939)
  | 6 => (19342813113834066795298, 19342813113834066795299)
  | 7 => (3316668915266472358590, 3316668915266472358591)
  | _ => (492133449873653236192, 492133449873653236193)

def dyZqPsi2ZeroLit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (5691610194868189144781117, 5691610194868189144781118)
  | 1 => (4528358625643823593595333, 4528358625643823593595334)
  | 2 => (2971056094284912659757898, 2971056094284912659757899)
  | 3 => (1432800971395116058911023, 1432800971395116058911024)
  | 4 => (453347182355485940514816, 453347182355485940514816)
  | 5 => (89550060712194753681938, 89550060712194753681939)
  | 6 => (11605687868300440077179, 11605687868300440077180)
  | 7 => (1105556305088824119530, 1105556305088824119531)
  | _ => (86847079389468218151, 86847079389468218152)

def dyZqPsi2OneLit (k : Fin 9) : Int × Int := match k.val with
  | 0 => (-5022008995471931598336281, -5022008995471931598336280)
  | 1 => (-3522056708834085017240815, -3522056708834085017240814)
  | 2 => (-1782633656570947595854739, -1782633656570947595854738)
  | 3 => (-477600323798372019637008, -477600323798372019637007)
  | 4 => (0, 0)
  | 5 => (29850020237398251227312, 29850020237398251227313)
  | 6 => (6963412720980264046307, 6963412720980264046308)
  | 7 => (859877126180196537412, 859877126180196537413)
  | _ => (76629775931883721898, 76629775931883721899)

def dyOfInt (m : Int) : Int × Int := (m * dyScale, m * dyScale)

def dyZqPsiTriple (k : Fin 9) (n : Nat) (rPrev2 rPrev1 rCur : Int × Int) :
    (Int × Int) × (Int × Int) × (Int × Int) :=
  let p0 := dyMul rCur (dyZqI1Pow2Lit k)
  let p1 := match n with
    | 0 => dyZqPsi1ZeroLit k
    | m + 1 =>
        let q1 := dySub (dyScaleInt 2 (dyZqLamLit k)) (dyOfInt ((m + 1 : Nat) : Int))
        dyMul q1 (dyMul rPrev1 (dyZqI1Pow4Lit k))
  let p2 := match n with
    | 0 => dyZqPsi2ZeroLit k
    | 1 => dyZqPsi2OneLit k
    | m + 2 =>
        let m2 : Int := ((m + 2 : Nat) : Int)
        let m1 : Int := ((m + 1 : Nat) : Int)
        let q2 := dyAdd (dySub (dyScaleInt 3 (dyDivPosInt 2 (dyZq4Lam2Lit k)))
          (dyScaleInt (6 * m2) (dyZqLamLit k))) (dyOfInt (m2 * m1))
        dyMul q2 (dyMul rPrev2 (dyZqI1Pow6Lit k))
  (p0, p1, p2)

def dyZqCoeffPair (cre cim : Fin 28 → Int × Int) (n : Nat) (psiC : Int × Int)
    (rP2 rP1 rC : List (Int × Int)) : (Int × Int) × (Int × Int) :=
  let init : (Int × Int) × (Int × Int) := (dyMul (cre 0) psiC, dyMul (cim 0) psiC)
  (List.finRange 9).foldl (fun acc k =>
    let tri := dyZqPsiTriple k n (rP2.getD k.val (0, 0)) (rP1.getD k.val (0, 0)) (rC.getD k.val (0, 0))
    let p0 := tri.1; let p1 := tri.2.1; let p2 := tri.2.2
    let i1 : Fin 28 := ⟨1 + k.val, by omega⟩
    let i2 : Fin 28 := ⟨10 + k.val, by omega⟩
    let i3 : Fin 28 := ⟨19 + k.val, by omega⟩
    let rAcc := dyAdd acc.1 (dyAdd (dyMul (cre i1) p0) (dyAdd (dyMul (cre i2) p1) (dyMul (cre i3) p2)))
    let iAcc := dyAdd acc.2 (dyAdd (dyMul (cim i1) p0) (dyAdd (dyMul (cim i2) p1) (dyMul (cim i3) p2)))
    (rAcc, iAcc)) init

def dyZqSeriesAux (cfRe cfIm cgRe cgIm : Fin 28 → Int × Int) (rStep : List (Int × Int))
    (n : Nat) (psiRatCur : Int × Int) (rP2 rP1 rC : List (Int × Int)) : Nat → List (Int × Int)
  | 0 =>
      let psiC := dyMul dySqrtPi psiRatCur
      let uf := dyZqCoeffPair cfRe cfIm n psiC rP2 rP1 rC
      let ug := dyZqCoeffPair cgRe cgIm n psiC rP2 rP1 rC
      let qn := dyScaleInt ((n + 1 : Nat) : Int) (dyAdd (dyMul uf.1 ug.1) (dyMul uf.2 ug.2))
      [qn]
  | rem + 1 =>
      let psiC := dyMul dySqrtPi psiRatCur
      let uf := dyZqCoeffPair cfRe cfIm n psiC rP2 rP1 rC
      let ug := dyZqCoeffPair cgRe cgIm n psiC rP2 rP1 rC
      let qn := dyScaleInt ((n + 1 : Nat) : Int) (dyAdd (dyMul uf.1 ug.1) (dyMul uf.2 ug.2))
      let psiRatNxt := dyDivPosInt (2 * ((n + 2 : Nat) : Int)) (dyScaleInt (2 * (n : Int) + 1) psiRatCur)
      let rNxt := List.zipWith dyMul rC rStep
      qn :: dyZqSeriesAux cfRe cfIm cgRe cgIm rStep (n + 1) psiRatNxt rP1 rC rNxt rem

def dyZqSeriesChunk (cfRe cfIm cgRe cgIm : Fin 28 → Int × Int) (rStep : List (Int × Int))
    (n : Nat) (psiRatCur : Int × Int) (rP2 rP1 rC : List (Int × Int)) :
    Nat → List (Int × Int) × (Int × Int) × List (Int × Int) × List (Int × Int) × List (Int × Int)
  | 0 => ([], psiRatCur, rP2, rP1, rC)
  | k + 1 =>
      let psiC := dyMul dySqrtPi psiRatCur
      let uf := dyZqCoeffPair cfRe cfIm n psiC rP2 rP1 rC
      let ug := dyZqCoeffPair cgRe cgIm n psiC rP2 rP1 rC
      let qn := dyScaleInt ((n + 1 : Nat) : Int) (dyAdd (dyMul uf.1 ug.1) (dyMul uf.2 ug.2))
      let psiRatNxt := dyDivPosInt (2 * ((n + 2 : Nat) : Int)) (dyScaleInt (2 * (n : Int) + 1) psiRatCur)
      let rNxt := List.zipWith dyMul rC rStep
      let res := dyZqSeriesChunk cfRe cfIm cgRe cgIm rStep (n + 1) psiRatNxt rP1 rC rNxt k
      (qn :: res.1, res.2)

theorem dyZqSeriesAux_split (cfRe cfIm cgRe cgIm : Fin 28 → Int × Int) (rStep : List (Int × Int)) :
    ∀ (k rem n : Nat) (psiRatCur : Int × Int) (rP2 rP1 rC : List (Int × Int)),
      let ch := dyZqSeriesChunk cfRe cfIm cgRe cgIm rStep n psiRatCur rP2 rP1 rC k
      dyZqSeriesAux cfRe cfIm cgRe cgIm rStep n psiRatCur rP2 rP1 rC (k + rem) =
        ch.1 ++ dyZqSeriesAux cfRe cfIm cgRe cgIm rStep (n + k) ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 rem
  | 0, rem, n, psi, r2, r1, rC => by simp [dyZqSeriesChunk]
  | k + 1, rem, n, psi, r2, r1, rC => by
      have hadd : k + 1 + rem = (k + rem) + 1 := by omega
      have hn : n + (k + 1) = (n + 1) + k := by omega
      rw [hadd, hn]
      simp only [dyZqSeriesAux, dyZqSeriesChunk, List.cons_append]
      congr 1
      exact dyZqSeriesAux_split cfRe cfIm cgRe cgIm rStep k rem (n + 1) _ r1 rC _

end ComplexGrothendieckUB
