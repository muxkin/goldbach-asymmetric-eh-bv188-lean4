import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseAnalyticB
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirect
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxesAux
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinCore

/-!
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Unconditional Pure Bombieri-Vinogradov Asymmetric Goldbach (1 + 1.88) and Shifted Twin (1 - 1.88)

End-to-end unconditional formalization in Lean 4.36.0 using 1965 Bombieri-Vinogradov
(`θ = 2499 / 5000 < 1 / 2`), a 14-bin log-exponent partition with semiprime cutoff
`cutR 11 = 468 / 1000`, a 51-row multi-mark direct linear sieve table (`q ∈ {0, 1}`),
and 14-bin Chen switching (`k ∈ {2, ..., 15}`, with rank-2 switching restricted to `i₁ ≥ 11`).

Since every surviving good semiprime `q₁ * q₂ ≥ N ^ (9999 / 10000)` with `q₁ < N ^ (468 / 1000)`
satisfies `q₂ > N ^ (5319 / 10000)` and `468 / 1000 < (88 / 100) * (5319 / 10000)`,
every good representation has either `q` prime or `q = q₁ * q₂` with `q₁ ≤ q₂ ^ (88 / 100)`.
-/

open scoped BigOperators Classical

namespace PureBV188

def thetaRat : ℚ := mkRat 2499 5000
noncomputable def θ : ℝ := 2499 / 5000
def iBeta : ℕ := 11
def wScale : ℕ := 10000
def cutsNat : List ℕ := [63, 81, 99, 135, 189, 225, 261, 297, 333, 378, 423, 468, 495, 657, 1000]
def cutAt (i : ℕ) : ℕ := cutsNat.getD i 1000
def cutRat (i : ℕ) : ℚ := (cutAt i : ℚ) / 1000
noncomputable def cutR (i : ℕ) : ℝ := (cutRat i : ℝ)

abbrev Row := List ℕ × ℕ × ℤ

def directGroup0 : List Row := [([], 0, (6969 : ℤ))]
def directGroup1 : List Row := [([], 1, (3029 : ℤ))]
def directGroup2 : List Row := [([0], 0, (-4984 : ℤ)), ([1], 0, (-5741 : ℤ)), ([2], 0, (-6523 : ℤ)), ([3], 0, (-5662 : ℤ)), ([4], 0, (-5000 : ℤ)), ([5], 0, (-4338 : ℤ)), ([6], 0, (-3315 : ℤ)), ([7], 0, (-2620 : ℤ)), ([8], 0, (-1987 : ℤ))]
def directGroup3 : List Row := [([1], 1, (-1639 : ℤ)), ([2], 1, (-161 : ℤ))]
def directGroup4 : List Row := [([0, 0], 0, (2997 : ℤ)), ([0, 1], 0, (3754 : ℤ)), ([1, 1], 0, (4632 : ℤ)), ([0, 2], 0, (4536 : ℤ)), ([1, 2], 0, (4065 : ℤ)), ([2, 2], 0, (3369 : ℤ)), ([0, 3], 0, (3675 : ℤ)), ([1, 3], 0, (3042 : ℤ)), ([2, 3], 0, (2347 : ℤ)), ([3, 3], 0, (1325 : ℤ)), ([0, 4], 0, (3013 : ℤ)), ([1, 4], 0, (2380 : ℤ)), ([2, 4], 0, (1685 : ℤ)), ([3, 4], 0, (662 : ℤ)), ([0, 5], 0, (2351 : ℤ)), ([1, 5], 0, (1718 : ℤ)), ([2, 5], 0, (1022 : ℤ)), ([0, 6], 0, (1329 : ℤ)), ([1, 6], 0, (695 : ℤ))]
def directGroup5 : List Row := [([1, 1], 1, (128 : ℤ))]
def directGroup6 : List Row := [([0, 0, 0], 0, (-1118 : ℤ)), ([0, 0, 1], 0, (-1805 : ℤ)), ([0, 1, 1], 0, (-2645 : ℤ)), ([1, 1, 1], 0, (-2351 : ℤ)), ([0, 0, 2], 0, (-2550 : ℤ)), ([0, 1, 2], 0, (-2562 : ℤ)), ([1, 1, 2], 0, (-2230 : ℤ)), ([0, 2, 2], 0, (-2045 : ℤ)), ([1, 2, 2], 0, (-1498 : ℤ)), ([2, 2, 2], 0, (-820 : ℤ)), ([0, 0, 3], 0, (-1991 : ℤ)), ([0, 1, 3], 0, (-1507 : ℤ)), ([1, 1, 3], 0, (-1084 : ℤ)), ([0, 2, 3], 0, (-1022 : ℤ)), ([1, 2, 3], 0, (-389 : ℤ)), ([0, 0, 4], 0, (-1387 : ℤ)), ([0, 1, 4], 0, (-753 : ℤ)), ([0, 0, 5], 0, (-364 : ℤ))]

def weightTable : List Row :=
  directGroup0 ++ directGroup1 ++ directGroup2 ++ directGroup3 ++ directGroup4 ++ directGroup5 ++ directGroup6

def mf14 (v : List ℕ) : ℕ :=
  (List.range 14).foldl (fun p i => p * ChenCoarse.fact (v.count i)) 1

def noBinBelow (v : List ℕ) : ℕ → Bool
  | 0 => true
  | q + 1 => !(v.contains q) && noBinBelow v q

def markWays14 (v ids : List ℕ) : ℕ := ChenCoarse.markWays v ids

def weightInt (v : List ℕ) : ℤ :=
  weightTable.foldl (fun a row =>
    let ids := row.1; let q := row.2.1; let w := row.2.2
    a + if noBinBelow v q then w * (markWays14 v ids : ℤ) else 0) 0

noncomputable def weightW (v : List ℕ) : ℝ := (weightInt v : ℝ) / 10000

def recip188 (h i : ℕ) (lower : Bool) : ChenCoarse.Spline :=
  let L := cutAt i / h
  let U := cutAt (i + 1) / h
  let R := 4 * L * (L + 1)
  ChenCoarse.spline L U (fun j =>
    if lower then Int.ofNat (ChenCoarse.precision * R / (j * (R + 1)))
    else ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) j)

def kernel188 (q : ℕ) (lower : Bool) : ChenCoarse.Spline :=
  let t : ℚ := mkRat (cutAt q : ℤ) 1000
  let b := cutAt q / 3
  let L := max 1 (b / 2)
  let val (k : ℕ) : ℤ :=
    let row := ChenCoarse.raw (k * (189 / b))
    let x : ℚ := mkRat (k : ℤ) b
    let v : ℚ := 4 * ((if lower then row.fl else row.Fu) : ℚ) / (t * x)
    if lower then v.floor else v.ceil
  ChenCoarse.spline L 167 val

def directRowCert188 (row : Row) : ℚ :=
  let v := row.1; let q := row.2.1; let w := row.2.2
  let low := decide (0 < w)
  let facs := v.map (fun i => recip188 3 i low) ++ [kernel188 q low]
  mkRat w (10000 * mf14 v) * ChenCoarse.calcAtList facs 833 5

def directCert188 : ℚ := (weightTable.map directRowCert188).sum

def validBoxesRevAux14 : ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, lo, hi, acc =>
    if lo < 1000 && 1000 < hi then [acc] else []
  | m + 1, jMax, lo, hi, acc =>
    (List.range (jMax + 1)).flatMap (fun i =>
      let lo2 := lo + cutAt i
      let hi2 := hi + cutAt (i + 1)
      if lo2 + m * 63 < 1000 then
        validBoxesRevAux14 m i lo2 hi2 (i :: acc)
      else [])

def switchBoxesOfRank14 (k : ℕ) : List (List ℕ) :=
  if k == 2 then (validBoxesRevAux14 2 13 0 0 []).filter (fun v => decide (11 ≤ v.headD 0))
  else validBoxesRevAux14 k 13 0 0 []

def allSwitchOccs14 : List (List ℕ) :=
  (List.range 14).flatMap (fun i => switchBoxesOfRank14 (2 + i))

def goodOccs14 : List (List ℕ) :=
  [[13]] ++ (validBoxesRevAux14 2 13 0 0 []).filter (fun v => decide (v.headD 14 < 11))

def isSortedNat : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSortedNat (b :: rest)

def validRow14 (row : Row) : Bool :=
  let ids := row.1; let q := row.2.1; let w := row.2.2
  (q == 0 || q == 1) &&
  decide (ids.length ≤ 3) &&
  isSortedNat ids &&
  ids.all (fun i => decide (q ≤ i ∧ i < 13)) &&
  decide (w ≠ 0) &&
  decide (w.natAbs ≤ 10000) &&
  decide (5 * (cutAt q + 10 + (ids.map (fun i => cutAt (i + 1))).sum) < 2499)

theorem weightTable_valid : weightTable.all validRow14 = true := by decide +kernel

theorem goodOccs14_weight_le : goodOccs14.all (fun v => decide (weightInt v ≤ 10000)) = true := by
  decide +kernel

def boxPoly14 (v : List ℕ) : ChenCoarse.Spline :=
  v.foldl (fun p i => ChenCoarse.convList p (recip188 9 i false) 1000 9) ChenCoarse.initPoly

def switchBoxInt14 (k : ℕ) (v : List ℕ) : ℤ :=
  let w := weightInt v
  if 0 < w then
    w * Int.ofNat (ChenCoarse.fact k / mf14 v) * ChenCoarse.dotList (boxPoly14 v) 1000 9 k
  else 0

def switchBoxCert14 (v : List ℕ) : ℚ :=
  let k := v.length
  (4 / thetaRat) * mkRat (switchBoxInt14 k v)
    (10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k)

def switchRankAcc14 (k : ℕ) : ℤ :=
  (switchBoxesOfRank14 k).foldl (fun acc v => acc + switchBoxInt14 k v) 0

def switchRankCert14 (k : ℕ) : ℚ :=
  (4 / thetaRat) * mkRat (switchRankAcc14 k)
    (10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k)

def switchCert14 : ℚ :=
  ((List.range 14).map (fun i => switchRankCert14 (2 + i))).sum

def weightIntFast (v : List ℕ) : ℤ :=
  let c0 : ℤ := (v.count 0 : ℤ)
  let c1 : ℤ := (v.count 1 : ℤ)
  let c2 : ℤ := (v.count 2 : ℤ)
  let c3 : ℤ := (v.count 3 : ℤ)
  let c4 : ℤ := (v.count 4 : ℤ)
  let c5 : ℤ := (v.count 5 : ℤ)
  let c6 : ℤ := (v.count 6 : ℤ)
  let c7 : ℤ := (v.count 7 : ℤ)
  let c8 : ℤ := (v.count 8 : ℤ)
  let b2_0 : ℤ := (ChenCoarse.bin2 (v.count 0) : ℤ)
  let b3_0 : ℤ := (ChenCoarse.bin3 (v.count 0) : ℤ)
  let b2_1 : ℤ := (ChenCoarse.bin2 (v.count 1) : ℤ)
  let b3_1 : ℤ := (ChenCoarse.bin3 (v.count 1) : ℤ)
  let b2_2 : ℤ := (ChenCoarse.bin2 (v.count 2) : ℤ)
  let b3_2 : ℤ := (ChenCoarse.bin3 (v.count 2) : ℤ)
  let b2_3 : ℤ := (ChenCoarse.bin2 (v.count 3) : ℤ)
  ((6969 : ℤ) + (-4984) * c0 + (-5741) * c1 + (-6523) * c2 + (-5662) * c3 + (-5000) * c4 + (-4338) * c5 + (-3315) * c6 + (-2620) * c7 + (-1987) * c8 + (2997) * b2_0 + (3754) * (c0 * c1) + (4632) * b2_1 + (4536) * (c0 * c2) + (4065) * (c1 * c2) + (3369) * b2_2 + (3675) * (c0 * c3) + (3042) * (c1 * c3) + (2347) * (c2 * c3) + (1325) * b2_3 + (3013) * (c0 * c4) + (2380) * (c1 * c4) + (1685) * (c2 * c4) + (662) * (c3 * c4) + (2351) * (c0 * c5) + (1718) * (c1 * c5) + (1022) * (c2 * c5) + (1329) * (c0 * c6) + (695) * (c1 * c6) + (-1118) * b3_0 + (-1805) * (b2_0 * c1) + (-2645) * (c0 * b2_1) + (-2351) * b3_1 + (-2550) * (b2_0 * c2) + (-2562) * (c0 * c1 * c2) + (-2230) * (b2_1 * c2) + (-2045) * (c0 * b2_2) + (-1498) * (c1 * b2_2) + (-820) * b3_2 + (-1991) * (b2_0 * c3) + (-1507) * (c0 * c1 * c3) + (-1084) * (b2_1 * c3) + (-1022) * (c0 * c2 * c3) + (-389) * (c1 * c2 * c3) + (-1387) * (b2_0 * c4) + (-753) * (c0 * c1 * c4) + (-364) * (b2_0 * c5)) + (if !(v.contains 0) then ((3029 : ℤ) + (-1639) * c1 + (-161) * c2 + (128) * b2_1) else 0)

theorem weightIntFast_eq (v : List ℕ) : weightIntFast v = weightInt v := by
  unfold weightIntFast weightInt weightTable directGroup0 directGroup1 directGroup2 directGroup3 directGroup4 directGroup5 directGroup6 markWays14 ChenCoarse.markWays
  dsimp [noBinBelow]
  by_cases h0 : v.contains 0 = true
  · simp only [h0, Bool.not_true, Bool.and_true, Bool.false_eq_true, ite_false]; push_cast; ring
  · have h0f : v.contains 0 = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.not_false, Bool.and_true, ite_true]; push_cast; ring

def recip9Lit14 : ℕ → ChenCoarse.Spline
  | 0 => [(0, 7, 14285715), (0, 9, -11111112), (1, 7, -1785715), (1, 8, 396827), (1, 9, 1388888)]
  | 1 => [(0, 9, 11111112), (0, 11, -9090910), (1, 9, -1111112), (1, 10, 202022), (1, 11, 909090)]
  | 2 => [(0, 11, 9090910), (0, 15, -6666667), (1, 11, -757576), (1, 12, 116550), (1, 13, 91576), (1, 14, 73259), (1, 15, 476191)]
  | 3 => [(0, 15, 6666667), (0, 21, -4761905), (1, 15, -416667), (1, 16, 49020), (1, 17, 40850), (1, 18, 34399), (1, 19, 29240), (1, 20, 25063), (1, 21, 238095)]
  | 4 => [(0, 21, 4761905), (0, 25, -4000000), (1, 21, -216450), (1, 22, 18822), (1, 23, 16468), (1, 24, 14493), (1, 25, 166667)]
  | 5 => [(0, 25, 4000000), (0, 29, -3448276), (1, 25, -153846), (1, 26, 11396), (1, 27, 10175), (1, 28, 9122), (1, 29, 123153)]
  | 6 => [(0, 29, 3448276), (0, 33, -3030304), (1, 29, -114942), (1, 30, 7415), (1, 31, 6720), (1, 32, 6111), (1, 33, 94696)]
  | 7 => [(0, 33, 3030304), (0, 37, -2702703), (1, 33, -89127), (1, 34, 5093), (1, 35, 4669), (1, 36, 4290), (1, 37, 75075)]
  | 8 => [(0, 37, 2702703), (0, 42, -2380953), (1, 37, -71124), (1, 38, 3648), (1, 39, 3373), (1, 40, 3128), (1, 41, 2903), (1, 42, 58072)]
  | 9 => [(0, 42, 2380953), (0, 47, -2127660), (1, 42, -55371), (1, 43, 2517), (1, 44, 2349), (1, 45, 2196), (1, 46, 2055), (1, 47, 46254)]
  | 10 => [(0, 47, 2127660), (0, 52, -1923077), (1, 47, -44326), (1, 48, 1809), (1, 49, 1700), (1, 50, 1602), (1, 51, 1507), (1, 52, 37708)]
  | 11 => [(0, 52, 1923077), (0, 55, -1818182), (1, 52, -36284), (1, 53, 1343), (1, 54, 1271), (1, 55, 33670)]
  | 12 => [(0, 55, 1818182), (0, 73, -1369864), (1, 55, -32467), (1, 56, 1138), (1, 57, 1081), (1, 58, 1026), (1, 59, 973), (1, 60, 927), (1, 61, 881), (1, 62, 839), (1, 63, 800), (1, 64, 764), (1, 65, 728), (1, 66, 696), (1, 67, 665), (1, 68, 636), (1, 69, 609), (1, 70, 583), (1, 71, 559), (1, 72, 537), (1, 73, 19025)]
  | 13 => [(0, 73, 1369864), (0, 111, -900901), (1, 73, -18512), (1, 74, 494), (1, 75, 474), (1, 76, 456), (1, 77, 438), (1, 78, 421), (1, 79, 406), (1, 80, 391), (1, 81, 377), (1, 82, 362), (1, 83, 350), (1, 84, 337), (1, 85, 326), (1, 86, 315), (1, 87, 303), (1, 88, 294), (1, 89, 284), (1, 90, 274), (1, 91, 265), (1, 92, 257), (1, 93, 249), (1, 94, 241), (1, 95, 233), (1, 96, 226), (1, 97, 220), (1, 98, 212), (1, 99, 205), (1, 100, 202), (1, 101, 193), (1, 102, 188), (1, 103, 184), (1, 104, 177), (1, 105, 174), (1, 106, 167), (1, 107, 163), (1, 108, 160), (1, 109, 153), (1, 110, 151), (1, 111, 8190)]
  | n => recip188 9 n false
theorem recip9Lit14_eq (i : ℕ) : recip9Lit14 i = recip188 9 i false := by
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | n + 14 => rfl

def r3LowLit : ℕ → ChenCoarse.Spline
  | 0 => [(0, 21, 4759329), (0, 27, -3701700), (1, 21, -216333), (1, 22, 18811), (1, 23, 16461), (1, 24, 14484), (1, 25, 12814), (1, 26, 11390), (1, 27, 142373)]
  | 1 => [(0, 27, 3702479), (0, 33, -3029301), (1, 27, -132232), (1, 28, 9120), (1, 29, 8208), (1, 30, 7413), (1, 31, 6717), (1, 32, 6109), (1, 33, 94665)]
  | 2 => [(0, 33, 3029627), (0, 45, -2221727), (1, 33, -89106), (1, 34, 5091), (1, 35, 4667), (1, 36, 4290), (1, 37, 3950), (1, 38, 3647), (1, 39, 3373), (1, 40, 3126), (1, 41, 2902), (1, 42, 2702), (1, 43, 2515), (1, 44, 2350), (1, 45, 50493)]
  | 3 => [(0, 45, 2221953), (0, 63, -1587109), (1, 45, -48303), (1, 46, 2055), (1, 47, 1927), (1, 48, 1809), (1, 49, 1701), (1, 50, 1600), (1, 51, 1508), (1, 52, 1423), (1, 53, 1344), (1, 54, 1270), (1, 55, 1202), (1, 56, 1140), (1, 57, 1079), (1, 58, 1026), (1, 59, 974), (1, 60, 926), (1, 61, 881), (1, 62, 839), (1, 63, 25599)]
  | 4 => [(0, 63, 1587203), (0, 75, -1333250), (1, 63, -24800), (1, 64, 763), (1, 65, 728), (1, 66, 696), (1, 67, 666), (1, 68, 635), (1, 69, 609), (1, 70, 584), (1, 71, 558), (1, 72, 537), (1, 73, 513), (1, 74, 494), (1, 75, 18017)]
  | 5 => [(0, 75, 1333274), (0, 87, -1149374), (1, 75, -17543), (1, 76, 456), (1, 77, 438), (1, 78, 421), (1, 79, 406), (1, 80, 390), (1, 81, 377), (1, 82, 363), (1, 83, 349), (1, 84, 338), (1, 85, 326), (1, 86, 314), (1, 87, 13365)]
  | 6 => [(0, 87, 1149387), (0, 99, -1010068), (1, 87, -13061), (1, 88, 293), (1, 89, 284), (1, 90, 275), (1, 91, 265), (1, 92, 256), (1, 93, 250), (1, 94, 240), (1, 95, 233), (1, 96, 227), (1, 97, 218), (1, 98, 214), (1, 99, 10306)]
  | 7 => [(0, 99, 1010075), (0, 111, -900878), (1, 99, -10101), (1, 100, 201), (1, 101, 193), (1, 102, 189), (1, 103, 183), (1, 104, 177), (1, 105, 174), (1, 106, 167), (1, 107, 164), (1, 108, 159), (1, 109, 153), (1, 110, 152), (1, 111, 8189)]
  | 8 => [(0, 111, 900882), (0, 126, -793634), (1, 111, -8043), (1, 112, 141), (1, 113, 140), (1, 114, 134), (1, 115, 132), (1, 116, 128), (1, 117, 125), (1, 118, 122), (1, 119, 118), (1, 120, 116), (1, 121, 113), (1, 122, 110), (1, 123, 108), (1, 124, 104), (1, 125, 103), (1, 126, 6349)]
  | n => recip188 3 n true
theorem r3LowLit_eq (i : ℕ) : r3LowLit i = recip188 3 i true := by
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | n + 9 => rfl

def r3UpLit : ℕ → ChenCoarse.Spline
  | 0 => [(0, 21, 4761905), (0, 27, -3703704), (1, 21, -216450), (1, 22, 18822), (1, 23, 16468), (1, 24, 14493), (1, 25, 12821), (1, 26, 11396), (1, 27, 142450)]
  | 1 => [(0, 27, 3703704), (0, 33, -3030304), (1, 27, -132275), (1, 28, 9122), (1, 29, 8211), (1, 30, 7415), (1, 31, 6720), (1, 32, 6111), (1, 33, 94696)]
  | 2 => [(0, 33, 3030304), (0, 45, -2222223), (1, 33, -89127), (1, 34, 5093), (1, 35, 4669), (1, 36, 4290), (1, 37, 3951), (1, 38, 3648), (1, 39, 3373), (1, 40, 3128), (1, 41, 2903), (1, 42, 2701), (1, 43, 2517), (1, 44, 2349), (1, 45, 50505)]
  | 3 => [(0, 45, 2222223), (0, 63, -1587302), (1, 45, -48309), (1, 46, 2055), (1, 47, 1928), (1, 48, 1809), (1, 49, 1700), (1, 50, 1602), (1, 51, 1507), (1, 52, 1424), (1, 53, 1343), (1, 54, 1271), (1, 55, 1203), (1, 56, 1138), (1, 57, 1081), (1, 58, 1026), (1, 59, 973), (1, 60, 927), (1, 61, 881), (1, 62, 839), (1, 63, 25602)]
  | 4 => [(0, 63, 1587302), (0, 75, -1333334), (1, 63, -24802), (1, 64, 764), (1, 65, 728), (1, 66, 696), (1, 67, 665), (1, 68, 636), (1, 69, 609), (1, 70, 583), (1, 71, 559), (1, 72, 537), (1, 73, 513), (1, 74, 494), (1, 75, 18018)]
  | 5 => [(0, 75, 1333334), (0, 87, -1149426), (1, 75, -17544), (1, 76, 456), (1, 77, 438), (1, 78, 421), (1, 79, 406), (1, 80, 391), (1, 81, 377), (1, 82, 362), (1, 83, 350), (1, 84, 337), (1, 85, 326), (1, 86, 315), (1, 87, 13365)]
  | 6 => [(0, 87, 1149426), (0, 99, -1010102), (1, 87, -13062), (1, 88, 294), (1, 89, 284), (1, 90, 274), (1, 91, 265), (1, 92, 257), (1, 93, 249), (1, 94, 241), (1, 95, 233), (1, 96, 226), (1, 97, 220), (1, 98, 212), (1, 99, 10307)]
  | 7 => [(0, 99, 1010102), (0, 111, -900901), (1, 99, -10102), (1, 100, 202), (1, 101, 193), (1, 102, 188), (1, 103, 184), (1, 104, 177), (1, 105, 174), (1, 106, 167), (1, 107, 163), (1, 108, 160), (1, 109, 153), (1, 110, 151), (1, 111, 8190)]
  | 8 => [(0, 111, 900901), (0, 126, -793651), (1, 111, -8043), (1, 112, 141), (1, 113, 139), (1, 114, 136), (1, 115, 130), (1, 116, 129), (1, 117, 125), (1, 118, 122), (1, 119, 118), (1, 120, 116), (1, 121, 113), (1, 122, 110), (1, 123, 107), (1, 124, 105), (1, 125, 103), (1, 126, 6349)]
  | n => recip188 3 n false
theorem r3UpLit_eq (i : ℕ) : r3UpLit i = recip188 3 i false := by
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | n + 9 => rfl

private def ker0Low : ChenCoarse.Spline := [(0, 10, 0), (0, 167, -1782333181), (1, 42, 144246883), (1, 43, -12824160), (1, 44, -11447500), (1, 45, -10252864), (1, 46, -9211760), (1, 47, -8300164), (1, 48, -7498902), (1, 49, -6792088), (1, 50, -6166175), (1, 51, -5610330), (1, 52, -5115156), (1, 53, -4672707), (1, 54, -4276452), (1, 55, -3920569), (1, 56, -3600003), (1, 57, -3310990), (1, 58, -3049550), (1, 59, -2812717), (1, 60, -2597753), (1, 61, -2402162), (1, 62, -2224008), (1, 63, -2061360), (1, 64, -1912785), (1, 65, -1776669), (1, 66, -1651961), (1, 67, -1537376), (1, 68, -1432118), (1, 69, -1335141), (1, 70, -1245806), (1, 71, -1163287), (1, 72, -1087188), (1, 73, -1016626), (1, 74, -951429), (1, 75, -890942), (1, 76, -834810), (1, 77, -782718), (1, 78, -734263), (1, 79, -689175), (1, 80, -647175), (1, 81, -608082), (1, 82, -571582), (1, 83, -537516), (1, 84, -501135), (1, 85, -450334), (1, 86, -401090), (1, 87, -357537), (1, 88, -318909), (1, 89, -284708), (1, 90, -254325), (1, 91, -227279), (1, 92, -203188), (1, 93, -181780), (1, 94, -162609), (1, 95, -145514), (1, 96, -130235), (1, 97, -116577), (1, 98, -104342), (1, 99, -93400), (1, 100, -83549), (1, 101, -74765), (1, 102, -66866), (1, 103, -59808), (1, 104, -53479), (1, 105, -47724), (1, 106, -42637), (1, 107, -38057), (1, 108, -33902), (1, 109, -30239), (1, 110, -26910), (1, 111, -23917), (1, 112, -21274), (1, 113, -18880), (1, 114, -16740), (1, 115, -14802), (1, 116, -13111), (1, 117, -11557), (1, 118, -10214), (1, 119, -8991), (1, 120, -7876), (1, 121, -6961), (1, 122, -6096), (1, 123, -5327), (1, 124, -4664), (1, 125, -4079), (1, 126, -3571), (1, 127, -3144), (1, 128, -2699), (1, 129, -2392), (1, 130, -2080), (1, 131, -1813), (1, 132, -1590), (1, 133, -1387), (1, 134, -1206), (1, 135, -1053), (1, 136, -942), (1, 137, -767), (1, 138, -703), (1, 139, -621), (1, 140, -523), (1, 141, -464), (1, 142, -399), (1, 143, -354), (1, 144, -290), (1, 145, -268), (1, 146, -215), (1, 147, -194), (1, 148, -181), (1, 149, -142), (1, 150, -121), (1, 151, -109), (1, 152, -100), (1, 153, -80), (1, 154, -69), (1, 155, -69), (1, 156, -41), (1, 157, -41), (1, 158, -40), (1, 159, -31), (1, 160, -14), (1, 161, -55), (1, 162, 4), (1, 163, 4), (1, 164, -54), (1, 165, -11), (1, 166, 3), (1, 167, 345)]
private theorem ker0Low_eq : kernel188 0 true = ker0Low := by decide +kernel
private def ker1Low : ChenCoarse.Spline := [(0, 13, 0), (0, 167, -1386188255), (1, 54, 88163248), (1, 55, -6187592), (1, 56, -5659449), (1, 57, -5187341), (1, 58, -4763962), (1, 59, -4383408), (1, 60, -4040267), (1, 61, -3730212), (1, 62, -3449387), (1, 63, -3194488), (1, 64, -2962517), (1, 65, -2751191), (1, 66, -2558172), (1, 67, -2381606), (1, 68, -2219835), (1, 69, -2071367), (1, 70, -1934904), (1, 71, -1809229), (1, 72, -1693342), (1, 73, -1586440), (1, 74, -1487607), (1, 75, -1396111), (1, 76, -1311346), (1, 77, -1232722), (1, 78, -1159682), (1, 79, -1091759), (1, 80, -1028577), (1, 81, -969659), (1, 82, -914790), (1, 83, -863530), (1, 84, -815641), (1, 85, -770894), (1, 86, -728956), (1, 87, -689756), (1, 88, -652932), (1, 89, -618458), (1, 90, -586054), (1, 91, -555595), (1, 92, -527007), (1, 93, -500088), (1, 94, -474723), (1, 95, -450889), (1, 96, -428353), (1, 97, -407171), (1, 98, -387103), (1, 99, -368222), (1, 100, -350355), (1, 101, -333449), (1, 102, -317471), (1, 103, -302340), (1, 104, -288062), (1, 105, -274477), (1, 106, -261646), (1, 107, -249453), (1, 108, -236213), (1, 109, -217325), (1, 110, -198571), (1, 111, -181529), (1, 112, -166018), (1, 113, -151883), (1, 114, -139063), (1, 115, -127328), (1, 116, -116657), (1, 117, -106888), (1, 118, -97964), (1, 119, -89837), (1, 120, -82364), (1, 121, -75553), (1, 122, -69276), (1, 123, -63556), (1, 124, -58310), (1, 125, -53491), (1, 126, -49079), (1, 127, -45023), (1, 128, -41287), (1, 129, -37873), (1, 130, -34727), (1, 131, -31847), (1, 132, -29192), (1, 133, -26758), (1, 134, -24535), (1, 135, -22443), (1, 136, -20571), (1, 137, -18818), (1, 138, -17224), (1, 139, -15749), (1, 140, -14403), (1, 141, -13159), (1, 142, -12016), (1, 143, -10951), (1, 144, -10007), (1, 145, -9125), (1, 146, -8296), (1, 147, -7569), (1, 148, -6861), (1, 149, -6263), (1, 150, -5651), (1, 151, -5155), (1, 152, -4670), (1, 153, -4224), (1, 154, -3823), (1, 155, -3444), (1, 156, -3147), (1, 157, -2818), (1, 158, -2539), (1, 159, -2298), (1, 160, -2066), (1, 161, -1863), (1, 162, -1673), (1, 163, -1529), (1, 164, -1356), (1, 165, -1225), (1, 166, -1094), (1, 167, -9484)]
private theorem ker1Low_eq : kernel188 1 true = ker1Low := by decide +kernel
private def ker0Up : ChenCoarse.Spline := [(0, 10, 13333333334), (0, 167, -1782488855), (1, 10, -1212121212), (1, 11, 202020202), (1, 12, 155400155), (1, 13, 122100122), (1, 14, 97680098), (1, 15, 79365080), (1, 16, 65359476), (1, 17, 54466232), (1, 18, 45866299), (1, 19, 38986355), (1, 20, 33416876), (1, 21, 28860028), (1, 22, 25095678), (1, 23, 21958717), (1, 24, 19323672), (1, 25, 17094017), (1, 26, 15194681), (1, 27, 13566681), (1, 28, 12163231), (1, 29, 10946907), (1, 30, 9887529), (1, 31, 8960574), (1, 32, 8145976), (1, 33, 7427213), (1, 34, 6790595), (1, 35, 6224712), (1, 36, 5720006), (1, 37, 5268426), (1, 38, 4863163), (1, 39, 4498426), (1, 40, 4169272), (1, 41, 3871467), (1, 42, 3601365), (1, 43, 3355818), (1, 44, 3132095), (1, 45, 2927830), (1, 46, 2740946), (1, 47, 2569637), (1, 48, 2412313), (1, 49, 2267573), (1, 50, 2134187), (1, 51, 2011062), (1, 52, 1897226), (1, 53, 1791826), (1, 54, 1694090), (1, 55, 1603334), (1, 56, 1518950), (1, 57, 1440382), (1, 58, 1367143), (1, 59, 1298786), (1, 60, 1234910), (1, 61, 1175158), (1, 62, 1119197), (1, 63, 2212401), (1, 64, 3100938), (1, 65, 2776409), (1, 66, 2490302), (1, 67, 2237572), (1, 68, 2013446), (1, 69, 1814413), (1, 70, 1637260), (1, 71, 1479114), (1, 72, 1337744), (1, 73, 1211078), (1, 74, 1097464), (1, 75, 995298), (1, 76, 903345), (1, 77, 820429), (1, 78, 745543), (1, 79, 677869), (1, 80, 616583), (1, 81, 561112), (1, 82, 510648), (1, 83, 464917), (1, 84, 423333), (1, 85, 385449), (1, 86, 350978), (1, 87, 319542), (1, 88, 290868), (1, 89, 264700), (1, 90, 240735), (1, 91, 218855), (1, 92, 198879), (1, 93, 180559), (1, 94, 163812), (1, 95, 148401), (1, 96, 134355), (1, 97, 121425), (1, 98, 109570), (1, 99, 98737), (1, 100, 88715), (1, 101, 79557), (1, 102, 71219), (1, 103, 63423), (1, 104, 56327), (1, 105, 49865), (1, 106, 43982), (1, 107, 38858), (1, 108, 34290), (1, 109, 30288), (1, 110, 26768), (1, 111, 23609), (1, 112, 20895), (1, 113, 18426), (1, 114, 16300), (1, 115, 14383), (1, 116, 12705), (1, 117, 11216), (1, 118, 9882), (1, 119, 8735), (1, 120, 7680), (1, 121, 6770), (1, 122, 5976), (1, 123, 5262), (1, 124, 4623), (1, 125, 4059), (1, 126, 3575), (1, 127, 3145), (1, 128, 2733), (1, 129, 2413), (1, 130, 2093), (1, 131, 1843), (1, 132, 1622), (1, 133, 1425), (1, 134, 1207), (1, 135, 1082), (1, 136, 951), (1, 137, 795), (1, 138, 701), (1, 139, 610), (1, 140, 522), (1, 141, 473), (1, 142, 388), (1, 143, 343), (1, 144, 299), (1, 145, 266), (1, 146, 207), (1, 147, 201), (1, 148, 161), (1, 149, 151), (1, 150, 111), (1, 151, 118), (1, 152, 90), (1, 153, 79), (1, 154, 60), (1, 155, 77), (1, 156, 40), (1, 157, 33), (1, 158, 47), (1, 159, 22), (1, 160, 22), (1, 161, 46), (1, 162, -4), (1, 163, -4), (1, 164, 60), (1, 165, 4), (1, 166, -4), (1, 167, -381)]
private theorem ker0Up_eq : kernel188 0 false = ker0Up := by decide +kernel
private def ker1Up : ChenCoarse.Spline := [(0, 13, 10256410257), (0, 167, -1386449701), (1, 13, -732600733), (1, 14, 97680098), (1, 15, 79365080), (1, 16, 65359476), (1, 17, 54466232), (1, 18, 45866299), (1, 19, 38986355), (1, 20, 33416876), (1, 21, 28860028), (1, 22, 25095678), (1, 23, 21958717), (1, 24, 19323672), (1, 25, 17094017), (1, 26, 15194681), (1, 27, 13566681), (1, 28, 12163231), (1, 29, 10946907), (1, 30, 9887529), (1, 31, 8960574), (1, 32, 8145976), (1, 33, 7427213), (1, 34, 6790595), (1, 35, 6224712), (1, 36, 5720006), (1, 37, 5268426), (1, 38, 4863163), (1, 39, 4498426), (1, 40, 4169272), (1, 41, 3871467), (1, 42, 3601365), (1, 43, 3355818), (1, 44, 3132095), (1, 45, 2927830), (1, 46, 2740946), (1, 47, 2569637), (1, 48, 2412313), (1, 49, 2267573), (1, 50, 2134187), (1, 51, 2011062), (1, 52, 1897226), (1, 53, 1791826), (1, 54, 1694090), (1, 55, 1603334), (1, 56, 1518950), (1, 57, 1440382), (1, 58, 1367143), (1, 59, 1298786), (1, 60, 1234910), (1, 61, 1175158), (1, 62, 1119197), (1, 63, 1066735), (1, 64, 1017501), (1, 65, 971251), (1, 66, 927762), (1, 67, 886831), (1, 68, 848274), (1, 69, 811919), (1, 70, 777613), (1, 71, 745211), (1, 72, 714588), (1, 73, 685616), (1, 74, 658193), (1, 75, 632211), (1, 76, 607580), (1, 77, 584211), (1, 78, 562026), (1, 79, 540949), (1, 80, 520915), (1, 81, 1046654), (1, 82, 1494976), (1, 83, 1371170), (1, 84, 1258980), (1, 85, 1157264), (1, 86, 1064853), (1, 87, 980703), (1, 88, 903988), (1, 89, 834006), (1, 90, 770055), (1, 91, 711482), (1, 92, 657820), (1, 93, 608629), (1, 94, 563386), (1, 95, 521838), (1, 96, 483593), (1, 97, 448370), (1, 98, 415872), (1, 99, 385890), (1, 100, 358190), (1, 101, 332610), (1, 102, 308902), (1, 103, 286991), (1, 104, 266717), (1, 105, 247846), (1, 106, 230367), (1, 107, 214180), (1, 108, 199120), (1, 109, 185123), (1, 110, 172105), (1, 111, 160021), (1, 112, 148739), (1, 113, 138251), (1, 114, 128501), (1, 115, 119362), (1, 116, 110875), (1, 117, 102938), (1, 118, 95571), (1, 119, 88659), (1, 120, 82228), (1, 121, 76230), (1, 122, 70565), (1, 123, 65342), (1, 124, 60423), (1, 125, 55843), (1, 126, 51532), (1, 127, 47541), (1, 128, 43771), (1, 129, 40257), (1, 130, 36964), (1, 131, 33921), (1, 132, 31012), (1, 133, 28317), (1, 134, 25792), (1, 135, 23457), (1, 136, 21260), (1, 137, 19302), (1, 138, 17540), (1, 139, 15890), (1, 140, 14453), (1, 141, 13108), (1, 142, 11917), (1, 143, 10799), (1, 144, 9831), (1, 145, 8898), (1, 146, 8100), (1, 147, 7350), (1, 148, 6675), (1, 149, 6060), (1, 150, 5499), (1, 151, 4977), (1, 152, 4533), (1, 153, 4105), (1, 154, 3709), (1, 155, 3371), (1, 156, 3053), (1, 157, 2775), (1, 158, 2513), (1, 159, 2258), (1, 160, 2059), (1, 161, 1855), (1, 162, 1683), (1, 163, 1512), (1, 164, 1382), (1, 165, 1227), (1, 166, 1118), (1, 167, 9528)]
private theorem ker1Up_eq : kernel188 1 false = ker1Up := by decide +kernel

mutual
def evalPT833 (gs : ℕ → ChenCoarse.Spline) : ChenCoarse.PT → ChenCoarse.Spline
  | ChenCoarse.PT.leaf w => [(0, 0, w)]
  | ChenCoarse.PT.node cs => evalPTList833 gs cs
def evalPTList833 (gs : ℕ → ChenCoarse.Spline) : ChenCoarse.PTList → ChenCoarse.Spline
  | ChenCoarse.PTList.nil => []
  | ChenCoarse.PTList.cons b t rest => ChenCoarse.mergePoly (ChenCoarse.convList (evalPT833 gs t) (gs b) 833 5) (evalPTList833 gs rest)
end

def evalWeightedSum833 (gs : ℕ → ChenCoarse.Spline) (f : ℕ → ℕ → ℤ) (xs : List (ℤ × List ℕ)) : ℤ :=
  xs.foldl (fun acc p => acc + p.1 * ChenCoarse.evalPoly f (p.2.foldl (fun q i => ChenCoarse.convList q (gs i) 833 5) ChenCoarse.initPoly)) 0

private theorem foldl_add_init14 {α : Type} (g : α → ℤ) (xs : List α) (a : ℤ) :
    xs.foldl (fun acc x => acc + g x) a = a + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, zero_add]; rw [ih (a + g x), ih (g x), Int.add_assoc]

private theorem evalWeightedSum833_append (gs : ℕ → ChenCoarse.Spline) (f : ℕ → ℕ → ℤ) (xs ys : List (ℤ × List ℕ)) :
    evalWeightedSum833 gs f (xs ++ ys) = evalWeightedSum833 gs f xs + evalWeightedSum833 gs f ys := by
  unfold evalWeightedSum833; rw [List.foldl_append, foldl_add_init14]

private theorem evalPoly_evalPT833_R (gs : ℕ → ChenCoarse.Spline) (t : ChenCoarse.PT) (f : ℕ → ℕ → ℤ) :
    ChenCoarse.evalPoly f (evalPT833 gs t) = evalWeightedSum833 gs f (ChenCoarse.ptExpandR t) := by
  have hstep : ∀ (b : ℕ) (xs : List (ℤ × List ℕ)) (g : ℕ → ℕ → ℤ),
      evalWeightedSum833 gs (fun i j => ChenCoarse.evalPoly (fun e a => if 5 * (j + a) < 833 then g (i + e) (j + a) else 0) (gs b)) xs =
        evalWeightedSum833 gs g (xs.map (fun p => (p.1, p.2 ++ [b]))) := by
    intro b xs g; unfold evalWeightedSum833
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons, zero_add]
      rw [foldl_add_init14 (fun x : ℤ × List ℕ => x.1 * ChenCoarse.evalPoly (fun i j => ChenCoarse.evalPoly (fun e a => if 5 * (j + a) < 833 then g (i + e) (j + a) else 0) (gs b)) (x.2.foldl (fun q i => ChenCoarse.convList q (gs i) 833 5) ChenCoarse.initPoly))]
      rw [foldl_add_init14 (fun x : ℤ × List ℕ => x.1 * ChenCoarse.evalPoly g (x.2.foldl (fun q i => ChenCoarse.convList q (gs i) 833 5) ChenCoarse.initPoly))]
      rw [ih]; congr 1; congr 1; rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rw [ChenCoarse.evalPoly_convList, ChenCoarse.evalPoly_swap]
  revert f
  refine ChenCoarse.PT.rec (motive_1 := fun t => ∀ f, ChenCoarse.evalPoly f (evalPT833 gs t) = evalWeightedSum833 gs f (ChenCoarse.ptExpandR t))
    (motive_2 := fun cs => ∀ f, ChenCoarse.evalPoly f (evalPTList833 gs cs) = evalWeightedSum833 gs f (ChenCoarse.ptExpandRList cs))
    ?_ ?_ ?_ ?_ t
  · intro w f; simp [evalPT833, ChenCoarse.ptExpandR, evalWeightedSum833, ChenCoarse.evalPoly, ChenCoarse.initPoly]
  · intro cs ih f; exact ih f
  · intro f; rfl
  · intro b t rest iht ihr f
    simp only [evalPTList833, ChenCoarse.ptExpandRList, ChenCoarse.evalPoly_mergePoly, evalWeightedSum833_append, ihr]
    congr 1; rw [ChenCoarse.evalPoly_convList, ChenCoarse.evalPoly_swap, iht, hstep]

def directGroupWeighted (rs : List Row) : List (ℤ × List ℕ) :=
  rs.map (fun r => (r.2.2 * Int.ofNat (6 / mf14 r.1), r.1))

private theorem directGroup_sum_eq (rs : List Row) (k q : ℕ) (low : Bool)
    (gs : ℕ → ChenCoarse.Spline) (ker : ChenCoarse.Spline) (t : ChenCoarse.PT) (dval : ℤ)
    (hgs : ∀ i, gs i = recip188 3 i low)
    (hker : kernel188 q low = ker)
    (hrs : rs.all (fun r => decide (r.1.length + 1 = k ∧ r.2.1 = q ∧ decide (0 < r.2.2) = low ∧ mf14 r.1 ∣ 6)) = true)
    (hexp : directGroupWeighted rs = ChenCoarse.ptExpandR t)
    (heval : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 gs t) ker 833 5) 833 5 k = dval) :
    (rs.map directRowCert188).sum =
      mkRat dval (60000 * (5 ^ (2 * k - 1) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.precision ^ k)) := by
  rw [← heval, ChenCoarse.dotList_eq_evalPoly, ChenCoarse.evalPoly_convList, ChenCoarse.evalPoly_swap, evalPoly_evalPT833_R, ← hexp]
  set D : ℕ := 5 ^ (2 * k - 1) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.precision ^ k
  set fk : ℕ → ℕ → ℤ := fun i j => ChenCoarse.evalPoly (fun e a => if 5 * (j + a) < 833 then Int.ofNat (ChenCoarse.moment 833 5 k (i + e) (j + a)) else 0) ker
  have hfold : ∀ (ls : List Row),
      (∀ r ∈ ls, r.1.length + 1 = k ∧ r.2.1 = q ∧ decide (0 < r.2.2) = low ∧ mf14 r.1 ∣ 6) →
      (ls.map directRowCert188).sum = mkRat (evalWeightedSum833 gs fk (directGroupWeighted ls)) (60000 * D) := by
    intro ls; induction ls with
    | nil => intro _; simp [directGroupWeighted, evalWeightedSum833, mkRat]
    | cons r rest ih =>
      intro hall
      rcases hall r List.mem_cons_self with ⟨hlen, hq, hlow, hdvd⟩
      have hih := ih (fun x hx => hall x (List.mem_cons_of_mem r hx))
      simp only [List.map_cons, List.sum_cons, directGroupWeighted, evalWeightedSum833, List.foldl_cons, zero_add]
      rw [foldl_add_init14, hih]
      change directRowCert188 r + mkRat _ (60000 * D) = mkRat (_ + evalWeightedSum833 gs fk (directGroupWeighted rest)) (60000 * D)
      simp only [Rat.mkRat_eq_div, Int.cast_add, add_div]
      congr 1
      rcases r with ⟨v, rq, rw_val⟩
      dsimp only at hlen hq hlow hdvd ⊢
      subst hq
      unfold directRowCert188 ChenCoarse.calcAtList
      simp only [hlow, hker, List.length_append, List.length_map, List.length_singleton, hlen]
      have hmap_gs : v.map (fun i => recip188 3 i low) = v.map gs := List.map_congr_left (fun i _ => (hgs i).symm)
      rw [hmap_gs, List.foldl_append, List.foldl_map]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ChenCoarse.dotList_eq_evalPoly, ChenCoarse.evalPoly_convList, ChenCoarse.evalPoly_swap]
      change mkRat rw_val (10000 * mf14 v) * mkRat (ChenCoarse.evalPoly fk _) D = _
      simp only [Rat.mkRat_eq_div]
      push_cast
      have hmf0 : (mf14 v : ℚ) ≠ 0 := by
        intro hz; have hm0 : mf14 v = 0 := by exact_mod_cast hz
        rw [hm0, zero_dvd_iff] at hdvd; omega
      have h6 : ((6 / mf14 v : ℕ) : ℚ) * (mf14 v : ℚ) = 6 := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [div_mul_div_comm]
      have hnum : (rw_val : ℚ) * (6 / (mf14 v : ℚ)) = (rw_val : ℚ) * (Int.ofNat (6 / mf14 v) : ℚ) := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        rw [← h6]; field_simp [hmf0]
      have h1 : (rw_val : ℚ) * (ChenCoarse.evalPoly fk (List.foldl (fun q i => ChenCoarse.convList q (gs i) 833 5) ChenCoarse.initPoly v) : ℚ) /
          ((10000 * (mf14 v : ℚ)) * (D : ℚ)) =
          ((rw_val : ℚ) * (6 / (mf14 v : ℚ))) * (ChenCoarse.evalPoly fk (List.foldl (fun q i => ChenCoarse.convList q (gs i) 833 5) ChenCoarse.initPoly v) : ℚ) /
          (60000 * (D : ℚ)) := by field_simp [hmf0]; ring
      rw [h1, hnum]
  exact hfold rs (fun r hr => of_decide_eq_true (List.all_eq_true.mp hrs r hr))

private theorem mkRat_ge_of_int188 (lo dval : ℤ) (den : ℕ) (hden : 0 < den)
    (h : lo * (den : ℤ) ≤ dval * 1000000000000) :
    (lo : ℚ) / 1000000000000 ≤ mkRat dval den := by
  rw [Rat.mkRat_eq_div]
  have hdq : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [div_le_div_iff₀ (by decide) hdq]
  have hq : (lo : ℚ) * (den : ℚ) ≤ (dval : ℚ) * 1000000000000 := by exact_mod_cast h
  linarith

private def dtree0 : ChenCoarse.PT := (ChenCoarse.PT.leaf (41814))
private theorem dexp_0 : directGroupWeighted directGroup0 = ChenCoarse.ptExpandR dtree0 := by decide +kernel
private theorem deval_0 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3LowLit dtree0) ker0Low 833 5) 833 5 1 = (372632427003330 : ℤ) := by decide +kernel
private theorem dgroup_0_ge : ((12421080900111 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup0.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup0 1 0 true r3LowLit ker0Low dtree0 (372632427003330) r3LowLit_eq ker0Low_eq (by decide +kernel) dexp_0 deval_0]
  exact mkRat_ge_of_int188 (12421080900111) (372632427003330) 30000000000000 (by decide) (by decide +kernel)

private def dtree1 : ChenCoarse.PT := (ChenCoarse.PT.leaf (18174))
private theorem dexp_1 : directGroupWeighted directGroup1 = ChenCoarse.ptExpandR dtree1 := by decide +kernel
private theorem deval_1 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3LowLit dtree1) ker1Low 833 5) 833 5 1 = (125962582007418 : ℤ) := by decide +kernel
private theorem dgroup_1_ge : ((4198752733580 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup1.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup1 1 1 true r3LowLit ker1Low dtree1 (125962582007418) r3LowLit_eq ker1Low_eq (by decide +kernel) dexp_1 deval_1]
  exact mkRat_ge_of_int188 (4198752733580) (125962582007418) 30000000000000 (by decide) (by decide +kernel)

private def dtree2 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-29904)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-34446)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (-39138)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (-33972)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (-30000)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (-26028)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (-19890)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.leaf (-15720)) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.leaf (-11922)) ChenCoarse.PTList.nil))))))))))
private theorem dexp_2 : directGroupWeighted directGroup2 = ChenCoarse.ptExpandR dtree2 := by decide +kernel
private theorem deval_2 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3UpLit dtree2) ker0Up 833 5) 833 5 2 = (-7285922963566098817716072 : ℤ) := by decide +kernel
private theorem dgroup_2_ge : ((-16190939919036 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup2.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup2 2 0 false r3UpLit ker0Up dtree2 (-7285922963566098817716072) r3UpLit_eq ker0Up_eq (by decide +kernel) dexp_2 deval_2]
  exact mkRat_ge_of_int188 (-16190939919036) (-7285922963566098817716072) 450000000000000000000000 (by decide) (by decide +kernel)

private def dtree3 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-9834)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (-966)) ChenCoarse.PTList.nil)))
private theorem dexp_3 : directGroupWeighted directGroup3 = ChenCoarse.ptExpandR dtree3 := by decide +kernel
private theorem deval_3 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3UpLit dtree3) ker1Up 833 5) 833 5 2 = (-236802645974869881724968 : ℤ) := by decide +kernel
private theorem dgroup_3_ge : ((-526228102167 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup3.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup3 2 1 false r3UpLit ker1Up dtree3 (-236802645974869881724968) r3UpLit_eq ker1Up_eq (by decide +kernel) dexp_3 deval_3]
  exact mkRat_ge_of_int188 (-526228102167) (-236802645974869881724968) 450000000000000000000000 (by decide) (by decide +kernel)

private def dtree4 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8991)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (22524)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (13896)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (27216)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (24390)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (10107)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (22050)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (18252)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (14082)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (3975)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (18078)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (14280)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (10110)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (3972)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (14106)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (10308)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (6132)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7974)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4170)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))))))
private theorem dexp_4 : directGroupWeighted directGroup4 = ChenCoarse.ptExpandR dtree4 := by decide +kernel
private theorem deval_4 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3LowLit dtree4) ker0Low 833 5) 833 5 3 = (93891698053824561419865066063600456 : ℤ) := by decide +kernel
private theorem dgroup_4_ge : ((4172964357947 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup4.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup4 3 0 true r3LowLit ker0Low dtree4 (93891698053824561419865066063600456) r3LowLit_eq ker0Low_eq (by decide +kernel) dexp_4 deval_4]
  exact mkRat_ge_of_int188 (4172964357947) (93891698053824561419865066063600456) 22500000000000000000000000000000000 (by decide) (by decide +kernel)

private def dtree5 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (384)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))
private theorem dexp_5 : directGroupWeighted directGroup5 = ChenCoarse.ptExpandR dtree5 := by decide +kernel
private theorem deval_5 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3LowLit dtree5) ker1Low 833 5) 833 5 3 = (78382792736002884570191736310656 : ℤ) := by decide +kernel
private theorem dgroup_5_ge : ((3483679677 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup5.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup5 3 1 true r3LowLit ker1Low dtree5 (78382792736002884570191736310656) r3LowLit_eq ker1Low_eq (by decide +kernel) dexp_5 deval_5]
  exact mkRat_ge_of_int188 (3483679677) (78382792736002884570191736310656) 22500000000000000000000000000000000 (by decide) (by decide +kernel)

private def dtree6 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-1118)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-5415)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-7935)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-2351)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-7650)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-15372)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-6690)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-6135)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-4494)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (-820)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-5973)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-9042)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-3252)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-6132)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (-2334)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-4161)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-4518)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (-1092)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))))
private theorem dexp_6 : directGroupWeighted directGroup6 = ChenCoarse.ptExpandR dtree6 := by decide +kernel
private theorem deval_6 : ChenCoarse.dotList (ChenCoarse.convList (evalPT833 r3UpLit dtree6) ker0Up 833 5) 833 5 4 = (-1337964453795936039754728615463537878691438168 : ℤ) := by decide +kernel
private theorem dgroup_6_ge : ((-566334160337 : ℤ) : ℚ) / 1000000000000 ≤ (directGroup6.map directRowCert188).sum := by
  rw [directGroup_sum_eq directGroup6 4 0 false r3UpLit ker0Up dtree6 (-1337964453795936039754728615463537878691438168) r3UpLit_eq ker0Up_eq (by decide +kernel) dexp_6 deval_6]
  exact mkRat_ge_of_int188 (-566334160337) (-1337964453795936039754728615463537878691438168) 2362500000000000000000000000000000000000000000 (by decide) (by decide +kernel)

private theorem add_div_1e12_ge {a b : ℤ} {x y : ℚ}
    (h1 : ((a : ℤ) : ℚ) / 1000000000000 ≤ x)
    (h2 : ((b : ℤ) : ℚ) / 1000000000000 ≤ y) :
    ((a + b : ℤ) : ℚ) / 1000000000000 ≤ x + y := by
  push_cast; rw [add_div]; exact add_le_add h1 h2

theorem directCert188_ge : (3512779489 : ℚ) / 1000000000 ≤ directCert188 := by
  have hsplit : directCert188 = (directGroup0.map directRowCert188).sum + (directGroup1.map directRowCert188).sum + (directGroup2.map directRowCert188).sum + (directGroup3.map directRowCert188).sum + (directGroup4.map directRowCert188).sum + (directGroup5.map directRowCert188).sum + (directGroup6.map directRowCert188).sum := by
    unfold directCert188 weightTable; simp only [List.map_append, List.sum_append]
  have htot := (add_div_1e12_ge (add_div_1e12_ge (add_div_1e12_ge (add_div_1e12_ge (add_div_1e12_ge (add_div_1e12_ge dgroup_0_ge dgroup_1_ge) dgroup_2_ge) dgroup_3_ge) dgroup_4_ge) dgroup_5_ge) dgroup_6_ge)
  have hnum : (3512779489 : ℚ) / 1000000000 ≤ ((((12421080900111 : ℤ) + (4198752733580 : ℤ) + (-16190939919036 : ℤ) + (-526228102167 : ℤ) + (4172964357947 : ℤ) + (3483679677 : ℤ) + (-566334160337 : ℤ) : ℤ)) : ℚ) / 1000000000000 := by decide +kernel
  rw [hsplit]; exact hnum.trans htot

def weightedPosBoxesFast14 (k : ℕ) : List (ℤ × List ℕ) :=
  (switchBoxesOfRank14 k).filterMap (fun v =>
    let w := weightIntFast v
    if 0 < w then some (w * Int.ofNat (ChenCoarse.fact k / mf14 v), v) else none)

private theorem switchRankAcc14_eq_evalWeightedSum (k : ℕ) :
    switchRankAcc14 k = ChenCoarse.evalWeightedSum recip9Lit14
      (fun i j => Int.ofNat (ChenCoarse.moment 1000 9 k i j)) (weightedPosBoxesFast14 k) := by
  unfold switchRankAcc14 weightedPosBoxesFast14 ChenCoarse.evalWeightedSum
  simp_rw [weightIntFast_eq]
  generalize switchBoxesOfRank14 k = bs
  induction bs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons, List.filterMap_cons, zero_add]
    by_cases hw : 0 < weightInt v
    · have hsw : switchBoxInt14 k v = weightInt v * Int.ofNat (ChenCoarse.fact k / mf14 v) * ChenCoarse.dotList (boxPoly14 v) 1000 9 k := by
        simp [switchBoxInt14, hw]
      simp only [hw, ite_true, List.foldl_cons, zero_add]
      rw [foldl_add_init14 (switchBoxInt14 k) vs (switchBoxInt14 k v),
          foldl_add_init14 (fun p : ℤ × List ℕ => p.1 * ChenCoarse.evalPoly (fun i j => Int.ofNat (ChenCoarse.moment 1000 9 k i j))
            (p.2.foldl (fun q i => ChenCoarse.convList q (recip9Lit14 i) 1000 9) ChenCoarse.initPoly))]
      rw [ih, hsw]; congr 1
      rw [ChenCoarse.dotList_eq_evalPoly, boxPoly14]
      have hb : (fun p i => ChenCoarse.convList p (recip188 9 i false) 1000 9) =
          (fun p i => ChenCoarse.convList p (recip9Lit14 i) 1000 9) := by
        funext p i; rw [recip9Lit14_eq]
      rw [hb]
    · have hsw : switchBoxInt14 k v = 0 := by simp [switchBoxInt14, hw]
      rw [hsw]; simp only [hw, ite_false]; exact ih

private theorem switchRankAcc14_of_PT_R (k : ℕ) (t : ChenCoarse.PT) (val : ℤ)
    (hexp : weightedPosBoxesFast14 k = ChenCoarse.ptExpandR t)
    (heval : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 t) 1000 9 k = val) :
    switchRankAcc14 k = val := by
  rw [switchRankAcc14_eq_evalWeightedSum, hexp, ← ChenCoarse.evalPoly_evalPT_R, ← ChenCoarse.dotList_eq_evalPoly, heval]

private theorem switchRankAcc14_of_PT_R_list (k : ℕ) (ts : List ChenCoarse.PT) (val : ℤ)
    (hexp : weightedPosBoxesFast14 k = (ts.map ChenCoarse.ptExpandR).flatten)
    (heval : (ts.map (fun t => ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 t) 1000 9 k)).sum = val) :
    switchRankAcc14 k = val := by
  rw [switchRankAcc14_eq_evalWeightedSum, hexp]
  have hsum : ∀ (ls : List ChenCoarse.PT),
      ChenCoarse.evalWeightedSum recip9Lit14 (fun i j => Int.ofNat (ChenCoarse.moment 1000 9 k i j))
        ((ls.map ChenCoarse.ptExpandR).flatten) =
      (ls.map (fun t => ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 t) 1000 9 k)).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons]
      rw [ChenCoarse.evalWeightedSum_append, ih, ← ChenCoarse.evalPoly_evalPT_R, ← ChenCoarse.dotList_eq_evalPoly]
  rw [hsum ts, heval]

private theorem switchRankCert14_le_of_int (k : ℕ) (acc cap : ℤ)
    (hacc : switchRankAcc14 k = acc)
    (hpos : 0 < 10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k)
    (hle : 20000000000000 * acc ≤
      2499 * ((10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k : ℕ) : ℤ) * cap) :
    switchRankCert14 k ≤ ((cap : ℤ) : ℚ) / 1000000000 := by
  unfold switchRankCert14; rw [hacc]
  have hth : (4 : ℚ) / thetaRat = 20000 / 2499 := by unfold thetaRat; decide +kernel
  rw [hth, Rat.mkRat_eq_div, div_mul_div_comm]
  set D : ℕ := 10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k
  have hDq : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hpos
  have hden : (0 : ℚ) < (2499 : ℚ) * (D : ℚ) := mul_pos (by decide) hDq
  rw [div_le_div_iff₀ hden (by decide)]
  have hq : (20000000000000 : ℚ) * (acc : ℚ) ≤ 2499 * (D : ℚ) * (cap : ℚ) := by exact_mod_cast hle
  linarith

private theorem switchRankCert14_zero_of_empty (k : ℕ) (h : weightedPosBoxesFast14 k = []) :
    switchRankCert14 k ≤ ((0 : ℤ) : ℚ) / 1000000000 := by
  have hacc : switchRankAcc14 k = 0 := by
    rw [switchRankAcc14_eq_evalWeightedSum, h]; rfl
  unfold switchRankCert14; rw [hacc]; simp [mkRat]

private def tree2 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.leaf (19996)) (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.leaf (9998)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private theorem exp_2 : weightedPosBoxesFast14 2 = ChenCoarse.ptExpandR tree2 := by decide +kernel
private theorem eval_2 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree2) 1000 9 2 = (1009055814000573044044 : ℤ) := by decide +kernel
private theorem switchRankAcc14_2 : switchRankAcc14 2 = (1009055814000573044044 : ℤ) := switchRankAcc14_of_PT_R 2 tree2 (1009055814000573044044) exp_2 eval_2
private theorem switchRankCert14_2_le : switchRankCert14 2 ≤ ((1025717216 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 2 (1009055814000573044044) (1025717216) switchRankAcc14_2 (by decide +kernel) (by decide +kernel)

private def tree3_0 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (12456)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.leaf (8313)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (5058)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (8127)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.leaf (10212)) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.leaf (4037)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (10104)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (18240)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (24378)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.leaf (14274)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (18066)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (22038)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (28176)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (13008)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (14994)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (16980)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (14070)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (10104)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (14268)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (18240)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (24378)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (14094)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (18066)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (22038)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (19884)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (26016)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (29988)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5955)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7854)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (9942)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (13008)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (3966)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (10098)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (14070)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.leaf (10104)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (10296)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (14268)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (18240)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (7962)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (14094)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (18066)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (15708)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (19884)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (26016)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11910)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (15708)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (19884)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5955)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))))) (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (3960)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (3966)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (6126)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (10098)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.leaf (14070)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (4164)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (10296)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.leaf (14268)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3786)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (7962)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.leaf (14094)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11910)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) ChenCoarse.PTList.nil))))))
private def tree3_1 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (15708)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (19884)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11910)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (15708)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private theorem exp_3 : weightedPosBoxesFast14 3 = ([tree3_0, tree3_1].map ChenCoarse.ptExpandR).flatten := by decide +kernel
private theorem eval_3_0 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree3_0) 1000 9 3 = (1055045756251054511317968565319904 : ℤ) := by decide +kernel
private theorem eval_3_1 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree3_1) 1000 9 3 = (69654614105563794355861874030094 : ℤ) := by decide +kernel
private theorem switchRankAcc14_3 : switchRankAcc14 3 = (1124700370356618305673830439349998 : ℤ) := by
  apply switchRankAcc14_of_PT_R_list 3 [tree3_0, tree3_1] (1124700370356618305673830439349998) exp_3
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_3_0, eval_3_1]
  decide +kernel
private theorem switchRankCert14_3_le : switchRankCert14 3 ≤ ((2352410042 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 3 (1124700370356618305673830439349998) (2352410042) switchRankAcc14_3 (by decide +kernel) (by decide +kernel)

private theorem switchRankCert14_4_le : switchRankCert14 4 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 4 (by decide +kernel)

private def tree5 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (60)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (32820)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12240)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (21510)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (25140)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (100680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (39540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (43080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (60)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (86820)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12060)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (61140)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (32040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (32820)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12240)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (21510)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (25140)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (38540)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (79260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (100680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (39540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (43080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (60)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (100680)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (86820)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12060)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (61140)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (32040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (32820)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12240)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (21510)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (25140)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (28380)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (75900)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (38540)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (79260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (100680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (39540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (43080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (60)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30260)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (100680)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (86820)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12060)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (61140)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (32040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 13 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2715)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))))
private theorem exp_5 : weightedPosBoxesFast14 5 = ChenCoarse.ptExpandR tree5 := by decide +kernel
private theorem eval_5 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree5) 1000 9 5 = (59848953840798651722956100143972722401293483807905605945 : ℤ) := by decide +kernel
private theorem switchRankAcc14_5 : switchRankAcc14 5 = (59848953840798651722956100143972722401293483807905605945 : ℤ) := switchRankAcc14_of_PT_R 5 tree5 (59848953840798651722956100143972722401293483807905605945) exp_5 eval_5
private theorem switchRankCert14_5_le : switchRankCert14 5 ≤ ((31546482 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 5 (59848953840798651722956100143972722401293483807905605945) (31546482) switchRankAcc14_5 (by decide +kernel) (by decide +kernel)

private def tree6_0 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (61155)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (31800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (16608)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (281700)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (440520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (364680)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (85560)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (79440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3480)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (606780)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (122760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (422460)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (195030)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (367740)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (140040)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (212940)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (209040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (90060)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (35880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (54240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (36120)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (49920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (466560)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (122640)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (281760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (65100)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (122640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (46800)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (50580)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (845280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (756000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (497880)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (6840)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (302400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (401040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (32580)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (292980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (660060)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1050120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (400320)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (388440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (31500)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (53460)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (80040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (26760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (97860)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (367380)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (541440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (64980)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (64530)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (703620)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (749340)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (213540)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (605700)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (844200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (161820)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (149760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (95180)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))
private def tree6_1 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (306840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (260700)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (44700)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (183780)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (212760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (18210)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (77040)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (98640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (60)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (144420)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (159120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3720)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (188520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (477360)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (499680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (109080)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (184140)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (33120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (184320)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (348480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (170220)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (357840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (314280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (32220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20700)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (518760)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (306000)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (130320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (247560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (802440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (762480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (181560)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (606960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (216720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (228480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (618120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (414000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (11340)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (249120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (37440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (66720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (98820)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13140)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1260)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (171420)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (315720)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (45900)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (38120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (22560)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (39060)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (98640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (41760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (26640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (21720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))
private def tree6_2 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (86820)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4500)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (33840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (14760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139680)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (49680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (486)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (98520)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (58050)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (65880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (212580)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (79740)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (64620)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (75600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (53520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (53460)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (240)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (97680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (86760)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (98100)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (124800)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (118440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (63720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (21060)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (97680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5430)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (73440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (261720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (90720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (128160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (68940)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (253620)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12408)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (99360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (230220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (336960)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (117660)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (132300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237780)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (92160)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (650520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (423540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (357480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (570240)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (198960)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (183840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (314040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (119220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (238440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (238560)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (64200)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (59610)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))
private def tree6_3 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (117180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (303360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (124620)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (106560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (395280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (626040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (291960)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (411120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (671760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (347940)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (269280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (238680)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (58080)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (309600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (693360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (336120)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (713880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1429200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (802080)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (735480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (705240)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (159480)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (302400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (497880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (194940)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (367560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (177480)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (455760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (244020)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (476100)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (779040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (102750)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (400440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (486000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (336120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (65040)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (236400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (590400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (452880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (53520)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237420)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (227160)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (30600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (108360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (505080)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (520560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (97800)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (366840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (540720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (86760)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (19800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (129060)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (166920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (788760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (76320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (163560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12408)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (99360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))
private def tree6_4 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (230220)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (336960)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (117660)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (132300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237780)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (92160)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (650520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (423540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (357480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (570240)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (198960)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (183840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (314040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (119220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (238440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (117180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (303360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (124620)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (106560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (395280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (626040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (291960)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (411120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (671760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (347940)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (269280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (238680)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (309600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (693360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (336120)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (713880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1429200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (102750)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (400440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (486000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (336120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (65040)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (236400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (590400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (452880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (53520)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237420)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (227160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (108360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (505080)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (76320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (163560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12408)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (99360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (230220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (336960)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (117660)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (132300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237780)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (92160)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))
private def tree6_5 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 11 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (650520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (423540)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (357480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (183840)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (117180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (303360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (124620)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (106560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (395280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (626040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (291960)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (411120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (671760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (309600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (102750)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (400440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (486000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (336120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (236400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (590400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (76320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (163560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 12 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5034)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2640)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (12408)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (99360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (230220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (132300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237780)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (237960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (117180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (303360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (106560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (395280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (102750)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (400440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 13 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5034)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))
private theorem exp_6 : weightedPosBoxesFast14 6 = ([tree6_0, tree6_1, tree6_2, tree6_3, tree6_4, tree6_5].map ChenCoarse.ptExpandR).flatten := by decide +kernel
private theorem eval_6_0 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_0) 1000 9 6 = (17356893244077335557411023140037464657154289257994022336749446441420 : ℤ) := by decide +kernel
private theorem eval_6_1 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_1) 1000 9 6 = (42646651276654899515526705578354023585173228700822649837067372464720 : ℤ) := by decide +kernel
private theorem eval_6_2 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_2) 1000 9 6 = (128604778584144641676800469518665133789163369201427184825052520069842 : ℤ) := by decide +kernel
private theorem eval_6_3 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_3) 1000 9 6 = (98126622331265860589199134234025990299824844456231964326133680541408 : ℤ) := by decide +kernel
private theorem eval_6_4 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_4) 1000 9 6 = (76138459919692733493976448344684124113368719115856584530983615078770 : ℤ) := by decide +kernel
private theorem eval_6_5 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree6_5) 1000 9 6 = (4433499175063968632929465695699152703648603321820579859011547389692 : ℤ) := by decide +kernel
private theorem switchRankAcc14_6 : switchRankAcc14 6 = (367306904530899439465843246511465889148333054054152985714998181985852 : ℤ) := by
  apply switchRankAcc14_of_PT_R_list 6 [tree6_0, tree6_1, tree6_2, tree6_3, tree6_4, tree6_5] (367306904530899439465843246511465889148333054054152985714998181985852) exp_6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_6_0, eval_6_1, eval_6_2, eval_6_3, eval_6_4, eval_6_5]
  decide +kernel
private theorem switchRankCert14_6_le : switchRankCert14 6 ≤ ((36215502 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 6 (367306904530899439465843246511465889148333054054152985714998181985852) (36215502) switchRankAcc14_6 (by decide +kernel) (by decide +kernel)

private def tree7_0 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1242885)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (326319)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2978220)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2143260)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1276100)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1860740)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (537215)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (715050)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (834120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (300475)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (834435)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1974000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1133160)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1043385)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1300425)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (444465)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (246393)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (461496)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (208698)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (417396)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (417438)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (176589)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (69566)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (47411)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (23093)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (63973)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3136140)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1560090)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2117220)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (513576)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6904800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3303720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3489570)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9267300)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (6006420)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3724980)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4681320)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1263885)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (545860)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2355780)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3033660)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1193360)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3058440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6931680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3923220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3640560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4137000)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1314040)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (947415)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1769880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (809340)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1605660)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1472940)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (534975)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (278166)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (145236)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1538040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1344000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2769480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1590750)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))
private def tree7_1 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (861735)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (874440)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (187278)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2567040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1050000)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1027320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5366340)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8266860)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3769080)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4359600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9601200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5583690)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3622080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3780840)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (916230)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (503790)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2777670)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4096890)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1777440)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4169340)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8952300)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4971330)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4662000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4609080)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1275540)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1325940)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2464980)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1150590)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2249100)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1717800)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (374220)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (347445)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (15120)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (719250)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1164240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (461790)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (561960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2307480)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3210060)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1411620)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1743420)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3312120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1720530)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1173200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (960260)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (189560)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (126000)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1348200)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2429280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1176700)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2501100)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5005560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2705640)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2575860)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2008860)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (386820)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (757260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1390620)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (682710)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1287300)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))
private def tree7_2 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (211260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (531930)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (292145)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (555765)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1010940)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8946)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (105966)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (40761)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (729120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (287280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1979880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1744680)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (864150)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1421280)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (374346)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1200360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (367185)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (267540)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2826180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4630500)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1913100)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2047500)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6042960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3919860)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2333520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3289860)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (915915)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (512120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2027760)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2275980)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (729960)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2097480)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4782960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2532600)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2249520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2745960)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (850220)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (707280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1232910)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (461790)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (910350)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (777630)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (187215)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139146)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (6216)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1174110)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4115160)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5082840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1963080)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2004240)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3944640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2068080)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1166550)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1191960)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (263130)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1603560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4306680)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4807320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1543920)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2407440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))
private def tree7_3 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10430280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13653360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5313000)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6669180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (14421960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7828380)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5017320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5334840)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1275540)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1184400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5405400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6754860)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2442720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6289920)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13126680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (6604920)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5985000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5879160)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1437660)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1969380)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3338160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1189020)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2273040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1210440)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (92925)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1400700)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3448620)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3607380)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1176840)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2140320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7605360)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9024120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3400320)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4622310)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8380260)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3909150)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2684220)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2045400)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (359730)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (832860)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4728780)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6683040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2695980)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6288660)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11907000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5613300)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5222700)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1665090)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (160580)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1351140)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (119532)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2413530)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1614480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (308910)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (698880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1981350)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1820700)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (425040)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (660240)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1175160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private def tree7_4 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (477330)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (304815)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (317520)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (75852)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (356895)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1927380)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3027150)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2240280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (493920)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1380120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5063940)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5386500)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1543920)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2309580)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4820760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2244690)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1395240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1554000)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (359310)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (680610)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2627730)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2657970)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (665280)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2120580)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4174380)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1633590)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1323000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1270080)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (643440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (873180)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (528885)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2804340)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4739490)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3722040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (968310)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2594760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8288280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8418060)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2565780)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4014360)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6824160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2656710)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1848840)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1287720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5412960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6078240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5074020)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (321615)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1402660)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2010120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1278900)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (253260)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1016400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2990400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2604000)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1135470)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (580860)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (4998)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (27300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))
private def tree7_5 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (562800)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (202692)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (44940)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (766080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (624540)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (345870)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2179800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1987650)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1046220)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2002140)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (594090)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (378980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1322160)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1417080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (443520)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1392300)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3066000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1673700)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1391460)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1887480)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (564200)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (638295)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1018290)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (354375)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (695940)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (563010)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (80010)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139188)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (178416)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (120960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (315000)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (245280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (440580)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (510720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (350700)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (308280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (333480)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (91476)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (900900)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2230200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (899430)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (750120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3621240)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5924520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2735880)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3265920)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6695640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3963960)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2442720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2759400)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (631890)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (784980)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3288600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4178160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1583400)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4174380)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7975800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4028220)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3410820)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3303720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private def tree7_6 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1693440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2479680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (420)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (571620)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1745730)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2318820)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (854595)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1311660)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4200840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5159700)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2111760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2920680)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4517100)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1976940)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1396920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (433440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2611980)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4106340)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4173120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (899220)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (469140)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (67200)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (581490)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1293600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (133560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (139860)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (528780)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2196600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2648520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1903440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (343350)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1102920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3318840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3044160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (510720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1215900)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1915200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (624960)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (215880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (532560)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (961800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3138660)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2739240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (471240)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2125620)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3197880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (872760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3950520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6073200)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4866960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1292130)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3532200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9767520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9107280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4625460)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1776600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (872340)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3378900)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4327470)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2220540)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private def tree7_7 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (459900)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (193830)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (90930)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (171885)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (269220)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (281190)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (510930)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (343875)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1146180)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1333710)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (937440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (779835)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (9863)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (562800)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (231882)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (40740)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (505260)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1549800)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (779940)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2002140)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (667065)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (205800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (567000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (248920)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (567840)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1949640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1381800)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1125180)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1887480)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (661500)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (432180)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (739200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (281400)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (562800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (61656)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (58800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (175140)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (333480)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (120666)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (461580)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (824040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1568280)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (792540)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3346560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3088260)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1910160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2759400)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1627920)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (999600)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1701000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4626720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1176840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (635670)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (851760)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2609460)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1683990)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (203280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (601440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1848420)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (766920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))
private def tree7_8 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (387135)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (65058)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (14294)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1260)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5670)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (695730)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (258468)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (306600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1302840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1948590)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1045800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2268000)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (733530)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (471660)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (832860)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (337540)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (833700)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2481360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1647660)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1391040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (498645)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (88242)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (10080)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (324660)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (308070)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (466410)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (477960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (594510)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2419200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2100000)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1590120)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4941720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (737100)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (32130)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (194880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (110418)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (336210)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (151200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (35280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (91644)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1386)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (28203)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (835800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (422940)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1113000)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (101115)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1517040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1141140)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (759780)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3806460)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (284900)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1306200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (225960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (171696)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (37800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (427350)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (681660)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (716520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (185640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))
private def tree7_9 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (193872)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (753480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (780360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (299460)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (302400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (161280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (145320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (108570)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (175098)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (353640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 10 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1386)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (225960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (193872)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (753480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (780360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (161280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (175098)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))
private theorem exp_7 : weightedPosBoxesFast14 7 = ([tree7_0, tree7_1, tree7_2, tree7_3, tree7_4, tree7_5, tree7_6, tree7_7, tree7_8, tree7_9].map ChenCoarse.ptExpandR).flatten := by decide +kernel
private theorem eval_7_0 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_0) 1000 9 7 = (767418949666326057513847778351131513182586560608374272408051976840865277897584416 : ℤ) := by decide +kernel
private theorem eval_7_1 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_1) 1000 9 7 = (581623745597828646609938576671914963825486969815857047710467022623592342325144916 : ℤ) := by decide +kernel
private theorem eval_7_2 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_2) 1000 9 7 = (535841704760142894253893562629444008244085826741392211521214677966534126073227331 : ℤ) := by decide +kernel
private theorem eval_7_3 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_3) 1000 9 7 = (690810936852084995334464870270761026374315155119650837933420857012706943438627540 : ℤ) := by decide +kernel
private theorem eval_7_4 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_4) 1000 9 7 = (178020896271750558095154461553932663710786863980709811850697774876812301523102781 : ℤ) := by decide +kernel
private theorem eval_7_5 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_5) 1000 9 7 = (351491042601154828108057449911527194384258851463213616147259969767848088662958940 : ℤ) := by decide +kernel
private theorem eval_7_6 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_6) 1000 9 7 = (70167290389593015515378487582779779284004714498228382290902343714783621574811600 : ℤ) := by decide +kernel
private theorem eval_7_7 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_7) 1000 9 7 = (30357428859163321343233777305101048494626714723656075533628991853965415179899451 : ℤ) := by decide +kernel
private theorem eval_7_8 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_8) 1000 9 7 = (4680455761943648127678514973834365497088349178543735275292455954100632971690319 : ℤ) := by decide +kernel
private theorem eval_7_9 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree7_9) 1000 9 7 = (3660134916534010857645037683578902932937545287704855626018383179893461727835974 : ℤ) := by decide +kernel
private theorem switchRankAcc14_7 : switchRankAcc14 7 = (3214072585676521975759292516934005465930177551417330846296954453791102211374883268 : ℤ) := by
  apply switchRankAcc14_of_PT_R_list 7 [tree7_0, tree7_1, tree7_2, tree7_3, tree7_4, tree7_5, tree7_6, tree7_7, tree7_8, tree7_9] (3214072585676521975759292516934005465930177551417330846296954453791102211374883268) exp_7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_7_0, eval_7_1, eval_7_2, eval_7_3, eval_7_4, eval_7_5, eval_7_6, eval_7_7, eval_7_8, eval_7_9]
  decide +kernel
private theorem switchRankCert14_7_le : switchRankCert14 7 ≤ ((35827247 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 7 (3214072585676521975759292516934005465930177551417330846296954453791102211374883268) (35827247) switchRankAcc14_7 (by decide +kernel) (by decide +kernel)

private def tree8_0 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (4938)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (431032)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (128208)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (495040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1383480)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3516660)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1292088)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2637264)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (621432)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (611520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5305440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4477200)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1570800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9236640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7870800)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3532200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5515720)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1358672)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (793800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1413440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (531440)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (548520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4541040)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7493640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3395280)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3543540)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10488240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (6995940)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4221840)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5745600)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1613500)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (565040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1988280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2224824)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (789432)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2225496)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5101824)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2855832)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2671200)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3188808)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1085168)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (505540)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (961016)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (445228)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (890456)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (890512)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (92176)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (339304)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (96432)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4103680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (283920)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6840960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7220640)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2966208)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4593120)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1020376)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (697704)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5853120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5266800)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6345360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))
private def tree8_1 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (27095040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (16139760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9352560)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (31113600)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (22678320)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10692360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (14516040)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (3408384)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4399920)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7377440)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2833880)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3205440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20079360)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (31375680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (14078400)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (15378720)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (40612320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (25740960)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (15869280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (19837440)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (5341000)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2219280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8375640)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9961560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3744440)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10011960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (22466640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12503400)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11733120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2466576)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (118608)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (242424)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (957432)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1102080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2176860)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (737520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5330640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3609200)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2161320)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5458320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3704400)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1674288)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1956024)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (398972)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3838800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1851360)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2908080)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (18385920)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (8699880)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2966880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (21490560)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (38278800)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (18849600)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13994400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (34520640)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (21745920)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10788960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12485760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8439480)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13653360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private def tree8_2 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5313420)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6326880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (32996880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (49170240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (21865200)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (24877440)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (58912560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3227280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13621440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1311520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2833040)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1001728)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (965440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6940080)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10307360)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4044600)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3213280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (12213600)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (16489200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6212640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6854400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5231520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (116536)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (64600)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1426320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3880800)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1629936)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3256848)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (797608)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (30408)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (94080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1929480)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (14656320)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (9463440)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4393200)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20287680)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (16000320)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7352520)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (11176200)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (2740248)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1170400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4505760)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5458880)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1721720)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2192960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (15227520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (23086560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (9628640)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10421040)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (29789760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (19064640)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11417280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1966440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7163520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7890120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7533960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (390096)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (299488)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (802368)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1571640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))
private def tree8_3 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4589760)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3507840)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2398200)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6614160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4625040)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2234736)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2798208)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (554400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7176960)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2590560)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13114080)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (29702400)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (11837280)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5117280)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (35088480)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (58353120)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (26570880)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20294400)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (51838080)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6071520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (20532960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (23775360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11840640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (58111200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3524640)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8794800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (8804880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1342320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11897760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (27805680)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10343760)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (231728)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1143744)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1730820)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (841120)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (99960)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (271488)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (57064)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (183792)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (310800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (236880)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1155840)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (200928)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1926960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3805200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4025280)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3338160)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (739200)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (19320)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4499040)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10206000)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11316480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2150400)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (13597920)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (762720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6426000)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (770784)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5280240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (11822160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4273080)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))
private def tree8_4 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (681520)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (15552)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1539888)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (511504)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (2592240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6552000)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (9130800)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3919440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2022720)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (862400)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6148800)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (12781440)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5883360)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1700160)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (13048)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (304080)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1215648)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2217600)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (483112)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1793568)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1002960)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (251664)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (655200)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1391376)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (251384)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (649824)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (50736)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil)))))) (ChenCoarse.PTList.cons 7 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (21112)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (75488)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (95144)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 8 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (110936)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (130592)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 9 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (222208)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (441168)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))))))
private theorem exp_8 : weightedPosBoxesFast14 8 = ([tree8_0, tree8_1, tree8_2, tree8_3, tree8_4].map ChenCoarse.ptExpandR).flatten := by decide +kernel
private theorem eval_8_0 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree8_0) 1000 9 8 = (1396512011103758558252766204509453606858751594277418822002823900781358422227101864695080060768 : ℤ) := by decide +kernel
private theorem eval_8_1 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree8_1) 1000 9 8 = (969655259951842622178565684638878617797893681505972445678923080735253084303501965189456748272 : ℤ) := by decide +kernel
private theorem eval_8_2 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree8_2) 1000 9 8 = (109156243020100729471528182438679755977734914317089836956237653676621963110254233951725280312 : ℤ) := by decide +kernel
private theorem eval_8_3 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree8_3) 1000 9 8 = (31002049079996362866060329308237099596175679419008190027774781312844224467120777951597825248 : ℤ) := by decide +kernel
private theorem eval_8_4 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree8_4) 1000 9 8 = (4423107246803345813296434779972378238820156770869148120600452592686037472012938718375139112 : ℤ) := by decide +kernel
private theorem switchRankAcc14_8 : switchRankAcc14 8 = (2510748670402501618582216835675221458469376026290358442786359869098763731579991780506235053712 : ℤ) := by
  apply switchRankAcc14_of_PT_R_list 8 [tree8_0, tree8_1, tree8_2, tree8_3, tree8_4] (2510748670402501618582216835675221458469376026290358442786359869098763731579991780506235053712) exp_8
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_8_0, eval_8_1, eval_8_2, eval_8_3, eval_8_4]
  decide +kernel
private theorem switchRankCert14_8_le : switchRankCert14 8 ≤ ((2056680 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 8 (2510748670402501618582216835675221458469376026290358442786359869098763731579991780506235053712) (2056680) switchRankAcc14_8 (by decide +kernel) (by decide +kernel)

private def tree9 : ChenCoarse.PT := (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (2246)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (429264)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (162468)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (5518044)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1707048)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4573800)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (1012248)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12240480)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (19124280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (20962620)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (7549416)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (12861072)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (2794176)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (3810240)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (4379760)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (6739740)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (31094280)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (18322920)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (9306360)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (36736560)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (27814500)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (12538890)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1411704)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4429404)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4895856)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1624644)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (2988720)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (15641640)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (22327704)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (10614240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1352820)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (291672)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.leaf (120762)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (1793232)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (11548656)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (4168584)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (7987896)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (11755800)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (42033600)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (47391120)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (12224520)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (70693560)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (3111192)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (46146240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (62354880)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (5637240)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 4 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 2 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (537516)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 3 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.leaf (1590624)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)))) (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (174168)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (357840)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 5 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (457272)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (376992)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) (ChenCoarse.PTList.cons 6 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (283104)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) (ChenCoarse.PTList.cons 1 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.node (ChenCoarse.PTList.cons 0 (ChenCoarse.PT.leaf (19152)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil)) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))) ChenCoarse.PTList.nil))))))
private theorem exp_9 : weightedPosBoxesFast14 9 = ChenCoarse.ptExpandR tree9 := by decide +kernel
private theorem eval_9 : ChenCoarse.dotList (ChenCoarse.evalPT recip9Lit14 tree9) 1000 9 9 = (7308440423645305505227965449156872476641877525673632296237400819071403593133467883069901682260633144864 : ℤ) := by decide +kernel
private theorem switchRankAcc14_9 : switchRankAcc14 9 = (7308440423645305505227965449156872476641877525673632296237400819071403593133467883069901682260633144864 : ℤ) := switchRankAcc14_of_PT_R 9 tree9 (7308440423645305505227965449156872476641877525673632296237400819071403593133467883069901682260633144864) exp_9 eval_9
private theorem switchRankCert14_9_le : switchRankCert14 9 ≤ ((302 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_le_of_int 9 (7308440423645305505227965449156872476641877525673632296237400819071403593133467883069901682260633144864) (302) switchRankAcc14_9 (by decide +kernel) (by decide +kernel)

private theorem switchRankCert14_10_le : switchRankCert14 10 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 10 (by decide +kernel)

private theorem switchRankCert14_11_le : switchRankCert14 11 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 11 (by decide +kernel)

private theorem switchRankCert14_12_le : switchRankCert14 12 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 12 (by decide +kernel)

private theorem switchRankCert14_13_le : switchRankCert14 13 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 13 (by decide +kernel)

private theorem switchRankCert14_14_le : switchRankCert14 14 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 14 (by decide +kernel)

private theorem switchRankCert14_15_le : switchRankCert14 15 ≤ ((0 : ℤ) : ℚ) / 1000000000 :=
  switchRankCert14_zero_of_empty 15 (by decide +kernel)

private theorem sum_sw_le_cons {x : ℕ} {xs : List ℕ} {a b : ℤ}
    (h1 : switchRankCert14 (2 + x) ≤ ((a : ℤ) : ℚ) / 1000000000)
    (h2 : (xs.map (fun i => switchRankCert14 (2 + i))).sum ≤ ((b : ℤ) : ℚ) / 1000000000) :
    ((x :: xs).map (fun i => switchRankCert14 (2 + i))).sum ≤ ((a + b : ℤ) : ℚ) / 1000000000 := by
  push_cast; rw [add_div]; exact add_le_add h1 h2

theorem switchCert14_le : switchCert14 ≤ (3483773471 : ℚ) / 1000000000 := by
  have hrange14 : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  have hrg : switchCert14 = (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).map (fun i => switchRankCert14 (2 + i))).sum := by
    unfold switchCert14; rw [hrange14]
  have hk2 : switchRankCert14 (2 + 0) ≤ ((1025717216 : ℤ) : ℚ) / 1000000000 := switchRankCert14_2_le
  have hk3 : switchRankCert14 (2 + 1) ≤ ((2352410042 : ℤ) : ℚ) / 1000000000 := switchRankCert14_3_le
  have hk4 : switchRankCert14 (2 + 2) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_4_le
  have hk5 : switchRankCert14 (2 + 3) ≤ ((31546482 : ℤ) : ℚ) / 1000000000 := switchRankCert14_5_le
  have hk6 : switchRankCert14 (2 + 4) ≤ ((36215502 : ℤ) : ℚ) / 1000000000 := switchRankCert14_6_le
  have hk7 : switchRankCert14 (2 + 5) ≤ ((35827247 : ℤ) : ℚ) / 1000000000 := switchRankCert14_7_le
  have hk8 : switchRankCert14 (2 + 6) ≤ ((2056680 : ℤ) : ℚ) / 1000000000 := switchRankCert14_8_le
  have hk9 : switchRankCert14 (2 + 7) ≤ ((302 : ℤ) : ℚ) / 1000000000 := switchRankCert14_9_le
  have hk10 : switchRankCert14 (2 + 8) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_10_le
  have hk11 : switchRankCert14 (2 + 9) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_11_le
  have hk12 : switchRankCert14 (2 + 10) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_12_le
  have hk13 : switchRankCert14 (2 + 11) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_13_le
  have hk14 : switchRankCert14 (2 + 12) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_14_le
  have hk15 : switchRankCert14 (2 + 13) ≤ ((0 : ℤ) : ℚ) / 1000000000 := switchRankCert14_15_le
  have hnil : (([] : List ℕ).map (fun i => switchRankCert14 (2 + i))).sum ≤ ((0 : ℤ) : ℚ) / 1000000000 := by simp
  have hall := (sum_sw_le_cons hk2 (sum_sw_le_cons hk3 (sum_sw_le_cons hk4 (sum_sw_le_cons hk5 (sum_sw_le_cons hk6 (sum_sw_le_cons hk7 (sum_sw_le_cons hk8 (sum_sw_le_cons hk9 (sum_sw_le_cons hk10 (sum_sw_le_cons hk11 (sum_sw_le_cons hk12 (sum_sw_le_cons hk13 (sum_sw_le_cons hk14 (sum_sw_le_cons hk15 hnil))))))))))))))
  have hsum : ((1025717216 : ℤ) + ((2352410042 : ℤ) + ((0 : ℤ) + ((31546482 : ℤ) + ((36215502 : ℤ) + ((35827247 : ℤ) + ((2056680 : ℤ) + ((302 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + ((0 : ℤ) + (0 : ℤ))))))))))))))) = (3483773471 : ℤ) := by decide +kernel
  rw [hsum] at hall
  have hcast : (((3483773471 : ℤ) : ℚ) / 1000000000) = (3483773471 : ℚ) / 1000000000 := by norm_num
  rw [hrg, ← hcast]; exact hall

theorem coarse_rational_margin_188 :
    (28 / 1000 : ℚ) ≤ directCert188 - switchCert14 - 17 / 740880 := by
  have hnum : (28 / 1000 : ℚ) ≤ (3512779489 : ℚ) / 1000000000 - (3483773471 : ℚ) / 1000000000 - 17 / 740880 := by decide +kernel
  exact hnum.trans (sub_le_sub_right (sub_le_sub directCert188_ge switchCert14_le) _)


/-! ### Section 1B. 14-Bin Cut Lemmas, Box Characterization, and Weight Bounds -/

def occFact14 (v : List ℕ) : ℕ :=
  (List.range 14).foldl (fun p i => p * Nat.factorial (v.count i)) 1

theorem mf14_eq_occFact14 (v : List ℕ) : mf14 v = occFact14 v := by
  unfold mf14 occFact14
  congr 1; funext p i; rw [ChenCoarse.fact_eq_factorial]

theorem occFact14_pos (v : List ℕ) : 0 < occFact14 v := by
  unfold occFact14
  have haux : ∀ (l : List ℕ) (a : ℕ), 0 < a →
      0 < l.foldl (fun acc i => acc * Nat.factorial (v.count i)) a := by
    intro l; induction l with
    | nil => intro a ha; exact ha
    | cons x xs ih => intro a ha; exact ih _ (Nat.mul_pos ha (Nat.factorial_pos _))
  exact haux (List.range 14) 1 Nat.one_pos

theorem cutAt_zero : cutAt 0 = 63 := by decide
theorem cutAt_one : cutAt 1 = 81 := by decide
theorem cutAt_eleven : cutAt 11 = 468 := by decide
theorem cutAt_thirteen : cutAt 13 = 657 := by decide
theorem cutAt_fourteen : cutAt 14 = 1000 := by decide

theorem cutAt_ge_14 {i : ℕ} (hi : 14 ≤ i) : cutAt i = 1000 := by
  by_cases h14 : i = 14
  · subst h14; decide
  · unfold cutAt
    have hlen : cutsNat.length ≤ i := by simp [cutsNat]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl

theorem cutAt_ge_63 (i : ℕ) : 63 ≤ cutAt i := by
  by_cases hi : i < 14
  · interval_cases i <;> decide
  · rw [cutAt_ge_14 (by omega)]; decide

theorem cutAt_pos (i : ℕ) : 0 < cutAt i :=
  lt_of_lt_of_le (by decide : 0 < 63) (cutAt_ge_63 i)

theorem cutAt_le_1000 (i : ℕ) : cutAt i ≤ 1000 := by
  by_cases hi : i < 14
  · interval_cases i <;> decide
  · rw [cutAt_ge_14 (by omega)]

theorem cutAt_lt_succ {i : ℕ} (hi : i < 14) : cutAt i < cutAt (i + 1) := by
  interval_cases i <;> decide

theorem cutAt_le_succ (i : ℕ) : cutAt i ≤ cutAt (i + 1) := by
  by_cases hi : i < 14
  · exact (cutAt_lt_succ hi).le
  · rw [cutAt_ge_14 (by omega), cutAt_ge_14 (by omega)]

theorem cutAt_mono {a b : ℕ} (hab : a ≤ b) : cutAt a ≤ cutAt b :=
  Nat.le_induction le_rfl (fun k _ ih => ih.trans (cutAt_le_succ k)) b hab

theorem cutR_eq_div (i : ℕ) : cutR i = (cutAt i : ℝ) / 1000 := by
  unfold cutR cutRat; push_cast; rfl

theorem cutR_zero : cutR 0 = ChenCore.t0 := by
  rw [cutR_eq_div, cutAt_zero]; unfold ChenCore.t0; norm_num

theorem cutR_one : cutR 1 = 81 / 1000 := by
  rw [cutR_eq_div, cutAt_one]; norm_num

theorem cutR_eleven : cutR 11 = 468 / 1000 := by
  rw [cutR_eq_div, cutAt_eleven]; norm_num

theorem cutR_fourteen : cutR 14 = 1 := by
  rw [cutR_eq_div, cutAt_fourteen]; norm_num

theorem cutR_ge_14 {i : ℕ} (hi : 14 ≤ i) : cutR i = 1 := by
  rw [cutR_eq_div, cutAt_ge_14 hi]; norm_num

theorem cutR_ge_t0 (i : ℕ) : ChenCore.t0 ≤ cutR i := by
  rw [cutR_eq_div]; unfold ChenCore.t0
  have h : (63 : ℝ) ≤ (cutAt i : ℝ) := by exact_mod_cast cutAt_ge_63 i
  linarith

theorem cutR_pos (i : ℕ) : 0 < cutR i :=
  lt_of_lt_of_le (by unfold ChenCore.t0; norm_num) (cutR_ge_t0 i)

theorem cutR_lt_succ {i : ℕ} (hi : i < 14) : cutR i < cutR (i + 1) := by
  rw [cutR_eq_div, cutR_eq_div]
  have h : (cutAt i : ℝ) < (cutAt (i + 1) : ℝ) := by exact_mod_cast cutAt_lt_succ hi
  linarith

theorem cutR_le_one (i : ℕ) : cutR i ≤ 1 := by
  rw [cutR_eq_div]
  have h : (cutAt i : ℝ) ≤ 1000 := by exact_mod_cast cutAt_le_1000 i
  linarith

theorem cutR_mono {a b : ℕ} (hab : a ≤ b) : cutR a ≤ cutR b := by
  rw [cutR_eq_div, cutR_eq_div]
  have h : (cutAt a : ℝ) ≤ (cutAt b : ℝ) := by exact_mod_cast cutAt_mono hab
  linarith

theorem validBoxesRevAux14_fwd :
    ∀ (m jMax lo hi : ℕ) (acc v : List ℕ),
      jMax < 14 → (∀ x ∈ acc, x < 14) →
      v ∈ validBoxesRevAux14 m jMax lo hi acc →
      v.length = m + acc.length ∧ (∀ x ∈ v, x < 14) := by
  intro m
  induction m with
  | zero =>
    intro jMax lo hi acc v _ hacc hv
    unfold validBoxesRevAux14 at hv
    split_ifs at hv
    · simp only [List.mem_singleton] at hv; subst hv; exact ⟨by simp, hacc⟩
    · simp at hv
  | succ m ih =>
    intro jMax lo hi acc v hj hacc hv
    unfold validBoxesRevAux14 at hv
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨i, hi_mem, hmem⟩
    dsimp only at hmem
    split_ifs at hmem
    · have hi_le : i ≤ jMax := Nat.lt_succ_iff.mp (List.mem_range.mp hi_mem)
      have hres := ih i (lo + cutAt i) (hi + cutAt (i + 1)) (i :: acc) v
        (lt_of_le_of_lt hi_le hj)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hacc x hx')
        hmem
      exact ⟨by simp only [List.length_cons] at hres; omega, hres.2⟩
    · simp at hmem

theorem switchBoxesOfRank14_fwd (k : ℕ) {v : List ℕ} (hv : v ∈ switchBoxesOfRank14 k) :
    v.length = k ∧ (∀ x ∈ v, x < 14) := by
  unfold switchBoxesOfRank14 at hv
  by_cases hk2 : k == 2
  · simp only [hk2, ite_true, List.mem_filter] at hv
    have hk : k = 2 := Nat.eq_of_beq_eq_true hk2; subst hk
    have h := validBoxesRevAux14_fwd 2 13 0 0 [] v (by decide) (by simp) hv.1
    exact ⟨by simpa using h.1, h.2⟩
  · simp only [hk2, Bool.false_eq_true, ite_false] at hv
    have h := validBoxesRevAux14_fwd k 13 0 0 [] v (by decide) (by simp) hv
    exact ⟨by simpa using h.1, h.2⟩

theorem mem_allSwitchOccs14_props {v : List ℕ} (hv : v ∈ allSwitchOccs14) :
    2 ≤ v.length ∧ v.length ≤ 15 ∧ (∀ x ∈ v, x < 14) := by
  unfold allSwitchOccs14 at hv
  rw [List.mem_flatMap] at hv
  rcases hv with ⟨i, hi_r, hmem⟩
  have hi14 : i < 14 := List.mem_range.mp hi_r
  have h := switchBoxesOfRank14_fwd (2 + i) hmem
  exact ⟨by omega, by omega, h.2⟩

private lemma sum_cutAt_ge_63_mul (l : List ℕ) : 63 * l.length ≤ (l.map cutAt).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := cutAt_ge_63 a
    omega

private lemma validBoxesRevAux14_bwd :
    ∀ (u : List ℕ) (jMax lo hi : ℕ) (acc : List ℕ),
      u.Pairwise (· ≥ ·) →
      (∀ x ∈ u, x ≤ jMax) →
      lo + (u.map cutAt).sum < 1000 →
      1000 < hi + (u.map (fun i => cutAt (i + 1))).sum →
      u.reverse ++ acc ∈ validBoxesRevAux14 u.length jMax lo hi acc := by
  intro u
  induction u with
  | nil =>
    intro jMax lo hi acc _ _ hlo hhi
    simp only [List.map_nil, List.sum_nil, add_zero, List.reverse_nil, List.nil_append,
      List.length_nil, validBoxesRevAux14] at hlo hhi ⊢
    have hcond : (decide (lo < 1000) && decide (1000 < hi)) = true := by
      simp [hlo, hhi]
    change acc ∈ if (decide (lo < 1000) && decide (1000 < hi)) = true then [acc] else []
    simp [hcond]
  | cons i u' ih =>
    intro jMax lo hi acc hpw hub hlo hhi
    rcases List.pairwise_cons.mp hpw with ⟨hi_ge, hpw'⟩
    have hi_le : i ≤ jMax := hub i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hlo hhi
    simp only [List.length_cons, validBoxesRevAux14, List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi_le), ?_⟩
    have h63 := sum_cutAt_ge_63_mul u'
    have hguard : lo + cutAt i + u'.length * 63 < 1000 := by omega
    simp only [hguard, ↓reduceIte]
    have hres := ih i (lo + cutAt i) (hi + cutAt (i + 1)) (i :: acc) hpw'
      (fun x hx => hi_ge x hx) (by omega) (by omega)
    simpa [List.reverse_cons, List.append_assoc] using hres

theorem mem_validBoxesRevAux14_of_sorted {v : List ℕ}
    (hv14 : ∀ x ∈ v, x < 14) (hpw : v.Pairwise (· ≤ ·))
    (hlo : (v.map cutAt).sum < 1000)
    (hhi : 1000 < (v.map (fun i => cutAt (i + 1))).sum) :
    v ∈ validBoxesRevAux14 v.length 13 0 0 [] := by
  have hrev_pw : v.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hpw
  have hrev_ub : ∀ x ∈ v.reverse, x ≤ 13 := fun x hx => by
    have := hv14 x (List.mem_reverse.mp hx); omega
  have hlo' : 0 + (v.reverse.map cutAt).sum < 1000 := by
    rw [zero_add, List.map_reverse, List.sum_reverse]; exact hlo
  have hhi' : 1000 < 0 + (v.reverse.map (fun i => cutAt (i + 1))).sum := by
    rw [zero_add, List.map_reverse, List.sum_reverse]; exact hhi
  have h := validBoxesRevAux14_bwd v.reverse 13 0 0 [] hrev_pw hrev_ub hlo' hhi'
  simpa using h

private theorem mkRat_add_eq14 (a b : ℤ) (d : ℕ) :
    mkRat a d + mkRat b d = mkRat (a + b) d := by
  simp only [Rat.mkRat_eq_div, Int.cast_add, add_div]

theorem switchRankCert14_eq_sum_boxCert (k : ℕ) :
    switchRankCert14 k = ((switchBoxesOfRank14 k).map switchBoxCert14).sum := by
  unfold switchRankCert14 switchRankAcc14
  have hlen : ∀ v ∈ switchBoxesOfRank14 k, v.length = k :=
    fun v hv => (switchBoxesOfRank14_fwd k hv).1
  generalize switchBoxesOfRank14 k = bs at hlen ⊢
  set D : ℕ := 10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) * ChenCoarse.fact k
  have hfold : ∀ (l : List (List ℕ)), (∀ v ∈ l, v.length = k) →
      (4 / thetaRat) * mkRat (l.foldl (fun acc v => acc + switchBoxInt14 k v) 0) D =
        (l.map switchBoxCert14).sum := by
    intro l hl
    induction l with
    | nil => simp [mkRat]
    | cons v vs ih =>
      have hv : v.length = k := hl v List.mem_cons_self
      have hvs : ∀ u ∈ vs, u.length = k := fun u hu => hl u (List.mem_cons_of_mem v hu)
      simp only [List.foldl_cons, zero_add, List.map_cons, List.sum_cons]
      rw [foldl_add_init14 (switchBoxInt14 k), ← mkRat_add_eq14, mul_add, ih hvs]
      congr 1; unfold switchBoxCert14; rw [hv]
  exact hfold bs hlen

theorem goodOccs14_weightW_le {v : List ℕ} (hv : v ∈ goodOccs14) : weightW v ≤ 1 := by
  have hdec := List.all_eq_true.mp goodOccs14_weight_le v hv
  have hle : weightInt v ≤ 10000 := of_decide_eq_true hdec
  unfold weightW
  have hR : (weightInt v : ℝ) ≤ 10000 := by exact_mod_cast hle
  linarith

private lemma markWays14_le_cube {v ids : List ℕ} (hlen : v.length ≤ 15) :
    markWays14 v ids ≤ 3375 := by
  have hcnt : ∀ x : ℕ, v.count x ≤ 15 := fun _ => List.count_le_length.trans hlen
  have hb2 : ∀ a : ℕ, a ≤ 15 → ChenCoarse.bin2 a ≤ 225 := fun a ha => by
    unfold ChenCoarse.bin2
    have : a * (a - 1) ≤ 15 * 15 := Nat.mul_le_mul ha ((Nat.sub_le a 1).trans ha)
    omega
  have hb3 : ∀ a : ℕ, a ≤ 15 → ChenCoarse.bin3 a ≤ 3375 := fun a ha => by
    unfold ChenCoarse.bin3
    have : a * (a - 1) * (a - 2) ≤ 15 * 15 * 15 :=
      Nat.mul_le_mul (Nat.mul_le_mul ha ((Nat.sub_le a 1).trans ha)) ((Nat.sub_le a 2).trans ha)
    omega
  unfold markWays14
  match ids with
  | [] => simp [ChenCoarse.markWays]
  | [x] => simp only [ChenCoarse.markWays]; exact (hcnt x).trans (by decide)
  | [x, y] =>
    simp only [ChenCoarse.markWays]
    split_ifs
    · exact (hb2 _ (hcnt x)).trans (by decide)
    · exact (Nat.mul_le_mul (hcnt x) (hcnt y)).trans (by decide)
  | [x, y, z] =>
    simp only [ChenCoarse.markWays]
    split_ifs
    · exact hb3 _ (hcnt x)
    · exact (Nat.mul_le_mul (hb2 _ (hcnt x)) (hcnt z)).trans (by decide)
    · exact (Nat.mul_le_mul (hcnt x) (hb2 _ (hcnt y))).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.mul_le_mul (hcnt x) (hcnt y)) (hcnt z)).trans (by decide)
  | _ :: _ :: _ :: _ :: _ => simp [ChenCoarse.markWays]

theorem weightTable_length : weightTable.length = 51 := by decide

theorem abs_weightW_le {v : List ℕ} (hlen : v.length ≤ 15) : |weightW v| ≤ 180000 := by
  have hfold_abs : ∀ (ls : List Row) (acc : ℤ),
      (∀ r ∈ ls, r.2.2.natAbs ≤ 10000) →
      (ls.foldl (fun a row =>
        a + if noBinBelow v row.2.1 then row.2.2 * (markWays14 v row.1 : ℤ) else 0) acc).natAbs ≤
      acc.natAbs + ls.length * (10000 * 3375) := by
    intro ls
    induction ls with
    | nil => intro acc _; simp
    | cons r rs ih =>
      intro acc hrs
      simp only [List.foldl_cons, List.length_cons]
      have hr : r.2.2.natAbs ≤ 10000 := hrs r List.mem_cons_self
      have hih := ih (acc + if noBinBelow v r.2.1 then r.2.2 * (markWays14 v r.1 : ℤ) else 0)
        (fun x hx => hrs x (List.mem_cons_of_mem r hx))
      have hterm : (if noBinBelow v r.2.1 then r.2.2 * (markWays14 v r.1 : ℤ) else 0).natAbs ≤
          10000 * 3375 := by
        split_ifs
        · rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul hr (markWays14_le_cube hlen)
        · simp
      have htri := Int.natAbs_add_le acc
        (if noBinBelow v r.2.1 then r.2.2 * (markWays14 v r.1 : ℤ) else 0)
      omega
  have hall : ∀ r ∈ weightTable, r.2.2.natAbs ≤ 10000 := by
    intro r hr
    have hv := List.all_eq_true.mp weightTable_valid r hr
    unfold validRow14 at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.2
  have hbd := hfold_abs weightTable 0 hall
  rw [weightTable_length] at hbd
  simp only [Int.natAbs_zero, zero_add] at hbd
  have hbdR : |(weightInt v : ℝ)| ≤ 1721250000 := by
    have h1 : ((weightInt v).natAbs : ℝ) ≤ ((51 * (10000 * 3375) : ℕ) : ℝ) := by exact_mod_cast hbd
    norm_num at h1; exact h1
  unfold weightW
  rw [abs_div, show |(10000 : ℝ)| = 10000 by norm_num]
  linarith
/-! ### Section 2. Real Coarse Analytic Bridge (B-Spline Certificate to Real Integrals) -/

open MeasureTheory intervalIntegral Set Filter CoarseAnalyticB

noncomputable def directKernel14 (q : ℕ) (isLower : Bool) (rem : ℝ) : ℝ :=
  4 * (if isLower then BjsBridge.u_f (rem / cutR q) else BjsBridge.u_F (rem / cutR q)) / rem

noncomputable def directIterIntegral14 (q : ℕ) (isLower : Bool) : List ℕ → ℝ → ℝ
  | [], rem => directKernel14 q isLower rem
  | i :: rest, rem =>
      ∫ x in cutR i..cutR (i + 1), (1 / x) * directIterIntegral14 q isLower rest (rem - x)

noncomputable def directRowIntegral14 (row : Row) : ℝ :=
  ((row.2.2 : ℝ) / (10000 * (occFact14 row.1 : ℝ))) *
    directIterIntegral14 row.2.1 (decide (0 < row.2.2)) row.1 θ

noncomputable def realDirectIntegral14 : ℝ :=
  (weightTable.map directRowIntegral14).sum

noncomputable def switchSliceIntegral14 : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], rem => if cutR i ≤ rem ∧ rem ≤ cutR (i + 1) then 1 / rem else 0
  | i :: rest, rem =>
      ∫ x in cutR i..cutR (i + 1), (1 / x) * switchSliceIntegral14 rest (rem - x)

noncomputable def switchOccJ14 (v : List ℕ) : ℝ :=
  switchSliceIntegral14 v 1 / (occFact14 v : ℝ)

noncomputable def realSwitchIntegral14 : ℝ :=
  (4 / θ) * (allSwitchOccs14.map (fun v => max (weightW v) 0 * switchOccJ14 v)).sum

private lemma splineDegLe_recip188 (h i : ℕ) (lower : Bool) :
    SplineDegLe 1 (recip188 h i lower) := by
  unfold recip188; exact CoarseAnalyticB.splineDegLe_spline _ _ _

private lemma splineDegLe_kernel188 (q : ℕ) (lower : Bool) :
    SplineDegLe 1 (kernel188 q lower) := by
  unfold kernel188; exact CoarseAnalyticB.splineDegLe_spline _ _ _

private lemma inv_chord_id188 {j : ℕ} (hj : 0 < j) {y : ℝ} (hy : 0 < y) :
    (((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) - 1 / y =
      (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  push_cast; field_simp [hjR.ne', hj1R.ne', hy.ne']; ring

theorem recip188_nonneg (h i : ℕ) (lower : Bool) (y : ℝ) :
    0 ≤ evalSplineK 1 (recip188 h i lower) y / (ChenCoarse.precision : ℝ) := by
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  refine div_nonneg ?_ hP.le
  unfold recip188
  refine evalSpline_spline_nonneg _ _ _ (fun j _ _ => ?_) y
  cases lower
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hj : j = 0
    · subst hj; unfold ChenCoarse.ceilQ; simp
    · have hcl := CoarseAnalyticAux.div_le_ceilQ (Int.ofNat ChenCoarse.precision) (Nat.pos_of_ne_zero hj)
      have hnn : (0 : ℝ) ≤ ((Int.ofNat ChenCoarse.precision : ℤ) : ℝ) / (j : ℝ) := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; positivity
      have h0 : (0 : ℝ) ≤ (ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) j : ℝ) := le_trans hnn hcl
      exact_mod_cast h0
  · simp only [ite_true]; exact Int.natCast_nonneg _

theorem recip188_lower_le {h i : ℕ} (hL : 0 < cutAt i / h)
    {y : ℝ} (hy1 : ((cutAt i / h : ℕ) : ℝ) < y) (hy2 : y ≤ ((cutAt (i + 1) / h : ℕ) : ℝ)) :
    evalSplineK 1 (recip188 h i true) y / (ChenCoarse.precision : ℝ) ≤ 1 / y := by
  set L : ℕ := cutAt i / h
  set U : ℕ := cutAt (i + 1) / h
  set R : ℕ := 4 * L * (L + 1)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc hy1 hy2
  have hj_pos : 0 < j := lt_of_lt_of_le hL hLj
  have hy_pos : 0 < y := lt_trans (by positivity) hy1
  unfold recip188
  change evalSplineK 1 (ChenCoarse.spline L U
    (fun k => Int.ofNat (ChenCoarse.precision * R / (k * (R + 1))))) y / (ChenCoarse.precision : ℝ) ≤ 1 / y
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2]
  have hknot : ∀ k : ℕ, 0 < k →
      ((Int.ofNat (ChenCoarse.precision * R / (k * (R + 1))) : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) ≤ (R : ℝ) / ((R : ℝ) + 1) * (1 / (k : ℝ)) := by
    intro k hk
    have hnat : ChenCoarse.precision * R / (k * (R + 1)) * (k * (R + 1)) ≤
        ChenCoarse.precision * R := Nat.div_mul_le_self _ _
    have hR_le : ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ) *
        ((k * (R + 1) : ℕ) : ℝ) ≤ ((ChenCoarse.precision * R : ℕ) : ℝ) := by exact_mod_cast hnat
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    push_cast at hR_le ⊢
    rw [div_le_iff₀ hP]
    have hmul : ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ) * ((k : ℝ) * ((R : ℝ) + 1)) ≤
        (ChenCoarse.precision : ℝ) * (R : ℝ) := by linarith
    calc ((ChenCoarse.precision * R / (k * (R + 1)) : ℕ) : ℝ)
        ≤ (ChenCoarse.precision : ℝ) * (R : ℝ) / ((k : ℝ) * ((R : ℝ) + 1)) :=
          (le_div_iff₀ (mul_pos hkR hR1)).mpr hmul
      _ = (R : ℝ) / ((R : ℝ) + 1) * (1 / (k : ℝ)) * (ChenCoarse.precision : ℝ) := by
          field_simp [hkR.ne', hR1.ne']
  have hk1 := hknot j hj_pos
  have hk2 := hknot (j + 1) (Nat.succ_pos j)
  have hchord_id := inv_chord_id188 hj_pos hy_pos
  have hbubble : (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) ≤ 1 / 4 := by
    have h1 := CoarseAnalyticAux.mul_sub_le_sq_div_four (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (x := y)
    have hdiff : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
    rw [hdiff] at h1; linarith
  have hjL : (L : ℝ) * ((L : ℝ) + 1) ≤ (j : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    have h1 : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hLj
    push_cast; nlinarith
  have hR_pos : (0 : ℝ) < (R : ℝ) := by dsimp [R]; positivity
  have hR_eq : (R : ℝ) = 4 * (L : ℝ) * ((L : ℝ) + 1) := by dsimp [R]; push_cast; ring
  have hrel : (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤
      (1 / y) * (1 / (R : ℝ)) := by
    have hden_pos : 0 < y * (j : ℝ) * ((j + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    have h2 : (1 / y) * (1 / (R : ℝ)) * (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) =
        (j : ℝ) * ((j + 1 : ℕ) : ℝ) / (R : ℝ) := by field_simp [hy_pos.ne', hR_pos.ne']
    rw [h2, le_div_iff₀ hR_pos, hR_eq]; nlinarith
  have hchord_up :
      (((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
      (1 / y) * (((R : ℝ) + 1) / (R : ℝ)) := by
    have hsum : (1 / y) + (1 / y) * (1 / (R : ℝ)) = (1 / y) * (((R : ℝ) + 1) / (R : ℝ)) := by
      field_simp [hy_pos.ne', hR_pos.ne']
    linarith
  have hscale : (R : ℝ) / ((R : ℝ) + 1) *
      ((((j + 1 : ℕ) : ℝ) - y) * (1 / (j : ℝ)) + (y - (j : ℝ)) * (1 / ((j + 1 : ℕ) : ℝ))) ≤ 1 / y := by
    have h1 := mul_le_mul_of_nonneg_left hchord_up (by positivity : (0 : ℝ) ≤ (R : ℝ) / ((R : ℝ) + 1))
    have h2 : (R : ℝ) / ((R : ℝ) + 1) * ((1 / y) * (((R : ℝ) + 1) / (R : ℝ))) = 1 / y := by
      field_simp [hR_pos.ne', (by positivity : (R : ℝ) + 1 ≠ 0)]
    linarith
  rw [add_div, mul_div_assoc, mul_div_assoc]
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  linarith

theorem recip188_upper_ge {h i : ℕ} (hL : 0 < cutAt i / h)
    {y : ℝ} (hy1 : ((cutAt i / h : ℕ) : ℝ) < y) (hy2 : y ≤ ((cutAt (i + 1) / h : ℕ) : ℝ)) :
    1 / y ≤ evalSplineK 1 (recip188 h i false) y / (ChenCoarse.precision : ℝ) := by
  set L : ℕ := cutAt i / h
  set U : ℕ := cutAt (i + 1) / h
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc hy1 hy2
  have hj_pos : 0 < j := lt_of_lt_of_le hL hLj
  have hy_pos : 0 < y := lt_trans (by positivity) hy1
  unfold recip188
  change 1 / y ≤ evalSplineK 1 (ChenCoarse.spline L U
    (fun k => ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) k)) y / (ChenCoarse.precision : ℝ)
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  have hknot : ∀ k : ℕ, 0 < k →
      1 / (k : ℝ) ≤ (ChenCoarse.ceilQ (Int.ofNat ChenCoarse.precision) k : ℝ) / (ChenCoarse.precision : ℝ) := by
    intro k hk
    have hcl := CoarseAnalyticAux.div_le_ceilQ (Int.ofNat ChenCoarse.precision) hk
    have hdiv := div_le_div_of_nonneg_right hcl hP.le
    have hsimp : ((Int.ofNat ChenCoarse.precision : ℤ) : ℝ) / (k : ℝ) / (ChenCoarse.precision : ℝ) =
        1 / (k : ℝ) := by
      have hkR : (k : ℝ) ≠ 0 := by positivity
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hP.ne', hkR]
    linarith
  have hk1 := hknot j hj_pos
  have hk2 := hknot (j + 1) (Nat.succ_pos j)
  have hchord_id := inv_chord_id188 hj_pos hy_pos
  have hnn : 0 ≤ (y - (j : ℝ)) * (((j + 1 : ℕ) : ℝ) - y) / (y * (j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
    have : 0 ≤ y - (j : ℝ) := by linarith
    have : 0 ≤ ((j + 1 : ℕ) : ℝ) - y := by linarith
    positivity
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  linarith

private lemma kernel188_params {q : ℕ} (hq : q = 0 ∨ q = 1) :
    let b := cutAt q / 3
    21 ≤ b ∧ 3 * b = cutAt q ∧ b * (189 / b) = 189 ∧
    167 * (189 / b) ≤ 1512 ∧ 167 + 1 ≤ 8 * b ∧ 1 ≤ max 1 (b / 2) ∧
    (63 / 1000 : ℝ) ≤ cutR q ∧
    ((mkRat (cutAt q : ℤ) 1000 : ℚ) : ℝ) = cutR q := by
  rcases hq with rfl | rfl <;>
    (refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
     · rw [cutR_eq_div]; unfold cutAt cutsNat; norm_num
     · rw [cutR_eq_div, Rat.mkRat_eq_div]; unfold cutAt cutsNat; norm_num)

theorem kernel188_lower_le {q : ℕ} (hq : q = 0 ∨ q = 1) {y : ℝ}
    (hy1 : ((max 1 (cutAt q / 3 / 2) : ℕ) : ℝ) < y) (hy2 : y ≤ 167) :
    evalSplineK 1 (kernel188 q true) y / (ChenCoarse.precision : ℝ) ≤
      directKernel14 q true ((3 / 1000 : ℝ) * y) + directErrUnit := by
  have hp := kernel188_params hq
  dsimp only at hp
  set b : ℕ := cutAt q / 3
  set L : ℕ := max 1 (b / 2)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < cutR q := lt_of_lt_of_le (by norm_num) hp.2.2.2.2.2.2.1
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc (U := 167) hy1 (by norm_num; exact hy2)
  have hj1 : 1 ≤ j := le_trans hp.2.2.2.2.2.1 hLj
  unfold kernel188
  change evalSplineK 1 (ChenCoarse.spline L 167 _) y / (ChenCoarse.precision : ℝ) ≤ _
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  simp only [ite_true]
  have hknot : ∀ k : ℕ, 1 ≤ k → k ≤ 167 →
      (((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).floor : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) ≤
      (4 / cutR q) * CoarseAnalyticAux.normf ((k : ℝ) / (b : ℝ)) := by
    intro k hk1 hk167
    have hfl_rat : (((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).floor : ℤ) : ℝ) ≤
        ((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) := by
      exact_mod_cast Rat.floor_le (4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
        (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b))
    have hcast : ((4 * ((ChenCoarse.raw (k * (189 / b))).fl : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) /
        (ChenCoarse.precision : ℝ) =
        (4 / cutR q) *
          ((((ChenCoarse.raw (k * (189 / b))).fl : ℝ) / (ChenCoarse.precision : ℝ)) /
            ((k : ℝ) / (b : ℝ))) := by
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, hp.2.2.2.2.2.2.2]
      rw [Rat.mkRat_eq_div]; push_cast
      have hkR : (k : ℝ) ≠ 0 := by positivity
      field_simp [hP.ne', ht_pos.ne', hb_pos.ne', hkR]
    have h189_pos : 1 ≤ 189 / b := by have := hp.2.2.1; nlinarith
    have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1 h189_pos
    have hidx2 : k * (189 / b) ≤ 1512 := (Nat.mul_le_mul_right (189 / b) hk167).trans hp.2.2.2.1
    have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).1
    have harg : ((k * (189 / b) : ℕ) : ℝ) / 189 = (k : ℝ) / (b : ℝ) := by
      have hmul : (b : ℝ) * ((189 / b : ℕ) : ℝ) = 189 := by exact_mod_cast hp.2.2.1
      push_cast; field_simp [hb_pos.ne']; linarith
    rw [harg] at hmesh
    have hdiv_le := div_le_div_of_nonneg_right hfl_rat hP.le
    rw [hcast] at hdiv_le
    have hnorm : (((ChenCoarse.raw (k * (189 / b))).fl : ℝ) / (ChenCoarse.precision : ℝ)) /
        ((k : ℝ) / (b : ℝ)) ≤ CoarseAnalyticAux.normf ((k : ℝ) / (b : ℝ)) :=
      div_le_div_of_nonneg_right hmesh (by positivity)
    exact hdiv_le.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have h8b : 167 + 1 ≤ 8 * b := hp.2.2.2.2.1
  have hk1 := hknot j hj1 (by omega)
  have hk2 := hknot (j + 1) (by omega) (by omega)
  have hs1 : (j : ℝ) / (b : ℝ) ≤ y / (b : ℝ) := div_le_div_of_nonneg_right hyj1.le hb_pos.le
  have hs2 : y / (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hyj2 hb_pos.le
  have hchord := CoarseAnalyticAux.normf_coarse_chord_lower hp.1 hj1 (by omega) hs1 hs2
  have hchord_eq : CoarseAnalyticAux.chord CoarseAnalyticAux.normf
        ((j : ℝ) / (b : ℝ)) (((j + 1 : ℕ) : ℝ) / (b : ℝ)) (y / (b : ℝ)) =
      (((j + 1 : ℕ) : ℝ) - y) * CoarseAnalyticAux.normf ((j : ℝ) / (b : ℝ)) +
      (y - (j : ℝ)) * CoarseAnalyticAux.normf (((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
    have hne : (j : ℝ) / (b : ℝ) ≠ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := by
      push_cast; intro heq; have h1 := (div_left_inj₀ hb_pos.ne').mp heq; linarith
    rw [CoarseAnalyticAux.chord_eq_convex _ hne]; push_cast; field_simp [hb_pos.ne']; ring
  have hker_eq : (4 / cutR q) * CoarseAnalyticAux.normf (y / (b : ℝ)) =
      directKernel14 q true ((3 / 1000 : ℝ) * y) := by
    unfold CoarseAnalyticAux.normf directKernel14
    simp only [ite_true]
    have h3b : cutR q = 3 * (b : ℝ) / 1000 := by
      rw [cutR_eq_div]; have h3bN : (cutAt q : ℝ) = 3 * (b : ℝ) := by exact_mod_cast hp.2.1.symm
      rw [h3bN]
    have hy_pos : 0 < y := lt_trans (by positivity) hy1
    have harg : (3 / 1000 : ℝ) * y / cutR q = y / (b : ℝ) := by rw [h3b]; field_simp [hb_pos.ne']
    rw [harg, h3b]; field_simp [hb_pos.ne', hy_pos.ne']
  have herr : (4 / cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) ≤ directErrUnit := by
    unfold directErrUnit
    have hdiv : 4 / cutR q ≤ 4 / (63 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.2.2.2.2.2.2.1
    calc (4 / cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ))
        ≤ (4 / (63 / 1000 : ℝ)) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (4 / (63 / 1000 : ℝ)) / (40000 * 8 * 21 ^ 2 : ℝ) := by ring
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  have hmul_chord := mul_le_mul_of_nonneg_left hchord (by positivity : 0 ≤ 4 / cutR q)
  rw [hchord_eq] at hmul_chord; linarith

theorem kernel188_upper_ge {q : ℕ} (hq : q = 0 ∨ q = 1) {y : ℝ}
    (hy1 : ((max 1 (cutAt q / 3 / 2) : ℕ) : ℝ) < y) (hy2 : y ≤ 167) :
    directKernel14 q false ((3 / 1000 : ℝ) * y) ≤
      evalSplineK 1 (kernel188 q false) y / (ChenCoarse.precision : ℝ) + directErrUnit := by
  have hp := kernel188_params hq
  dsimp only at hp
  set b : ℕ := cutAt q / 3
  set L : ℕ := max 1 (b / 2)
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < cutR q := lt_of_lt_of_le (by norm_num) hp.2.2.2.2.2.2.1
  obtain ⟨j, hLj, hjU, hyj1, hyj2⟩ := exists_knot_of_Ioc (U := 167) hy1 (by norm_num; exact hy2)
  have hj1 : 1 ≤ j := le_trans hp.2.2.2.2.2.1 hLj
  unfold kernel188
  change _ ≤ evalSplineK 1 (ChenCoarse.spline L 167 _) y / (ChenCoarse.precision : ℝ) + directErrUnit
  rw [evalSpline_spline_chord _ hLj hjU hyj1 hyj2, add_div, mul_div_assoc, mul_div_assoc]
  simp only [Bool.false_eq_true, ite_false]
  have hknot : ∀ k : ℕ, 1 ≤ k → k ≤ 167 →
      (4 / cutR q) * CoarseAnalyticAux.normF ((k : ℝ) / (b : ℝ)) ≤
      (((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).ceil : ℤ) : ℝ) /
        (ChenCoarse.precision : ℝ) := by
    intro k hk1 hk167
    have hcl_rat : ((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) ≤
        (((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b)).ceil : ℤ) : ℝ) := by
      exact_mod_cast Rat.le_ceil (x := 4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
        (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b))
    have hcast : ((4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
          (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) : ℚ) : ℝ) /
        (ChenCoarse.precision : ℝ) =
        (4 / cutR q) *
          ((((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) / (ChenCoarse.precision : ℝ)) /
            ((k : ℝ) / (b : ℝ))) := by
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, hp.2.2.2.2.2.2.2]
      rw [Rat.mkRat_eq_div]; push_cast
      have hkR : (k : ℝ) ≠ 0 := by positivity
      field_simp [hP.ne', ht_pos.ne', hb_pos.ne', hkR]
    have h189_pos : 1 ≤ 189 / b := by have := hp.2.2.1; nlinarith
    have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1 h189_pos
    have hidx2 : k * (189 / b) ≤ 1512 := (Nat.mul_le_mul_right (189 / b) hk167).trans hp.2.2.2.1
    have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).2.2.2
    have harg : ((k * (189 / b) : ℕ) : ℝ) / 189 = (k : ℝ) / (b : ℝ) := by
      have hmul : (b : ℝ) * ((189 / b : ℕ) : ℝ) = 189 := by exact_mod_cast hp.2.2.1
      push_cast; field_simp [hb_pos.ne']; linarith
    rw [harg] at hmesh
    have hdiv_le := div_le_div_of_nonneg_right hcl_rat hP.le
    rw [hcast] at hdiv_le
    have hnorm : CoarseAnalyticAux.normF ((k : ℝ) / (b : ℝ)) ≤
        (((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) / (ChenCoarse.precision : ℝ)) /
          ((k : ℝ) / (b : ℝ)) :=
      div_le_div_of_nonneg_right hmesh (by positivity)
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans hdiv_le
  have h8b : 167 + 1 ≤ 8 * b := hp.2.2.2.2.1
  have hk1 := hknot j hj1 (by omega)
  have hk2 := hknot (j + 1) (by omega) (by omega)
  have hs1 : (j : ℝ) / (b : ℝ) ≤ y / (b : ℝ) := div_le_div_of_nonneg_right hyj1.le hb_pos.le
  have hs2 : y / (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hyj2 hb_pos.le
  have hchord := CoarseAnalyticAux.normF_coarse_chord_upper hp.1 hj1 (by omega) hs1 hs2
  have hchord_eq : CoarseAnalyticAux.chord CoarseAnalyticAux.normF
        ((j : ℝ) / (b : ℝ)) (((j + 1 : ℕ) : ℝ) / (b : ℝ)) (y / (b : ℝ)) =
      (((j + 1 : ℕ) : ℝ) - y) * CoarseAnalyticAux.normF ((j : ℝ) / (b : ℝ)) +
      (y - (j : ℝ)) * CoarseAnalyticAux.normF (((j + 1 : ℕ) : ℝ) / (b : ℝ)) := by
    have hne : (j : ℝ) / (b : ℝ) ≠ ((j + 1 : ℕ) : ℝ) / (b : ℝ) := by
      push_cast; intro heq; have h1 := (div_left_inj₀ hb_pos.ne').mp heq; linarith
    rw [CoarseAnalyticAux.chord_eq_convex _ hne]; push_cast; field_simp [hb_pos.ne']; ring
  have hker_eq : (4 / cutR q) * CoarseAnalyticAux.normF (y / (b : ℝ)) =
      directKernel14 q false ((3 / 1000 : ℝ) * y) := by
    unfold CoarseAnalyticAux.normF directKernel14
    simp only [Bool.false_eq_true, ite_false]
    have h3b : cutR q = 3 * (b : ℝ) / 1000 := by
      rw [cutR_eq_div]; have h3bN : (cutAt q : ℝ) = 3 * (b : ℝ) := by exact_mod_cast hp.2.1.symm
      rw [h3bN]
    have hy_pos : 0 < y := lt_trans (by positivity) hy1
    have harg : (3 / 1000 : ℝ) * y / cutR q = y / (b : ℝ) := by rw [h3b]; field_simp [hb_pos.ne']
    rw [harg, h3b]; field_simp [hb_pos.ne', hy_pos.ne']
  have herr : (4 / cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) ≤ directErrUnit := by
    unfold directErrUnit
    have hdiv : 4 / cutR q ≤ 4 / (63 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp.2.2.2.2.2.2.1
    calc (4 / cutR q) * (1 / (40000 * 8 * 21 ^ 2 : ℝ))
        ≤ (4 / (63 / 1000 : ℝ)) * (1 / (40000 * 8 * 21 ^ 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (4 / (63 / 1000 : ℝ)) / (40000 * 8 * 21 ^ 2 : ℝ) := by ring
  have hm1 := mul_le_mul_of_nonneg_left hk1 (by linarith : 0 ≤ ((j + 1 : ℕ) : ℝ) - y)
  have hm2 := mul_le_mul_of_nonneg_left hk2 (by linarith : 0 ≤ y - (j : ℝ))
  have hmul_chord := mul_le_mul_of_nonneg_left hchord (by positivity : 0 ≤ 4 / cutR q)
  rw [hchord_eq] at hmul_chord; linarith

theorem kernel188_upper_nonneg {q : ℕ} (hq : q = 0 ∨ q = 1) (y : ℝ) :
    0 ≤ evalSplineK 1 (kernel188 q false) y / (ChenCoarse.precision : ℝ) := by
  have hp := kernel188_params hq
  dsimp only at hp
  set b : ℕ := cutAt q / 3
  have hP : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
  refine div_nonneg ?_ hP.le
  unfold kernel188
  refine evalSpline_spline_nonneg _ _ _ (fun k hk1 hk2 => ?_) y
  simp only [Bool.false_eq_true, ite_false]
  have hk1' : 1 ≤ k := le_trans hp.2.2.2.2.2.1 hk1
  have h189_pos : 1 ≤ 189 / b := by have := hp.2.2.1; nlinarith
  have hidx1 : 1 ≤ k * (189 / b) := Nat.mul_pos hk1' h189_pos
  have hidx2 : k * (189 / b) ≤ 1512 := (Nat.mul_le_mul_right (189 / b) hk2).trans hp.2.2.2.1
  have hmesh := (CoarseAnalyticAux.mesh_enclosure (k * (189 / b)) hidx1 hidx2).2.2.2
  have hFu_nn : (0 : ℚ) ≤ ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) := by
    have huF : (0 : ℝ) ≤ BjsBridge.u_F (((k * (189 / b) : ℕ) : ℝ) / 189) :=
      BjsBridge.u_F_nonneg (by positivity)
    have hR : (0 : ℝ) ≤ ((ChenCoarse.raw (k * (189 / b))).Fu : ℝ) := by
      have := huF.trans hmesh
      exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2]) |>.1
    have hZ : (0 : ℤ) ≤ (ChenCoarse.raw (k * (189 / b))).Fu := by exact_mod_cast hR
    exact_mod_cast hZ
  have hden_nn : (0 : ℚ) ≤ mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b := by
    have h1 : (0 : ℚ) ≤ mkRat (cutAt q : ℤ) 1000 := by rw [Rat.mkRat_eq_div]; positivity
    have h2 : (0 : ℚ) ≤ mkRat (k : ℤ) b := by rw [Rat.mkRat_eq_div]; positivity
    exact mul_nonneg h1 h2
  have hv_nn : (0 : ℚ) ≤ 4 * ((ChenCoarse.raw (k * (189 / b))).Fu : ℚ) /
      (mkRat (cutAt q : ℤ) 1000 * mkRat (k : ℤ) b) :=
    div_nonneg (mul_nonneg (by norm_num) hFu_nn) hden_nn
  exact_mod_cast (hv_nn.trans Rat.le_ceil)

private lemma evalSplineK_convList_recip188 {k A B h i : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    (hLU : cutAt i / h < cutAt (i + 1) / h)
    (lower : Bool) (p : ChenCoarse.Spline) {y : ℝ} (hy0 : 0 ≤ y) (hyAB : y ≤ (A : ℝ) / (B : ℝ)) :
    evalSplineK (k + 1) (ChenCoarse.convList p (recip188 h i lower) A B) y =
      ∫ u in ((cutAt i / h : ℕ) : ℝ)..((cutAt (i + 1) / h : ℕ) : ℝ),
        evalSplineK 1 (recip188 h i lower) u * evalSplineK k p (y - u) := by
  unfold recip188
  exact evalSplineK_convList_spline hk hB hLU p _ hy0 hyAB

private noncomputable def scaledDirectIter14 (q : ℕ) (low : Bool) (v : List ℕ) (y : ℝ) : ℝ :=
  directIterIntegral14 q low v ((3 / 1000 : ℝ) * y)

private noncomputable def splineDirectIter14 (q : ℕ) (low : Bool) (v : List ℕ) (y : ℝ) : ℝ :=
  evalSplineK (v.length + 1)
    ((v.map (fun i => recip188 3 i low) ++ [kernel188 q low]).foldl
      (fun z f => ChenCoarse.convList z f 833 5) ChenCoarse.initPoly) y /
    (ChenCoarse.precision : ℝ) ^ (v.length + 1)

private def sumCutU3_14 (v : List ℕ) : ℝ :=
  (v.map (fun i => ((cutAt (i + 1) / 3 : ℕ) : ℝ))).sum

private lemma cutAt_div3_exact14 {i : ℕ} (hi : i < 13) :
    3 * (cutAt i / 3) = cutAt i ∧
    3 * (cutAt (i + 1) / 3) = cutAt (i + 1) ∧
    0 < cutAt i / 3 ∧
    cutAt i / 3 < cutAt (i + 1) / 3 ∧
    cutAt (i + 1) / 3 - cutAt i / 3 ≤ cutAt i / 3 := by
  interval_cases i <;> decide

private lemma cutR_eq_div3_14 {i : ℕ} (h3 : 3 * (cutAt i / 3) = cutAt i) :
    cutR i = (3 / 1000 : ℝ) * ((cutAt i / 3 : ℕ) : ℝ) := by
  rw [cutR_eq_div]
  have hR : (cutAt i : ℝ) = 3 * ((cutAt i / 3 : ℕ) : ℝ) := by exact_mod_cast h3.symm
  rw [hR]; ring

private lemma integral_inv_bin_le_one14 {i : ℕ} (hi : i < 13) :
    ∫ u in ((cutAt i / 3 : ℕ) : ℝ)..((cutAt (i + 1) / 3 : ℕ) : ℝ), (1 / u) ≤ 1 := by
  have hc := cutAt_div3_exact14 hi
  set L : ℕ := cutAt i / 3
  set U : ℕ := cutAt (i + 1) / 3
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
  have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
  have hhi : IntervalIntegrable (fun u : ℝ => 1 / u) volume (L : ℝ) (U : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hLU]
    exact continuousOn_const.div continuousOn_id fun u hu => by linarith [hu.1]
  have hle : ∫ u in (L : ℝ)..(U : ℝ), (1 / u) ≤ ∫ _ in (L : ℝ)..(U : ℝ), (1 / (L : ℝ)) :=
    intervalIntegral.integral_mono_on hLU hhi intervalIntegrable_const fun u hu =>
      one_div_le_one_div_of_le hL_pos hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hdiff : (U : ℝ) - (L : ℝ) ≤ (L : ℝ) := by
    have hnat : U ≤ L + L := by omega
    have hR : (U : ℝ) ≤ (L : ℝ) + (L : ℝ) := by exact_mod_cast hnat
    linarith
  exact hle.trans (by rw [mul_one_div, div_le_one hL_pos]; exact hdiff)

private lemma scaledDirectIter14_cons {q : ℕ} {low : Bool} {i : ℕ} (hi : i < 13)
    (rest : List ℕ) (y : ℝ) :
    scaledDirectIter14 q low (i :: rest) y =
      ∫ u in ((cutAt i / 3 : ℕ) : ℝ)..((cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / u) * scaledDirectIter14 q low rest (y - u) := by
  have hc := cutAt_div3_exact14 hi
  conv_lhs => unfold scaledDirectIter14 directIterIntegral14
  rw [cutR_eq_div3_14 hc.1, cutR_eq_div3_14 hc.2.1]
  have hc0 : (3 / 1000 : ℝ) ≠ 0 := by norm_num
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x : ℝ => (1 / x) * directIterIntegral14 q low rest ((3 / 1000 : ℝ) * y - x))
    (a := ((cutAt i / 3 : ℕ) : ℝ)) (b := ((cutAt (i + 1) / 3 : ℕ) : ℝ)) (c := (3 / 1000 : ℝ)) hc0
  have hsmul : (3 / 1000 : ℝ) •
      ∫ u in ((cutAt i / 3 : ℕ) : ℝ)..((cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / ((3 / 1000 : ℝ) * u)) *
        directIterIntegral14 q low rest ((3 / 1000 : ℝ) * y - (3 / 1000 : ℝ) * u) =
      ∫ u in ((cutAt i / 3 : ℕ) : ℝ)..((cutAt (i + 1) / 3 : ℕ) : ℝ),
        (1 / u) * scaledDirectIter14 q low rest (y - u) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold scaledDirectIter14
    rw [show (3 / 1000 : ℝ) * y - (3 / 1000 : ℝ) * u = (3 / 1000 : ℝ) * (y - u) by ring]
    field_simp [hc0]
  rw [← hsmul, hcomp, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ hc0]

private lemma measurable_u_f14 : Measurable BjsBridge.u_f := by
  have hcont : Continuous BjsBridge.u_f := by
    rw [continuous_iff_continuousAt]; intro x
    rcases lt_or_ge 0 x with hx | hx
    · exact BjsBridge.u_f_continuousOn.continuousAt (Ioi_mem_nhds hx)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x).congr ?_
      filter_upwards [Iio_mem_nhds (by linarith : x < 2)] with t ht
      exact (BjsBridge.u_f_le_two (Set.mem_Iio.mp ht).le).symm
  exact hcont.measurable

private lemma measurable_u_F14 : Measurable BjsBridge.u_F := by
  refine measurable_of_isOpen fun U hU => ?_
  have hsplit : BjsBridge.u_F ⁻¹' U =
      (Set.Ioi (0 : ℝ) ∩ BjsBridge.u_F ⁻¹' U) ∪ (Set.Iic (0 : ℝ) ∩ BjsBridge.u_F ⁻¹' U) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iic]
    by_cases hx : 0 < x
    · simp [hx, not_le.mpr hx]
    · simp [hx, not_lt.mp hx]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · have hopen : IsOpen (Set.Ioi (0 : ℝ) ∩ BjsBridge.u_F ⁻¹' U) := by
      rw [isOpen_iff_mem_nhds]; rintro x ⟨hx, hxu⟩
      exact Filter.inter_mem (Ioi_mem_nhds hx)
        ((BjsBridge.u_F_continuousOn.continuousAt (Ioi_mem_nhds hx)).preimage_mem_nhds (hU.mem_nhds hxu))
    exact hopen.measurableSet
  · have hzero : ∀ x ∈ Set.Iic (0 : ℝ), BjsBridge.u_F x = 0 := fun x hx => by
      unfold BjsBridge.u_F; rw [BuchstabSwitching.buchstabF_le_zero 2 hx]; ring
    by_cases h0 : (0 : ℝ) ∈ U
    · rw [show Set.Iic (0 : ℝ) ∩ BjsBridge.u_F ⁻¹' U = Set.Iic (0 : ℝ) by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun h => h.1, fun hx => ⟨hx, by rw [hzero x hx]; exact h0⟩⟩]
      exact measurableSet_Iic
    · rw [show Set.Iic (0 : ℝ) ∩ BjsBridge.u_F ⁻¹' U = ∅ by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hmem⟩; rw [hzero x hx] at hmem; exact h0 hmem]
      exact MeasurableSet.empty

private lemma measurable_directKernel14 (q : ℕ) (low : Bool) :
    Measurable (directKernel14 q low) := by
  unfold directKernel14
  cases low
  · simp only [Bool.false_eq_true, ite_false]
    exact (measurable_const.mul (measurable_u_F14.comp (measurable_id.div_const _))).div measurable_id
  · simp only [ite_true]
    exact (measurable_const.mul (measurable_u_f14.comp (measurable_id.div_const _))).div measurable_id

lemma directKernel14_continuousOn_Ioi (q : ℕ) (isLower : Bool) :
    ContinuousOn (directKernel14 q isLower) (Set.Ioi 0) := by
  unfold directKernel14
  have hq : 0 < cutR q := cutR_pos q
  have hdiv : ContinuousOn (fun rem : ℝ => rem / cutR q) (Set.Ioi 0) := continuousOn_id.div_const _
  have hmaps : Set.MapsTo (fun rem : ℝ => rem / cutR q) (Set.Ioi 0) (Set.Ioi 0) :=
    fun rem hrem => div_pos hrem hq
  have hu : ContinuousOn (fun rem : ℝ =>
      if isLower then BjsBridge.u_f (rem / cutR q) else BjsBridge.u_F (rem / cutR q)) (Set.Ioi 0) := by
    cases isLower
    · exact BjsBridge.u_F_continuousOn.comp hdiv hmaps
    · exact BjsBridge.u_f_continuousOn.comp hdiv hmaps
  exact (continuousOn_const.mul hu).div continuousOn_id fun rem hrem => ne_of_gt hrem

private lemma scaledDirectIter14_reg (q : ℕ) (low : Bool) (v : List ℕ) (hv : ∀ i ∈ v, i < 13) :
    Measurable (scaledDirectIter14 q low v) ∧
    (∀ y, sumCutU3_14 v < y → 0 ≤ scaledDirectIter14 q low v y) ∧
    (∀ R₁ R₂, sumCutU3_14 v < R₁ → R₁ ≤ R₂ →
      ∃ C : ℝ, ∀ y ∈ Set.Icc R₁ R₂, |scaledDirectIter14 q low v y| ≤ C) := by
  induction v with
  | nil =>
    refine ⟨(measurable_directKernel14 q low).comp (measurable_const.mul measurable_id), ?_, ?_⟩
    · intro y hy
      simp only [sumCutU3_14, List.map_nil, List.sum_nil] at hy
      unfold scaledDirectIter14 directIterIntegral14 directKernel14
      have ht : 0 < cutR q := cutR_pos q
      have hrem : 0 < (3 / 1000 : ℝ) * y := by positivity
      cases low
      · simp only [Bool.false_eq_true, ite_false]
        exact div_nonneg (mul_nonneg (by norm_num) (BjsBridge.u_F_nonneg (div_pos hrem ht))) hrem.le
      · simp only [ite_true]
        exact div_nonneg (mul_nonneg (by norm_num) (BjsBridge.u_f_nonneg _)) hrem.le
    · intro R₁ R₂ hR₁ _
      simp only [sumCutU3_14, List.map_nil, List.sum_nil] at hR₁
      have hcont : ContinuousOn (scaledDirectIter14 q low []) (Set.Icc R₁ R₂) := by
        unfold scaledDirectIter14 directIterIntegral14
        exact (directKernel14_continuousOn_Ioi q low).comp
          (continuousOn_const.mul continuousOn_id) fun y hy =>
            mul_pos (by norm_num : (0 : ℝ) < 3 / 1000) (lt_of_lt_of_le hR₁ hy.1)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨C, fun y hy => by simpa [Real.norm_eq_abs] using hC y hy⟩
  | cons i rest ih =>
    have hi : i < 13 := hv i List.mem_cons_self
    have hrest := ih (fun j hj => hv j (List.mem_cons_of_mem i hj))
    have hc := cutAt_div3_exact14 hi
    set L : ℕ := cutAt i / 3
    set U : ℕ := cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hmeas : Measurable (scaledDirectIter14 q low (i :: rest)) := by
      have heq : scaledDirectIter14 q low (i :: rest) =
          fun y => ∫ u in Set.Ioc (L : ℝ) (U : ℝ), (1 / u) * scaledDirectIter14 q low rest (y - u) := by
        funext y; rw [scaledDirectIter14_cons hi rest y, intervalIntegral.integral_of_le hLU]
      rw [heq]
      have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
          (1 / p.2) * scaledDirectIter14 q low rest (p.1 - p.2)) :=
        ((measurable_const.div measurable_snd).mul
          (hrest.1.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
      exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioc (L : ℝ) (U : ℝ)))).measurable
    refine ⟨hmeas, ?_, ?_⟩
    · intro y hy
      rw [scaledDirectIter14_cons hi rest y]
      refine intervalIntegral.integral_nonneg hLU fun u hu => ?_
      have hsum : sumCutU3_14 (i :: rest) = (U : ℝ) + sumCutU3_14 rest := by simp [sumCutU3_14, U]
      rw [hsum] at hy
      have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
      exact mul_nonneg (by positivity) (hrest.2.1 (y - u) (by linarith [hu.2]))
    · intro R₁ R₂ hR₁ _
      have hsum : sumCutU3_14 (i :: rest) = (U : ℝ) + sumCutU3_14 rest := by simp [sumCutU3_14, U]
      rw [hsum] at hR₁
      obtain ⟨C, hC⟩ := hrest.2.2 (R₁ - (U : ℝ)) (R₂ - (L : ℝ)) (by linarith) (by linarith)
      refine ⟨((U : ℝ) - (L : ℝ)) * ((1 / (L : ℝ)) * max C 0), fun y hy => ?_⟩
      rw [scaledDirectIter14_cons hi rest y]
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun u => (1 / u) * scaledDirectIter14 q low rest (y - u)) hLU
      have hi_abs : IntervalIntegrable (fun u => |(1 / u) * scaledDirectIter14 q low rest (y - u)|)
          volume (L : ℝ) (U : ℝ) := by
        refine intervalIntegrable_of_measurable_bdd
          (((measurable_const.div measurable_id).mul (hrest.1.comp (measurable_const.sub measurable_id))).abs)
          ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
        rw [Set.uIcc_of_le hLU] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        rw [abs_abs, abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
        exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
          ((hC (y - u) ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      have hmono : ∫ u in (L : ℝ)..(U : ℝ), |(1 / u) * scaledDirectIter14 q low rest (y - u)| ≤
          ∫ _ in (L : ℝ)..(U : ℝ), ((1 / (L : ℝ)) * max C 0) :=
        intervalIntegral.integral_mono_on hLU hi_abs intervalIntegrable_const fun u hu => by
          have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
          exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
            ((hC (y - u) ⟨by linarith [hy.1, hu.2], by linarith [hy.2, hu.1]⟩).trans (le_max_left _ _))
            (abs_nonneg _) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      exact habs.trans hmono

private lemma splineDirectIter14_cons {q : ℕ} {low : Bool} {i : ℕ} (hi : i < 13)
    (rest : List ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 833 / 5) :
    splineDirectIter14 q low (i :: rest) y =
      ∫ u in ((cutAt i / 3 : ℕ) : ℝ)..((cutAt (i + 1) / 3 : ℕ) : ℝ),
        (evalSplineK 1 (recip188 3 i low) u / (ChenCoarse.precision : ℝ)) *
        splineDirectIter14 q low rest (y - u) := by
  have hc := cutAt_div3_exact14 hi
  unfold splineDirectIter14
  simp only [List.map_cons, List.cons_append, List.length_cons]
  have hcons := evalSplineR_foldl_convList_cons
    (fun deg j => truncPow (rest.length + 1 + 1 + deg - 1) j y)
    (recip188 3 i low)
    (rest.map (fun j => recip188 3 j low) ++ [kernel188 q low]) 833 5
  change evalSplineR _ _ / _ = _
  rw [hcons]
  have hconv := evalSplineK_convList_recip188 (k := rest.length + 1) (A := 833) (B := 5)
    (by omega) (by norm_num) hc.2.2.2.1 low
    ((rest.map (fun j => recip188 3 j low) ++ [kernel188 q low]).foldl
      (fun z f => ChenCoarse.convList z f 833 5) ChenCoarse.initPoly)
    hy0 (by push_cast; linarith)
  unfold evalSplineK at hconv
  change _ / (ChenCoarse.precision : ℝ) ^ (rest.length + 1 + 1) = _
  rw [hconv, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold evalSplineK; rw [pow_succ']; ring

private lemma splineDirectIter14_lower_le {q : ℕ} (hq : q = 0 ∨ q = 1) (v : List ℕ)
    (hv : ∀ i ∈ v, i < 13) {y : ℝ} (hy1 : 21 + sumCutU3_14 v ≤ y) (hy2 : y ≤ 833 / 5) :
    splineDirectIter14 q true v y ≤ scaledDirectIter14 q true v y + directErrUnit := by
  induction v generalizing y with
  | nil =>
    simp only [sumCutU3_14, List.map_nil, List.sum_nil, add_zero] at hy1
    unfold splineDirectIter14 scaledDirectIter14 directIterIntegral14
    simp only [List.map_nil, List.nil_append, List.length_nil, zero_add, List.foldl_cons,
      List.foldl_nil, pow_one]
    rw [evalSplineK_convList_initPoly (A := 833) (B := 5) (by norm_num) _ (by push_cast; linarith)]
    have hL21 : ((max 1 (cutAt q / 3 / 2) : ℕ) : ℝ) < 21 := by
      rcases hq with rfl | rfl <;> (unfold cutAt cutsNat; norm_num)
    exact kernel188_lower_le hq (lt_of_lt_of_le hL21 hy1) (by linarith)
  | cons i rest ih =>
    have hi : i < 13 := hv i List.mem_cons_self
    have hrest_v : ∀ j ∈ rest, j < 13 := fun j hj => hv j (List.mem_cons_of_mem i hj)
    have hc := cutAt_div3_exact14 hi
    set L : ℕ := cutAt i / 3
    set U : ℕ := cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hsum_nn : 0 ≤ sumCutU3_14 (i :: rest) :=
      List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity
    have hy0 : 0 ≤ y := by linarith
    rw [splineDirectIter14_cons hi rest hy0 hy2, scaledDirectIter14_cons hi rest y]
    have hreg := scaledDirectIter14_reg q true rest hrest_v
    have hsum_cons : sumCutU3_14 (i :: rest) = (U : ℝ) + sumCutU3_14 rest := by simp [sumCutU3_14, U]
    rw [hsum_cons] at hy1
    have hi_lhs : IntervalIntegrable (fun u =>
        (evalSplineK 1 (recip188 3 i true) u / (ChenCoarse.precision : ℝ)) *
        splineDirectIter14 q true rest (y - u)) volume (L : ℝ) (U : ℝ) := by
      unfold splineDirectIter14
      have hm := intervalIntegrable_evalSplineK_mul 1 (rest.length + 1) (recip188 3 i true)
        ((rest.map (fun j => recip188 3 j true) ++ [kernel188 q true]).foldl
          (fun z f => ChenCoarse.convList z f 833 5) ChenCoarse.initPoly) y (L : ℝ) (U : ℝ)
      exact intervalIntegrable_eq
        (hm.div_const ((ChenCoarse.precision : ℝ) * (ChenCoarse.precision : ℝ) ^ (rest.length + 1)))
        (fun _ => by ring)
    have hi_rhs1 : IntervalIntegrable (fun u => (1 / u) * scaledDirectIter14 q true rest (y - u))
        volume (L : ℝ) (U : ℝ) := by
      obtain ⟨C, hC⟩ := hreg.2.2 (y - (U : ℝ)) (y - (L : ℝ)) (by linarith) (by linarith)
      refine intervalIntegrable_of_measurable_bdd
        ((measurable_const.div measurable_id).mul (hreg.1.comp (measurable_const.sub measurable_id)))
        ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
      rw [Set.uIcc_of_le hLU] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
      exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
        ((hC (y - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    have hi_rhs2 : IntervalIntegrable (fun u : ℝ => (1 / u) * directErrUnit) volume (L : ℝ) (U : ℝ) := by
      have hcont : ContinuousOn (fun u : ℝ => (1 / u) * directErrUnit) (Set.uIcc (L : ℝ) (U : ℝ)) := by
        rw [Set.uIcc_of_le hLU]
        exact (continuousOn_const.div continuousOn_id fun u hu =>
          (lt_of_lt_of_le hL_pos (Set.mem_Icc.mp hu).1).ne').mul continuousOn_const
      exact hcont.intervalIntegrable
    have hpt : (fun u =>
        (evalSplineK 1 (recip188 3 i true) u / (ChenCoarse.precision : ℝ)) *
          splineDirectIter14 q true rest (y - u))
        ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
        (fun u => (1 / u) * scaledDirectIter14 q true rest (y - u) + (1 / u) * directErrUnit) := by
      show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hneL] with u hne hu
      have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hne.symm
      have hrec_nn := recip188_nonneg 3 i true u
      have hrec_le := recip188_lower_le hc.2.2.1 hu1 hu.2
      have hih := ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])
      have hsc_nn := hreg.2.1 (y - u) (by linarith [hu.2])
      have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
      calc (evalSplineK 1 (recip188 3 i true) u / (ChenCoarse.precision : ℝ)) *
              splineDirectIter14 q true rest (y - u)
          ≤ (evalSplineK 1 (recip188 3 i true) u / (ChenCoarse.precision : ℝ)) *
              (scaledDirectIter14 q true rest (y - u) + directErrUnit) :=
            mul_le_mul_of_nonneg_left hih hrec_nn
        _ ≤ (1 / u) * (scaledDirectIter14 q true rest (y - u) + directErrUnit) :=
            mul_le_mul_of_nonneg_right hrec_le (by linarith)
        _ = (1 / u) * scaledDirectIter14 q true rest (y - u) + (1 / u) * directErrUnit := by ring
    have hmono := intervalIntegral.integral_mono_ae_restrict hLU hi_lhs (hi_rhs1.add hi_rhs2) hpt
    rw [intervalIntegral.integral_add hi_rhs1 hi_rhs2, intervalIntegral.integral_mul_const] at hmono
    have hbin := integral_inv_bin_le_one14 hi
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    have hmul : (∫ u in (L : ℝ)..(U : ℝ), 1 / u) * directErrUnit ≤ 1 * directErrUnit :=
      mul_le_mul_of_nonneg_right hbin herr_nn
    linarith

private lemma splineDirectIter14_upper_ge {q : ℕ} (hq : q = 0 ∨ q = 1) (v : List ℕ)
    (hv : ∀ i ∈ v, i < 13) {y : ℝ} (hy1 : 21 + sumCutU3_14 v ≤ y) (hy2 : y ≤ 833 / 5) :
    0 ≤ splineDirectIter14 q false v y ∧
    scaledDirectIter14 q false v y ≤ splineDirectIter14 q false v y + directErrUnit := by
  induction v generalizing y with
  | nil =>
    simp only [sumCutU3_14, List.map_nil, List.sum_nil, add_zero] at hy1
    unfold splineDirectIter14 scaledDirectIter14 directIterIntegral14
    simp only [List.map_nil, List.nil_append, List.length_nil, zero_add, List.foldl_cons,
      List.foldl_nil, pow_one]
    rw [evalSplineK_convList_initPoly (A := 833) (B := 5) (by norm_num) _ (by push_cast; linarith)]
    have hL21 : ((max 1 (cutAt q / 3 / 2) : ℕ) : ℝ) < 21 := by
      rcases hq with rfl | rfl <;> (unfold cutAt cutsNat; norm_num)
    exact ⟨kernel188_upper_nonneg hq y, kernel188_upper_ge hq (lt_of_lt_of_le hL21 hy1) (by linarith)⟩
  | cons i rest ih =>
    have hi : i < 13 := hv i List.mem_cons_self
    have hrest_v : ∀ j ∈ rest, j < 13 := fun j hj => hv j (List.mem_cons_of_mem i hj)
    have hc := cutAt_div3_exact14 hi
    set L : ℕ := cutAt i / 3
    set U : ℕ := cutAt (i + 1) / 3
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hc.2.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hc.2.2.1
    have hsum_nn : 0 ≤ sumCutU3_14 (i :: rest) :=
      List.sum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; positivity
    have hy0 : 0 ≤ y := by linarith
    rw [splineDirectIter14_cons hi rest hy0 hy2, scaledDirectIter14_cons hi rest y]
    have hreg := scaledDirectIter14_reg q false rest hrest_v
    have hsum_cons : sumCutU3_14 (i :: rest) = (U : ℝ) + sumCutU3_14 rest := by simp [sumCutU3_14, U]
    rw [hsum_cons] at hy1
    have hnn : 0 ≤ ∫ u in (L : ℝ)..(U : ℝ),
        (evalSplineK 1 (recip188 3 i false) u / (ChenCoarse.precision : ℝ)) *
        splineDirectIter14 q false rest (y - u) :=
      intervalIntegral.integral_nonneg hLU fun u hu =>
        mul_nonneg (recip188_nonneg 3 i false u)
          (ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])).1
    refine ⟨hnn, ?_⟩
    have hi_lhs : IntervalIntegrable (fun u => (1 / u) * scaledDirectIter14 q false rest (y - u))
        volume (L : ℝ) (U : ℝ) := by
      obtain ⟨C, hC⟩ := hreg.2.2 (y - (U : ℝ)) (y - (L : ℝ)) (by linarith) (by linarith)
      refine intervalIntegrable_of_measurable_bdd
        ((measurable_const.div measurable_id).mul (hreg.1.comp (measurable_const.sub measurable_id)))
        ⟨(1 / (L : ℝ)) * max C 0, fun u hu => ?_⟩
      rw [Set.uIcc_of_le hLU] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos)]
      exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
        ((hC (y - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    have hi_rhs1 : IntervalIntegrable (fun u =>
        (evalSplineK 1 (recip188 3 i false) u / (ChenCoarse.precision : ℝ)) *
        splineDirectIter14 q false rest (y - u)) volume (L : ℝ) (U : ℝ) := by
      unfold splineDirectIter14
      have hm := intervalIntegrable_evalSplineK_mul 1 (rest.length + 1) (recip188 3 i false)
        ((rest.map (fun j => recip188 3 j false) ++ [kernel188 q false]).foldl
          (fun z f => ChenCoarse.convList z f 833 5) ChenCoarse.initPoly) y (L : ℝ) (U : ℝ)
      exact intervalIntegrable_eq
        (hm.div_const ((ChenCoarse.precision : ℝ) * (ChenCoarse.precision : ℝ) ^ (rest.length + 1)))
        (fun _ => by ring)
    have hi_rhs2 : IntervalIntegrable (fun u : ℝ => (1 / u) * directErrUnit) volume (L : ℝ) (U : ℝ) := by
      have hcont : ContinuousOn (fun u : ℝ => (1 / u) * directErrUnit) (Set.uIcc (L : ℝ) (U : ℝ)) := by
        rw [Set.uIcc_of_le hLU]
        exact (continuousOn_const.div continuousOn_id fun u hu =>
          (lt_of_lt_of_le hL_pos (Set.mem_Icc.mp hu).1).ne').mul continuousOn_const
      exact hcont.intervalIntegrable
    have hpt : (fun u => (1 / u) * scaledDirectIter14 q false rest (y - u))
        ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
        (fun u =>
          (evalSplineK 1 (recip188 3 i false) u / (ChenCoarse.precision : ℝ)) *
            splineDirectIter14 q false rest (y - u) + (1 / u) * directErrUnit) := by
      show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hneL] with u hne hu
      have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hne.symm
      have hrec_ge := recip188_upper_ge hc.2.2.1 hu1 hu.2
      have hih := ih hrest_v (y := y - u) (by linarith [hu.2]) (by linarith [hu.1])
      have hu_pos : 0 < u := lt_trans hL_pos hu1
      have hmul1 : (1 / u) * scaledDirectIter14 q false rest (y - u) ≤
          (1 / u) * (splineDirectIter14 q false rest (y - u) + directErrUnit) :=
        mul_le_mul_of_nonneg_left hih.2 (by positivity)
      have hmul2 : (1 / u) * splineDirectIter14 q false rest (y - u) ≤
          (evalSplineK 1 (recip188 3 i false) u / (ChenCoarse.precision : ℝ)) *
            splineDirectIter14 q false rest (y - u) :=
        mul_le_mul_of_nonneg_right hrec_ge hih.1
      linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict hLU hi_lhs (hi_rhs1.add hi_rhs2) hpt
    rw [intervalIntegral.integral_add hi_rhs1 hi_rhs2, intervalIntegral.integral_mul_const] at hmono
    have hbin := integral_inv_bin_le_one14 hi
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    have hmul : (∫ u in (L : ℝ)..(U : ℝ), 1 / u) * directErrUnit ≤ 1 * directErrUnit :=
      mul_le_mul_of_nonneg_right hbin herr_nn
    linarith

private def tableRowAdmissible14 (r : Row) : Bool :=
  (r.2.1 == 0 || r.2.1 == 1) &&
  r.1.all (fun i => decide (i < 13)) &&
  decide (105 + 5 * (r.1.map (fun i => cutAt (i + 1) / 3)).sum ≤ 833) &&
  decide (Int.natAbs r.2.2 ≤ 10000)

private theorem all_table_admissible14 :
    weightTable.all tableRowAdmissible14 = true := by decide +kernel

theorem directCert188_sub_loss_le_realDirectIntegral14 :
    (directCert188 : ℝ) - (51 : ℝ) * directErrUnit ≤ realDirectIntegral14 := by
  unfold directCert188 realDirectIntegral14
  have hrow : ∀ r ∈ weightTable,
      (directRowCert188 r : ℝ) - directErrUnit ≤ directRowIntegral14 r := by
    intro r hr
    have hadm := List.all_eq_true.mp all_table_admissible14 r hr
    unfold tableRowAdmissible14 at hadm
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hadm
    rcases hadm with ⟨⟨⟨hq, hbins⟩, hrem⟩, habs⟩
    rcases r with ⟨v, q, w⟩
    dsimp only at hq hbins hrem habs ⊢
    unfold directRowCert188 directRowIntegral14
    dsimp only
    rw [Rat.cast_mul, Rat.mkRat_eq_div, mf14_eq_occFact14]
    push_cast
    set facs := v.map (fun i => recip188 3 i (decide (0 < w))) ++ [kernel188 q (decide (0 < w))]
    have hfacs_ne : facs ≠ [] := by simp [facs]
    have hfacs_deg : ∀ f ∈ facs, SplineDegLe 1 f := by
      intro f hf
      simp only [facs, List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ⟨i, _, rfl⟩ | rfl
      · exact splineDegLe_recip188 3 i _
      · exact splineDegLe_kernel188 q _
    have hcalc := calcAtList_eq_evalSplineK (A := 833) (B := 5) hfacs_ne (by norm_num) hfacs_deg
    have hlen : facs.length = v.length + 1 := by simp [facs]
    rw [hlen] at hcalc
    have hcalc' : (ChenCoarse.calcAtList facs 833 5 : ℝ) =
        splineDirectIter14 q (decide (0 < w)) v (833 / 5) := by
      unfold splineDirectIter14; simpa [facs] using hcalc
    rw [hcalc']
    have hθ_eq : θ = (3 / 1000 : ℝ) * (833 / 5) := by unfold θ; norm_num
    have hreal_eq : directIterIntegral14 q (decide (0 < w)) v θ =
        scaledDirectIter14 q (decide (0 < w)) v (833 / 5) := by
      unfold scaledDirectIter14; rw [hθ_eq]
    rw [hreal_eq]
    have hremR : 21 + sumCutU3_14 v ≤ 833 / 5 := by
      have hR : (105 : ℝ) + 5 * ((v.map (fun i => cutAt (i + 1) / 3)).sum : ℝ) ≤ 833 := by
        exact_mod_cast hrem
      have hsum_cast : ((v.map (fun i => cutAt (i + 1) / 3)).sum : ℝ) = sumCutU3_14 v := by
        unfold sumCutU3_14; rw [Nat.cast_list_sum, List.map_map]; rfl
      rw [hsum_cast] at hR; linarith
    have hocc_ge1 : (1 : ℝ) ≤ (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
    have hocc_pos : (0 : ℝ) < (occFact14 v : ℝ) := by linarith
    have hcoeff_abs : |(w : ℝ) / (10000 * (occFact14 v : ℝ))| ≤ 1 := by
      have hden_pos : (0 : ℝ) < 10000 * (occFact14 v : ℝ) := mul_pos (by norm_num) hocc_pos
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
      have hw_le : |(w : ℝ)| ≤ 10000 := by
        have hwZ : -10000 ≤ w ∧ w ≤ 10000 := by omega
        exact abs_le.mpr ⟨by exact_mod_cast hwZ.1, by exact_mod_cast hwZ.2⟩
      nlinarith
    have herr_nn : 0 ≤ directErrUnit := by unfold directErrUnit; positivity
    by_cases hw : 0 < w
    · have hlow : decide (0 < w) = true := decide_eq_true hw
      rw [hlow]
      have hbound := splineDirectIter14_lower_le hq v hbins hremR le_rfl
      have hc_nn : 0 ≤ (w : ℝ) / (10000 * (occFact14 v : ℝ)) := by
        have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        positivity
      have hc_le1 : (w : ℝ) / (10000 * (occFact14 v : ℝ)) ≤ 1 := (le_abs_self _).trans hcoeff_abs
      have h1 := mul_le_mul_of_nonneg_left hbound hc_nn
      nlinarith
    · have hlow : decide (0 < w) = false := decide_eq_false hw
      rw [hlow]
      have hbound := (splineDirectIter14_upper_ge hq v hbins hremR le_rfl).2
      have hc_np : (w : ℝ) / (10000 * (occFact14 v : ℝ)) ≤ 0 := by
        have hwR : (w : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        exact div_nonpos_of_nonpos_of_nonneg hwR (by positivity)
      have hc_ge : -1 ≤ (w : ℝ) / (10000 * (occFact14 v : ℝ)) := (abs_le.mp hcoeff_abs).1
      have h1 := mul_le_mul_of_nonpos_left hbound hc_np
      nlinarith
  have hsum_le : ∀ (ls : List Row),
      (∀ r ∈ ls, (directRowCert188 r : ℝ) - directErrUnit ≤ directRowIntegral14 r) →
      ((ls.map directRowCert188).sum : ℝ) - (ls.length : ℝ) * directErrUnit ≤
      (ls.map directRowIntegral14).sum := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hr
      simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith [hr r List.mem_cons_self, ih fun x hx => hr x (List.mem_cons_of_mem r hx)]
  have htot := hsum_le weightTable hrow
  have hlen_wt : weightTable.length = 51 := by decide
  rw [hlen_wt] at htot
  simpa using htot

/-! #### Switching Integral Upper Bound -/

private lemma prod_factorial_dvd_factorial_sum14 (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).foldl (fun acc i => acc * Nat.factorial (f i)) 1) ∣
      Nat.factorial ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.map_append, List.sum_append]
    simp only [List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    exact dvd_trans (Nat.mul_dvd_mul_right ih (Nat.factorial (f n)))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma sum_count_eq_length14 (v : List ℕ) (hv : ∀ x ∈ v, x < 14) :
    ((List.range 14).map (fun i => v.count i)).sum = v.length := by
  induction v with
  | nil => decide
  | cons a t ih =>
    have ha : a < 14 := hv a List.mem_cons_self
    have ht := ih (fun x hx => hv x (List.mem_cons_of_mem a hx))
    have hsplit : ∀ (ls : List ℕ),
        (ls.map (fun i => (a :: t).count i)).sum =
          (ls.map (fun i => t.count i)).sum + (ls.map (fun i => if a == i then 1 else 0)).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons x xs ihx => simp only [List.map_cons, List.sum_cons]; rw [ihx, List.count_cons]; omega
    rw [hsplit, ht, List.length_cons]
    have h1 : ((List.range 14).map (fun i => if a == i then 1 else 0)).sum = 1 := by
      interval_cases a <;> decide
    omega

private lemma mf14_dvd_fact (v : List ℕ) (hv : ∀ x ∈ v, x < 14) :
    mf14 v ∣ ChenCoarse.fact v.length := by
  rw [mf14_eq_occFact14, ChenCoarse.fact_eq_factorial, ← sum_count_eq_length14 v hv]
  exact prod_factorial_dvd_factorial_sum14 (fun i => v.count i) 14

private noncomputable def truncCutR14 (i : ℕ) : ℝ :=
  ((cutAt i / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ)

private lemma cutAt_div9_props14 {i : ℕ} (hi : i < 14) :
    9 * (cutAt i / 9) = cutAt i ∧
    0 < cutAt i / 9 ∧
    cutAt i / 9 < cutAt (i + 1) / 9 ∧
    (i < 13 → 9 * (cutAt (i + 1) / 9) = cutAt (i + 1)) := by
  interval_cases i <;> decide

private lemma truncCutR14_eq_cutR {i : ℕ} (hi : i < 14) : truncCutR14 i = cutR i := by
  have hp := cutAt_div9_props14 hi
  unfold truncCutR14; rw [cutR_eq_div]
  have hR : (cutAt i : ℝ) = ((cutAt i / 9 : ℕ) : ℝ) * 9 := by
    have : cutAt i = (cutAt i / 9) * 9 := by omega
    exact_mod_cast this
  rw [hR]; ring

private lemma truncCutR14_succ_le_cutR {i : ℕ} (hi : i < 14) :
    truncCutR14 (i + 1) ≤ cutR (i + 1) ∧
    (i = 13 → truncCutR14 (i + 1) = 999 / 1000) ∧
    (i < 13 → truncCutR14 (i + 1) = cutR (i + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold truncCutR14; rw [cutR_eq_div]
    have hnat : cutAt (i + 1) / 9 * 9 ≤ cutAt (i + 1) := Nat.div_mul_le_self _ _
    have hR : ((cutAt (i + 1) / 9 : ℕ) : ℝ) * 9 ≤ (cutAt (i + 1) : ℝ) := by exact_mod_cast hnat
    linarith
  · intro h13; subst h13; unfold truncCutR14 cutAt cutsNat; norm_num
  · intro hlt; exact truncCutR14_eq_cutR (by omega)

private noncomputable def switchSliceTrunc14 : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], rem => if truncCutR14 i ≤ rem ∧ rem ≤ truncCutR14 (i + 1) then 1 / rem else 0
  | i :: rest, rem =>
      ∫ x in truncCutR14 i..truncCutR14 (i + 1), (1 / x) * switchSliceTrunc14 rest (rem - x)

private lemma switchSliceIntegral14_eq_zero_of_lt (v : List ℕ) {rem : ℝ}
    (h : rem < (v.length : ℝ) * (63 / 1000 : ℝ)) :
    switchSliceIntegral14 v rem = 0 := by
  induction v generalizing rem with
  | nil => rfl
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [switchSliceIntegral14, List.length_singleton, Nat.cast_one, one_mul] at h ⊢
      have hge := cutR_ge_t0 i
      unfold ChenCore.t0 at hge
      have hnot : ¬ (cutR i ≤ rem ∧ rem ≤ cutR (i + 1)) := fun h1 => by linarith [h1.1]
      simp [hnot]
    | cons j rest2 =>
      unfold switchSliceIntegral14
      have hz : ∫ x in cutR i..cutR (i + 1),
            (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x) =
          ∫ _ in cutR i..cutR (i + 1), (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (cutR_mono (Nat.le_succ i))] at hx
        have hge := cutR_ge_t0 i
        unfold ChenCore.t0 at hge
        have hlen : ((i :: j :: rest2).length : ℝ) = ((j :: rest2).length : ℝ) + 1 := by simp
        rw [hlen] at h
        rw [ih (by linarith [hx.1]), mul_zero]
      rw [hz, intervalIntegral.integral_zero]

private lemma switchSliceIntegral14_eq_trunc (v : List ℕ) (hne : v ≠ [])
    (hv : ∀ x ∈ v, x < 14) {rem : ℝ}
    (hrem : rem ≤ 999 / 1000 + ((v.length - 1 : ℕ) : ℝ) * (63 / 1000 : ℝ)) :
    switchSliceIntegral14 v rem = switchSliceTrunc14 v rem := by
  induction v generalizing rem with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    have hi : i < 14 := hv i List.mem_cons_self
    have ht1 := truncCutR14_eq_cutR hi
    have ht2 := truncCutR14_succ_le_cutR hi
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] at hrem
      unfold switchSliceIntegral14 switchSliceTrunc14
      rw [ht1]
      by_cases hi13 : i < 13
      · rw [ht2.2.2 hi13]
      · have heq13 : i = 13 := by omega
        rw [ht2.2.1 heq13, show cutR (i + 1) = 1 by rw [heq13]; exact cutR_fourteen]
        have h1 : rem ≤ 1 := by linarith
        simp [hrem, h1]
    | cons j rest2 =>
      unfold switchSliceIntegral14 switchSliceTrunc14
      rw [ht1]
      have hrest_v : ∀ x ∈ j :: rest2, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      have hcongr : ∀ x ∈ Set.uIcc (cutR i) (truncCutR14 (i + 1)),
          switchSliceIntegral14 (j :: rest2) (rem - x) =
            switchSliceTrunc14 (j :: rest2) (rem - x) := by
        intro x hx
        have hle : cutR i ≤ truncCutR14 (i + 1) := by
          rw [← ht1]; have hp := cutAt_div9_props14 hi; unfold truncCutR14
          have hR : ((cutAt i / 9 : ℕ) : ℝ) ≤ ((cutAt (i + 1) / 9 : ℕ) : ℝ) := by
            exact_mod_cast hp.2.2.1.le
          linarith
        rw [Set.uIcc_of_le hle] at hx
        have hx63 : 63 / 1000 ≤ x := by
          have := cutR_ge_t0 i; unfold ChenCore.t0 at this; linarith [hx.1]
        have hsub_len : (((i :: j :: rest2).length - 1 : ℕ) : ℝ) =
            (((j :: rest2).length - 1 : ℕ) : ℝ) + 1 := by simp
        rw [hsub_len] at hrem
        exact ih (List.cons_ne_nil j rest2) hrest_v (by linarith)
      by_cases hi13 : i < 13
      · rw [ht2.2.2 hi13]
        exact intervalIntegral.integral_congr fun x hx => by rw [hcongr x (by rwa [ht2.2.2 hi13])]
      · have heq13 : i = 13 := by omega
        have ht13 := ht2.2.1 heq13
        have htail_zero : ∀ x ∈ Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1)),
            (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x) = 0 := by
          intro x hx
          have hsub_len : (((i :: j :: rest2).length - 1 : ℕ) : ℝ) = ((j :: rest2).length : ℝ) := by simp
          rw [hsub_len] at hrem; rw [ht13] at hx
          rw [switchSliceIntegral14_eq_zero_of_lt (j :: rest2) (by linarith [hx.1]), mul_zero]
        have hsplit : ∫ x in cutR i..cutR (i + 1),
              (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x) =
            ∫ x in cutR i..truncCutR14 (i + 1),
              (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x) := by
          have hle1 : cutR i ≤ truncCutR14 (i + 1) := by
            rw [ht13, heq13, cutR_eq_div, cutAt_thirteen]; norm_num
          have hle2 : truncCutR14 (i + 1) ≤ cutR (i + 1) := ht2.1
          rw [intervalIntegral.integral_of_le (hle1.trans hle2), intervalIntegral.integral_of_le hle1]
          rw [(Set.Ioc_union_Ioc_eq_Ioc hle1 hle2).symm]
          have hdisj : Disjoint (Set.Ioc (cutR i) (truncCutR14 (i + 1)))
              (Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1))) :=
            Set.Ioc_disjoint_Ioc_of_le le_rfl
          have hzero_on : Set.EqOn
              (fun x => (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x))
              (fun _ => 0) (Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1))) :=
            fun x hx => htail_zero x hx
          have hzero_int : ∫ x in Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1)),
              (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x) = 0 := by
            rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hzero_on, MeasureTheory.integral_zero]
          have hint2 : IntegrableOn
              (fun x => (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x))
              (Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1))) volume :=
            integrableOn_zero.congr_fun hzero_on.symm measurableSet_Ioc
          by_cases hint1 : IntegrableOn
              (fun x => (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x))
              (Set.Ioc (cutR i) (truncCutR14 (i + 1))) volume
          · rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2, hzero_int, add_zero]
          · have hnot : ¬ IntegrableOn
                (fun x => (1 / x) * switchSliceIntegral14 (j :: rest2) (rem - x))
                (Set.Ioc (cutR i) (truncCutR14 (i + 1)) ∪
                 Set.Ioc (truncCutR14 (i + 1)) (cutR (i + 1))) volume := fun h =>
              hint1 (h.mono_set Set.subset_union_left)
            rw [MeasureTheory.integral_undef hnot, MeasureTheory.integral_undef hint1]
        rw [hsplit]
        exact intervalIntegral.integral_congr fun x hx => by rw [hcongr x hx]

private noncomputable def scaledSwitchTrunc14 (v : List ℕ) (y : ℝ) : ℝ :=
  (9 / 1000 : ℝ) * switchSliceTrunc14 v ((9 / 1000 : ℝ) * y)

private lemma scaledSwitchTrunc14_singleton (i : ℕ) (y : ℝ) :
    scaledSwitchTrunc14 [i] y =
      if ((cutAt i / 9 : ℕ) : ℝ) ≤ y ∧ y ≤ ((cutAt (i + 1) / 9 : ℕ) : ℝ) then 1 / y else 0 := by
  unfold scaledSwitchTrunc14 switchSliceTrunc14 truncCutR14
  have h9 : (0 : ℝ) < 9 / 1000 := by norm_num
  have hiff : ((cutAt i / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) ≤ (9 / 1000 : ℝ) * y ∧
      (9 / 1000 : ℝ) * y ≤ ((cutAt (i + 1) / 9 : ℕ) : ℝ) * (9 / 1000 : ℝ) ↔
      ((cutAt i / 9 : ℕ) : ℝ) ≤ y ∧ y ≤ ((cutAt (i + 1) / 9 : ℕ) : ℝ) := by
    constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩)
  simp only [hiff]; split_ifs
  · field_simp [h9.ne']
  · ring

private lemma scaledSwitchTrunc14_cons (i : ℕ) {rest : List ℕ} (hne : rest ≠ []) (y : ℝ) :
    scaledSwitchTrunc14 (i :: rest) y =
      ∫ u in ((cutAt i / 9 : ℕ) : ℝ)..((cutAt (i + 1) / 9 : ℕ) : ℝ),
        (1 / u) * scaledSwitchTrunc14 rest (y - u) := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons j rest2 =>
    conv_lhs => unfold scaledSwitchTrunc14 switchSliceTrunc14
    unfold truncCutR14
    have hc0 : (9 / 1000 : ℝ) ≠ 0 := by norm_num
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => (1 / x) * switchSliceTrunc14 (j :: rest2) ((9 / 1000 : ℝ) * y - x))
      (a := ((cutAt i / 9 : ℕ) : ℝ)) (b := ((cutAt (i + 1) / 9 : ℕ) : ℝ)) (c := (9 / 1000 : ℝ)) hc0
    rw [mul_comm ((cutAt i / 9 : ℕ) : ℝ), mul_comm ((cutAt (i + 1) / 9 : ℕ) : ℝ)]
    have hsmul : (9 / 1000 : ℝ) * ((9 / 1000 : ℝ) *
        ∫ u in ((cutAt i / 9 : ℕ) : ℝ)..((cutAt (i + 1) / 9 : ℕ) : ℝ),
          (1 / ((9 / 1000 : ℝ) * u)) *
          switchSliceTrunc14 (j :: rest2) ((9 / 1000 : ℝ) * y - (9 / 1000 : ℝ) * u)) =
        ∫ u in ((cutAt i / 9 : ℕ) : ℝ)..((cutAt (i + 1) / 9 : ℕ) : ℝ),
          (1 / u) * scaledSwitchTrunc14 (j :: rest2) (y - u) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      unfold scaledSwitchTrunc14
      rw [show (9 / 1000 : ℝ) * y - (9 / 1000 : ℝ) * u = (9 / 1000 : ℝ) * (y - u) by ring]
      field_simp [hc0]
    rw [← hsmul, hcomp, smul_eq_mul, mul_inv_cancel_left₀ hc0]

private lemma scaledSwitchTrunc14_reg (v : List ℕ) (hne : v ≠ []) (hv : ∀ x ∈ v, x < 14) :
    Measurable (scaledSwitchTrunc14 v) ∧
    (∀ y, 0 ≤ scaledSwitchTrunc14 v y) ∧
    ∃ M : ℝ, ∀ y, scaledSwitchTrunc14 v y ≤ M := by
  induction v with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    have hi : i < 14 := hv i List.mem_cons_self
    have hp := cutAt_div9_props14 hi
    set L : ℕ := cutAt i / 9
    set U : ℕ := cutAt (i + 1) / 9
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hp.2.1
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp.2.2.1.le
    cases rest with
    | nil =>
      have heq : scaledSwitchTrunc14 [i] = fun y => if (L : ℝ) ≤ y ∧ y ≤ (U : ℝ) then 1 / y else 0 := by
        funext y; exact scaledSwitchTrunc14_singleton i y
      rw [heq]
      refine ⟨Measurable.ite measurableSet_Icc (measurable_const.div measurable_id) measurable_const,
        fun y => by
          dsimp only
          split_ifs with h
          · exact (one_div_pos.mpr (lt_of_lt_of_le hL_pos h.1)).le
          · exact le_rfl,
        ⟨1 / (L : ℝ), fun y => by
          dsimp only
          split_ifs with h
          · exact one_div_le_one_div_of_le hL_pos h.1
          · positivity⟩⟩
    | cons j rest2 =>
      rcases ih (List.cons_ne_nil j rest2) (fun x hx => hv x (List.mem_cons_of_mem i hx)) with ⟨hrm, hrnn, ⟨M, hrM⟩⟩
      have hM_nn : 0 ≤ M := le_trans (hrnn 0) (hrM 0)
      have hmeas : Measurable (scaledSwitchTrunc14 (i :: j :: rest2)) := by
        have heq : scaledSwitchTrunc14 (i :: j :: rest2) =
            fun y => ∫ u in Set.Ioc (L : ℝ) (U : ℝ),
              (1 / u) * scaledSwitchTrunc14 (j :: rest2) (y - u) := by
          funext y; rw [scaledSwitchTrunc14_cons i (List.cons_ne_nil j rest2) y, intervalIntegral.integral_of_le hLU]
        rw [heq]
        have hsm : StronglyMeasurable (fun p : ℝ × ℝ =>
            (1 / p.2) * scaledSwitchTrunc14 (j :: rest2) (p.1 - p.2)) :=
          ((measurable_const.div measurable_snd).mul
            (hrm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
        exact (hsm.integral_prod_right (ν := volume.restrict (Set.Ioc (L : ℝ) (U : ℝ)))).measurable
      refine ⟨hmeas, fun y => ?_, ⟨((U : ℝ) - (L : ℝ)) * ((1 / (L : ℝ)) * M), fun y => ?_⟩⟩
      · rw [scaledSwitchTrunc14_cons i (List.cons_ne_nil j rest2) y]
        exact intervalIntegral.integral_nonneg hLU fun u hu =>
          mul_nonneg (one_div_pos.mpr (lt_of_lt_of_le hL_pos hu.1)).le (hrnn _)
      · rw [scaledSwitchTrunc14_cons i (List.cons_ne_nil j rest2) y]
        have hi_lhs : IntervalIntegrable
            (fun u => (1 / u) * scaledSwitchTrunc14 (j :: rest2) (y - u)) volume (L : ℝ) (U : ℝ) := by
          refine intervalIntegrable_of_measurable_bdd
            ((measurable_const.div measurable_id).mul (hrm.comp (measurable_const.sub measurable_id)))
            ⟨(1 / (L : ℝ)) * M, fun u hu => ?_⟩
          rw [Set.uIcc_of_le hLU] at hu
          have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos), abs_of_nonneg (hrnn _)]
          exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1) (hrM _) (hrnn _) (by positivity)
        have hmono := intervalIntegral.integral_mono_on hLU hi_lhs intervalIntegrable_const fun u hu =>
          mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1) (hrM _) (hrnn _) (by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; exact hmono

private lemma splineSwitch14_cons {i : ℕ} (hi : i < 14) {rest : List ℕ} (hne : rest ≠ [])
    {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 1000 / 9) :
    evalSplineK ((i :: rest).length) (boxPoly14 (i :: rest)) y /
        (ChenCoarse.precision : ℝ) ^ (i :: rest).length =
      ∫ u in ((cutAt i / 9 : ℕ) : ℝ)..((cutAt (i + 1) / 9 : ℕ) : ℝ),
        (evalSplineK 1 (recip188 9 i false) u / (ChenCoarse.precision : ℝ)) *
        (evalSplineK rest.length (boxPoly14 rest) (y - u) /
          (ChenCoarse.precision : ℝ) ^ rest.length) := by
  have hp := cutAt_div9_props14 hi
  unfold boxPoly14
  have hmap : ∀ (vs : List ℕ),
      vs.foldl (fun p j => ChenCoarse.convList p (recip188 9 j false) 1000 9) ChenCoarse.initPoly =
      (vs.map (fun j => recip188 9 j false)).foldl
        (fun p f => ChenCoarse.convList p f 1000 9) ChenCoarse.initPoly := fun vs => by rw [List.foldl_map]
  rw [hmap (i :: rest), List.map_cons]
  have hcons := evalSplineR_foldl_convList_cons
    (fun deg j => truncPow ((i :: rest).length + deg - 1) j y)
    (recip188 9 i false) (rest.map (fun j => recip188 9 j false)) 1000 9
  unfold evalSplineK
  rw [hcons, ← hmap rest]
  have hconv := evalSplineK_convList_recip188 (k := rest.length) (A := 1000) (B := 9)
    (List.length_pos_iff.mpr hne) (by norm_num) hp.2.2.1 false
    (rest.foldl (fun p j => ChenCoarse.convList p (recip188 9 j false) 1000 9) ChenCoarse.initPoly)
    hy0 (by push_cast; linarith)
  unfold evalSplineK at hconv
  simp only [List.length_cons]
  rw [hconv, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [pow_succ']; ring

private lemma scaledSwitchTrunc14_le_spline (v : List ℕ) (hlen : 2 ≤ v.length)
    (hv : ∀ x ∈ v, x < 14) {y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ 1000 / 9) :
    scaledSwitchTrunc14 v y ≤
      evalSplineK v.length (boxPoly14 v) y / (ChenCoarse.precision : ℝ) ^ v.length := by
  induction v generalizing y with
  | nil => simp at hlen
  | cons i rest ih =>
    have hi : i < 14 := hv i List.mem_cons_self
    have hrest_v : ∀ x ∈ rest, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have hp := cutAt_div9_props14 hi
    set L : ℕ := cutAt i / 9
    set U : ℕ := cutAt (i + 1) / 9
    have hLU : (L : ℝ) ≤ (U : ℝ) := by exact_mod_cast hp.2.2.1.le
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hp.2.1
    cases rest with
    | nil => simp at hlen
    | cons j rest2 =>
      rw [scaledSwitchTrunc14_cons i (List.cons_ne_nil j rest2) y,
          splineSwitch14_cons hi (List.cons_ne_nil j rest2) hy0 hyY]
      rcases scaledSwitchTrunc14_reg (j :: rest2) (List.cons_ne_nil j rest2) hrest_v with ⟨hrm, hrnn, ⟨M, hrM⟩⟩
      have hi_lhs : IntervalIntegrable
          (fun u => (1 / u) * scaledSwitchTrunc14 (j :: rest2) (y - u)) volume (L : ℝ) (U : ℝ) := by
        refine intervalIntegrable_of_measurable_bdd
          ((measurable_const.div measurable_id).mul (hrm.comp (measurable_const.sub measurable_id)))
          ⟨(1 / (L : ℝ)) * max M 0, fun u hu => ?_⟩
        rw [Set.uIcc_of_le hLU] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hL_pos hu.1
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hu_pos), abs_of_nonneg (hrnn _)]
        exact mul_le_mul (one_div_le_one_div_of_le hL_pos hu.1)
          ((hrM _).trans (le_max_left _ _)) (hrnn _) (by positivity)
      have hi_rhs : IntervalIntegrable (fun u =>
          (evalSplineK 1 (recip188 9 i false) u / (ChenCoarse.precision : ℝ)) *
          (evalSplineK (j :: rest2).length (boxPoly14 (j :: rest2)) (y - u) /
            (ChenCoarse.precision : ℝ) ^ (j :: rest2).length)) volume (L : ℝ) (U : ℝ) := by
        have hm := intervalIntegrable_evalSplineK_mul 1 (j :: rest2).length
          (recip188 9 i false) (boxPoly14 (j :: rest2)) y (L : ℝ) (U : ℝ)
        exact intervalIntegrable_eq
          (hm.div_const ((ChenCoarse.precision : ℝ) * (ChenCoarse.precision : ℝ) ^ (j :: rest2).length))
          (fun _ => by ring)
      cases rest2 with
      | nil =>
        have hj : j < 14 := hrest_v j List.mem_cons_self
        have hpj := cutAt_div9_props14 hj
        set Lj : ℕ := cutAt j / 9
        have hpt : (fun u => (1 / u) * scaledSwitchTrunc14 [j] (y - u))
            ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
            (fun u =>
              (evalSplineK 1 (recip188 9 i false) u / (ChenCoarse.precision : ℝ)) *
              (evalSplineK ([j]).length (boxPoly14 [j]) (y - u) /
                (ChenCoarse.precision : ℝ) ^ ([j]).length)) := by
          show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
          have hne_ae : ∀ᵐ u ∂volume, u ≠ y - (Lj : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hneL, hne_ae] with u hneL1 hne hu
          have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hneL1.symm
          have hrec_i := recip188_upper_ge hp.2.1 hu1 hu.2
          have hbox1 : evalSplineK 1 (boxPoly14 [j]) (y - u) =
              evalSplineK 1 (recip188 9 j false) (y - u) := by
            unfold boxPoly14; simp only [List.foldl_cons, List.foldl_nil]
            exact evalSplineK_convList_initPoly (A := 1000) (B := 9) (by norm_num) _
              (by push_cast; linarith [hu.1])
          simp only [List.length_singleton]
          rw [hbox1, pow_one, scaledSwitchTrunc14_singleton]
          split_ifs with hmem
          · have hlt_j : (Lj : ℝ) < y - u :=
              lt_of_le_of_ne hmem.1 fun heq => hne (by linarith)
            have hrec_j := recip188_upper_ge hpj.2.1 hlt_j hmem.2
            have hyu_pos : 0 < y - u := lt_trans (by exact_mod_cast hpj.2.1) hlt_j
            exact mul_le_mul hrec_i hrec_j (by positivity) (recip188_nonneg 9 i false u)
          · rw [mul_zero]
            exact mul_nonneg (recip188_nonneg 9 i false u) (recip188_nonneg 9 j false (y - u))
        exact intervalIntegral.integral_mono_ae_restrict hLU hi_lhs hi_rhs hpt
      | cons k rest3 =>
        have hpt : (fun u => (1 / u) * scaledSwitchTrunc14 (j :: k :: rest3) (y - u))
            ≤ᵐ[volume.restrict (Set.Icc (L : ℝ) (U : ℝ))]
            (fun u =>
              (evalSplineK 1 (recip188 9 i false) u / (ChenCoarse.precision : ℝ)) *
              (evalSplineK (j :: k :: rest3).length (boxPoly14 (j :: k :: rest3)) (y - u) /
                (ChenCoarse.precision : ℝ) ^ (j :: k :: rest3).length)) := by
          show ∀ᵐ u ∂volume.restrict (Set.Icc (L : ℝ) (U : ℝ)), _
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hneL : ∀ᵐ u ∂volume, u ≠ (L : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hneL] with u hneL1 hu
          have hu1 : (L : ℝ) < u := lt_of_le_of_ne hu.1 hneL1.symm
          have hrec_i := recip188_upper_ge hp.2.1 hu1 hu.2
          by_cases hyu0 : 0 ≤ y - u
          · exact mul_le_mul hrec_i (ih (by simp) hrest_v hyu0 (by linarith [hu.1]))
              (hrnn _) (recip188_nonneg 9 i false u)
          · have hlt0 : y - u < 0 := lt_of_not_ge hyu0
            have hzero_sc : scaledSwitchTrunc14 (j :: k :: rest3) (y - u) = 0 := by
              unfold scaledSwitchTrunc14
              have hsc0 : switchSliceTrunc14 (j :: k :: rest3) ((9 / 1000 : ℝ) * (y - u)) = 0 := by
                have hlt_rem : (9 / 1000 : ℝ) * (y - u) <
                    ((j :: k :: rest3).length : ℝ) * (63 / 1000 : ℝ) := by
                  have : (0 : ℝ) ≤ ((j :: k :: rest3).length : ℝ) := Nat.cast_nonneg _
                  nlinarith
                have htr := switchSliceIntegral14_eq_trunc (j :: k :: rest3) (List.cons_ne_nil j _)
                  hrest_v (rem := (9 / 1000 : ℝ) * (y - u)) (by
                    have : (0 : ℝ) ≤ (((j :: k :: rest3).length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                    linarith)
                rw [← htr]; exact switchSliceIntegral14_eq_zero_of_lt _ hlt_rem
              rw [hsc0, mul_zero]
            have hzero_sp : evalSplineK (j :: k :: rest3).length
                (boxPoly14 (j :: k :: rest3)) (y - u) = 0 :=
              evalSplineK_eq_zero_of_nonpos _ _ hlt0.le
            rw [hzero_sc, hzero_sp, zero_div, mul_zero, mul_zero]
        exact intervalIntegral.integral_mono_ae_restrict hLU hi_lhs hi_rhs hpt

theorem realSwitchIntegral14_le_switchCert14 :
    realSwitchIntegral14 ≤ (switchCert14 : ℝ) := by
  unfold realSwitchIntegral14 switchCert14 allSwitchOccs14
  have hθ_eq : (thetaRat : ℝ) = θ := by
    unfold thetaRat θ; rw [Rat.mkRat_eq_div]; norm_num
  have h4θ_pos : 0 < 4 / θ := by unfold θ; norm_num
  have hbox_le : ∀ (k : ℕ), 2 ≤ k → ∀ v ∈ switchBoxesOfRank14 k,
      (4 / θ) * (max (weightW v) 0 * switchOccJ14 v) ≤ (switchBoxCert14 v : ℝ) := by
    intro k hk2 v hv
    obtain ⟨hv_len, hv_lt14⟩ := switchBoxesOfRank14_fwd k hv
    unfold switchBoxCert14 switchBoxInt14
    rw [hv_len, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, hθ_eq]
    by_cases hw : 0 < weightInt v
    · simp only [hw, ite_true]
      have hW_pos : 0 < weightW v := by
        unfold weightW
        have hwR : (0 : ℝ) < (weightInt v : ℝ) := by exact_mod_cast hw
        positivity
      rw [max_eq_left hW_pos.le]
      have htr : switchSliceIntegral14 v 1 = switchSliceTrunc14 v 1 := by
        refine switchSliceIntegral14_eq_trunc v (List.ne_nil_of_length_pos (by omega)) hv_lt14 ?_
        rw [hv_len]
        have hk2R : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
        linarith
      have hsc_eq : switchSliceIntegral14 v 1 =
          (1000 / 9 : ℝ) * scaledSwitchTrunc14 v (1000 / 9) := by
        unfold scaledSwitchTrunc14
        rw [show (9 / 1000 : ℝ) * (1000 / 9 : ℝ) = 1 by norm_num, htr]; ring
      have hsp := scaledSwitchTrunc14_le_spline v (by omega) hv_lt14 (by norm_num) le_rfl
      rw [hv_len] at hsp
      have hdeg : SplineDegLe k (boxPoly14 v) := by
        unfold boxPoly14
        rw [show v.foldl (fun p i => ChenCoarse.convList p (recip188 9 i false) 1000 9)
              ChenCoarse.initPoly =
            (v.map (fun i => recip188 9 i false)).foldl
              (fun p f => ChenCoarse.convList p f 1000 9) ChenCoarse.initPoly by rw [List.foldl_map]]
        have hlen_map : (v.map (fun i => recip188 9 i false)).length = k := by
          rw [List.length_map, hv_len]
        rw [← hlen_map]
        exact splineDegLe_foldl_convList _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨i, _, rfl⟩; exact splineDegLe_recip188 9 i false) 1000 9
      have hdot := dotList_div_eq_evalSplineK (A := 1000) (B := 9) (by omega) (by norm_num) hdeg
      push_cast at hdot
      rw [← hdot] at hsp
      have hdvd : mf14 v ∣ ChenCoarse.fact k := by rw [← hv_len]; exact mf14_dvd_fact v hv_lt14
      have hmf_pos : (0 : ℝ) < (mf14 v : ℝ) := by rw [mf14_eq_occFact14]; exact_mod_cast occFact14_pos v
      have hfk_pos : (0 : ℝ) < (ChenCoarse.fact k : ℝ) := by rw [ChenCoarse.fact_eq_factorial]; positivity
      have hf2k_pos : (0 : ℝ) < (ChenCoarse.fact (2 * k - 1) : ℝ) := by
        rw [ChenCoarse.fact_eq_factorial]; positivity
      have hpow9 : (9 : ℝ) ^ (2 * k) = 9 * (9 : ℝ) ^ (2 * k - 1) := by
        have : 2 * k = (2 * k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hrhs_eq :
          ((mkRat (weightInt v * Int.ofNat (ChenCoarse.fact k / mf14 v) *
              ChenCoarse.dotList (boxPoly14 v) 1000 9 k)
            (10 * ChenCoarse.precision ^ k * 9 ^ (2 * k) * ChenCoarse.fact (2 * k - 1) *
              ChenCoarse.fact k) : ℚ) : ℝ) =
          weightW v *
            ((1000 / 9 : ℝ) *
              ((ChenCoarse.dotList (boxPoly14 v) 1000 9 k : ℝ) /
                ((9 : ℝ) ^ (2 * k - 1) * (ChenCoarse.fact (2 * k - 1) : ℝ)) /
                (ChenCoarse.precision : ℝ) ^ k) / (occFact14 v : ℝ)) := by
        rw [Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
        unfold weightW
        rw [← mf14_eq_occFact14 v]
        simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [hpow9]
        have h9ne : (9 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
        have hPne : (ChenCoarse.precision : ℝ) ^ k ≠ 0 := by
          have : (0 : ℝ) < (ChenCoarse.precision : ℝ) := by unfold ChenCoarse.precision; norm_num
          positivity
        have hmf_eq : ((ChenCoarse.fact k / mf14 v : ℕ) : ℝ) * (mf14 v : ℝ) =
            (ChenCoarse.fact k : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
        field_simp [hmf_pos.ne', hfk_pos.ne', hf2k_pos.ne', h9ne, hPne]
        rw [← hmf_eq]; ring
      rw [hrhs_eq]
      unfold switchOccJ14; rw [hsc_eq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hW_pos.le) h4θ_pos.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsp (by norm_num))
        (by exact_mod_cast (occFact14_pos v).le)
    · simp only [hw, ite_false]
      have hW_np : weightW v ≤ 0 := by
        unfold weightW
        have hwR : (weightInt v : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hw)
        exact div_nonpos_of_nonpos_of_nonneg hwR (by norm_num)
      rw [max_eq_right hW_np, zero_mul, mul_zero]; simp [mkRat]
  have hrank_le : ∀ (k : ℕ), 2 ≤ k →
      (4 / θ) * ((switchBoxesOfRank14 k).map (fun v => max (weightW v) 0 * switchOccJ14 v)).sum ≤
      (switchRankCert14 k : ℝ) := by
    intro k hk2
    rw [switchRankCert14_eq_sum_boxCert k]
    have haux : ∀ (ls : List (List ℕ)),
        (∀ v ∈ ls, (4 / θ) * (max (weightW v) 0 * switchOccJ14 v) ≤ (switchBoxCert14 v : ℝ)) →
        (4 / θ) * (ls.map (fun v => max (weightW v) 0 * switchOccJ14 v)).sum ≤
          ((ls.map switchBoxCert14).sum : ℝ) := by
      intro ls; induction ls with
      | nil => intro _; simp
      | cons v vs ih =>
        intro hls; simp only [List.map_cons, List.sum_cons, Rat.cast_add]; rw [mul_add]
        exact add_le_add (hls v List.mem_cons_self) (ih fun u hu => hls u (List.mem_cons_of_mem v hu))
    exact haux (switchBoxesOfRank14 k) (hbox_le k hk2)
  have hflat : ∀ (ns : List ℕ),
      (4 / θ) * (((ns.flatMap (fun i => switchBoxesOfRank14 (2 + i))).map
          (fun v => max (weightW v) 0 * switchOccJ14 v)).sum) ≤
      ((ns.map (fun i => switchRankCert14 (2 + i))).sum : ℝ) := by
    intro ns; induction ns with
    | nil => simp
    | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Rat.cast_add]
      rw [mul_add]; exact add_le_add (hrank_le (2 + i) (by omega)) ih
  exact hflat (List.range 14)

private lemma margin_ge_combine14 {m d l s rD rS : ℝ}
    (hd : d - l ≤ rD) (hs : rS ≤ s) (hm : m ≤ d - l - s) :
    m ≤ rD - rS := by
  linarith

theorem real_margin_188_ge :
    (28 / 1000 : ℝ) ≤ realDirectIntegral14 - realSwitchIntegral14 := by
  have hd_num : (((3512779489 : ℚ) / 1000000000) : ℝ) ≤ (directCert188 : ℝ) := by
    exact_mod_cast directCert188_ge
  have hs_num : (switchCert14 : ℝ) ≤ (((3483773471 : ℚ) / 1000000000) : ℝ) := by
    exact_mod_cast switchCert14_le
  have h1 : (3512779489 : ℝ) / 1000000000 ≤ (directCert188 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hd_num
  have h2 : (switchCert14 : ℝ) ≤ (3483773471 : ℝ) / 1000000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hs_num
  have hD := le_trans (sub_le_sub_right h1 _) directCert188_sub_loss_le_realDirectIntegral14
  have hS := le_trans realSwitchIntegral14_le_switchCert14 h2
  have hnum : (28 / 1000 : ℝ) ≤
      (3512779489 : ℝ) / 1000000000 - (51 : ℝ) * directErrUnit -
        (3483773471 : ℝ) / 1000000000 := by
    unfold directErrUnit; norm_num
  exact margin_ge_combine14 hD hS hnum
/-! ### Section 3A. 14-Bin Occupancy Vector and Semiprime `(88 / 100)` Classification -/

open Finset BuchstabSwitching ChenMertens

noncomputable def binOf14 (N p : ℕ) : ℕ :=
  ((List.range 14).find? (fun i =>
    decide ((N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1)))).getD 14

noncomputable def occVec14 (N m : ℕ) : List ℕ :=
  (m.primeFactors.toList.map (binOf14 N)).mergeSort (fun a b => decide (a ≤ b))

theorem occVec14_length (N m : ℕ) : (occVec14 N m).length = m.primeFactors.card := by
  unfold occVec14; simp

private lemma find?_range_eq_some14 {n i : ℕ} {f : ℕ → Bool}
    (hi : i < n) (hfi : f i = true) (hprev : ∀ j < i, f j = false) :
    (List.range n).find? f = some i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    by_cases him : i < m
    · rw [ih him]; rfl
    · have : i = m := by omega
      subst this
      have hnone : (List.range i).find? f = none :=
        List.find?_eq_none.mpr fun j hj => by simp [hprev j (List.mem_range.mp hj)]
      simp [hnone, hfi]

theorem binOf14_eq_iff {N p i : ℕ} (hN : 2 ≤ N) (hi : i < 14) :
    binOf14 N p = i ↔ (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  unfold binOf14
  constructor
  · intro hbin
    cases hfind : (List.range 14).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) with
    | none => rw [hfind] at hbin; simp at hbin; omega
    | some j =>
      rw [hfind] at hbin; simp at hbin; subst hbin
      have htrue := List.find?_some hfind
      exact of_decide_eq_true htrue
  · intro hp
    have hfind : (List.range 14).find? (fun j =>
        decide ((N : ℝ) ^ cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (j + 1))) = some i :=
      find?_range_eq_some14 hi (decide_eq_true hp) fun j hj => decide_eq_false fun hjp => by
        have hpow := Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_mono (a := j + 1) (b := i) (by omega))
        linarith [hp.1, hjp.2]
    rw [hfind]; rfl

theorem binOf14_spec_of_bounds {N p : ℕ} (_hN : 2 ≤ N)
    (hlo : (N : ℝ) ^ ChenCore.t0 ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ)) :
    binOf14 N p < 14 ∧
      (N : ℝ) ^ cutR (binOf14 N p) ≤ (p : ℝ) ∧
      (p : ℝ) < (N : ℝ) ^ cutR (binOf14 N p + 1) := by
  let pred : ℕ → Bool := fun i =>
    decide ((N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1))
  have hex : ∃ i ∈ List.range 14, pred i = true := by
    have h14 : (p : ℝ) < (N : ℝ) ^ cutR 14 := by rw [cutR_fourteen, Real.rpow_one]; exact hhi
    have hex_lt : ∃ k : ℕ, k < 14 ∧ (p : ℝ) < (N : ℝ) ^ cutR (k + 1) := ⟨13, by omega, h14⟩
    let i := Nat.find hex_lt
    have hi_spec := Nat.find_spec hex_lt
    have hi_lo : (N : ℝ) ^ cutR i ≤ (p : ℝ) := by
      by_cases hi0 : i = 0
      · rw [hi0, cutR_zero]; exact hlo
      · have hprev : ¬ (i - 1 < 14 ∧ (p : ℝ) < (N : ℝ) ^ cutR (i - 1 + 1)) :=
          Nat.find_min hex_lt (by omega)
        rw [show i - 1 + 1 = i by omega] at hprev
        push Not at hprev
        exact hprev (by omega)
    exact ⟨i, List.mem_range.mpr hi_spec.1, decide_eq_true ⟨hi_lo, hi_spec.2⟩⟩
  have hne : (List.range 14).find? pred ≠ none := fun hnone => by
    rcases hex with ⟨i, hi, hpi⟩
    have := List.find?_eq_none.mp hnone i hi
    simp [hpi] at this
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : i ∈ List.range 14 := List.mem_of_find?_eq_some hi
  have hbd : (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1) := by
    have htrue := List.find?_some hi
    dsimp only [pred] at htrue
    exact of_decide_eq_true htrue
  have hbin : binOf14 N p = i := by
    unfold binOf14; change ((List.range 14).find? pred).getD 14 = i; rw [hi]; rfl
  rw [hbin]
  exact ⟨List.mem_range.mp hmem, hbd.1, hbd.2⟩

theorem count_occVec14_eq_card_filter (N m i : ℕ) :
    (occVec14 N m).count i = (m.primeFactors.filter (fun p => binOf14 N p = i)).card := by
  unfold occVec14
  rw [(List.mergeSort_perm _ _).count_eq]
  have hcnt : ∀ l : List ℕ, (l.map (binOf14 N)).count i =
      (l.filter (fun x => decide (binOf14 N x = i))).length := fun l => by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
      by_cases h0 : binOf14 N a = i <;> simp [h0, beq_false_of_ne]
  rw [hcnt, ← List.toFinset_card_of_nodup ((Finset.nodup_toList m.primeFactors).filter _)]
  congr 1; ext p; simp

private lemma prod_primeFactors_eq_self14 {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  calc ∏ q ∈ m.primeFactors, q
      = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := by
          refine Finset.prod_congr rfl fun q hq => ?_
          have hle1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
          have hge1 : 1 ≤ m.factorization q :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((Nat.support_factorization m).symm ▸ hq))
          rw [le_antisymm hle1 hge1, pow_one]
    _ = m := hfac

/-- Key arithmetic classification: every squarefree `m ∈ [N ^ (9999/10000), N)` with all prime
factors `≥ N ^ t0` either lies in `goodOccs14` (and is prime or `q₁ * q₂` with
`q₁ ≤ q₂ ^ (88 / 100)`) or lies in `allSwitchOccs14`. -/
theorem good_or_switch_of_sqfree_ge_9999 {N m : ℕ} (hN : 4 ≤ N)
    (hm2 : 2 ≤ m) (hmN : m < N) (hsq : Squarefree m)
    (hbig : (N : ℝ) ^ (9999 / 10000 : ℝ) ≤ (m : ℝ))
    (hrough : ∀ p ∈ m.primeFactors, (N : ℝ) ^ ChenCore.t0 ≤ (p : ℝ)) :
    (occVec14 N m ∈ goodOccs14 ∧
      (m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = m ∧
        (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100))) ∨
    occVec14 N m ∈ allSwitchOccs14 := by
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  set v := occVec14 N m
  have hperm : List.Perm v (m.primeFactors.toList.map (binOf14 N)) := List.mergeSort_perm _ _
  have hv_len : v.length = m.primeFactors.card := occVec14_length N m
  have hne_pf : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩⟩
  have hlen1 : 1 ≤ v.length := by rw [hv_len]; exact Finset.card_pos.mpr hne_pf
  have hlen15 : v.length ≤ 15 := by
    rw [hv_len]; exact ChenTwin2h.primeFactors_card_le_15_of_bounds hN (by omega) hmN hrough
  have hv14 : ∀ x ∈ v, x < 14 := fun x hx => by
    rcases List.mem_map.mp (hperm.subset hx) with ⟨q, hq, rfl⟩
    have hqm : q ∈ m.primeFactors := Finset.mem_toList.mp hq
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqm)
    exact (binOf14_spec_of_bounds (by omega) (hrough q hqm)
      (by exact_mod_cast lt_of_le_of_lt hqle hmN)).1
  have hpw : v.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (trans := by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
      (total := by intro a b; simp; omega)
      (m.primeFactors.toList.map (binOf14 N))
    exact h.imp fun {a b} hab => of_decide_eq_true hab
  have hprod_m : ∏ q ∈ m.primeFactors, (q : ℝ) = (m : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_self14 hm0 hsq]
  -- Lower exponent sum `< 1000`
  have hlo : (v.map cutAt).sum < 1000 := by
    have hsum_eq : (v.map cutAt).sum = ∑ q ∈ m.primeFactors, cutAt (binOf14 N q) := by
      rw [(hperm.map _).sum_eq, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]; rfl
    have hcast : ((v.map cutAt).sum : ℝ) / 1000 = ∑ q ∈ m.primeFactors, cutR (binOf14 N q) := by
      rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => (cutR_eq_div _).symm
    have hle_m : (N : ℝ) ^ (∑ q ∈ m.primeFactors, cutR (binOf14 N q)) ≤ (m : ℝ) := by
      rw [← hprod_m, Real.rpow_sum_of_pos hNpos]
      refine Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hNpos.le _) fun q hq => ?_
      have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
      exact (binOf14_spec_of_bounds (by omega) (hrough q hq)
        (by exact_mod_cast lt_of_le_of_lt hqle hmN)).2.1
    have hexp_lt : (∑ q ∈ m.primeFactors, cutR (binOf14 N q)) < 1 := by
      by_contra hge; push Not at hge
      have hN_le : (N : ℝ) ≤ (N : ℝ) ^ (∑ q ∈ m.primeFactors, cutR (binOf14 N q)) := by
        conv_lhs => rw [← Real.rpow_one (N : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
      have hmNR : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
      linarith
    rw [← hcast] at hexp_lt
    have hR : ((v.map cutAt).sum : ℝ) < 1000 := by linarith
    exact_mod_cast hR
  -- Upper exponent sum `> 999`
  have hhi999 : 999 < (v.map (fun i => cutAt (i + 1))).sum := by
    have hsum_eq : (v.map (fun i => cutAt (i + 1))).sum =
        ∑ q ∈ m.primeFactors, cutAt (binOf14 N q + 1) := by
      rw [(hperm.map _).sum_eq, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe,
        Finset.coe_toList]; rfl
    have hcast : ((v.map (fun i => cutAt (i + 1))).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, cutR (binOf14 N q + 1) := by
      rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => (cutR_eq_div _).symm
    have hm_lt : (m : ℝ) < (N : ℝ) ^ (∑ q ∈ m.primeFactors, cutR (binOf14 N q + 1)) := by
      rw [← hprod_m, Real.rpow_sum_of_pos hNpos]
      have hlt_each : ∀ q ∈ m.primeFactors, (q : ℝ) < (N : ℝ) ^ cutR (binOf14 N q + 1) := fun q hq => by
        have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
        exact (binOf14_spec_of_bounds (by omega) (hrough q hq)
          (by exact_mod_cast lt_of_le_of_lt hqle hmN)).2.2
      have hprod_strict : ∀ s : Finset ℕ, s.Nonempty →
          (∀ q ∈ s, (0 : ℝ) < (q : ℝ)) →
          (∀ q ∈ s, (q : ℝ) < (N : ℝ) ^ cutR (binOf14 N q + 1)) →
          ∏ q ∈ s, (q : ℝ) < ∏ q ∈ s, (N : ℝ) ^ cutR (binOf14 N q + 1) := by
        intro s hs hpos hlt
        induction s using Finset.induction_on with
        | empty => simp at hs
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha_pos := hpos a (Finset.mem_insert_self a t)
          have ha_lt := hlt a (Finset.mem_insert_self a t)
          by_cases ht : t = ∅
          · subst ht; simpa using ha_lt
          · have hih := ih (Finset.nonempty_iff_ne_empty.mpr ht)
              (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
              (fun q hq => hlt q (Finset.mem_insert_of_mem hq))
            exact mul_lt_mul'' ha_lt hih ha_pos.le
              (Finset.prod_pos fun q hq => hpos q (Finset.mem_insert_of_mem hq)).le
      exact hprod_strict m.primeFactors hne_pf
        (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) hlt_each
    have hexp_gt : (9999 / 10000 : ℝ) < ∑ q ∈ m.primeFactors, cutR (binOf14 N q + 1) := by
      by_contra hle; push Not at hle
      linarith [Real.rpow_le_rpow_of_exponent_le hN1.le hle, hbig, hm_lt]
    rw [← hcast] at hexp_gt
    have hR : (999 : ℝ) < ((v.map (fun i => cutAt (i + 1))).sum : ℝ) := by linarith
    exact_mod_cast hR
  -- Split by `v.length = 1`, `v.length = 2`, or `3 ≤ v.length`
  rcases eq_or_lt_of_le hlen1 with hlen_eq1 | hlen_ge2
  · -- Case `v.length = 1`: `m` is prime and `v = [13]`
    left
    have hcard1 : m.primeFactors.card = 1 := by omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hset⟩
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_singleton_self p)
    have hpm := prod_primeFactors_eq_self14 hm0 hsq
    rw [hset, Finset.prod_singleton] at hpm
    have hmP : m.Prime := hpm ▸ hpP
    obtain ⟨i, hv_eq⟩ : ∃ i, v = [i] := by
      cases hv_c : v with
      | nil => simp [hv_c] at hlen_eq1
      | cons i rest =>
        have hr0 : rest.length = 0 := by
          have hvl : v.length = 1 := hlen_eq1.symm
          rw [hv_c, List.length_cons] at hvl; omega
        exact ⟨i, by rw [List.eq_nil_of_length_eq_zero hr0]⟩
    have hi14 : i < 14 := hv14 i (by simp [hv_eq])
    have hcut_gt : 999 < cutAt (i + 1) := by simpa [hv_eq] using hhi999
    have hi13 : i = 13 := by
      by_contra hne13
      have hlt13 : i < 13 := by omega
      have hle657 : cutAt (i + 1) ≤ 657 := by interval_cases i <;> decide
      omega
    subst hi13
    exact ⟨by unfold goodOccs14; simp [hv_eq], Or.inl hmP⟩
  · -- `2 ≤ v.length`: upgrade `999 < sum` to `1000 < sum` via mod-9 divisibility
    have hhi1000 : 1000 < (v.map (fun i => cutAt (i + 1))).sum := by
      by_cases h13 : 13 ∈ v
      · obtain ⟨l₁, l₂, hv_eq⟩ := List.append_of_mem h13
        have hlen_other : 1 ≤ l₁.length + l₂.length := by
          have := congrArg List.length hv_eq; simp at this; omega
        have hge81 : ∀ l : List ℕ, 81 * l.length ≤ (l.map (fun i => cutAt (i + 1))).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ihl =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hx81 : 81 ≤ cutAt (x + 1) := by
              by_cases hx : x < 14
              · interval_cases x <;> decide
              · rw [cutAt_ge_14 (by omega)]; decide
            omega
        rw [hv_eq]
        have hc14 : cutAt (13 + 1) = 1000 := cutAt_fourteen
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hc14]
        have h1 := hge81 l₁; have h2 := hge81 l₂; omega
      · have hdvd9 : 9 ∣ (v.map (fun i => cutAt (i + 1))).sum := by
          have hgen : ∀ l : List ℕ, (∀ x ∈ l, x < 13) →
              9 ∣ (l.map (fun i => cutAt (i + 1))).sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons x xs ihl =>
              intro hxs; simp only [List.map_cons, List.sum_cons]
              have hx13 : x < 13 := hxs x List.mem_cons_self
              have h9x : 9 ∣ cutAt (x + 1) := by interval_cases x <;> decide
              exact dvd_add h9x (ihl fun y hy => hxs y (List.mem_cons_of_mem x hy))
          exact hgen v fun x hx => by
            have := hv14 x hx; have : x ≠ 13 := fun h => h13 (h ▸ hx); omega
        rcases hdvd9 with ⟨k, hk⟩; omega
    have hmem_valid : v ∈ validBoxesRevAux14 v.length 13 0 0 [] :=
      mem_validBoxesRevAux14_of_sorted hv14 hpw hlo hhi1000
    rcases eq_or_lt_of_le (show 2 ≤ v.length by omega) with hlen_eq2 | hlen_ge3
    · -- Case `v.length = 2`
      have hv_len2 : v.length = 2 := hlen_eq2.symm
      rw [hv_len2] at hmem_valid
      obtain ⟨i, j, hv_eq⟩ : ∃ i j, v = [i, j] := by
        cases hv_c : v with
        | nil => simp [hv_c] at hv_len2
        | cons i rest =>
          cases hr_c : rest with
          | nil => simp [hv_c, hr_c] at hv_len2
          | cons j rest2 =>
            have hr0 : rest2.length = 0 := by
              rw [hv_c, hr_c, List.length_cons, List.length_cons] at hv_len2; omega
            exact ⟨i, j, by rw [List.eq_nil_of_length_eq_zero hr0]⟩
      have hij : i ≤ j := by
        rw [hv_eq] at hpw; exact (List.pairwise_cons.mp hpw).1 j List.mem_cons_self
      by_cases hi11 : i < 11
      · -- Good asymmetric semiprime `q₁ ≤ q₂ ^ (88 / 100)`!
        left
        have hgood : v ∈ goodOccs14 := by
          unfold goodOccs14
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨hmem_valid, ?_⟩)
          simp [hv_eq, hi11]
        refine ⟨hgood, Or.inr ?_⟩
        have hcard2 : m.primeFactors.card = 2 := by omega
        rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab_ne, hset⟩
        have haP : a.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self a {b})
        have hbP : b.Prime := Nat.prime_of_mem_primeFactors
          (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have hprod_ab := prod_primeFactors_eq_self14 hm0 hsq
        rw [hset, Finset.prod_pair hab_ne] at hprod_ab
        obtain ⟨q₁, q₂, hq₁P, hq₂P, hq_lt, hq_mul, hset_q⟩ :
            ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ q₁ * q₂ = m ∧
              m.primeFactors = {q₁, q₂} := by
          rcases lt_or_gt_of_ne hab_ne with hlt | hgt
          · exact ⟨a, b, haP, hbP, hlt, hprod_ab, hset⟩
          · exact ⟨b, a, hbP, haP, hgt, by rw [mul_comm]; exact hprod_ab,
              by rw [Finset.pair_comm]; exact hset⟩
        have hq₁_pf : q₁ ∈ m.primeFactors := hset_q ▸ Finset.mem_insert_self q₁ {q₂}
        have hq₂_pf : q₂ ∈ m.primeFactors :=
          hset_q ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)
        have hq₁_spec := binOf14_spec_of_bounds (by omega) (hrough q₁ hq₁_pf)
          (by exact_mod_cast lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨q₂, hq_mul.symm⟩) hmN)
        have hq₂_spec := binOf14_spec_of_bounds (by omega) (hrough q₂ hq₂_pf)
          (by exact_mod_cast lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨q₁, by rw [mul_comm]; exact hq_mul.symm⟩) hmN)
        have hbin_le : binOf14 N q₁ ≤ binOf14 N q₂ := by
          by_contra hgt; push Not at hgt
          have hpow := Real.rpow_le_rpow_of_exponent_le hN1.le
            (cutR_mono (a := binOf14 N q₂ + 1) (b := binOf14 N q₁) (by omega))
          have hqltR : (q₁ : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq_lt
          linarith [hq₂_spec.2.2, hq₁_spec.2.1]
        have hbin1_eq_i : binOf14 N q₁ = i := by
          have hm1 : binOf14 N q₁ ∈ [i, j] := by
            rw [← hv_eq]
            exact hperm.mem_iff.mpr (List.mem_map.mpr ⟨q₁, Finset.mem_toList.mpr hq₁_pf, rfl⟩)
          have hm2 : i ∈ m.primeFactors.toList.map (binOf14 N) :=
            hperm.mem_iff.mp (by simp [hv_eq])
          rcases List.mem_map.mp hm2 with ⟨q, hq_mem, hbin_q⟩
          have hq_pair : q = q₁ ∨ q = q₂ := by
            have hq_pf : q ∈ m.primeFactors := Finset.mem_toList.mp hq_mem
            rw [hset_q] at hq_pf
            simpa using hq_pf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1
          rcases hq_pair with rfl | rfl
          · exact hbin_q
          · rcases hm1 with h1 | h1; all_goals omega
        have hq₁_ub : (q₁ : ℝ) ≤ (N : ℝ) ^ (468 / 1000 : ℝ) := by
          have h1 : (q₁ : ℝ) ≤ (N : ℝ) ^ cutR (i + 1) := by
            rw [← hbin1_eq_i]; exact hq₁_spec.2.2.le
          have h2 : (N : ℝ) ^ cutR (i + 1) ≤ (N : ℝ) ^ cutR 11 :=
            Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_mono (by omega))
          rw [cutR_eleven] at h2
          exact h1.trans h2
        have hq₂_lb : (N : ℝ) ^ (5319 / 10000 : ℝ) ≤ (q₂ : ℝ) := by
          have hmulR : (q₁ : ℝ) * (q₂ : ℝ) = (m : ℝ) := by exact_mod_cast hq_mul
          have hprod_N : (N : ℝ) ^ (468 / 1000 : ℝ) * (N : ℝ) ^ (5319 / 10000 : ℝ) ≤
              (N : ℝ) ^ (468 / 1000 : ℝ) * (q₂ : ℝ) := by
            calc (N : ℝ) ^ (468 / 1000 : ℝ) * (N : ℝ) ^ (5319 / 10000 : ℝ)
                = (N : ℝ) ^ (9999 / 10000 : ℝ) := by
                  rw [← Real.rpow_add hNpos]; norm_num
              _ ≤ (m : ℝ) := hbig
              _ = (q₁ : ℝ) * (q₂ : ℝ) := hmulR.symm
              _ ≤ (N : ℝ) ^ (468 / 1000 : ℝ) * (q₂ : ℝ) :=
                  mul_le_mul_of_nonneg_right hq₁_ub (by positivity)
          exact le_of_mul_le_mul_left hprod_N (Real.rpow_pos_of_pos hNpos _)
        have hq₁_le_q₂88 : (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100) := by
          calc (q₁ : ℝ)
              ≤ (N : ℝ) ^ (468 / 1000 : ℝ) := hq₁_ub
            _ ≤ (N : ℝ) ^ ((5319 / 10000 : ℝ) * ((88 : ℝ) / 100)) :=
                Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
            _ = ((N : ℝ) ^ (5319 / 10000 : ℝ)) ^ ((88 : ℝ) / 100) :=
                Real.rpow_mul hNpos.le _ _
            _ ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100) :=
                Real.rpow_le_rpow (by positivity) hq₂_lb (by norm_num)
        exact ⟨q₁, q₂, hq₁P, hq₂P, hq_mul, hq₁_le_q₂88⟩
      · -- `11 ≤ i`: rank-2 switched semiprime!
        right
        unfold allSwitchOccs14
        rw [List.mem_flatMap]
        refine ⟨0, List.mem_range.mpr (by decide), ?_⟩
        unfold switchBoxesOfRank14
        rw [hv_eq] at hmem_valid ⊢
        exact List.mem_filter.mpr ⟨hmem_valid, by simp; omega⟩
    · -- Case `3 ≤ v.length ≤ 15`: switched occupancy!
      right
      unfold allSwitchOccs14
      rw [List.mem_flatMap]
      refine ⟨v.length - 2, List.mem_range.mpr (by omega), ?_⟩
      rw [show 2 + (v.length - 2) = v.length by omega]
      unfold switchBoxesOfRank14
      have hne2 : (v.length == 2) = false := beq_false_of_ne (by omega)
      rw [hne2]; exact hmem_valid

/-! ### Section 3B. Unified `ModOneSieveCtx` (`d = 1`), Pointwise Inequality, and Small Tails -/

structure ModOneSieveCtx (N : ℕ) (E₀ : ℝ) where
  Cand : Finset ℕ
  distFn : ℕ → ℕ
  hEven : Even N
  hN4 : 4 ≤ N
  hE₀ : 0 ≤ E₀
  hcand_bounds : ∀ m ∈ Cand, 2 ≤ m ∧ m < N ∧ Nat.Coprime m N
  hdirect_ap : ∀ k : ℕ, 1 ≤ k → Nat.Coprime N k →
      |(((Cand.filter (fun n => k ∣ n)).card : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ))| ≤
        ChenCore.maxPrimeAPError (N : ℝ) k + (E₀ + (Nat.log 2 N : ℝ))
  hdist_le : ∀ m : ℕ, m ≤ 2 * N → distFn m ≤ 2 * N
  hdist_prime : ∀ m ∈ Cand, (distFn m).Prime
  hdist_inj : Set.InjOn distFn (Cand : Set ℕ)
  hswitch_ap : ∀ k : ℕ, 1 ≤ k → Nat.Coprime N k →
      ∃ c < k, Nat.Coprime c k ∧ ∀ m : ℕ, k ∣ distFn m ↔ Nat.mod m k = c

noncomputable def roughCandCtx {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) : Finset ℕ :=
  ctx.Cand.filter (fun m => ∀ p ∈ m.primeFactors, (N : ℝ) ^ ChenCore.t0 ≤ (p : ℝ))

noncomputable def roughNonSqfreeCtx {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) : Finset ℕ :=
  (roughCandCtx ctx).filter (fun m => ¬ Squarefree m)

noncomputable def roughSmallCtx {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) : Finset ℕ :=
  ((roughCandCtx ctx).filter Squarefree).filter
    (fun m => (m : ℝ) < (N : ℝ) ^ (9999 / 10000 : ℝ))

noncomputable def roughMainSwitchCtx {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) : Finset ℕ :=
  ((roughCandCtx ctx).filter (fun m : ℕ => Squarefree m ∧ (N : ℝ) ^ (9999 / 10000 : ℝ) ≤ (m : ℝ))).filter
    (fun m => occVec14 N m ∈ allSwitchOccs14)

noncomputable def good188CandCtx {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) : Finset ℕ :=
  ctx.Cand.filter (fun m =>
    m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = m ∧
      (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100))

theorem ctx_occVec14_length_le_15 {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    {m : ℕ} (hm : m ∈ roughCandCtx ctx) :
    (occVec14 N m).length ≤ 15 := by
  rcases Finset.mem_filter.mp hm with ⟨hmC, hrough⟩
  have hbd := ctx.hcand_bounds m hmC
  rw [occVec14_length]
  exact ChenTwin2h.primeFactors_card_le_15_of_bounds ctx.hN4 (by omega) hbd.2.1 hrough

/-- Pointwise 14-bin `(1 ± 1.88)` weight inequality: every good survivor receives weight `≤ 1`
(not `2`!), every main switched survivor is bounded by `max (weightW (occVec14 N m)) 0`, and
non-squarefree + `m < N ^ (9999/10000)` tails have `|weightW| ≤ 180000`. -/
theorem ctx_pointwise_188_ineq {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) :
    (∑ m ∈ roughCandCtx ctx, weightW (occVec14 N m))
      - (∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0)
      - 180000 * ((roughNonSqfreeCtx ctx).card : ℝ)
      - 180000 * ((roughSmallCtx ctx).card : ℝ)
      ≤ ((good188CandCtx ctx).card : ℝ) := by
  let R := roughCandCtx ctx
  let S_sq := R.filter Squarefree
  let S_nsq := roughNonSqfreeCtx ctx
  let S_sm := roughSmallCtx ctx
  let S_main := R.filter (fun m : ℕ => Squarefree m ∧ (N : ℝ) ^ (9999 / 10000 : ℝ) ≤ (m : ℝ))
  let S_sw := roughMainSwitchCtx ctx
  let S_gd := S_main.filter (fun m => occVec14 N m ∉ allSwitchOccs14)
  have hsplit1 : ∑ m ∈ R, weightW (occVec14 N m) =
      (∑ m ∈ S_sq, weightW (occVec14 N m)) + ∑ m ∈ S_nsq, weightW (occVec14 N m) :=
    (Finset.sum_filter_add_sum_filter_not R Squarefree (fun m => weightW (occVec14 N m))).symm
  have hS_main_eq : S_main = S_sq.filter (fun m : ℕ => ¬ (m : ℝ) < (N : ℝ) ^ (9999 / 10000 : ℝ)) := by
    ext m; simp only [S_main, S_sq, Finset.mem_filter, not_lt]; tauto
  have hsplit2 : ∑ m ∈ S_sq, weightW (occVec14 N m) =
      (∑ m ∈ S_sm, weightW (occVec14 N m)) + ∑ m ∈ S_main, weightW (occVec14 N m) := by
    rw [hS_main_eq]
    exact (Finset.sum_filter_add_sum_filter_not S_sq
      (fun m => (m : ℝ) < (N : ℝ) ^ (9999 / 10000 : ℝ)) (fun m => weightW (occVec14 N m))).symm
  have hsplit3 : ∑ m ∈ S_main, weightW (occVec14 N m) =
      (∑ m ∈ S_sw, weightW (occVec14 N m)) + ∑ m ∈ S_gd, weightW (occVec14 N m) :=
    (Finset.sum_filter_add_sum_filter_not S_main
      (fun m => occVec14 N m ∈ allSwitchOccs14) (fun m => weightW (occVec14 N m))).symm
  have hnsq_le : ∑ m ∈ S_nsq, weightW (occVec14 N m) ≤ 180000 * (S_nsq.card : ℝ) := by
    calc ∑ m ∈ S_nsq, weightW (occVec14 N m)
        ≤ ∑ _m ∈ S_nsq, (180000 : ℝ) := Finset.sum_le_sum fun m hm =>
            (le_abs_self _).trans (abs_weightW_le (ctx_occVec14_length_le_15 ctx (Finset.mem_filter.mp hm).1))
      _ = 180000 * (S_nsq.card : ℝ) := by simp [mul_comm]
  have hsm_le : ∑ m ∈ S_sm, weightW (occVec14 N m) ≤ 180000 * (S_sm.card : ℝ) := by
    calc ∑ m ∈ S_sm, weightW (occVec14 N m)
        ≤ ∑ _m ∈ S_sm, (180000 : ℝ) := Finset.sum_le_sum fun m hm =>
            (le_abs_self _).trans (abs_weightW_le
              (ctx_occVec14_length_le_15 ctx (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1))
      _ = 180000 * (S_sm.card : ℝ) := by simp [mul_comm]
  have hsw_le : ∑ m ∈ S_sw, weightW (occVec14 N m) ≤
      ∑ m ∈ S_sw, max (weightW (occVec14 N m)) 0 :=
    Finset.sum_le_sum fun _ _ => le_max_left _ _
  have hgd_prop : ∀ m ∈ S_gd, occVec14 N m ∈ goodOccs14 ∧ m ∈ good188CandCtx ctx := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_main, hnot_sw⟩
    rcases Finset.mem_filter.mp hm_main with ⟨hmR, hsq, hbig⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmC, hrough⟩
    have hbd := ctx.hcand_bounds m hmC
    have hcl := (good_or_switch_of_sqfree_ge_9999 ctx.hN4 hbd.1 hbd.2.1 hsq hbig hrough).resolve_right hnot_sw
    exact ⟨hcl.1, Finset.mem_filter.mpr ⟨hmC, hcl.2⟩⟩
  have hgd_sum : ∑ m ∈ S_gd, weightW (occVec14 N m) ≤ (S_gd.card : ℝ) := by
    calc ∑ m ∈ S_gd, weightW (occVec14 N m)
        ≤ ∑ _m ∈ S_gd, (1 : ℝ) := Finset.sum_le_sum fun m hm =>
            goodOccs14_weightW_le (hgd_prop m hm).1
      _ = (S_gd.card : ℝ) := by simp
  have hgd_sub : S_gd ⊆ good188CandCtx ctx := fun m hm => (hgd_prop m hm).2
  have hgd_card : (S_gd.card : ℝ) ≤ ((good188CandCtx ctx).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hgd_sub
  linarith

private lemma sum_inv_sq_Icc_le14 (R0 M : ℕ) (hR0 : 2 ≤ R0) :
    ∑ r ∈ Finset.Icc R0 M, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((R0 : ℝ) - 1) := by
  by_cases hle : R0 ≤ M
  · obtain ⟨n, rfl⟩ : ∃ n, M = R0 + n := ⟨M - R0, by omega⟩
    induction n with
    | zero =>
      simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
      have hR : (2 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    | succ k ih =>
      have hIcc : Finset.Icc R0 (R0 + (k + 1)) = insert (R0 + k + 1) (Finset.Icc R0 (R0 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : R0 + k + 1 ∉ Finset.Icc R0 (R0 + k) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      -- Use clean telescoping upper bound `1 / m^2 ≤ 1 / (m - 1) - 1 / m`!
      clear ih
      have htele : ∀ m : ℕ, 2 ≤ m →
          (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := fun m hm => by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h1 : 0 < ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
        have h2 : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
          field_simp [(by linarith : (m : ℝ) - 1 ≠ 0), (by linarith : (m : ℝ) ≠ 0)]; ring
        rw [h2]
        exact one_div_le_one_div_of_le h1 (by nlinarith)
      have hsum_tele : ∀ t : ℕ,
          ∑ r ∈ Finset.Icc R0 (R0 + t), (1 : ℝ) / (r : ℝ) ^ 2 ≤
            1 / ((R0 : ℝ) - 1) - 1 / ((R0 + t : ℕ) : ℝ) := by
        intro t; induction t with
        | zero =>
          simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
          exact htele R0 hR0
        | succ s ihs =>
          have hI : Finset.Icc R0 (R0 + (s + 1)) = insert (R0 + s + 1) (Finset.Icc R0 (R0 + s)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hn : R0 + s + 1 ∉ Finset.Icc R0 (R0 + s) := by simp
          rw [hI, Finset.sum_insert hn]
          have ht1 := htele (R0 + s + 1) (by omega)
          have hsub_eq : ((R0 + s + 1 : ℕ) : ℝ) - 1 = ((R0 + s : ℕ) : ℝ) := by push_cast; ring
          rw [hsub_eq] at ht1
          have hcast_eq : ((R0 + (s + 1) : ℕ) : ℝ) = ((R0 + s + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast_eq]; linarith
      have htot := hsum_tele (k + 1)
      have hI2 : Finset.Icc R0 (R0 + (k + 1)) = insert (R0 + k + 1) (Finset.Icc R0 (R0 + k)) := hIcc
      rw [hI2, Finset.sum_insert hnot] at htot
      have hpos_last : (0 : ℝ) ≤ 1 / ((R0 + (k + 1) : ℕ) : ℝ) := by positivity
      linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    have hR : (2 : ℝ) ≤ (R0 : ℝ) := by exact_mod_cast hR0
    exact div_nonneg zero_le_one (by linarith)

theorem ctx_nonSquarefree_small (η : ℝ) (hη : 0 < η) :
    ∃ N₃ : ℕ, 65536 ≤ N₃ ∧ ∀ N : ℕ, N₃ ≤ N → ∀ {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀),
      180000 * ((roughNonSqfreeCtx ctx).card : ℝ) ≤ η * ChenCore.mainScale N 1 := by
  obtain ⟨Na, hNa4, hNa⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η / (32 * 180000)) (α := ChenCore.t0) (by positivity) (by unfold ChenCore.t0; norm_num) 2
  obtain ⟨Nb, _, hNb⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η / (32 * 180000)) (α := 1 / 2) (by positivity) (by norm_num) 2
  refine ⟨max 65536 (max Na Nb), le_max_left _ _, fun N hN {E₀} ctx => ?_⟩
  have hN65 : 65536 ≤ N := (le_max_left _ _).trans hN
  have hNaN : Na ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNbN : Nb ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNt0_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ChenCore.t0 := by
    have h65R : (2 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN65
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((16 : ℕ) : ℝ) * ChenCore.t0) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold ChenCore.t0; norm_num)
      _ = ((2 : ℝ) ^ (16 : ℕ)) ^ ChenCore.t0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (N : ℝ) ^ ChenCore.t0 := Real.rpow_le_rpow (by positivity) h65R (by unfold ChenCore.t0; norm_num)
  set R0 : ℕ := Nat.ceil ((N : ℝ) ^ ChenCore.t0)
  have hR0_ge2 : 2 ≤ R0 := by exact_mod_cast hNt0_ge2.trans (Nat.le_ceil _)
  have hsub : roughNonSqfreeCtx ctx ⊆
      (Finset.Icc R0 (Nat.sqrt N)).biUnion (fun r => (Finset.range (N + 1)).filter (fun m => r ^ 2 ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmR, hnsq⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmC, hrough⟩
    have hbd := ctx.hcand_bounds m hmC
    have hex : ∃ r : ℕ, r.Prime ∧ r * r ∣ m := by
      by_contra h0; push Not at h0
      exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun r hr => h0 r hr)
    rcases hex with ⟨r, hrP, hrr⟩
    have hrm : r ∣ m := dvd_trans (dvd_mul_left r r) hrr
    have hr_pf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩
    exact Finset.mem_biUnion.mpr ⟨r,
      Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hrough r hr_pf),
        Nat.le_sqrt.mpr ((Nat.le_of_dvd (by omega) hrr).trans hbd.2.1.le)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [sq] using hrr⟩⟩
  have hcard_nat : (roughNonSqfreeCtx ctx).card ≤ ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (N / r ^ 2 + 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_))
    have hsq_le := ExceptionalModuli.square_hits_le N 1 0 r (Nat.coprime_one_left r)
    simp only [one_mul, Nat.ModEq, Nat.mod_one, true_and] at hsq_le
    exact hsq_le
  have hcard_R : ((roughNonSqfreeCtx ctx).card : ℝ) ≤
      2 * ((N : ℝ) / (N : ℝ) ^ ChenCore.t0 + Real.sqrt (N : ℝ)) := by
    have h1 : ((roughNonSqfreeCtx ctx).card : ℝ) ≤
        ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), ((N : ℝ) / (r : ℝ) ^ 2 + 1) := by
      have hcast : ((roughNonSqfreeCtx ctx).card : ℝ) ≤
          ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (((N / r ^ 2 : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_nat
      refine hcast.trans (Finset.sum_le_sum fun r _ => ?_)
      have hd : ((N / r ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / ((r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hd; linarith
    rw [Finset.sum_add_distrib] at h1
    have hsum1 : ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (N : ℝ) / (r : ℝ) ^ 2 ≤
        2 * ((N : ℝ) / (N : ℝ) ^ ChenCore.t0) := by
      have hfac : ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (N : ℝ) / (r : ℝ) ^ 2 =
          (N : ℝ) * ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hinv : 1 / ((R0 : ℝ) - 1) ≤ 2 / (N : ℝ) ^ ChenCore.t0 := by
        have : (N : ℝ) ^ ChenCore.t0 ≤ (R0 : ℝ) := Nat.le_ceil _
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      rw [hfac]
      calc (N : ℝ) * ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2
          ≤ (N : ℝ) * (1 / ((R0 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le14 R0 (Nat.sqrt N) hR0_ge2) hNpos.le
        _ ≤ (N : ℝ) * (2 / (N : ℝ) ^ ChenCore.t0) := mul_le_mul_of_nonneg_left hinv hNpos.le
        _ = 2 * ((N : ℝ) / (N : ℝ) ^ ChenCore.t0) := by ring
    have hsum2 : ∑ _r ∈ Finset.Icc R0 (Nat.sqrt N), (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : (Finset.Icc R0 (Nat.sqrt N)).card ≤ Nat.sqrt N := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hle : ((Finset.Icc R0 (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans
        (Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N))
    linarith [Real.sqrt_nonneg (N : ℝ)]
  have hpart1 : 180000 * 2 * ((N : ℝ) / (N : ℝ) ^ ChenCore.t0) ≤
      (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : (32 * 180000 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ η * (N : ℝ) ^ ChenCore.t0 := by
      have := mul_le_mul_of_nonneg_left (hNa N hNaN) (by norm_num : (0 : ℝ) ≤ 32 * 180000)
      linarith [show (32 * 180000 : ℝ) * (η / (32 * 180000) * (N : ℝ) ^ ChenCore.t0) =
        η * (N : ℝ) ^ ChenCore.t0 by ring]
    rw [← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hNpos _) (sq_pos_of_pos hlog)]
    nlinarith [hNpos]
  have hpart2 : 180000 * 2 * Real.sqrt (N : ℝ) ≤ (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hmul : (16 * 180000 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left (hNb N hNbN) (by norm_num : (0 : ℝ) ≤ 32 * 180000)
      linarith [show (32 * 180000 : ℝ) * (η / (32 * 180000) * (N : ℝ) ^ (1 / 2 : ℝ)) =
        η * (N : ℝ) ^ (1 / 2 : ℝ) by ring]
    rw [le_div_iff₀ (sq_pos_of_pos hlog), Real.sqrt_eq_rpow]
    calc 180000 * 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ (1 / 2 : ℝ) * (360000 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((η / 4) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.log (N : ℝ))]) (by positivity)
      _ = (η / 4) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (η / 4) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have htot : 180000 * ((roughNonSqfreeCtx ctx).card : ℝ) ≤
      η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have hring_η : (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
        (η / 4) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
    linarith
  exact htot.trans (mul_le_mul_of_nonneg_left hms hη.le)

theorem ctx_roughSmall_small (η : ℝ) (hη : 0 < η) :
    ∃ N₄ : ℕ, 4 ≤ N₄ ∧ ∀ N : ℕ, N₄ ≤ N → ∀ {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀),
      180000 * ((roughSmallCtx ctx).card : ℝ) ≤ η * ChenCore.mainScale N 1 := by
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := η / (8 * 180000)) (α := 1 / 10000) (by positivity) (by norm_num) 2
  refine ⟨N₀, hN₀4, fun N hN {E₀} ctx => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hsub : roughSmallCtx ctx ⊆ Finset.range (Nat.ceil ((N : ℝ) ^ (9999 / 10000 : ℝ))) := by
    intro m hm
    exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hm).2)
  have hcard : ((roughSmallCtx ctx).card : ℝ) ≤ 2 * (N : ℝ) ^ (9999 / 10000 : ℝ) := by
    have h1 : ((roughSmallCtx ctx).card : ℝ) ≤
        (Nat.ceil ((N : ℝ) ^ (9999 / 10000 : ℝ)) : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    have h2 : (Nat.ceil ((N : ℝ) ^ (9999 / 10000 : ℝ)) : ℝ) <
        (N : ℝ) ^ (9999 / 10000 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ (9999 / 10000 : ℝ) :=
      Real.one_le_rpow hN1.le (by norm_num)
    linarith
  have hmul : (4 * 180000 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (η / 2) * (N : ℝ) ^ (1 / 10000 : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hN₀ N hN) (by norm_num : (0 : ℝ) ≤ 8 * 180000)
    linarith [show (8 * 180000 : ℝ) * (η / (8 * 180000) * (N : ℝ) ^ (1 / 10000 : ℝ)) =
      η * (N : ℝ) ^ (1 / 10000 : ℝ) by ring]
  have hbd : 180000 * ((roughSmallCtx ctx).card : ℝ) ≤
      η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [show η * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (η / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos hlog)]
    calc 180000 * ((roughSmallCtx ctx).card : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ 180000 * (2 * (N : ℝ) ^ (9999 / 10000 : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (by positivity)
      _ = (N : ℝ) ^ (9999 / 10000 : ℝ) * (360000 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ (9999 / 10000 : ℝ) * ((η / 2) * (N : ℝ) ^ (1 / 10000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (Real.log (N : ℝ))]) (by positivity)
      _ = (η / 2) * ((N : ℝ) ^ (9999 / 10000 : ℝ) * (N : ℝ) ^ (1 / 10000 : ℝ)) := by ring
      _ = (η / 2) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show (9999 / 10000 : ℝ) + 1 / 10000 = 1 by norm_num,
            Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  exact hbd.trans (mul_le_mul_of_nonneg_left hms hη.le)

/-! ### Section 3C. Multi-Mark (`q ∈ {0, 1}`) 51-Row Direct Linear Sieve Lower Bound -/

def markWaysList14 (v ids : List ℕ) : ℕ :=
  (List.range 14).foldl (fun acc i => acc * Nat.choose (v.count i) (ids.count i)) 1

def weightIntList (v : List ℕ) : ℤ :=
  weightTable.foldl (fun a row =>
    let ids := row.1; let q := row.2.1; let w := row.2.2
    a + if noBinBelow v q then w * (markWaysList14 v ids : ℤ) else 0) 0

private lemma bin2_eq_choose14 (a : ℕ) : ChenCoarse.bin2 a = Nat.choose a 2 := by
  unfold ChenCoarse.bin2; exact (Nat.choose_two_right a).symm

private lemma bin3_eq_choose14 (a : ℕ) : ChenCoarse.bin3 a = Nat.choose a 3 := by
  unfold ChenCoarse.bin3
  have h := Nat.descFactorial_eq_factorial_mul_choose a 3
  have h6 : 6 * Nat.choose a 3 = a * (a - 1) * (a - 2) := by
    simpa [Nat.descFactorial_succ, Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using h.symm
  omega

private lemma foldl_mul_range14 (f : ℕ → ℕ) :
    (List.range 14).foldl (fun acc i => acc * f i) 1 = ∏ i ∈ Finset.range 14, f i := by
  have haux : ∀ n a, (List.range n).foldl (fun acc i => acc * f i) a = a * ∏ i ∈ Finset.range n, f i := by
    intro n; induction n with
    | zero => intro a; simp
    | succ k ih => intro a; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons,
        List.foldl_nil, Finset.prod_range_succ, mul_assoc]
  simpa using haux 14 1

private lemma count_cons_eq14 (a : ℕ) (l : List ℕ) (x : ℕ) :
    (a :: l).count x = (if a = x then 1 else 0) + l.count x := by
  rw [List.count_cons]; by_cases h : a = x <;> simp [h, Nat.add_comm]

private lemma markWays14_eq_markWaysList14 {ids : List ℕ}
    (hlen : ids.length ≤ 3) (hsort : isSortedNat ids = true)
    (h14 : ∀ x ∈ ids, x < 14) (v : List ℕ) :
    markWays14 v ids = markWaysList14 v ids := by
  unfold markWays14 markWaysList14
  rw [foldl_mul_range14]
  match ids with
  | [] =>
    simp [ChenCoarse.markWays]
  | [x] =>
    have hx : x ∈ Finset.range 14 := Finset.mem_range.mpr (h14 x List.mem_cons_self)
    rw [Finset.prod_eq_single x]
    · simp [ChenCoarse.markWays]
    · intro i _ hix
      have hc : ([x] : List ℕ).count i = 0 := by
        simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
      simp [hc]
    · intro h; exact absurd hx h
  | [x, y] =>
    have hx : x ∈ Finset.range 14 := Finset.mem_range.mpr (h14 x List.mem_cons_self)
    have hy : y ∈ Finset.range 14 :=
      Finset.mem_range.mpr (h14 y (List.mem_cons_of_mem x List.mem_cons_self))
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.prod_eq_single x]
      · simp [ChenCoarse.markWays, bin2_eq_choose14]
      · intro i _ hix
        have hc : ([x, x] : List ℕ).count i = 0 := by
          simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
        simp [hc]
      · intro h; exact absurd hx h
    · have hbeq : (x == y) = false := beq_false_of_ne hxy
      simp only [ChenCoarse.markWays, hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.mul_prod_erase (Finset.range 14) _ hx]
      have hy_er : y ∈ (Finset.range 14).erase x :=
        Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
      rw [Finset.prod_eq_single_of_mem y hy_er]
      · have hcx : ([x, y] : List ℕ).count x = 1 := by
          simp [Ne.symm hxy]
        have hcy : ([x, y] : List ℕ).count y = 1 := by
          simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
        simp [hcx, hcy]
      · intro i hi hiy
        have hix : i ≠ x := (Finset.mem_erase.mp hi).1
        have hc : ([x, y] : List ℕ).count i = 0 := by
          simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
        simp [hc]
  | [x, y, z] =>
    have hx : x ∈ Finset.range 14 := Finset.mem_range.mpr (h14 x List.mem_cons_self)
    have hy : y ∈ Finset.range 14 :=
      Finset.mem_range.mpr (h14 y (List.mem_cons_of_mem x List.mem_cons_self))
    have hz : z ∈ Finset.range 14 :=
      Finset.mem_range.mpr (h14 z (List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self)))
    simp only [isSortedNat, Bool.and_eq_true, decide_eq_true_eq] at hsort
    have hxy_le : x ≤ y := hsort.1
    have hyz_le : y ≤ z := hsort.2.1
    by_cases hxz : x = z
    · have hxy : x = y := by omega
      subst hxz; subst hxy
      rw [Finset.prod_eq_single x]
      · simp [ChenCoarse.markWays, bin3_eq_choose14]
      · intro i _ hix
        have hc : ([x, x, x] : List ℕ).count i = 0 := by
          simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
        simp [hc]
      · intro h; exact absurd hx h
    · have hxz_f : (x == z) = false := beq_false_of_ne hxz
      by_cases hxy : x = y
      · subst hxy
        simp only [ChenCoarse.markWays, hxz_f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [← Finset.mul_prod_erase (Finset.range 14) _ hx]
        have hz_er : z ∈ (Finset.range 14).erase x := Finset.mem_erase.mpr ⟨Ne.symm hxz, hz⟩
        rw [Finset.prod_eq_single_of_mem z hz_er]
        · have hcx : ([x, x, z] : List ℕ).count x = 2 := by
            simp [Ne.symm hxz]
          have hcz : ([x, x, z] : List ℕ).count z = 1 := by
            simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
          simp [hcx, hcz, bin2_eq_choose14]
        · intro i hi hiz
          have hix : i ≠ x := (Finset.mem_erase.mp hi).1
          have hc : ([x, x, z] : List ℕ).count i = 0 := by
            simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
          simp [hc]
      · have hxy_f : (x == y) = false := beq_false_of_ne hxy
        by_cases hyz : y = z
        · subst hyz
          simp only [ChenCoarse.markWays, hxz_f, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          rw [← Finset.mul_prod_erase (Finset.range 14) _ hx]
          have hy_er : y ∈ (Finset.range 14).erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
          rw [Finset.prod_eq_single_of_mem y hy_er]
          · have hcx : ([x, y, y] : List ℕ).count x = 1 := by
              simp [Ne.symm hxy]
            have hcy : ([x, y, y] : List ℕ).count y = 2 := by
              simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
            simp [hcx, hcy, bin2_eq_choose14]
          · intro i hi hiy
            have hix : i ≠ x := (Finset.mem_erase.mp hi).1
            have hc : ([x, y, y] : List ℕ).count i = 0 := by
              simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
            simp [hc]
        · have hyz_f : (y == z) = false := beq_false_of_ne hyz
          simp only [ChenCoarse.markWays, hxz_f, hxy_f, hyz_f, Bool.false_eq_true, ↓reduceIte]
          rw [← Finset.mul_prod_erase (Finset.range 14) _ hx]
          have hy_er : y ∈ (Finset.range 14).erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
          rw [← Finset.mul_prod_erase ((Finset.range 14).erase x) _ hy_er]
          have hz_er : z ∈ ((Finset.range 14).erase x).erase y :=
            Finset.mem_erase.mpr ⟨Ne.symm hyz, Finset.mem_erase.mpr ⟨Ne.symm hxz, hz⟩⟩
          rw [Finset.prod_eq_single_of_mem z hz_er]
          · have hcx : ([x, y, z] : List ℕ).count x = 1 := by
              simp [Ne.symm hxy, Ne.symm hxz]
            have hcy : ([x, y, z] : List ℕ).count y = 1 := by
              simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
            have hcz : ([x, y, z] : List ℕ).count z = 1 := by
              simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
            rw [hcx, hcy, hcz]; simp [mul_assoc]
          · intro i hi hiz
            have hiy : i ≠ y := (Finset.mem_erase.mp hi).1
            have hix : i ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            have hc : ([x, y, z] : List ℕ).count i = 0 := by
              simp only [count_cons_eq14, List.count_nil]; split_ifs; all_goals omega
            simp [hc]
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hlen; omega

private lemma weightInt_eq_weightIntList (v : List ℕ) : weightInt v = weightIntList v := by
  unfold weightInt weightIntList
  have hfold : ∀ (l : List Row) (acc : ℤ), (∀ r ∈ l, validRow14 r = true) →
      l.foldl (fun a row =>
        a + if noBinBelow v row.2.1 then row.2.2 * (markWays14 v row.1 : ℤ) else 0) acc =
      l.foldl (fun a row =>
        a + if noBinBelow v row.2.1 then row.2.2 * (markWaysList14 v row.1 : ℤ) else 0) acc := by
    intro l; induction l with
    | nil => intro acc _; rfl
    | cons r rs ih =>
      intro acc hl
      have hr := hl r List.mem_cons_self
      unfold validRow14 at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
      have hmw : markWays14 v r.1 = markWaysList14 v r.1 :=
        markWays14_eq_markWaysList14 hr.1.1.1.1.1.2 hr.1.1.1.1.2
          (fun x hx => lt_trans (hr.1.1.1.2 x hx).2 (by decide)) v
      simp only [List.foldl_cons, hmw]
      exact ih _ fun x hx => hl x (List.mem_cons_of_mem r hx)
  exact hfold weightTable 0 (List.all_eq_true.mp weightTable_valid)

private lemma nat_mul_descFactorial_pred14 (n k : ℕ) :
    n * Nat.descFactorial (n - 1) k = Nat.descFactorial n (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show m + 1 - (r + 1) = m - r by omega, ← ih]; ring

noncomputable def roughCandQ {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) (q : ℕ) : Finset ℕ :=
  ctx.Cand.filter (fun m => ∀ r ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ r ∣ m)

private lemma mem_roughCandQ_iff {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    {q : ℕ} (hq : q = 0 ∨ q = 1) (m : ℕ) :
    m ∈ roughCandQ ctx q ↔ m ∈ roughCandCtx ctx ∧ noBinBelow (occVec14 N m) q = true := by
  have hN4 := ctx.hN4
  have hN2 : 2 ≤ N := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  rcases hq with rfl | rfl
  · simp only [noBinBelow, and_true, roughCandQ, roughCandCtx, Finset.mem_filter, cutR_zero]
    constructor
    · rintro ⟨hmC, hsift⟩
      refine ⟨hmC, fun r hr => ?_⟩
      have hrP := Nat.prime_of_mem_primeFactors hr
      have hrm := Nat.dvd_of_mem_primeFactors hr
      have hcop := (ctx.hcand_bounds m hmC).2.2
      have hrndvd : ¬ r ∣ N * 1 := by
        rw [mul_one]; exact fun h => hrP.not_dvd_one (hcop ▸ Nat.dvd_gcd hrm h)
      have hr2 : 2 < r := by
        have := hrP.two_le
        have : r ≠ 2 := fun h2 => hrndvd (by rw [mul_one, h2]; exact even_iff_two_dvd.mp ctx.hEven)
        omega
      by_contra hlt; push Not at hlt
      exact hsift r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hrP, hr2, hrndvd⟩) hrm
    · rintro ⟨hmC, hrough⟩
      have hbd := ctx.hcand_bounds m hmC
      refine ⟨hmC, fun r hr hrm => ?_⟩
      rcases Finset.mem_filter.mp hr with ⟨hrlt, hrP, _, _⟩
      have hge := hrough r (Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩)
      have hlt : (r : ℝ) < (N : ℝ) ^ ChenCore.t0 := Nat.lt_ceil.mp (Finset.mem_range.mp hrlt)
      linarith
  · simp only [noBinBelow, Bool.and_true, Bool.not_eq_true', roughCandQ, roughCandCtx, Finset.mem_filter]
    constructor
    · rintro ⟨hmC, hsift⟩
      have hrough1 : ∀ r ∈ m.primeFactors, (N : ℝ) ^ cutR 1 ≤ (r : ℝ) := fun r hr => by
        have hrP := Nat.prime_of_mem_primeFactors hr
        have hrm := Nat.dvd_of_mem_primeFactors hr
        have hcop := (ctx.hcand_bounds m hmC).2.2
        have hrndvd : ¬ r ∣ N * 1 := by
          rw [mul_one]; exact fun h => hrP.not_dvd_one (hcop ▸ Nat.dvd_gcd hrm h)
        have hr2 : 2 < r := by
          have := hrP.two_le
          have : r ≠ 2 := fun h2 => hrndvd (by rw [mul_one, h2]; exact even_iff_two_dvd.mp ctx.hEven)
          omega
        by_contra hlt; push Not at hlt
        exact hsift r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hlt), hrP, hr2, hrndvd⟩) hrm
      have hpow01 : (N : ℝ) ^ ChenCore.t0 ≤ (N : ℝ) ^ cutR 1 := by
        rw [← cutR_zero]; exact Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_mono (by decide))
      refine ⟨⟨hmC, fun r hr => hpow01.trans (hrough1 r hr)⟩, ?_⟩
      by_contra h0_ne
      have h0_true : (occVec14 N m).contains 0 = true := by
        cases h0 : (occVec14 N m).contains 0
        · exact absurd h0 h0_ne
        · rfl
      have hpos : 0 < (occVec14 N m).count 0 := List.count_pos_iff.mpr (List.contains_iff_mem.mp h0_true)
      rw [count_occVec14_eq_card_filter, Finset.card_pos] at hpos
      rcases hpos with ⟨r, hr⟩
      rcases Finset.mem_filter.mp hr with ⟨hrpf, hbin0⟩
      linarith [((binOf14_eq_iff hN2 (by decide : 0 < 14)).mp hbin0).2, hrough1 r hrpf]
    · rintro ⟨⟨hmC, hrough⟩, hno0⟩
      have hbd := ctx.hcand_bounds m hmC
      have hc0 : (occVec14 N m).count 0 = 0 := List.count_eq_zero.mpr fun h => by
        rw [List.contains_iff_mem.mpr h] at hno0; exact Bool.false_ne_true hno0.symm
      rw [count_occVec14_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
      refine ⟨hmC, fun r hr hrm => ?_⟩
      rcases Finset.mem_filter.mp hr with ⟨hrlt, hrP, _, _⟩
      have hrpf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩
      exact hc0 hrpf ((binOf14_eq_iff hN2 (by decide : 0 < 14)).mpr
        ⟨by rw [cutR_zero]; exact hrough r hrpf, Nat.lt_ceil.mp (Finset.mem_range.mp hrlt)⟩)

private noncomputable def markedTupleIndicator14 (N : ℕ) : List ℕ → Finset ℕ → ℕ → ℕ
  | [], _, _ => 1
  | i :: rest, used, m =>
      ∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
        markedTupleIndicator14 N rest (insert p used) m

private lemma markedTupleIndicator14_eq_prod_descFactorial {N m : ℕ}
    (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m N) :
    ∀ (ids : List ℕ) (used : Finset ℕ), (∀ i ∈ ids, i < 14) →
      markedTupleIndicator14 N ids used m =
        ∏ i ∈ Finset.range 14, Nat.descFactorial
          ((m.primeFactors.filter (fun p => binOf14 N p = i ∧ p ∉ used)).card) (ids.count i)
  | [], used, _ => by simp [markedTupleIndicator14]
  | i₀ :: rest, used, hids => by
    have hi₀ : i₀ < 14 := hids i₀ List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < 14 := fun i hi => hids i (List.mem_cons_of_mem i₀ hi)
    set S₀ := m.primeFactors.filter (fun p => binOf14 N p = i₀ ∧ p ∉ used)
    have hset : (primeBinCoprime N 1 (cutR i₀) (cutR (i₀ + 1))).filter (fun p => p ∉ used ∧ p ∣ m) = S₀ := by
      ext p
      simp only [S₀, primeBinCoprime, mul_one, Finset.mem_filter, mem_primeBin_iff,
        Nat.mem_primeFactors, binOf14_eq_iff hN hi₀]
      exact ⟨fun ⟨⟨⟨hpP, hlo, hhi⟩, _⟩, hpnu, hpm⟩ => ⟨⟨hpP, hpm, hm0⟩, ⟨hlo, hhi⟩, hpnu⟩,
        fun ⟨⟨hpP, hpm, _⟩, ⟨hlo, hhi⟩, hpnu⟩ => ⟨⟨⟨hpP, hlo, hhi⟩, fun hdvd => by
          have hg := Nat.dvd_gcd hpm hdvd; rw [hcop.gcd_eq_one] at hg; exact hpP.not_dvd_one hg⟩, hpnu, hpm⟩⟩
    simp only [markedTupleIndicator14, hset]
    have hinner : ∀ p ∈ S₀, markedTupleIndicator14 N rest (insert p used) m =
        Nat.descFactorial (S₀.card - 1) (rest.count i₀) *
          ∏ i ∈ (Finset.range 14).erase i₀, Nat.descFactorial
            ((m.primeFactors.filter (fun q => binOf14 N q = i ∧ q ∉ used)).card) (rest.count i) := by
      intro p hp
      rw [markedTupleIndicator14_eq_prod_descFactorial hN hm0 hcop rest (insert p used) hrest,
        ← Finset.mul_prod_erase (Finset.range 14) _ (Finset.mem_range.mpr hi₀)]
      have hpi₀ : binOf14 N p = i₀ := (Finset.mem_filter.mp hp).2.1
      have hcard0 : (m.primeFactors.filter (fun q => binOf14 N q = i₀ ∧ q ∉ insert p used)).card = S₀.card - 1 := by
        rw [show m.primeFactors.filter (fun q => binOf14 N q = i₀ ∧ q ∉ insert p used) = S₀.erase p by
          ext q; simp only [S₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_or]; tauto,
          Finset.card_erase_of_mem hp]
      rw [hcard0]; congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      rw [show m.primeFactors.filter (fun q => binOf14 N q = i ∧ q ∉ insert p used) =
          m.primeFactors.filter (fun q => binOf14 N q = i ∧ q ∉ used) by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, not_or]
        exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩,
          fun ⟨a, b, c⟩ => ⟨a, b, fun h => hine (by rw [← b, h, hpi₀]), c⟩⟩]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ← mul_assoc,
      nat_mul_descFactorial_pred14, ← Finset.mul_prod_erase (Finset.range 14) _ (Finset.mem_range.mpr hi₀),
      show (i₀ :: rest).count i₀ = rest.count i₀ + 1 by simp]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      simp [List.count_cons, beq_false_of_ne (Finset.mem_erase.mp hi).1.symm]

private lemma markedTupleIndicator14_empty_eq {N m : ℕ}
    (hN : 2 ≤ N) (hm0 : m ≠ 0) (hcop : Nat.Coprime m N) {ids : List ℕ} (hids : ∀ i ∈ ids, i < 14) :
    markedTupleIndicator14 N ids ∅ m = markWaysList14 (occVec14 N m) ids * occFact14 ids := by
  rw [markedTupleIndicator14_eq_prod_descFactorial hN hm0 hcop ids ∅ hids]
  unfold markWaysList14 occFact14
  rw [foldl_mul_range14, foldl_mul_range14, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show m.primeFactors.filter (fun p => binOf14 N p = i ∧ p ∉ (∅ : Finset ℕ)) =
      m.primeFactors.filter (fun p => binOf14 N p = i) by ext p; simp,
    ← count_occVec14_eq_card_filter, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

noncomputable def iterSieveCount14 {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) (q : ℕ) :
    List ℕ → Finset ℕ → ℕ → ℝ
  | [], _, e => sieveCount (ctx.Cand.filter (fun m => e ∣ m)) (fun _ => (1 : ℝ))
      (ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q))
  | i :: rest, used, e =>
      ∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used),
        iterSieveCount14 ctx q rest (insert p used) (e * p)

private lemma sum_markedTupleIndicator14_eq_iterSieveCount {N : ℕ} {E₀ : ℝ}
    (ctx : ModOneSieveCtx N E₀) (q : ℕ) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ), e ≠ 0 → e.primeFactors = used →
      ∑ m ∈ (roughCandQ ctx q).filter (fun m => e ∣ m), (markedTupleIndicator14 N ids used m : ℝ) =
        iterSieveCount14 ctx q ids used e
  | [], used, e, _, _ => by
    simp only [markedTupleIndicator14, iterSieveCount14, Nat.cast_one, Finset.sum_const,
      nsmul_eq_mul, mul_one, sieveCount_const_one]
    congr 2; ext m; simp only [roughCandQ, Finset.mem_filter]; tauto
  | i :: rest, used, e, he0, hepf => by
    simp only [markedTupleIndicator14, iterSieveCount14, Nat.cast_sum]
    set B := (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used)
    have hinner : ∀ m ∈ (roughCandQ ctx q).filter (fun m => e ∣ m),
        (∑ p ∈ (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used ∧ p ∣ m),
          (markedTupleIndicator14 N rest (insert p used) m : ℝ)) =
        ∑ p ∈ B, if p ∣ m then (markedTupleIndicator14 N rest (insert p used) m : ℝ) else 0 := fun m _ => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext p; simp only [B, Finset.mem_filter]; tauto) fun _ _ => rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpP : p.Prime := (mem_primeBin_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    have hcop_ep : Nat.Coprime e p :=
      (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        (Finset.mem_filter.mp hp).2 (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, he0⟩)).symm
    have hfilt : ((roughCandQ ctx q).filter (fun m => e ∣ m)).filter (fun m => p ∣ m) =
        (roughCandQ ctx q).filter (fun m => (e * p) ∣ m) := by
      ext m; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hm, hem⟩, hpm⟩ => ⟨hm, hcop_ep.mul_dvd_of_dvd_of_dvd hem hpm⟩,
        fun ⟨hm, h⟩ => ⟨⟨hm, dvd_trans (dvd_mul_right e p) h⟩, dvd_trans (dvd_mul_left p e) h⟩⟩
    rw [← Finset.sum_filter, hfilt]
    exact sum_markedTupleIndicator14_eq_iterSieveCount ctx q rest (insert p used) (e * p)
      (Nat.mul_ne_zero he0 hpP.ne_zero)
      (by rw [Nat.primeFactors_mul he0 hpP.ne_zero, hepf, hpP.primeFactors, Finset.union_comm, Finset.insert_eq])

private lemma validRow14_props {row : Row} (h : validRow14 row = true) :
    (row.2.1 = 0 ∨ row.2.1 = 1) ∧ row.1.length ≤ 3 ∧
    (∀ i ∈ row.1, row.2.1 ≤ i ∧ i < 13) ∧
    row.2.2 ≠ 0 ∧ |(row.2.2 : ℝ)| ≤ 10000 ∧
    cutR row.2.1 + 1 / 100 < θ - (row.1.map (fun i => cutR (i + 1))).sum := by
  unfold validRow14 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hq, hlen⟩, _hsorted⟩, hall⟩, hne0⟩, hw10000⟩, hsum_nat⟩
  refine ⟨hq, hlen, hall, hne0, ?_, ?_⟩
  · have h1 : -10000 ≤ row.2.2 ∧ row.2.2 ≤ 10000 := by omega
    rw [abs_le]; exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  · have hsum_map : (row.1.map (fun i => cutR (i + 1))).sum =
        ((row.1.map (fun i => cutAt (i + 1))).sum : ℝ) / 1000 := by
      clear hq hlen hall hne0 hw10000 hsum_nat
      induction row.1 with
      | nil => simp
      | cons i rest ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih, cutR_eq_div]; ring
    have hnatR : (5 : ℝ) * ((cutAt row.2.1 : ℝ) + 10 +
        ((row.1.map (fun i => cutAt (i + 1))).sum : ℝ)) < 2499 := by exact_mod_cast hsum_nat
    rw [hsum_map, cutR_eq_div]; unfold θ; linarith

private lemma foldl_add_eq_map_sum14 {α : Type*} (l : List α) (f : α → ℤ) :
    ∀ a : ℤ, l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma sum_weightW_roughCandCtx_eq_table_sum {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) :
    ∑ m ∈ roughCandCtx ctx, weightW (occVec14 N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / (10000 * (occFact14 row.1 : ℝ))) *
        iterSieveCount14 ctx row.2.1 row.1 ∅ 1)).sum := by
  let rowVal : Row → ℕ → ℝ := fun row m =>
    if noBinBelow (occVec14 N m) row.2.1 then (markWaysList14 (occVec14 N m) row.1 : ℝ) else 0
  have hrow_pt : ∀ m : ℕ, weightW (occVec14 N m) =
      (weightTable.map (fun row => ((row.2.2 : ℝ) / 10000) * rowVal row m)).sum := fun m => by
    unfold weightW
    rw [weightInt_eq_weightIntList]
    unfold weightIntList
    rw [foldl_add_eq_map_sum14 weightTable _ 0, zero_add]
    have hcast : ∀ l : List Row,
        (((l.map (fun row => if noBinBelow (occVec14 N m) row.2.1 then
            row.2.2 * (markWaysList14 (occVec14 N m) row.1 : ℤ) else 0)).sum : ℤ) : ℝ) / 10000 =
        (l.map (fun row => ((row.2.2 : ℝ) / 10000) * rowVal row m)).sum := fun l => by
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, rowVal]
        congr 1; split_ifs <;> push_cast <;> ring
    exact hcast weightTable
  simp_rw [hrow_pt]
  have hswap : ∀ l : List Row,
      ∑ m ∈ roughCandCtx ctx, (l.map (fun row => ((row.2.2 : ℝ) / 10000) * rowVal row m)).sum =
      (l.map (fun row => ((row.2.2 : ℝ) / 10000) * ∑ m ∈ roughCandCtx ctx, rowVal row m)).sum := fun l => by
    induction l with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, ← Finset.mul_sum]
  rw [hswap]
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  obtain ⟨hq, _, hall13, _, _, _⟩ := validRow14_props (List.all_eq_true.mp weightTable_valid row hrow)
  have hof_pos : (0 : ℝ) < (occFact14 row.1 : ℝ) := by exact_mod_cast occFact14_pos row.1
  have hraw : ∑ m ∈ roughCandCtx ctx, rowVal row m =
      iterSieveCount14 ctx row.2.1 row.1 ∅ 1 / (occFact14 row.1 : ℝ) := by
    rw [eq_div_iff hof_pos.ne', Finset.sum_mul,
      ← sum_markedTupleIndicator14_eq_iterSieveCount ctx row.2.1 row.1 ∅ 1 one_ne_zero (by simp),
      show (roughCandQ ctx row.2.1).filter (fun m => 1 ∣ m) = roughCandQ ctx row.2.1 by ext m; simp]
    have hfilt_eq : roughCandQ ctx row.2.1 =
        (roughCandCtx ctx).filter (fun m => noBinBelow (occVec14 N m) row.2.1 = true) := by
      ext m; simp only [Finset.mem_filter, mem_roughCandQ_iff ctx hq m]
    rw [hfilt_eq]
    -- Rewrite LHS sum over `roughCandCtx ctx` by filtering on `noBinBelow`
    have hlhs : ∑ m ∈ roughCandCtx ctx, rowVal row m * (occFact14 row.1 : ℝ) =
        ∑ m ∈ (roughCandCtx ctx).filter (fun m => noBinBelow (occVec14 N m) row.2.1 = true),
          (markWaysList14 (occVec14 N m) row.1 : ℝ) * (occFact14 row.1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [rowVal]; cases noBinBelow (occVec14 N m) row.2.1 <;> simp
    rw [hlhs]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmC := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    have hbd := ctx.hcand_bounds m hmC
    have hN4 := ctx.hN4
    exact_mod_cast (markedTupleIndicator14_empty_eq (by omega) (by omega) hbd.2.2
      (fun i hi => by have := (hall13 i hi).2; omega)).symm
  rw [hraw]; ring

noncomputable def directRemError14 (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
    ((k.divisors.card : ℝ) ^ 3) * ChenCore.maxPrimeAPError (N : ℝ) k

theorem directRemError14_nonneg (N : ℕ) : 0 ≤ directRemError14 N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg _ _)

private noncomputable def tupleRemSum14 (N : ℕ) (E₀ : ℝ) (e j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e),
    ((k.divisors.card : ℝ) ^ j) *
      (ChenCore.maxPrimeAPError (N : ℝ) (e * k) + (E₀ + (Nat.log 2 N : ℝ)))

private lemma prod_totient_of_prime_finset14 {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, p).totient = ∏ p ∈ R, (p - 1) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hR p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

private lemma gProd_chenG_eq_inv_totient14 {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 2 < p) :
    gProd ChenCore.chenG (∏ p ∈ R, p) = 1 / (((∏ p ∈ R, p).totient : ℕ) : ℝ) := by
  unfold gProd
  rw [SieveDirect.primeFactors_prod_of_prime_sd (fun p hp => (hR p hp).1),
    prod_totient_of_prime_finset14 (fun p hp => (hR p hp).1), Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => by
    have hp2 := (hR p hp).2
    simp only [ChenCore.chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]

private lemma prod_union_injOn14 {Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (hprime : ∀ p ∈ Q ∪ P', p.Prime) (W : Finset ℕ → Prop) [DecidablePred W] :
    Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ((Q.powerset ×ˢ P'.powerset.filter W : Finset (Finset ℕ × Finset ℕ)) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ heq
  rcases Finset.mem_product.mp h₁ with ⟨hS₁, hT₁⟩
  rcases Finset.mem_product.mp h₂ with ⟨hS₂, hT₂⟩
  have hS₁Q := Finset.mem_powerset.mp hS₁; have hS₂Q := Finset.mem_powerset.mp hS₂
  have hT₁P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
  have hT₂P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
  have hun : S₁ ∪ T₁ = S₂ ∪ T₂ := by
    rw [← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₁Q hT₁P hp)),
      ← SieveDirect.primeFactors_prod_of_prime_sd
        (fun p hp => hprime p (Finset.union_subset_union hS₂Q hT₂P hp))]
    exact congrArg Nat.primeFactors heq
  have hS : S₁ = S₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_left T₁ hp) with h | h
      · exact h
      · exact absurd (hT₂P h) (Finset.disjoint_left.mp hdisj (hS₁Q hp))
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_left T₂ hp) with h | h
      · exact h
      · exact absurd (hT₁P h) (Finset.disjoint_left.mp hdisj (hS₂Q hp))
  have hT : T₁ = T₂ := by
    ext p; constructor <;> intro hp
    · rcases Finset.mem_union.mp (hun ▸ Finset.mem_union_right S₁ hp) with h | h
      · exact absurd (hT₁P hp) (Finset.disjoint_left.mp hdisj (hS₂Q h))
      · exact h
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_union_right S₂ hp) with h | h
      · exact absurd (hT₂P hp) (Finset.disjoint_left.mp hdisj (hS₁Q h))
      · exact h
  rw [hS, hT]

private lemma riRem_le_tupleRemSum14 {N e : ℕ} {E₀ u₀ z D_sieve : ℝ}
    (ctx : ModOneSieveCtx N E₀)
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀) (he1 : 1 ≤ e) (hNe : Nat.Coprime N e)
    (he_sift : ∀ p ∈ ChenCore.siftPrimes N 1 z, ¬ p ∣ e)
    (hD_eq : D_sieve = (N : ℝ) ^ θ / ((e : ℝ) * SieveDirect.prodSmallPrimes u₀))
    (W : Finset ℕ → Prop) [DecidablePred W]
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter W,
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    SieveDirect.riRemX (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ)) (gProd ChenCore.chenG)
      (ChenCore.li2 (N : ℝ) / (e.totient : ℝ)) Q P' W ≤ tupleRemSum14 N E₀ e 0 := by
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter W
  set F : ℕ → ℝ := fun m => ChenCore.maxPrimeAPError (N : ℝ) (e * m) + (E₀ + (Nat.log 2 N : ℝ))
  have hrew_rhs : tupleRemSum14 N E₀ e 0 = ∑ m ∈ Finset.Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e), F m := by
    unfold tupleRemSum14; simp [F]
  rw [SieveDirect.riRemX, ← Finset.sum_product', hrew_rhs]
  have hle_F : ∑ ST ∈ dom, |sieveDivMass (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
        (∏ p ∈ ST.1 ∪ ST.2, p) - gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) *
          (ChenCore.li2 (N : ℝ) / (e.totient : ℝ))| ≤
      ∑ ST ∈ dom, F (∏ p ∈ ST.1 ∪ ST.2, p) := Finset.sum_le_sum fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    set R := ST.1 ∪ ST.2
    set m := ∏ p ∈ R, p
    have hR : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N ∧ ¬ p ∣ e := fun p hp => by
      have hpS : p ∈ ChenCore.siftPrimes N 1 z :=
        hQP ▸ Finset.union_subset_union (Finset.mem_powerset.mp hS)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
      rcases Finset.mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      rw [mul_one] at hpnd
      exact ⟨hpP, hp2, hpnd, he_sift p hpS⟩
    have hm_pos : 0 < m := Finset.prod_pos fun p hp => (hR p hp).1.pos
    have hcop_em : Nat.Coprime e m :=
      Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.2).symm
    have hcop_Nm : Nat.Coprime N m :=
      Nat.Coprime.prod_right fun p hp => ((hR p hp).1.coprime_iff_not_dvd.mpr (hR p hp).2.2.1).symm
    have hmain_eq : gProd ChenCore.chenG m * (ChenCore.li2 (N : ℝ) / (e.totient : ℝ)) =
        ChenCore.li2 (N : ℝ) / ((e * m).totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient14 (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩),
        Nat.totient_mul hcop_em, Nat.cast_mul]; ring
    have hfilt_em : (ctx.Cand.filter (fun n => e ∣ n)).filter (fun n => m ∣ n) =
        ctx.Cand.filter (fun n => (e * m) ∣ n) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hn, hen⟩, hmn⟩ => ⟨hn, hcop_em.mul_dvd_of_dvd_of_dvd hen hmn⟩,
        fun ⟨hn, h⟩ => ⟨⟨hn, dvd_trans (dvd_mul_right e m) h⟩, dvd_trans (dvd_mul_left m e) h⟩⟩
    rw [hmain_eq, sieveDivMass_const_one, hfilt_em]
    exact ctx.hdirect_ap (e * m) (Nat.mul_pos he1 hm_pos) (hNe.mul_right hcop_Nm)
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / e) := fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hm_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union (Finset.mem_powerset.mp hS)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hm_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θ / (e : ℝ) :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θ / (e : ℝ) := by
          rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne', hepos.ne']
    have hem_lt : ((e * ∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θ := by
      rw [Nat.cast_mul, mul_comm]; exact (lt_div_iff₀ hepos).mp hm_lt
    exact Finset.mem_Icc.mpr ⟨hm_pos, (Nat.le_div_iff_mul_le (by omega)).mpr
      (by simpa [mul_comm] using Nat.le_floor hem_lt.le)⟩
  refine hle_F.trans ?_
  rw [← Finset.sum_image (prod_union_injOn14 hdisj hprime W)]
  have hE₀ := ctx.hE₀
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ =>
    add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity)

private lemma divisor_regroup_step14 (M j : ℕ) (A : Finset ℕ) (H : ℕ → ℝ)
    (hA : ∀ p ∈ A, 1 ≤ p) (hH : ∀ n, 0 ≤ H n) :
    ∑ p ∈ A, ∑ k ∈ Finset.Icc 1 (M / p), ((k.divisors.card : ℝ) ^ j) * H (p * k) ≤
      ∑ n ∈ Finset.Icc 1 M, ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by
  set S := A.sigma (fun p => Finset.Icc 1 (M / p))
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Finset.Icc 1 M := fun x hx => by
    rcases Finset.mem_sigma.mp hx with ⟨hp, hk⟩; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkM⟩
    have hp1 := hA x.1 hp
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hp1 hk1, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp1).mp hkM⟩
  rw [Finset.sum_sigma', ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hfib : (S.filter (fun x => x.1 * x.2 = n)).card ≤ n.divisors.card :=
    Finset.card_le_card_of_injOn (fun x => x.1)
      (fun x hx => Nat.mem_divisors.mpr ⟨⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩, by omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        have hp1 : 0 < x₁.1 := hA x₁.1 (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1).1
        have hk : x₁.2 = x₂.2 :=
          Nat.eq_of_mul_eq_mul_left hp1 (by rw [(Finset.mem_filter.mp hx₁).2, ← (Finset.mem_filter.mp hx₂).2, heq])
        cases x₁; cases x₂; dsimp at heq hk; subst heq; subst hk; rfl)
  calc ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), ((x.2.divisors.card : ℝ) ^ j) * H (x.1 * x.2)
      ≤ ∑ _x ∈ S.filter (fun x => x.1 * x.2 = n), ((n.divisors.card : ℝ) ^ j) * H n :=
        Finset.sum_le_sum fun x hx => by
          have heq := (Finset.mem_filter.mp hx).2; rw [heq]
          have htau : (x.2.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
            exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd ⟨x.1, by rw [mul_comm, heq]⟩ (by omega)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htau j) (hH n)
    _ = ((S.filter (fun x => x.1 * x.2 = n)).card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) := by
        simp [nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * (((n.divisors.card : ℝ) ^ j) * H n) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib) (mul_nonneg (by positivity) (hH n))
    _ = ((n.divisors.card : ℝ) ^ (j + 1)) * H n := by rw [pow_succ']; ring

private lemma directKernel14_le_64 {q : ℕ} (isLower : Bool) {r : ℝ} (hr : cutR q ≤ r) :
    0 ≤ directKernel14 q isLower r ∧ directKernel14 q isLower r ≤ 64 := by
  have hq : 0 < cutR q := cutR_pos q
  have hq_ge : ChenCore.t0 ≤ cutR q := cutR_ge_t0 q
  have hr_pos : 0 < r := lt_of_lt_of_le hq hr
  have hs1 : 1 ≤ r / cutR q := (one_le_div hq).mpr hr
  have hu : 0 ≤ (if isLower then BjsBridge.u_f (r / cutR q) else BjsBridge.u_F (r / cutR q)) ∧
      (if isLower then BjsBridge.u_f (r / cutR q) else BjsBridge.u_F (r / cutR q)) ≤ r / cutR q := by
    cases isLower
    · exact ⟨BjsBridge.u_F_nonneg (by linarith), BjsBridge.u_F_le_self hs1⟩
    · exact ⟨BjsBridge.u_f_nonneg _, BjsBridge.u_f_le_self hs1⟩
  unfold directKernel14
  refine ⟨div_nonneg (mul_nonneg (by norm_num) hu.1) hr_pos.le, ?_⟩
  calc 4 * (if isLower then BjsBridge.u_f (r / cutR q) else BjsBridge.u_F (r / cutR q)) / r
      ≤ 4 * (r / cutR q) / r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by norm_num)) hr_pos.le
    _ = 4 / cutR q := by field_simp [hr_pos.ne', hq.ne']
    _ ≤ 4 / ChenCore.t0 := div_le_div_of_nonneg_left (by norm_num) (by unfold ChenCore.t0; norm_num) hq_ge
    _ ≤ 64 := by unfold ChenCore.t0; norm_num

private lemma directKernel14_eq_buchstab_scale {q : ℕ} (isLower : Bool) {r : ℝ} (hr : 0 < r) :
    directKernel14 q isLower r =
      (if isLower then buchstabf cBuchstab (r / cutR q) else buchstabF cBuchstab (r / cutR q)) *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) := by
  have hq : 0 < cutR q := cutR_pos q
  unfold directKernel14
  cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (s := r / cutR q) (div_pos hr hq).ne'
    rw [show buchstabF cBuchstab (r / cutR q) * (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) =
      (buchstabF cBuchstab (r / cutR q) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / cutR q) by ring, h]
    field_simp [hq.ne', hr.ne']; ring
  · have h := BjsBridge.buchstabf_cBuchstab_mul_exp_neg_gamma (s := r / cutR q) (div_pos hr hq).ne'
    rw [show buchstabf cBuchstab (r / cutR q) * (2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q) =
      (buchstabf cBuchstab (r / cutR q) * Real.exp (-Real.eulerMascheroniConstant)) * (2 / cutR q) by ring, h]
    field_simp [hq.ne', hr.ne']; ring

private lemma bjs_coeff_err_bounds14 {K Ks LV sc err δ_LV δ_k : ℝ}
    (hKs_nn : 0 ≤ Ks) (hKs_64 : Ks ≤ 64) (hLV_nn : 0 ≤ LV) (hLV_2 : LV ≤ 2)
    (hLV_err : |LV - 1| ≤ 3 * δ_LV) (h64 : 64 * (3 * δ_LV) ≤ δ_k / 4)
    (hkdiff : |Ks - K| ≤ δ_k / 4) (_hsc_nn : 0 ≤ sc) (hsc_64 : sc ≤ 64)
    (herr_nn : 0 ≤ err) (herr_bd : 130 * err ≤ δ_k / 4) :
    |LV * Ks - K| ≤ δ_k / 2 ∧ err * (LV * sc) ≤ δ_k / 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : |LV * Ks - Ks| ≤ 64 * (3 * δ_LV) := by
      rw [show LV * Ks - Ks = (LV - 1) * Ks by ring, abs_mul, abs_of_nonneg hKs_nn]
      have := abs_nonneg (LV - 1); nlinarith
    have htri := abs_add_le (LV * Ks - Ks) (Ks - K)
    rw [sub_add_sub_cancel] at htri; linarith
  · have hprod : LV * sc ≤ 128 := by nlinarith
    have := mul_le_mul_of_nonneg_left hprod herr_nn; linarith

private theorem single_tuple_sieve_bound14 (q : ℕ) (hq : q = 0 ∨ q = 1) (isLower : Bool)
    {δ_k : ℝ} (hδk : 0 < δ_k) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N : ℕ) {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) (e : ℕ),
      N₀ ≤ N → 1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (directKernel14 q true rem - δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) -
          tupleRemSum14 N E₀ e 0 ≤
          sieveCount (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q))
      else
        sieveCount (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q)) ≤
          (directKernel14 q false rem + δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) +
            tupleRemSum14 N E₀ e 0 := by
  set ε : ℝ := min (1 / 74) (δ_k / (520 * (SieveDirect.bjsLyapBound + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : 130 * (ε * SieveDirect.bjsLyapBound) ≤ δ_k / 4 := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right _ _ : ε ≤ δ_k / (520 * (SieveDirect.bjsLyapBound + 1)))
      (by positivity : 0 ≤ 130 * SieveDirect.bjsLyapBound)
    have hle : 130 * SieveDirect.bjsLyapBound * (δ_k / (520 * (SieveDirect.bjsLyapBound + 1))) ≤ δ_k / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := chen_allLevelsMertensCond hε0
  have hq_pos : 0 < cutR q := cutR_pos q
  have hq_le_θ : 2 * cutR q ≤ θ := by
    rcases hq with rfl | rfl <;> rw [cutR_eq_div] <;> unfold cutAt cutsNat θ <;> norm_num
  have huc : UniformContinuousOn (directKernel14 q isLower) (Set.Icc (cutR q) θ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((directKernel14_continuousOn_Ioi q isLower).mono fun x hx => lt_of_lt_of_le hq_pos hx.1)
  obtain ⟨δ_uc, hδuc_pos, hδuc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ_k / 4) (by positivity)
  set δ_LV : ℝ := min (1 / 4) (δ_k / 1024)
  have hδLV : 0 < δ_LV := lt_min (by norm_num) (by positivity)
  obtain ⟨N_li, hNli4, hNli⟩ := SieveDirect.li2_ratio_asymp hδLV
  obtain ⟨N_V, hNV⟩ := chen_eulerProd_asymp δ_LV hδLV
  set Δ_lim : ℝ := min (1 / 200) (δ_uc / 2)
  have hΔlim : 0 < Δ_lim := lt_min (by norm_num) (by positivity)
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  refine ⟨max N_li (max N_V N_Q), le_trans hNli4 (le_max_left _ _),
    fun N {E₀} ctx e hN he1 hNe he_sift hrem_lo hrem_hi => ?_⟩
  dsimp only
  set rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
  have hN_li : N_li ≤ N := (le_max_left _ _).trans hN
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := ctx.hN4
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hCQ_pos := SieveDirect.prodSmallPrimes_pos u₀
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim.le
    rw [mul_div_cancel₀ _ hΔlim.ne'] at h; linarith
  have hΔQ_200 : Δ_Q < 1 / 200 := lt_of_lt_of_le hΔQ_lt (min_le_left _ _)
  have hΔQ_uc : Δ_Q < δ_uc := lt_of_lt_of_le hΔQ_lt ((min_le_right _ _).trans (by linarith))
  set z : ℝ := (N : ℝ) ^ cutR q
  have hz1 : 1 < z := Real.one_lt_rpow hN1 hq_pos
  have hz_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by have := cutR_ge_t0 q; unfold ChenCore.t0 at *; linarith)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (cutR_le_one q)
  set D_sieve : ℝ := (N : ℝ) ^ θ / ((e : ℝ) * SieveDirect.prodSmallPrimes u₀)
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; positivity
  set rem_s : ℝ := rem - Δ_Q
  have hlogD : Real.log D_sieve = rem_s * Real.log (N : ℝ) := by
    dsimp [D_sieve, rem_s, rem, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θ).ne' (mul_pos he_pos hCQ_pos).ne',
      Real.log_rpow hNpos θ, Real.log_mul he_pos.ne' hCQ_pos.ne']
    field_simp [hlogN.ne']; ring
  have hlogz : Real.log z = cutR q * Real.log (N : ℝ) := Real.log_rpow hNpos (cutR q)
  have hs_eq : Real.log D_sieve / Real.log z = rem_s / cutR q := by
    rw [hlogD, hlogz]; field_simp [hlogN.ne', hq_pos.ne']
  have hrems_ge : cutR q ≤ rem_s := by dsimp [rem_s]; linarith
  have hrems_le : rem_s ≤ θ := by dsimp [rem_s]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right hrems_ge hlogN.le
  set Q : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩; rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  set I_e : Finset ℕ := ctx.Cand.filter (fun n => e ∣ n)
  set X_e : ℝ := ChenCore.li2 (N : ℝ) / (e.totient : ℝ)
  have hX_nn : 0 ≤ X_e := div_nonneg (PrimeBV.li2_nonneg _) (by positivity)
  set L_rat : ℝ := ChenCore.li2 (N : ℝ) / ((N : ℝ) / Real.log (N : ℝ))
  set V_base : ℝ := 2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  set V_rat : ℝ := eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) / V_base
  have hVbase_pos : 0 < V_base :=
    div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N 1)) (Real.exp_pos _)) (Real.log_pos hz1)
  have hL_err : |L_rat - 1| ≤ δ_LV := hNli N hN_li
  have hV_err : |V_rat - 1| ≤ δ_LV := hNV N 1 z hN_V ctx.hEven le_rfl (by simpa using (by omega : 1 ≤ N)) hz_lo hz_hi
  have hLV_err : |L_rat * V_rat - 1| ≤ 3 * δ_LV := by
    have hLb := abs_le.mp hL_err; have hVb := abs_le.mp hV_err
    have h14 : δ_LV ≤ 1 / 4 := min_le_left _ _
    have hVabs : |V_rat| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |(L_rat - 1) * V_rat| ≤ (5 / 4) * δ_LV := by
      rw [abs_mul]
      calc |L_rat - 1| * |V_rat| ≤ δ_LV * (5 / 4) := by gcongr
        _ = (5 / 4) * δ_LV := by ring
    rw [show L_rat * V_rat - 1 = (L_rat - 1) * V_rat + (V_rat - 1) by ring]
    linarith [abs_add_le ((L_rat - 1) * V_rat) (V_rat - 1)]
  have hLV_nn : 0 ≤ L_rat * V_rat := by
    have := (abs_le.mp hLV_err).1; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  have hLV_2 : L_rat * V_rat ≤ 2 := by
    have := (abs_le.mp hLV_err).2; have : δ_LV ≤ 1 / 4 := min_le_left _ _; linarith
  set sc2 : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) / cutR q
  have hsc2_64 : sc2 ≤ 64 := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    calc sc2 ≤ 2 * 1 / ChenCore.t0 := div_le_div₀ (by positivity) (by linarith)
          (by unfold ChenCore.t0; norm_num) (cutR_ge_t0 q)
      _ ≤ 64 := by unfold ChenCore.t0; norm_num
  have hXeV : X_e * eulerProd ChenCore.chenG (Q ∪ P') =
      (L_rat * V_rat) * sc2 * (ChenCore.mainScale N 1 / (e.totient : ℝ)) := by
    rw [hQP]
    have hL : ChenCore.li2 (N : ℝ) = L_rat * ((N : ℝ) / Real.log (N : ℝ)) := by
      dsimp [L_rat]; field_simp [hNpos.ne', hlogN.ne']
    have hV : eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) = V_rat * V_base := by
      dsimp [V_rat]; field_simp [hVbase_pos.ne']
    have hetot : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    dsimp [X_e, sc2]; rw [hL, hV]; dsimp [V_base]; rw [hlogz]
    unfold ChenCore.mainScale; simp only [Nat.totient_one, Nat.cast_one, one_mul]
    field_simp [hetot, hlogN.ne', hq_pos.ne']
  have hscale_nn : 0 ≤ ChenCore.mainScale N 1 / (e.totient : ℝ) :=
    div_nonneg (SieveDirect.mainScale_pos (by omega) le_rfl).le (by positivity)
  have hkern_diff : |directKernel14 q isLower rem_s - directKernel14 q isLower rem| ≤ δ_k / 4 := by
    have hdist : dist rem_s rem < δ_uc := by
      rw [Real.dist_eq, show rem_s - rem = -Δ_Q by dsimp [rem_s]; ring, abs_neg, abs_of_nonneg hΔQ_nn]
      exact hΔQ_uc
    exact (Real.dist_eq _ _ ▸ hδuc rem_s ⟨hrems_ge, hrems_le⟩ rem ⟨by linarith, hrem_hi⟩ hdist).le
  have h64LV : 64 * (3 * δ_LV) ≤ δ_k / 4 := by have : δ_LV ≤ δ_k / 1024 := min_le_right _ _; linarith
  have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (div_nonneg (lt_of_lt_of_le hq_pos hrems_ge).le hq_pos.le)
  cases isLower
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change sieveCount I_e (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N 1 z) ≤
      (directKernel14 q false rem + δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) + tupleRemSum14 N E₀ e 0
    have hub := SieveDirect.upper_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) ChenCore.chenG hX_nn
      hz1 hDz hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
    dsimp only at hub; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hub
    have hrem_bd : SieveDirect.riRemX I_e (fun _ => (1 : ℝ)) (gProd ChenCore.chenG) X_e Q P' (DPlus D_sieve) ≤
        tupleRemSum14 N E₀ e 0 :=
      riRem_le_tupleRemSum14 ctx hdisj hQP hQ_sub he1 hNe he_sift rfl (DPlus D_sieve)
        fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
      tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
    set err1 : ℝ := ε * C1_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / cutR q))
    have herr_nn : 0 ≤ err1 := by dsimp [err1]; have := h_bjs_nonneg (rem_s / cutR q); positivity
    have herr_le : err1 ≤ ε * SieveDirect.bjsLyapBound :=
      (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (SieveDirect.C1_bjs_le_lyapBound hε0 hε74) hε0.le)
    have hce := bjs_coeff_err_bounds14 (err := err1)
      (directKernel14_le_64 false hrems_ge).1 (directKernel14_le_64 false hrems_ge).2
      hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
      herr_nn (by linarith)
    have h1 : buchstabF cBuchstab (rem_s / cutR q) * (L_rat * V_rat * sc2) =
        L_rat * V_rat * directKernel14 q false rem_s := by
      rw [directKernel14_eq_buchstab_scale false (lt_of_lt_of_le hq_pos hrems_ge)]
      simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [sc2]; ring
    have hcoeff : (buchstabF cBuchstab (rem_s / cutR q) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
        (L_rat * V_rat * sc2) ≤ directKernel14 q false rem + δ_k := by
      rw [add_mul, h1, show ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q) = err1 by dsimp [err1]; ring]
      linarith [(abs_le.mp hce.1).2, hce.2]
    have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
    have hassoc1 : (buchstabF cBuchstab (rem_s / cutR q) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
        (L_rat * V_rat * sc2 * (ChenCore.mainScale N 1 / (e.totient : ℝ))) =
        ((buchstabF cBuchstab (rem_s / cutR q) +
          ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
          (L_rat * V_rat * sc2)) * (ChenCore.mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
    have hassoc2 : (directKernel14 q false rem + δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) =
        (directKernel14 q false rem + δ_k) * (ChenCore.mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
    rw [hassoc1] at hub; rw [hassoc2]; linarith
  · simp only [↓reduceIte]
    change (directKernel14 q true rem - δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) -
      tupleRemSum14 N E₀ e 0 ≤ sieveCount I_e (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N 1 z)
    by_cases hDz2 : z ^ 2 ≤ D_sieve
    · have hlb := SieveDirect.lower_explicit_with_X (I := I_e) hdisj (fun _ => (1 : ℝ)) ChenCore.chenG hX_nn
        hz1 hDz2 hε0 hε74 (fun _ _ => zero_le_one) hprime hQ_V hP'_lt hg (hMert N 1 z)
      dsimp only at hlb; rw [mul_assoc _ X_e, hXeV, hs_eq, hQP] at hlb
      have hrem_bd : SieveDirect.riRemX I_e (fun _ => (1 : ℝ)) (gProd ChenCore.chenG) X_e Q P' (DMinus D_sieve) ≤
          tupleRemSum14 N E₀ e 0 :=
        riRem_le_tupleRemSum14 ctx hdisj hQP hQ_sub he1 hNe he_sift rfl (DMinus D_sieve)
          fun S hS T hT => (riRemMinus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz)
            (fun p hp => lt_of_lt_of_le (hP'_lt p hp) hDz) hS hT).2.2
      have hC2_nn : 0 ≤ C2_bjs constDecaySeq ε :=
        tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
      set err2 : ℝ := ε * C2_bjs constDecaySeq ε * (Real.exp 2 * h_bjs (rem_s / cutR q))
      have herr_nn : 0 ≤ err2 := by dsimp [err2]; have := h_bjs_nonneg (rem_s / cutR q); positivity
      have herr_le : err2 ≤ ε * SieveDirect.bjsLyapBound :=
        (mul_le_mul_of_nonneg_left hh_le (by positivity)).trans
          (by rw [mul_one]; exact mul_le_mul_of_nonneg_left (SieveDirect.C2_bjs_le_lyapBound hε0 hε74) hε0.le)
      have hce := bjs_coeff_err_bounds14 (err := err2)
        (directKernel14_le_64 true hrems_ge).1 (directKernel14_le_64 true hrems_ge).2
        hLV_nn hLV_2 hLV_err h64LV hkern_diff (by dsimp [sc2]; positivity) hsc2_64
        herr_nn (by linarith)
      have h1 : buchstabf cBuchstab (rem_s / cutR q) * (L_rat * V_rat * sc2) =
          L_rat * V_rat * directKernel14 q true rem_s := by
        rw [directKernel14_eq_buchstab_scale true (lt_of_lt_of_le hq_pos hrems_ge)]
        simp only [↓reduceIte]; dsimp [sc2]; ring
      have hcoeff : directKernel14 q true rem - δ_k ≤
          (buchstabf cBuchstab (rem_s / cutR q) -
            ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
            (L_rat * V_rat * sc2) := by
        rw [sub_mul, h1, show ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q) = err2 by dsimp [err2]; ring]
        linarith [(abs_le.mp hce.1).1, hce.2]
      have hmul_sc := mul_le_mul_of_nonneg_right hcoeff hscale_nn
      have hassoc1 : (buchstabf cBuchstab (rem_s / cutR q) -
          ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
          (L_rat * V_rat * sc2 * (ChenCore.mainScale N 1 / (e.totient : ℝ))) =
          ((buchstabf cBuchstab (rem_s / cutR q) -
            ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs (rem_s / cutR q)) *
            (L_rat * V_rat * sc2)) * (ChenCore.mainScale N 1 / (e.totient : ℝ)) := (mul_assoc _ _ _).symm
      have hassoc2 : (directKernel14 q true rem - δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) =
          (directKernel14 q true rem - δ_k) * (ChenCore.mainScale N 1 / (e.totient : ℝ)) := mul_div_assoc _ _ _
      rw [hassoc1] at hlb; rw [hassoc2]; linarith
    · have hcnt_nn : 0 ≤ sieveCount I_e (fun _ => (1 : ℝ)) (ChenCore.siftPrimes N 1 z) :=
        Finset.sum_nonneg fun _ _ => zero_le_one
      have hE₀ := ctx.hE₀
      have hrem_nn : 0 ≤ tupleRemSum14 N E₀ e 0 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
      have hrems_lt2 : rem_s < 2 * cutR q := by
        have hl := Real.log_lt_log hD_pos (lt_of_not_ge hDz2)
        rw [hlogD, Real.log_pow, hlogz] at hl
        have hl' : rem_s * Real.log (N : ℝ) < (2 * cutR q) * Real.log (N : ℝ) := by
          push_cast at hl; rw [← mul_assoc] at hl; exact hl
        exact lt_of_mul_lt_mul_right hl' hlogN.le
      have hkern_le : directKernel14 q true rem ≤ δ_k := by
        by_cases hle2 : rem ≤ 2 * cutR q
        · unfold directKernel14
          have hs2 : rem / cutR q ≤ 2 := (div_le_iff₀ hq_pos).mpr hle2
          simp only [↓reduceIte, BjsBridge.u_f_le_two hs2, mul_zero, zero_div]
          exact hδk.le
        · push Not at hle2
          have hdist : dist rem (2 * cutR q) < δ_uc := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hle2)]; dsimp [rem_s] at hrems_lt2; linarith
          have h0 : directKernel14 q true (2 * cutR q) = 0 := by
            unfold directKernel14; simp [mul_div_cancel_right₀ _ hq_pos.ne', BjsBridge.u_f_le_two le_rfl]
          have hdiff := hδuc rem ⟨by linarith, hrem_hi⟩ (2 * cutR q) ⟨by linarith, hq_le_θ⟩ hdist
          rw [Real.dist_eq, h0, sub_zero] at hdiff; linarith [(abs_le.mp hdiff.le).2]
      have hneg : (directKernel14 q true rem - δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) ≤ 0 := by
        rw [mul_div_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hscale_nn
      linarith

private lemma iter_sieve_bound_step14 {N q : ℕ} {E₀ δ_k : ℝ} (ctx : ModOneSieveCtx N E₀)
    (isLower : Bool)
    (hsingle : ∀ e : ℕ, 1 ≤ e → Nat.Coprime N e →
      (∀ p ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) →
      θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      if isLower then
        (directKernel14 q true rem - δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) -
          tupleRemSum14 N E₀ e 0 ≤
          sieveCount (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
            (ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q))
      else
        sieveCount (ctx.Cand.filter (fun n => e ∣ n)) (fun _ => (1 : ℝ))
          (ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q)) ≤
          (directKernel14 q false rem + δ_k) * ChenCore.mainScale N 1 / (e.totient : ℝ) +
            tupleRemSum14 N E₀ e 0) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ),
      (∀ i ∈ ids, q ≤ i ∧ i < 13) →
      1 ≤ e → e.primeFactors = used → Nat.Coprime N e →
      (∀ p ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ p ∣ e) →
      cutR q + 1 / 100 ≤ θ - Real.log (e : ℝ) / Real.log (N : ℝ) - (ids.map (fun i => cutR (i + 1))).sum →
      let rem := θ - Real.log (e : ℝ) / Real.log (N : ℝ)
      let boxes := ids.map (fun i => (cutR i, cutR (i + 1)))
      if isLower then
        (ChenCore.mainScale N 1 / (e.totient : ℝ)) *
          (primeIterSum N 1 (directKernel14 q true) boxes used rem -
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used rem) -
          tupleRemSum14 N E₀ e ids.length ≤
          iterSieveCount14 ctx q ids used e
      else
        iterSieveCount14 ctx q ids used e ≤
          (ChenCore.mainScale N 1 / (e.totient : ℝ)) *
            (primeIterSum N 1 (directKernel14 q false) boxes used rem +
              δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used rem) +
            tupleRemSum14 N E₀ e ids.length
  | [], used, e, _, he1, _, hNe, hes, hrem => by
    have hN4 := ctx.hN4
    have hrem_hi : θ - Real.log (e : ℝ) / Real.log (N : ℝ) ≤ θ := by
      have : 0 ≤ Real.log (e : ℝ) / Real.log (N : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast he1))
          (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).le
      linarith
    have hs := hsingle e he1 hNe hes (by simpa using hrem) hrem_hi
    simp only [List.map_nil, primeIterSum, iterSieveCount14, List.length_nil]
    cases isLower <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;> linarith [
      show (ChenCore.mainScale N 1 / (e.totient : ℝ)) *
          (directKernel14 q true (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) - δ_k * 1) =
        (directKernel14 q true (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) - δ_k) *
          ChenCore.mainScale N 1 / (e.totient : ℝ) by ring,
      show (ChenCore.mainScale N 1 / (e.totient : ℝ)) *
          (directKernel14 q false (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) + δ_k * 1) =
        (directKernel14 q false (θ - Real.log (e : ℝ) / Real.log (N : ℝ)) + δ_k) *
          ChenCore.mainScale N 1 / (e.totient : ℝ) by ring]
  | i :: rest, used, e, hall13, he1, hepf, hNe, hes, hrem => by
    have hN4 := ctx.hN4
    have hE₀ := ctx.hE₀
    have hqi : q ≤ i := (hall13 i List.mem_cons_self).1
    set B := (primeBinCoprime N 1 (cutR i) (cutR (i + 1))).filter (fun p => p ∉ used)
    set boxes' := rest.map (fun j => (cutR j, cutR (j + 1)))
    have hstep_p : ∀ p ∈ B,
        (if isLower then
          (ChenCore.mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) *
            (primeIterSum N 1 (directKernel14 q true) boxes' (insert p used)
                (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)) -
              δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
                (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) -
            tupleRemSum14 N E₀ (e * p) rest.length ≤
            iterSieveCount14 ctx q rest (insert p used) (e * p)
        else
          iterSieveCount14 ctx q rest (insert p used) (e * p) ≤
            (ChenCore.mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) *
              (primeIterSum N 1 (directKernel14 q false) boxes' (insert p used)
                  (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)) +
                δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
                  (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) +
              tupleRemSum14 N E₀ (e * p) rest.length) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpbc, hpnu⟩
      rcases Finset.mem_filter.mp hpbc with ⟨hpb, hpndvd⟩
      rcases mem_primeBin_iff.mp hpb with ⟨hpP, hplo, _⟩
      have hlogp := log_div_log_mem_Ico_of_mem_primeBin (by omega) hpb
      have hcop_ep : Nat.Coprime e p := (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        hpnu (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, by omega⟩)).symm
      have hcop_Np : Nat.Coprime N p :=
        (hpP.coprime_iff_not_dvd.mpr fun h => hpndvd (by simpa using h)).symm
      have hes' : ∀ r ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ cutR q), ¬ r ∣ e * p := fun r hr hrep => by
        rcases (Finset.mem_filter.mp hr).2.1.dvd_mul.mp hrep with hre | hrp
        · exact hes r hr hre
        · have heq := (Nat.prime_dvd_prime_iff_eq (Finset.mem_filter.mp hr).2.1 hpP).mp hrp; subst heq
          have hr_lt : (r : ℝ) < (N : ℝ) ^ cutR q :=
            Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
          have hpow : (N : ℝ) ^ cutR q ≤ (N : ℝ) ^ cutR i :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N).le (cutR_mono hqi)
          linarith
      have hrem_eq : θ - Real.log ((e * p : ℕ) : ℝ) / Real.log (N : ℝ) =
          θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : e ≠ 0)) (by exact_mod_cast hpP.ne_zero), add_div]
        ring
      have hih := iter_sieve_bound_step14 ctx isLower hsingle rest (insert p used) (e * p)
        (fun j hj => hall13 j (List.mem_cons_of_mem i hj)) (Nat.mul_pos he1 hpP.pos)
        (by rw [Nat.primeFactors_mul (by omega) hpP.ne_zero, hepf, hpP.primeFactors, Finset.union_comm, Finset.insert_eq])
        (hNe.mul_right hcop_Np) hes'
        (by rw [hrem_eq]; simp only [List.map_cons, List.sum_cons] at hrem; linarith [hlogp.2])
      have hsc_eq : ChenCore.mainScale N 1 / ((e * p).totient : ℝ) =
          (ChenCore.mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) := by
        rw [Nat.totient_mul hcop_ep, Nat.totient_prime hpP, Nat.cast_mul, Nat.cast_sub hpP.one_le,
          Nat.cast_one, div_mul_eq_div_div, div_eq_mul_one_div]
      dsimp only at hih ⊢; rwa [hrem_eq, hsc_eq] at hih
    have hregroup : ∑ p ∈ B, tupleRemSum14 N E₀ (e * p) rest.length ≤
        tupleRemSum14 N E₀ e (i :: rest).length := by
      unfold tupleRemSum14
      have hrew : ∀ p ∈ B, ∑ k ∈ Finset.Icc 1 (⌊(N : ℝ) ^ θ⌋₊ / (e * p)),
            ((k.divisors.card : ℝ) ^ rest.length) *
              (ChenCore.maxPrimeAPError (N : ℝ) ((e * p) * k) + (E₀ + (Nat.log 2 N : ℝ))) =
          ∑ k ∈ Finset.Icc 1 ((⌊(N : ℝ) ^ θ⌋₊ / e) / p),
            ((k.divisors.card : ℝ) ^ rest.length) *
              (ChenCore.maxPrimeAPError (N : ℝ) (e * (p * k)) + (E₀ + (Nat.log 2 N : ℝ))) :=
        fun p _ => by rw [Nat.div_div_eq_div_mul]; exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc e p k]
      rw [Finset.sum_congr rfl hrew, List.length_cons]
      exact divisor_regroup_step14 (⌊(N : ℝ) ^ θ⌋₊ / e) rest.length B
        (fun n => ChenCore.maxPrimeAPError (N : ℝ) (e * n) + (E₀ + (Nat.log 2 N : ℝ)))
        (fun p hp => (mem_primeBin_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1.one_le)
        (fun _ => add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
    have hlin : ∀ (f g : ℕ → ℝ) (s : ℝ),
        ∑ p ∈ B, (ChenCore.mainScale N 1 / (e.totient : ℝ)) * (1 / ((p : ℝ) - 1)) * (f p + s * g p) =
        (ChenCore.mainScale N 1 / (e.totient : ℝ)) *
          ((∑ p ∈ B, (1 / ((p : ℝ) - 1)) * f p) + s * ∑ p ∈ B, (1 / ((p : ℝ) - 1)) * g p) := fun f g s => by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    cases isLower
    · simp only [Bool.false_eq_true, ↓reduceIte, iterSieveCount14, List.map_cons, primeIterSum]
      have hsum := Finset.sum_le_sum fun p hp => by
        have h := hstep_p p hp; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
      rw [Finset.sum_add_distrib, hlin] at hsum
      dsimp only [B, boxes'] at hsum hregroup; linarith
    · simp only [↓reduceIte, iterSieveCount14, List.map_cons, primeIterSum]
      have hsum := Finset.sum_le_sum fun p hp => by
        have h := hstep_p p hp; simp only [↓reduceIte] at h; exact h
      rw [Finset.sum_sub_distrib] at hsum
      have hlin' := hlin
        (fun p => primeIterSum N 1 (directKernel14 q true) boxes' (insert p used)
          (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ)))
        (fun p => primeIterSum N 1 (fun _ => (1 : ℝ)) boxes' (insert p used)
          (θ - Real.log (e : ℝ) / Real.log (N : ℝ) - Real.log (p : ℝ) / Real.log (N : ℝ))) (-δ_k)
      simp_rw [neg_mul, ← sub_eq_add_neg] at hlin'
      rw [hlin'] at hsum
      dsimp only [B, boxes'] at hsum hregroup; linarith

private lemma endpoint_divisor_sum_small14 (E₀ : ℝ) (hE₀ : 0 ≤ E₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (E₀ + (Nat.log 2 N : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) ≤
        δ * ChenCore.mainScale N 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fac : ℝ := (E₀ + 1 + 1 / Real.log 2) * (2 : ℝ) ^ 8
  have hCfac : 0 < C_fac := by dsimp [C_fac]; positivity
  obtain ⟨N₁, hN₁4, hN₁⟩ := SieveDirect.exists_nat_log_pow_le_rpow (c := δ / (2 * C_fac))
    (α := 1 - θ) (by positivity) (by unfold θ; norm_num) 11
  refine ⟨N₁, hN₁4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := hN₁4.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast hN4)))
  set M : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by unfold θ; norm_num))
  have hM_le : (M : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
  have hM_leN : (M : ℝ) ≤ (N : ℝ) := hM_le.trans (Real.rpow_le_self_of_one_le hN1.le (by unfold θ; norm_num))
  have htau : ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤ (N : ℝ) ^ θ * (2 * Real.log (N : ℝ)) ^ 8 := by
    have h1 : ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤
        (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) / (k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => by
        have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hdiv : (1 : ℝ) ≤ (M : ℝ) / (k : ℝ) := (one_le_div hk1).mpr (by exact_mod_cast (Finset.mem_Icc.mp hk).2)
        calc ((k.divisors.card : ℝ) ^ 3) = 1 * _ := (one_mul _).symm
          _ ≤ ((M : ℝ) / (k : ℝ)) * _ := mul_le_mul_of_nonneg_right hdiv (by positivity)
          _ = (M : ℝ) * (((k.divisors.card : ℝ) ^ 3) / (k : ℝ)) := by ring
    have hlogM : 1 + Real.log (M : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      linarith [Real.log_le_log (by exact_mod_cast hM1 : (0 : ℝ) < M) hM_leN]
    have hlogM_nn : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M)]
    exact (h1.trans (mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_le 3 M hM1) (by positivity))).trans
      (mul_le_mul hM_le (pow_le_pow_left₀ hlogM_nn hlogM 8) (by positivity) (by positivity))
  have hlog2_bd : E₀ + (Nat.log 2 N : ℝ) ≤ (E₀ + 1 + 1 / Real.log 2) * Real.log (N : ℝ) := by
    have := SieveDirect.nat_log2_le_real_log_div (by omega : 2 ≤ N)
    have : Real.log (N : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (N : ℝ) := by ring
    nlinarith
  have hlhs : (E₀ + (Nat.log 2 N : ℝ)) * ∑ k ∈ Finset.Icc 1 M, ((k.divisors.card : ℝ) ^ 3) ≤
      C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 :=
    (mul_le_mul hlog2_bd htau (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
      (by dsimp [C_fac]; rw [mul_pow]; ring)
  have hrhs : C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 ≤
      δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.log (N : ℝ)))]
    have hmul : C_fac * (Real.log (N : ℝ)) ^ 11 ≤ (δ / 2) * (N : ℝ) ^ (1 - θ) := by
      have h := mul_le_mul_of_nonneg_left (hN₁ N hN) hCfac.le
      have hid : C_fac * (δ / (2 * C_fac) * (N : ℝ) ^ (1 - θ)) = (δ / 2) * (N : ℝ) ^ (1 - θ) := by
        field_simp [hCfac.ne']
      linarith
    calc C_fac * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ 9 * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ θ * (C_fac * (Real.log (N : ℝ)) ^ 11) := by ring
      _ ≤ (N : ℝ) ^ θ * ((δ / 2) * (N : ℝ) ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - θ)) := by ring
      _ = (δ / 2) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  exact hlhs.trans (hrhs.trans (mul_le_mul_of_nonneg_left hms hδ.le))

private lemma directIterIntegral14_eq_iterLogIntegral (q : ℕ) (isLower : Bool) :
    ∀ (ids : List ℕ) (rem : ℝ),
      directIterIntegral14 q isLower ids rem =
        iterLogIntegral (directKernel14 q isLower)
          (ids.map (fun i => (cutR i, cutR (i + 1)))) rem
  | [], _ => rfl
  | i :: rest, rem => by
    simp only [directIterIntegral14, List.map_cons, iterLogIntegral]
    exact intervalIntegral.integral_congr fun x _ =>
      by rw [directIterIntegral14_eq_iterLogIntegral q isLower rest (rem - x)]

private theorem prime_directIterSum14_tendsto (q : ℕ) (isLower : Bool) (ids : List ℕ)
    (hids : ∀ i ∈ ids, i < 14)
    (hrem_pos : 0 < θ - (ids.map (fun i => cutR (i + 1))).sum) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N →
      |primeIterSum N 1 (directKernel14 q isLower)
          (ids.map (fun i => (cutR i, cutR (i + 1)))) ∅ θ -
        directIterIntegral14 q isLower ids θ| ≤ ε := by
  intro ε hε
  set boxes := ids.map (fun i => (cutR i, cutR (i + 1)))
  have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab hab => by
    rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩
    exact ⟨cutR_pos i, cutR_lt_succ (hids i hi)⟩
  have hsub : Set.Icc (θ - (boxes.map Prod.snd).sum) (θ - (boxes.map Prod.fst).sum) ⊆ Set.Ioi 0 := by
    intro x hx
    have hmap : boxes.map Prod.snd = ids.map (fun i => cutR (i + 1)) := by simp [boxes, Function.comp_def]
    rw [hmap] at hx; exact lt_of_lt_of_le hrem_pos hx.1
  have hcont : ContinuousOn (directKernel14 q isLower)
      (Set.Icc (θ - (boxes.map Prod.snd).sum) (θ - (boxes.map Prod.fst).sum)) :=
    (directKernel14_continuousOn_Ioi q isLower).mono hsub
  obtain ⟨N₀, hN₀⟩ := prime_reciprocal_box_integral_weighted boxes θ θ hboxes hcont 0 ε hε
  refine ⟨N₀, fun N hN hN4 => ?_⟩
  rw [directIterIntegral14_eq_iterLogIntegral]
  exact (hN₀ N 1 ∅ θ ⟨le_rfl, le_rfl⟩ hN le_rfl (by simpa using (by omega : 1 ≤ N)) (by simp)).2

private lemma primeIterSum_const_one_indep_rem14 (N : ℕ) :
    ∀ (boxes : List (ℝ × ℝ)) (used : Finset ℕ) (r₁ r₂ : ℝ),
      primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used r₁ =
        primeIterSum N 1 (fun _ => (1 : ℝ)) boxes used r₂
  | [], _, _, _ => rfl
  | (_, _) :: rest, used, r₁, r₂ =>
      Finset.sum_congr rfl fun p _ => by rw [primeIterSum_const_one_indep_rem14 N rest (insert p used)]

private lemma row_sieve_lower_bound14 (E₀ : ℝ) (hE₀ : 0 ≤ E₀) (row : Row) (hrow : validRow14 row = true)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N_row : ℕ, 4 ≤ N_row ∧ ∀ (N : ℕ) (ctx : ModOneSieveCtx N E₀),
      N_row ≤ N →
      (directRowIntegral14 row - δ) * ChenCore.mainScale N 1 - directRemError14 N ≤
        ((row.2.2 : ℝ) / (10000 * (occFact14 row.1 : ℝ))) *
          iterSieveCount14 ctx row.2.1 row.1 ∅ 1 := by
  rcases row with ⟨ids, q, w⟩
  obtain ⟨hq_case, hlen3, hall13, hw_ne0, hw10000, hrem_strict⟩ := validRow14_props hrow
  dsimp only at hq_case hlen3 hall13 hw_ne0 hw10000 hrem_strict ⊢
  set isLower : Bool := decide (0 < w)
  set boxes := ids.map (fun i => (cutR i, cutR (i + 1)))
  have hids14 : ∀ i ∈ ids, i < 14 := fun i hi => by have := (hall13 i hi).2; omega
  have hboxes : ∀ ab ∈ boxes, 0 < ab.1 ∧ ab.1 < ab.2 := fun ab hab => by
    rcases List.mem_map.mp hab with ⟨i, hi, rfl⟩; exact ⟨cutR_pos i, cutR_lt_succ (hids14 i hi)⟩
  obtain ⟨N_box, hNbox⟩ := prime_reciprocal_box_integral boxes hboxes 1 zero_lt_one
  set B_row : ℝ := |(boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod| + 2
  have hBrow_pos : 0 < B_row := by dsimp [B_row]; positivity
  set δ_k : ℝ := δ / (3 * B_row)
  have hδk : 0 < δ_k := by dsimp [δ_k]; positivity
  obtain ⟨N_s, hNs4, hNs⟩ := single_tuple_sieve_bound14 q hq_case isLower hδk
  obtain ⟨N_int, hNint⟩ := prime_directIterSum14_tendsto q isLower ids hids14
    (by have := cutR_pos q; linarith) (δ / 3) (by positivity)
  obtain ⟨N_end, _, hNend⟩ := endpoint_divisor_sum_small14 E₀ hE₀ (δ := δ / 3) (by positivity)
  set coeff : ℝ := (w : ℝ) / (10000 * (occFact14 ids : ℝ))
  have hof_pos : (0 : ℝ) < (occFact14 ids : ℝ) := by exact_mod_cast occFact14_pos ids
  have hof_ge1 : (1 : ℝ) ≤ (occFact14 ids : ℝ) := by exact_mod_cast occFact14_pos ids
  have hcoeff_abs_le1 : |coeff| ≤ 1 := by
    have hden_pos : 0 < 10000 * (occFact14 ids : ℝ) := by positivity
    dsimp [coeff]; rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]; nlinarith
  refine ⟨max (max N_box N_s) (max N_int N_end),
    le_trans hNs4 ((le_max_right _ _).trans (le_max_left _ _)),
    fun N ctx hN => ?_⟩
  have hN_s : N_s ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN4 : 4 ≤ N := ctx.hN4
  have hms_pos := SieveDirect.mainScale_pos (N := N) (d := 1) (by omega) le_rfl
  have hbox_le : primeIterSum N 1 (fun _ => (1 : ℝ)) boxes ∅ θ ≤ B_row := by
    rw [primeIterSum_const_one_indep_rem14 N boxes ∅ θ 0]
    have h1 := (abs_le.mp (hNbox N 1 (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
      le_rfl (by simpa using (by omega : 1 ≤ N))).2).2
    have h2 := le_abs_self (boxes.map (fun ab => ∫ x in ab.1..ab.2, (1 : ℝ) / x)).prod
    dsimp [B_row]; linarith
  have hint_err : |primeIterSum N 1 (directKernel14 q isLower) boxes ∅ θ -
      directIterIntegral14 q isLower ids θ| ≤ δ / 3 :=
    hNint N (((le_max_left _ _).trans (le_max_right _ _)).trans hN) hN4
  have hend_bd := hNend N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
  have hstep := iter_sieve_bound_step14 ctx isLower
    (fun e he1 hNe hes hlo hhi => hNs N ctx e hN_s he1 hNe hes hlo hhi)
    ids ∅ 1 hall13 le_rfl (by simp) (Nat.coprime_one_right N)
    (fun p hp hp1 => (Finset.mem_filter.mp hp).2.1.not_dvd_one hp1)
    (by simp only [Nat.cast_one, Real.log_one, zero_div, sub_zero]; exact hrem_strict.le)
  have hrem_split : tupleRemSum14 N E₀ 1 ids.length ≤
      directRemError14 N + (δ / 3) * ChenCore.mainScale N 1 := by
    unfold tupleRemSum14 directRemError14; simp only [Nat.div_one, one_mul]
    have hdist : ∀ k : ℕ, ((k.divisors.card : ℝ) ^ 3) *
        (ChenCore.maxPrimeAPError (N : ℝ) k + (E₀ + (Nat.log 2 N : ℝ))) =
        ((k.divisors.card : ℝ) ^ 3) * ChenCore.maxPrimeAPError (N : ℝ) k +
        (E₀ + (Nat.log 2 N : ℝ)) * ((k.divisors.card : ℝ) ^ 3) := fun _ => by ring
    calc ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ ids.length) *
            (ChenCore.maxPrimeAPError (N : ℝ) k + (E₀ + (Nat.log 2 N : ℝ)))
        ≤ ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) *
            (ChenCore.maxPrimeAPError (N : ℝ) k + (E₀ + (Nat.log 2 N : ℝ))) := Finset.sum_le_sum fun k hk => by
          have hk1 := (Finset.mem_Icc.mp hk).1
          have htau1 : (1 : ℝ) ≤ (k.divisors.card : ℝ) := by
            exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩⟩
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htau1 hlen3)
            (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity))
      _ = (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
            ((k.divisors.card : ℝ) ^ 3) * ChenCore.maxPrimeAPError (N : ℝ) k) +
          (E₀ + (Nat.log 2 N : ℝ)) * ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, ((k.divisors.card : ℝ) ^ 3) := by
          simp_rw [hdist, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith
  have hδkB : δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) boxes ∅ θ ≤ δ / 3 := by
    have h1 := mul_le_mul_of_nonneg_left hbox_le hδk.le
    have h2 : δ_k * B_row = δ / 3 := by dsimp [δ_k]; field_simp [hBrow_pos.ne']
    linarith
  change (coeff * directIterIntegral14 q isLower ids θ - δ) * ChenCore.mainScale N 1 -
    directRemError14 N ≤ coeff * iterSieveCount14 ctx q ids ∅ 1
  simp only [Nat.totient_one, Nat.cast_one, div_one, Real.log_one, zero_div, sub_zero] at hstep
  dsimp only [boxes] at hint_err hδkB
  have hrem_nn := directRemError14_nonneg N
  by_cases hw_pos : 0 < w
  · have his : isLower = true := decide_eq_true hw_pos
    have hc_pos : 0 < coeff := div_pos (by exact_mod_cast hw_pos) (by positivity)
    have hc_le1 : coeff ≤ 1 := by rwa [abs_of_pos hc_pos] at hcoeff_abs_le1
    simp only [his, ↓reduceIte] at hstep hint_err ⊢
    have hinner : (directIterIntegral14 q true ids θ - 2 * δ / 3) * ChenCore.mainScale N 1 -
        (directRemError14 N + (δ / 3) * ChenCore.mainScale N 1) ≤
        iterSieveCount14 ctx q ids ∅ 1 := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hint_err).1] :
        directIterIntegral14 q true ids θ - 2 * δ / 3 ≤
          primeIterSum N 1 (directKernel14 q true) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ -
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ) hms_pos.le
      rw [mul_comm (ChenCore.mainScale N 1)] at hm; linarith
    have hmul := mul_le_mul_of_nonneg_left hinner hc_pos.le
    have hc_rem : coeff * directRemError14 N ≤ directRemError14 N := mul_le_of_le_one_left hrem_nn hc_le1
    have hc_δ : coeff * (δ * ChenCore.mainScale N 1) ≤ δ * ChenCore.mainScale N 1 :=
      mul_le_of_le_one_left (mul_nonneg hδ.le hms_pos.le) hc_le1
    linarith
  · have hw_neg : w < 0 := lt_of_le_of_ne (not_lt.mp hw_pos) hw_ne0
    have his : isLower = false := decide_eq_false hw_pos
    have hc_neg : coeff < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hw_neg) (by positivity)
    have hneg_le1 : -coeff ≤ 1 := by rwa [abs_of_neg hc_neg] at hcoeff_abs_le1
    simp only [his, Bool.false_eq_true, ↓reduceIte] at hstep hint_err ⊢
    have hinner : iterSieveCount14 ctx q ids ∅ 1 ≤
        (directIterIntegral14 q false ids θ + 2 * δ / 3) * ChenCore.mainScale N 1 +
          (directRemError14 N + (δ / 3) * ChenCore.mainScale N 1) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hint_err).2] :
        primeIterSum N 1 (directKernel14 q false) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ +
            δ_k * primeIterSum N 1 (fun _ => (1 : ℝ)) (ids.map fun i => (cutR i, cutR (i + 1))) ∅ θ ≤
          directIterIntegral14 q false ids θ + 2 * δ / 3) hms_pos.le
      rw [mul_comm (ChenCore.mainScale N 1)] at hm; linarith
    have hmul := mul_le_mul_of_nonpos_left hinner hc_neg.le
    have hc_rem : (-coeff) * directRemError14 N ≤ directRemError14 N := mul_le_of_le_one_left hrem_nn hneg_le1
    have hc_δ : (-coeff) * (δ * ChenCore.mainScale N 1) ≤ δ * ChenCore.mainScale N 1 :=
      mul_le_of_le_one_left (mul_nonneg hδ.le hms_pos.le) hneg_le1
    linarith

theorem ctx_direct_sieve_lower_bound (E₀ : ℝ) (hE₀ : 0 ≤ E₀) (η : ℝ) (hη : 0 < η) :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ (N : ℕ) (ctx : ModOneSieveCtx N E₀),
      N₁ ≤ N →
      (realDirectIntegral14 - η) * ChenCore.mainScale N 1 - 51 * directRemError14 N ≤
        ∑ m ∈ roughCandCtx ctx, weightW (occVec14 N m) := by
  set δ : ℝ := η / 51
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlist : ∀ l : List Row, (∀ row ∈ l, validRow14 row = true) →
      ∃ N_l : ℕ, 4 ≤ N_l ∧ ∀ (N : ℕ) (ctx : ModOneSieveCtx N E₀),
        N_l ≤ N →
        ((l.map directRowIntegral14).sum - (l.length : ℝ) * δ) * ChenCore.mainScale N 1 -
          (l.length : ℝ) * directRemError14 N ≤
        (l.map (fun row => ((row.2.2 : ℝ) / (10000 * (occFact14 row.1 : ℝ))) *
          iterSieveCount14 ctx row.2.1 row.1 ∅ 1)).sum := by
    intro l; induction l with
    | nil => intro _; exact ⟨4, le_rfl, fun _ _ _ => by simp⟩
    | cons r rs ih =>
      intro hv
      obtain ⟨Nr, hNr4, hNr⟩ := row_sieve_lower_bound14 E₀ hE₀ r (hv r List.mem_cons_self) hδ
      obtain ⟨Nrs, hNrs4, hNrs⟩ := ih fun x hx => hv x (List.mem_cons_of_mem r hx)
      refine ⟨max Nr Nrs, le_trans hNrs4 (le_max_right _ _), fun N ctx hN => ?_⟩
      have h1 := hNr N ctx ((le_max_left _ _).trans hN)
      have h2 := hNrs N ctx ((le_max_right _ _).trans hN)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨N₁, hN₁4, hN₁⟩ := hlist weightTable (List.all_eq_true.mp weightTable_valid)
  refine ⟨N₁, hN₁4, fun N ctx hN => ?_⟩
  have hmain := hN₁ N ctx hN
  rw [weightTable_length, show ((51 : ℕ) : ℝ) * δ = η by dsimp [δ]; ring] at hmain
  rw [sum_weightW_roughCandCtx_eq_table_sum ctx]
  simpa [realDirectIntegral14] using hmain
/-! ### Section 3D. 14-Bin Switched Linear Sieve Upper Bound and Pure-BV Remainder Bound -/

section Switch14

open Finset Filter MeasureTheory intervalIntegral BuchstabSwitching SwitchBoxes

def binCellRange14 (M i : ℕ) : Finset ℕ :=
  Finset.Ico (cutAt i * M) (cutAt (i + 1) * M)

def rawBoxGrid14 (M : ℕ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | i :: rest =>
      (binCellRange14 M i).biUnion fun j =>
        (rawBoxGrid14 M rest).image (fun tl => j :: tl)

def switchBoxesBudget14 (M : ℕ) (v : List ℕ) (budget : ℕ) : Finset (List ℕ) :=
  (rawBoxGrid14 M v).filter (fun r => r.sum ≤ budget)

noncomputable def switchBoxes14 (N : ℕ) (v : List ℕ) : Finset (List ℕ) :=
  switchBoxesBudget14 (gridScale N) v (gridDiv N - 1)

def posSwitchOccs14 : List (List ℕ) :=
  allSwitchOccs14.filter (fun v => decide (0 < weightInt v))

noncomputable def switchWeight14 (N : ℕ) (v : List ℕ) (m : ℕ) : ℝ :=
  (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ)

noncomputable def totalSwitchWeight14 (N : ℕ) (m : ℕ) : ℝ :=
  (posSwitchOccs14.map (fun v => weightW v * switchWeight14 N v m)).sum

noncomputable def switchBoxTotalMass14 (N : ℕ) (v : List ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), switchWeight14 N v m

noncomputable def totalSwitchMass14 (N : ℕ) : ℝ :=
  (posSwitchOccs14.map (fun v => weightW v * switchBoxTotalMass14 N v)).sum

noncomputable def switchBoxCoprimeMass14 (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then switchWeight14 N v m else 0

noncomputable def totalSwitchCoprimeMass14 (N : ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then totalSwitchWeight14 N m else 0

noncomputable def switchBoxError14 (N : ℕ) (v : List ℕ) (q : ℕ) : ℝ :=
  (∑ r ∈ switchBoxes14 N v, boxConvError N r q) / (occFact14 v : ℝ)

noncomputable def switchBoxErrorSum14 (N : ℕ) (q : ℕ) : ℝ :=
  (posSwitchOccs14.map (fun v => weightW v * switchBoxError14 N v q)).sum

noncomputable def switchRemError14 (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, switchBoxErrorSum14 N k

private lemma posSwitchOccs14_mem_allSwitchOccs14 {v : List ℕ} (hv : v ∈ posSwitchOccs14) :
    v ∈ allSwitchOccs14 :=
  (List.mem_filter.mp hv).1

private lemma posSwitchOccs14_weightW_pos {v : List ℕ} (hv : v ∈ posSwitchOccs14) :
    0 < weightW v := by
  have hpos : 0 < weightInt v := of_decide_eq_true (List.mem_filter.mp hv).2
  unfold weightW
  have hR : (0 : ℝ) < (weightInt v : ℝ) := by exact_mod_cast hpos
  positivity

private lemma switchWeight14_nonneg (N : ℕ) (v : List ℕ) (m : ℕ) : 0 ≤ switchWeight14 N v m :=
  div_nonneg (Finset.sum_nonneg fun _ _ => boxWeight_nonneg N _ m) (by positivity)

private lemma totalSwitchWeight14_nonneg (N : ℕ) (m : ℕ) : 0 ≤ totalSwitchWeight14 N m :=
  List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact mul_nonneg (posSwitchOccs14_weightW_pos hv).le (switchWeight14_nonneg N v m)

private lemma totalSwitchMass14_nonneg (N : ℕ) : 0 ≤ totalSwitchMass14 N :=
  List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact mul_nonneg (posSwitchOccs14_weightW_pos hv).le
      (Finset.sum_nonneg fun _ _ => switchWeight14_nonneg N v _)

private lemma switchBoxError14_nonneg (N : ℕ) (v : List ℕ) (q : ℕ) : 0 ≤ switchBoxError14 N v q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => boxConvError_nonneg N _ q) (by positivity)

lemma switchBoxErrorSum14_nonneg (N : ℕ) (q : ℕ) : 0 ≤ switchBoxErrorSum14 N q :=
  List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact mul_nonneg (posSwitchOccs14_weightW_pos hv).le (switchBoxError14_nonneg N v q)

theorem switchRemError14_nonneg (N : ℕ) : 0 ≤ switchRemError14 N :=
  Finset.sum_nonneg fun _ _ => switchBoxErrorSum14_nonneg N _

private lemma realSwitchIntegral14_eq_sum_pos :
    realSwitchIntegral14 =
      (4 / θ) * (posSwitchOccs14.map (fun v => weightW v * switchOccJ14 v)).sum := by
  unfold realSwitchIntegral14 posSwitchOccs14
  refine congrArg ((4 / θ) * ·) ?_
  have haux : ∀ l : List (List ℕ),
      (l.map (fun v => max (weightW v) 0 * switchOccJ14 v)).sum =
      ((l.filter (fun v => decide (0 < weightInt v))).map (fun v => weightW v * switchOccJ14 v)).sum := by
    intro l; induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hw : 0 < weightInt v
      · have hW : 0 < weightW v := by
          unfold weightW
          have : (0 : ℝ) < (weightInt v : ℝ) := by exact_mod_cast hw
          positivity
        simp only [decide_eq_true hw, ↓reduceIte, List.map_cons, List.sum_cons, max_eq_left hW.le, ih]
      · have hW : weightW v ≤ 0 := by
          unfold weightW
          exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp hw) (by norm_num)
        simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, max_eq_right hW, zero_mul, zero_add, ih]
  exact haux allSwitchOccs14

private lemma rawBoxGrid14_mem_cons {M i : ℕ} {rest r : List ℕ} :
    r ∈ rawBoxGrid14 M (i :: rest) ↔
      ∃ j tl, r = j :: tl ∧ j ∈ binCellRange14 M i ∧ tl ∈ rawBoxGrid14 M rest := by
  simp only [rawBoxGrid14, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨by rintro ⟨j, hj, tl, htl, rfl⟩; exact ⟨j, tl, rfl, hj, htl⟩,
    by rintro ⟨j, tl, rfl, hj, htl⟩; exact ⟨j, hj, tl, htl, rfl⟩⟩

private lemma rawBoxGrid14_length {M : ℕ} {v r : List ℕ} (hr : r ∈ rawBoxGrid14 M v) :
    r.length = v.length := by
  induction v generalizing r with
  | nil => have h := Finset.mem_singleton.mp hr; subst h; rfl
  | cons i rest ih =>
    rcases rawBoxGrid14_mem_cons.mp hr with ⟨j, tl, rfl, _, htl⟩
    simp [ih htl]

private lemma rawBoxGrid14_forall₂_binCellRange14 {M : ℕ} {v r : List ℕ} :
    r ∈ rawBoxGrid14 M v ↔ List.Forall₂ (fun j i => j ∈ binCellRange14 M i) r v := by
  induction v generalizing r with
  | nil => simp [rawBoxGrid14]
  | cons i rest ih =>
    rw [rawBoxGrid14_mem_cons]
    exact ⟨by rintro ⟨j, tl, rfl, hj, htl⟩; exact List.Forall₂.cons hj (ih.mp htl),
      fun h => by cases h with | cons hj htl => exact ⟨_, _, rfl, hj, ih.mpr htl⟩⟩

private lemma sum_switchBoxesBudget14_cons (M i : ℕ) (rest : List ℕ) (budget : ℕ) (F : List ℕ → ℝ) :
    ∑ r ∈ switchBoxesBudget14 M (i :: rest) budget, F r =
      ∑ j ∈ (binCellRange14 M i).filter (fun j => j ≤ budget),
        ∑ tl ∈ switchBoxesBudget14 M rest (budget - j), F (j :: tl) := by
  have hEq : switchBoxesBudget14 M (i :: rest) budget =
      ((binCellRange14 M i).filter (fun j => j ≤ budget)).biUnion fun j =>
        (switchBoxesBudget14 M rest (budget - j)).image (fun tl => j :: tl) := by
    ext r
    simp only [switchBoxesBudget14, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
      rawBoxGrid14_mem_cons]
    constructor
    · rintro ⟨⟨j, tl, rfl, hj, htl⟩, hsum⟩
      simp only [List.sum_cons] at hsum
      exact ⟨j, ⟨hj, by omega⟩, tl, ⟨htl, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjb⟩, tl, ⟨htl, htsum⟩, rfl⟩
      exact ⟨⟨j, tl, rfl, hj, htl⟩, by simp only [List.sum_cons]; omega⟩
  rw [hEq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_image]
    intro tl₁ _ tl₂ _ heq; exact (List.cons.inj heq).2
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hr₁ with ⟨tl₁, _, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨tl₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

private lemma card_rawBoxGrid14_le (M : ℕ) (v : List ℕ) :
    (rawBoxGrid14 M v).card ≤ (1000 * M) ^ v.length := by
  induction v with
  | nil => simp [rawBoxGrid14]
  | cons i rest ih =>
    have hbin : (binCellRange14 M i).card ≤ 1000 * M := by
      unfold binCellRange14; rw [Nat.card_Ico]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right M (cutAt_le_1000 (i + 1)))
    have hcard : (rawBoxGrid14 M (i :: rest)).card ≤
        (binCellRange14 M i).card * (rawBoxGrid14 M rest).card := by
      conv_lhs => rw [rawBoxGrid14]
      calc ((binCellRange14 M i).biUnion fun j => (rawBoxGrid14 M rest).image (fun tl => j :: tl)).card
          ≤ ∑ j ∈ binCellRange14 M i, ((rawBoxGrid14 M rest).image (fun tl => j :: tl)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ binCellRange14 M i, (rawBoxGrid14 M rest).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = (binCellRange14 M i).card * (rawBoxGrid14 M rest).card := by simp
    simp only [List.length_cons, pow_succ']
    exact hcard.trans (Nat.mul_le_mul hbin ih)

private lemma switchBoxes14_card_le_of_log_ge_one {N : ℕ} {v : List ℕ}
    (hv : v ∈ allSwitchOccs14) (hlog : 1 ≤ Real.log (N : ℝ)) :
    ((switchBoxes14 N v).card : ℝ) ≤ (2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
  have hmem := mem_allSwitchOccs14_props hv
  have hcard_nat : (switchBoxes14 N v).card ≤ (gridDiv N) ^ v.length := by
    unfold switchBoxes14 switchBoxesBudget14 gridDiv
    exact (Finset.card_filter_le _ _).trans (card_rawBoxGrid14_le (gridScale N) v)
  have hdiv_le : (gridDiv N : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    unfold gridDiv; push_cast; linarith [gridScale_le_two_mul_log_pow hlog]
  have hbase_ge1 : (1 : ℝ) ≤ 2000 * (Real.log (N : ℝ)) ^ (gridB + 1) := by
    have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) := one_le_pow₀ hlog; linarith
  calc ((switchBoxes14 N v).card : ℝ)
      ≤ (gridDiv N : ℝ) ^ v.length := by exact_mod_cast hcard_nat
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ v.length :=
        pow_le_pow_left₀ (by positivity) hdiv_le _
    _ ≤ (2000 * (Real.log (N : ℝ)) ^ (gridB + 1)) ^ 15 :=
        pow_le_pow_right₀ hbase_ge1 hmem.2.1
    _ = (2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
        rw [mul_pow, ← pow_mul, mul_comm (gridB + 1) 15]

private theorem switch_box14_count_polylog (v : List ℕ) (hv : v ∈ allSwitchOccs14) :
    ∃ C_v : ℝ, 0 < C_v ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ((switchBoxes14 N v).card : ℝ) ≤ C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1)) := by
  refine ⟨(2000 : ℝ) ^ 15, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1))] with N hN
  have hNe : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast hN)
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNe; rwa [Real.log_exp] at h
  exact switchBoxes14_card_le_of_log_ge_one hv hlog

private lemma cellLoR_ge_t0_14 {N j i : ℕ} (hN : 1 ≤ N)
    (hj : j ∈ binCellRange14 (gridScale N) i) :
    (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j := by
  have hlo := (Finset.mem_Ico.mp hj).1
  have hj63 : 63 * gridScale N ≤ j := (Nat.mul_le_mul_right _ (cutAt_ge_63 i)).trans hlo
  have hexp : ChenCore.t0 ≤ (j : ℝ) * gridStep N := by
    unfold ChenCore.t0 gridStep gridDiv
    have hjR : (63 : ℝ) * (gridScale N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj63
    push_cast
    rw [mul_one_div, le_div_iff₀ (by have := gridScale_pos N; positivity)]
    linarith
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp

private lemma box_coord_ge_t0_14 {N : ℕ} {v r : List ℕ}
    (_hv : v ∈ allSwitchOccs14) (hr : r ∈ switchBoxes14 N v) {j : ℕ} (hj : j ∈ r) :
    ChenCore.t0 ≤ (j : ℝ) * gridStep N := by
  have hfa : List.Forall₂ (fun x i => x ∈ binCellRange14 (gridScale N) i) r v :=
    rawBoxGrid14_forall₂_binCellRange14.mp (Finset.mem_filter.mp hr).1
  obtain ⟨i, _, hji⟩ := forall₂_exists_right hfa hj
  have hlo := (Finset.mem_Ico.mp hji).1
  have hj63 : 63 * gridScale N ≤ j := (Nat.mul_le_mul_right _ (cutAt_ge_63 i)).trans hlo
  unfold ChenCore.t0 gridStep gridDiv
  have hjR : (63 : ℝ) * (gridScale N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj63
  push_cast
  rw [mul_one_div, le_div_iff₀ (by have := gridScale_pos N; positivity)]
  linarith

private lemma box_prod_cellHiR_le_two_mul14 (N : ℕ) (hN : 1 ≤ N) {v r : List ℕ}
    (hv : v ∈ allSwitchOccs14) (hr : r ∈ switchBoxes14 N v) :
    (r.map (cellHiR N)).prod ≤ 2 * (N : ℝ) := by
  have hmem := mem_allSwitchOccs14_props hv
  have hrraw : r ∈ rawBoxGrid14 (gridScale N) v := (Finset.mem_filter.mp hr).1
  have hrsum : r.sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
  have hrlen : r.length = v.length := rawBoxGrid14_length hrraw
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hprod_eq : ∀ l : List ℕ,
      (l.map (cellHiR N)).prod = (N : ℝ) ^ (((l.sum + l.length : ℕ) : ℝ) * gridStep N) := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, cellHiR, ih, List.sum_cons, List.length_cons]
      rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
  rw [hprod_eq]
  have hsum_le : r.sum + r.length ≤ gridDiv N + 15 := by have := gridDiv_pos N; omega
  have hexp : (((r.sum + r.length : ℕ) : ℝ) * gridStep N) ≤ 1 + 15 * gridStep N := by
    have h1 : ((r.sum + r.length : ℕ) : ℝ) ≤ (gridDiv N : ℝ) + 15 := by exact_mod_cast hsum_le
    calc (((r.sum + r.length : ℕ) : ℝ) * gridStep N)
        ≤ ((gridDiv N : ℝ) + 15) * gridStep N := mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le
      _ = (gridDiv N : ℝ) * gridStep N + 15 * gridStep N := by ring
      _ = 1 + 15 * gridStep N := by rw [gridDiv_mul_step N]
  have hpow1 : (N : ℝ) ^ (((r.sum + r.length : ℕ) : ℝ) * gridStep N) ≤ (N : ℝ) ^ (1 + 15 * gridStep N) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have h15_le : 15 * gridStep N * Real.log (N : ℝ) ≤ Real.log 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hdiv_ge : (1000 : ℝ) * max 1 (Real.log (N : ℝ)) ≤ (gridDiv N : ℝ) := by
      unfold gridDiv; push_cast
      have h1 : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
      have h2 : Real.log (N : ℝ) ≤ (gridScale N : ℝ) := by
        by_cases hl : Real.log (N : ℝ) ≤ 1
        · linarith
        · push Not at hl
          have hpow_le : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (gridB + 1) :=
            le_self_pow₀ hl.le (by decide : gridB + 1 ≠ 0)
          exact hpow_le.trans (gridScale_ge_log_pow N)
      have hmax : max 1 (Real.log (N : ℝ)) ≤ (gridScale N : ℝ) := max_le h1 h2
      linarith
    have hratio : Real.log (N : ℝ) / (gridDiv N : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by have := gridDiv_pos N; positivity) (by norm_num)]
      have : Real.log (N : ℝ) ≤ max 1 (Real.log (N : ℝ)) := le_max_right _ _
      linarith
    unfold gridStep
    rw [show 15 * (1 / (gridDiv N : ℝ)) * Real.log (N : ℝ) = 15 * (Real.log (N : ℝ) / (gridDiv N : ℝ)) by ring]
    linarith
  have hfactor : (N : ℝ) ^ (15 * gridStep N) ≤ 2 := by
    rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log (N : ℝ))]
    exact (Real.exp_le_exp.mpr h15_le).trans_eq (Real.exp_log (by norm_num))
  calc (N : ℝ) ^ (((r.sum + r.length : ℕ) : ℝ) * gridStep N)
      ≤ (N : ℝ) ^ (1 + 15 * gridStep N) := hpow1
    _ = (N : ℝ) * (N : ℝ) ^ (15 * gridStep N) := by rw [Real.rpow_add hNpos, Real.rpow_one]
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hfactor hNpos.le
    _ = 2 * (N : ℝ) := by ring

private lemma box_prod_cellM2_le_two_mul14 (N : ℕ) {v r : List ℕ}
    (hv : v ∈ allSwitchOccs14) (hr : r ∈ switchBoxes14 N v) :
    (r.map (cellM2 N)).prod ≤ 2 * N := by
  by_cases hN0 : N = 0
  · subst hN0
    have hmem := mem_allSwitchOccs14_props hv
    have hrlen : r.length = v.length := rawBoxGrid14_length (Finset.mem_filter.mp hr).1
    cases r with
    | nil => simp at hrlen; omega
    | cons j tl =>
      have hpos : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) * gridStep 0) := mul_pos (by positivity) (gridStep_pos 0)
      have hhi0 : cellHiR 0 j = 0 := by unfold cellHiR; simpa using Real.zero_rpow hpos.ne'
      have hm2 : cellM2 0 j = 0 := by simp [cellM2, hhi0]
      simp [hm2]
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hleR : ((r.map (cellM2 N)).prod : ℝ) ≤ (r.map (cellHiR N)).prod := by
      rw [Nat.cast_list_prod, List.map_map]
      clear hr hv hN0 hN1
      induction r with
      | nil => simp
      | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons, Function.comp_apply]
        exact mul_le_mul (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) ih
          (List.prod_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.cast_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    exact_mod_cast hleR.trans (box_prod_cellHiR_le_two_mul14 N hN1 hv hr)

private lemma switchBoxTotalMass14_eq_prod_sum (N : ℕ) {v : List ℕ} (hv : v ∈ allSwitchOccs14) :
    switchBoxTotalMass14 N v =
      (∑ r ∈ switchBoxes14 N v,
        (r.map (fun j => (((cellInterval N j).filter Nat.Prime).card : ℝ))).prod) /
        (occFact14 v : ℝ) := by
  unfold switchBoxTotalMass14 switchWeight14
  rw [← Finset.sum_div, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
      (r.map (cellInterval N)) (r.map (cellM2 N)) := by
    clear hr hv
    induction r with
    | nil => exact List.Forall₂.nil
    | cons j tl ih => exact List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
  have hsub : Finset.Icc 1 (r.map (cellM2 N)).prod ⊆ Finset.Icc 1 (2 * N) :=
    Finset.Icc_subset_Icc_right (box_prod_cellM2_le_two_mul14 N hv hr)
  have hsum_eq : ∑ m ∈ Finset.Icc 1 (2 * N), boxWeight N r m =
      ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
        (countPrimeTuples (r.map (cellInterval N)) m : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun m hm hnot => ?_
    have hgt : (r.map (cellM2 N)).prod < m := by
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      exact hnot (Finset.mem_Icc.mp hm).1
    rw [countPrimeTuples_eq_zero_of_gt hU hgt]; simp
  rw [hsum_eq, sum_countPrimeTuples_eq_prod_card _ _ hU, List.map_map]; rfl

/-! #### Covering Inequality for `roughMainSwitchCtx` -/

private def primeTupleSet14 : List (Finset ℕ) → ℕ → Finset (List ℕ)
  | [], m => if m = 1 then {[]} else ∅
  | I :: rest, m =>
      (I.filter (fun p => p.Prime ∧ p ∣ m)).biUnion fun p =>
        (primeTupleSet14 rest (m / p)).image (fun tl => p :: tl)

private lemma card_primeTupleSet14 (L : List (Finset ℕ)) (m : ℕ) :
    (primeTupleSet14 L m).card = countPrimeTuples L m := by
  induction L generalizing m with
  | nil => simp only [primeTupleSet14, countPrimeTuples]; split_ifs <;> simp
  | cons I rest ih =>
    simp only [primeTupleSet14, countPrimeTuples]
    rw [Finset.card_biUnion]
    · have hfilt : I.filter (fun p => p.Prime ∧ p ∣ m) = (I.filter Nat.Prime).filter (fun p => p ∣ m) := by
        ext p; simp only [Finset.mem_filter]; tauto
      rw [hfilt, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma mem_primeTupleSet14_of_forall₂ {L : List (Finset ℕ)} {ps : List ℕ}
    (h : List.Forall₂ (fun p I => p ∈ I ∧ p.Prime) ps L) :
    ps ∈ primeTupleSet14 L ps.prod := by
  induction h with
  | nil => simp [primeTupleSet14]
  | @cons p I tl rest hpI _ ih =>
    simp only [primeTupleSet14, List.prod_cons, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨p, Finset.mem_filter.mpr ⟨hpI.1, hpI.2, dvd_mul_right p tl.prod⟩, tl, ?_, rfl⟩
    simpa [Nat.mul_div_cancel_left tl.prod hpI.2.pos] using ih

private noncomputable def validOrderings14 (N : ℕ) : List ℕ → Finset ℕ → Finset (List ℕ)
  | [], S => if S = ∅ then {[]} else ∅
  | i :: rest, S =>
      (S.filter (fun p => binOf14 N p = i)).biUnion fun p =>
        (validOrderings14 N rest (S.erase p)).image (fun tl => p :: tl)

private lemma occFact14_cons_clean {i : ℕ} (hi : i < 14) (rest : List ℕ) :
    occFact14 (i :: rest) = (rest.count i + 1) * occFact14 rest := by
  unfold occFact14
  rw [foldl_mul_range14, foldl_mul_range14]
  have hmem : i ∈ Finset.range 14 := Finset.mem_range.mpr hi
  rw [← Finset.mul_prod_erase (Finset.range 14) (fun j => Nat.factorial ((i :: rest).count j)) hmem,
      ← Finset.mul_prod_erase (Finset.range 14) (fun j => Nat.factorial (rest.count j)) hmem]
  have heq_other : ∏ j ∈ (Finset.range 14).erase i, Nat.factorial ((i :: rest).count j) =
      ∏ j ∈ (Finset.range 14).erase i, Nat.factorial (rest.count j) :=
    Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ i := Finset.ne_of_mem_erase hj; simp [Ne.symm hne]
  rw [heq_other, List.count_cons_self, Nat.factorial_succ, mul_assoc]

private lemma card_validOrderings14 (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ),
      (∀ x ∈ v, x < 14) → S.card = v.length →
      (∀ j, (S.filter (fun p => binOf14 N p = j)).card = v.count j) →
      (validOrderings14 N v S).card = occFact14 v := by
  intro v; induction v with
  | nil =>
    intro S _ hcard _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst hS0
    simp [validOrderings14, occFact14]
  | cons i rest ih =>
    intro S hv hcard hcnt
    have hi : i < 14 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    simp only [validOrderings14]
    rw [Finset.card_biUnion]
    · have hinner : ∀ p ∈ S.filter (fun p => binOf14 N p = i),
          ((validOrderings14 N rest (S.erase p)).image (fun tl => p :: tl)).card = occFact14 rest := by
        intro p hp
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have hpbin : binOf14 N p = i := (Finset.mem_filter.mp hp).2
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        refine ih (S.erase p) hrest (by rw [Finset.card_erase_of_mem hpS, hcard]; simp) fun j => ?_
        by_cases hji : j = i
        · subst hji
          have hf : (S.erase p).filter (fun q => binOf14 N q = j) =
              (S.filter (fun q => binOf14 N q = j)).erase p := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hf, Finset.card_erase_of_mem hp, hcnt j, List.count_cons_self]; omega
        · have hf : (S.erase p).filter (fun q => binOf14 N q = j) =
              S.filter (fun q => binOf14 N q = j) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hqS⟩, hqb⟩ => ⟨hqS, hqb⟩,
              fun ⟨hqS, hqb⟩ => ⟨⟨fun hqp => hji (by subst hqp; exact hqb.symm.trans hpbin), hqS⟩, hqb⟩⟩
          rw [hf, hcnt j, List.count_cons, beq_false_of_ne (Ne.symm hji)]; simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcnt i,
        List.count_cons_self, occFact14_cons_clean hi rest]
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨_, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

private lemma validOrderings14_spec (N : ℕ) :
    ∀ (v : List ℕ) (S : Finset ℕ) (ps : List ℕ),
      ps ∈ validOrderings14 N v S →
      ps.prod = ∏ q ∈ S, q ∧ List.Forall₂ (fun p i => p ∈ S ∧ binOf14 N p = i) ps v := by
  intro v; induction v with
  | nil =>
    intro S ps hps; simp only [validOrderings14] at hps
    split_ifs at hps with hS
    · subst hS; have hps0 := Finset.mem_singleton.mp hps; subst hps0; simp
    · simp at hps
  | cons i rest ih =>
    intro S ps hps
    simp only [validOrderings14, Finset.mem_biUnion, Finset.mem_image] at hps
    rcases hps with ⟨p, hp, tl, htl, rfl⟩
    have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
    have hpbin : binOf14 N p = i := (Finset.mem_filter.mp hp).2
    obtain ⟨hprod, hfa⟩ := ih (S.erase p) tl htl
    refine ⟨?_, List.Forall₂.cons ⟨hpS, hpbin⟩ (hfa.imp fun q j hqj =>
      ⟨Finset.mem_of_mem_erase hqj.1, hqj.2⟩)⟩
    rw [List.prod_cons, hprod, Finset.mul_prod_erase S (fun q => q) hpS]

private noncomputable def cellOf14 (N p : ℕ) : ℕ :=
  Nat.floor ((Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ))

private lemma cellOf14_spec {N p i : ℕ} (hN : 2 ≤ N)
    (hlo : (N : ℝ) ^ cutR i ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ) ^ cutR (i + 1)) :
    cellOf14 N p ∈ binCellRange14 (gridScale N) i ∧
      cellLoR N (cellOf14 N p) ≤ (p : ℝ) ∧
      (p : ℝ) < cellHiR N (cellOf14 N p) ∧
      p ∈ cellInterval N (cellOf14 N p) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hlo
  have hdiv_pos : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
  have hx_lo : cutR i ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hlo
    rwa [Real.log_rpow hNpos] at h
  have hx_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < cutR (i + 1) := by
    rw [div_lt_iff₀ hlogN]
    have h := Real.log_lt_log hp_pos hhi
    rwa [Real.log_rpow hNpos] at h
  have hcut_mul : ∀ k : ℕ, cutR k * (gridDiv N : ℝ) = ((cutAt k * gridScale N : ℕ) : ℝ) := fun k => by
    rw [cutR_eq_div]; unfold gridDiv; push_cast; ring
  have hscale_lo : ((cutAt i * gridScale N : ℕ) : ℝ) ≤
      (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) := by
    rw [← hcut_mul i]; exact mul_le_mul_of_nonneg_right hx_lo hdiv_pos.le
  have hscale_hi : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) <
      ((cutAt (i + 1) * gridScale N : ℕ) : ℝ) := by
    rw [← hcut_mul (i + 1)]; exact mul_lt_mul_of_pos_right hx_hi hdiv_pos
  have hmem_bin : cellOf14 N p ∈ binCellRange14 (gridScale N) i :=
    Finset.mem_Ico.mpr ⟨Nat.le_floor hscale_lo,
      (Nat.floor_lt (le_trans (Nat.cast_nonneg _) hscale_lo)).mpr hscale_hi⟩
  have hfl_le : (cellOf14 N p : ℝ) ≤ (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) :=
    Nat.floor_le (le_trans (Nat.cast_nonneg _) hscale_lo)
  have hlt_fl : (Real.log (p : ℝ) / Real.log (N : ℝ)) * (gridDiv N : ℝ) < ((cellOf14 N p + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have he_lo : (cellOf14 N p : ℝ) * gridStep N ≤ Real.log (p : ℝ) / Real.log (N : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hfl_le (gridStep_pos N).le
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have he_hi : Real.log (p : ℝ) / Real.log (N : ℝ) < ((cellOf14 N p + 1 : ℕ) : ℝ) * gridStep N := by
    have h := mul_lt_mul_of_pos_right hlt_fl (gridStep_pos N)
    rwa [mul_assoc, gridDiv_mul_step N, mul_one] at h
  have hN_logp : (N : ℝ) ^ (Real.log (p : ℝ) / Real.log (N : ℝ)) = (p : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos, mul_div_cancel₀ _ hlogN.ne', Real.exp_log hp_pos]
  have hp_lo : cellLoR N (cellOf14 N p) ≤ (p : ℝ) := by
    unfold cellLoR; rw [← hN_logp]; exact Real.rpow_le_rpow_of_exponent_le hN1.le he_lo
  have hp_hi : (p : ℝ) < cellHiR N (cellOf14 N p) := by
    unfold cellHiR; rw [← hN_logp]; exact Real.rpow_lt_rpow_of_exponent_lt hN1 he_hi
  have hmem_I : p ∈ cellInterval N (cellOf14 N p) := by
    unfold cellInterval cellM1 cellM2
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hp_hi.le⟩
    have hceil_pos : 1 ≤ Nat.ceil (cellLoR N (cellOf14 N p)) :=
      Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have hle0 : cellLoR N (cellOf14 N p) ≤ 0 := Nat.ceil_eq_zero.mp h0
        unfold cellLoR at hle0
        linarith [Real.rpow_pos_of_pos hNpos ((cellOf14 N p : ℝ) * gridStep N)]
    have hceil_le : Nat.ceil (cellLoR N (cellOf14 N p)) ≤ p := Nat.ceil_le.mpr hp_lo
    omega
  exact ⟨hmem_bin, hp_lo, hp_hi, hmem_I⟩

private theorem one_le_switchWeight14_of_mainSwitch {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    {m : ℕ} (hm : m ∈ roughMainSwitchCtx ctx) :
    1 ≤ switchWeight14 N (occVec14 N m) m := by
  rcases Finset.mem_filter.mp hm with ⟨hm_main, hv⟩
  rcases Finset.mem_filter.mp hm_main with ⟨hmR, hsq, _⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmC, hrough⟩
  have hN4 := ctx.hN4
  have hbd := ctx.hcand_bounds m hmC
  set v := occVec14 N m
  have hmem := mem_allSwitchOccs14_props hv
  have hm0 : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hcnt : ∀ j, (m.primeFactors.filter (fun p => binOf14 N p = j)).card = v.count j :=
    fun j => (count_occVec14_eq_card_filter N m j).symm
  have hcard_ord : (validOrderings14 N v m.primeFactors).card = occFact14 v :=
    card_validOrderings14 N v m.primeFactors hmem.2.2 (occVec14_length N m).symm hcnt
  let target := (switchBoxes14 N v).sigma fun r => primeTupleSet14 (r.map (cellInterval N)) m
  have hcard_le : (validOrderings14 N v m.primeFactors).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn (fun ps => ⟨ps.map (cellOf14 N), ps⟩) ?_ ?_
    · intro ps hps
      obtain ⟨hprod_ps, hfa⟩ := validOrderings14_spec N v m.primeFactors ps hps
      have hprod_m : ps.prod = m := hprod_ps.trans (prod_primeFactors_eq_self14 hm0 hsq)
      have hfa_cell : List.Forall₂ (fun p i =>
          cellOf14 N p ∈ binCellRange14 (gridScale N) i ∧
          cellLoR N (cellOf14 N p) ≤ (p : ℝ) ∧
          p ∈ cellInterval N (cellOf14 N p) ∧ p.Prime) ps v := by
        refine hfa.imp fun p i hpi => ?_
        have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpi.1
        have hple : p ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpi.1)
        have hplt : (p : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_le_of_lt hple hbd.2.1
        have hbin := binOf14_spec_of_bounds (by omega) (hrough p hpi.1) hplt
        rw [hpi.2] at hbin
        have hc := cellOf14_spec (by omega) hbin.2.1 hbin.2.2
        exact ⟨hc.1, hc.2.1, hc.2.2.2, hpP⟩
      have hraw : ps.map (cellOf14 N) ∈ rawBoxGrid14 (gridScale N) v := by
        rw [rawBoxGrid14_forall₂_binCellRange14, List.forall₂_map_left_iff]
        exact hfa_cell.imp fun _ _ h => h.1
      have hsum_budget : (ps.map (cellOf14 N)).sum ≤ gridDiv N - 1 := by
        have hlo_prod : (N : ℝ) ^ (((ps.map (cellOf14 N)).sum : ℝ) * gridStep N) ≤ (ps.prod : ℝ) := by
          have h1 : ∀ l : List ℕ,
              (∀ p ∈ l, cellLoR N (cellOf14 N p) ≤ (p : ℝ)) →
              (N : ℝ) ^ (((l.map (cellOf14 N)).sum : ℝ) * gridStep N) ≤ (l.prod : ℝ) := by
            intro l hl; induction l with
            | nil => simp
            | cons p tl ihl =>
              simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, Nat.cast_mul, add_mul]
              rw [Real.rpow_add hNpos]
              exact mul_le_mul (hl p List.mem_cons_self)
                (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
                (Real.rpow_nonneg hNpos.le _) (by positivity)
          refine h1 ps fun p hp => ?_
          obtain ⟨i, _, hpi⟩ := forall₂_exists_right hfa_cell hp
          exact hpi.2.1
        rw [hprod_m] at hlo_prod
        have hmN : (m : ℝ) < (N : ℝ) := by exact_mod_cast hbd.2.1
        have hexp_lt : ((ps.map (cellOf14 N)).sum : ℝ) * gridStep N < 1 := by
          by_contra hge; push Not at hge
          have : (N : ℝ) ≤ (N : ℝ) ^ (((ps.map (cellOf14 N)).sum : ℝ) * gridStep N) := by
            conv_lhs => rw [← Real.rpow_one (N : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hN1.le hge
          linarith
        have hlt_div : ((ps.map (cellOf14 N)).sum : ℝ) < (gridDiv N : ℝ) := by
          unfold gridStep at hexp_lt
          have hdp : (0 : ℝ) < (gridDiv N : ℝ) := by have := gridDiv_pos N; positivity
          rwa [mul_one_div, div_lt_one hdp] at hexp_lt
        have hlt_nat : (ps.map (cellOf14 N)).sum < gridDiv N := by exact_mod_cast hlt_div
        omega
      have hmem_box : ps.map (cellOf14 N) ∈ switchBoxes14 N v :=
        Finset.mem_filter.mpr ⟨hraw, hsum_budget⟩
      have hmem_tup : ps ∈ primeTupleSet14 ((ps.map (cellOf14 N)).map (cellInterval N)) m := by
        rw [← hprod_m]
        refine mem_primeTupleSet14_of_forall₂ ?_
        rw [List.map_map, List.forall₂_map_right_iff]
        have hself : ∀ l : List ℕ,
            (∀ p ∈ l, p ∈ cellInterval N (cellOf14 N p) ∧ p.Prime) →
            List.Forall₂ (fun p q => p ∈ cellInterval N (cellOf14 N q) ∧ p.Prime) l l := by
          intro l hl; induction l with
          | nil => exact List.Forall₂.nil
          | cons p tl ihl =>
            exact List.Forall₂.cons (hl p List.mem_cons_self)
              (ihl fun q hq => hl q (List.mem_cons_of_mem p hq))
        refine hself ps fun p hp => ?_
        obtain ⟨i, _, hpi⟩ := forall₂_exists_right hfa_cell hp
        exact hpi.2.2
      exact Finset.mem_sigma.mpr ⟨hmem_box, hmem_tup⟩
    · intro ps₁ _ ps₂ _ heq; exact congrArg Sigma.snd heq
  have htarget_card : target.card = ∑ r ∈ switchBoxes14 N v, countPrimeTuples (r.map (cellInterval N)) m := by
    dsimp [target]; rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun r _ => card_primeTupleSet14 _ m
  have hnat : occFact14 v ≤ ∑ r ∈ switchBoxes14 N v, countPrimeTuples (r.map (cellInterval N)) m := by
    linarith [hcard_ord, hcard_le, htarget_card]
  have hfact_pos : (0 : ℝ) < (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  unfold switchWeight14 boxWeight
  rw [one_le_div hfact_pos]; exact_mod_cast hnat

private theorem max_weightW_le_totalSwitchWeight14 {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    {m : ℕ} (hm : m ∈ roughMainSwitchCtx ctx) :
    max (weightW (occVec14 N m)) 0 ≤ totalSwitchWeight14 N m := by
  have hv : occVec14 N m ∈ allSwitchOccs14 := (Finset.mem_filter.mp hm).2
  set v := occVec14 N m
  by_cases hpos : 0 < weightInt v
  · have hWpos : 0 < weightW v := by
      unfold weightW
      have : (0 : ℝ) < (weightInt v : ℝ) := by exact_mod_cast hpos
      positivity
    rw [max_eq_left hWpos.le]
    have hv_pos : v ∈ posSwitchOccs14 := List.mem_filter.mpr ⟨hv, decide_eq_true hpos⟩
    have h1 : weightW v ≤ weightW v * switchWeight14 N v m := by
      have hsw := one_le_switchWeight14_of_mainSwitch ctx hm; nlinarith
    have hmem_map : weightW v * switchWeight14 N v m ∈
        posSwitchOccs14.map (fun u => weightW u * switchWeight14 N u m) :=
      List.mem_map.mpr ⟨v, hv_pos, rfl⟩
    have hnn : ∀ x ∈ posSwitchOccs14.map (fun u => weightW u * switchWeight14 N u m), 0 ≤ x := by
      intro x hx; rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact mul_nonneg (posSwitchOccs14_weightW_pos hu).le (switchWeight14_nonneg N u m)
    exact h1.trans (List.single_le_sum hnn _ hmem_map)
  · have hWle : weightW v ≤ 0 := by
      unfold weightW
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.mp hpos) (by norm_num)
    rw [max_eq_right hWle]; exact totalSwitchWeight14_nonneg N m

/-! #### AP Error Decomposition, Coprime Replacement, and Rectangular Convolution BV -/

private theorem abs_switchWeight14_ap_sub_coprime_le {N : ℕ} {v : List ℕ}
    (hv : v ∈ allSwitchOccs14) {q c : ℕ} (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0)
      - switchBoxCoprimeMass14 N v q / (q.totient : ℝ)| ≤
      switchBoxError14 N v q := by
  have hmem := mem_allSwitchOccs14_props hv
  have hfact_pos : (0 : ℝ) < (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  have hrew :
      (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0) -
        switchBoxCoprimeMass14 N v q / (q.totient : ℝ) =
      (∑ r ∈ switchBoxes14 N v,
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then boxWeight N r m else 0) -
          (1 / (q.totient : ℝ)) *
            (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N r m else 0))) /
        (occFact14 v : ℝ) := by
    unfold switchBoxCoprimeMass14 switchWeight14
    have h1 : (∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m q = c then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0) =
        (∑ r ∈ switchBoxes14 N v, ∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then boxWeight N r m else 0) / (occFact14 v : ℝ) := by
      have ha : (∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0) =
          ∑ m ∈ Finset.Icc 1 (2 * N),
            (if Nat.mod m q = c then ∑ r ∈ switchBoxes14 N v, boxWeight N r m else 0) / (occFact14 v : ℝ) :=
        Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
      rw [ha, ← Finset.sum_div]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    have h2 : (∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.Coprime m q then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0) /
        (q.totient : ℝ) =
        (∑ r ∈ switchBoxes14 N v, (1 / (q.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N r m else 0) /
        (occFact14 v : ℝ) := by
      have h2a : (∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.Coprime m q then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0) =
          (∑ r ∈ switchBoxes14 N v, ∑ m ∈ Finset.Icc 1 (2 * N),
            if Nat.Coprime m q then boxWeight N r m else 0) / (occFact14 v : ℝ) := by
        have ha : (∑ m ∈ Finset.Icc 1 (2 * N),
            if Nat.Coprime m q then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0) =
            ∑ m ∈ Finset.Icc 1 (2 * N),
              (if Nat.Coprime m q then ∑ r ∈ switchBoxes14 N v, boxWeight N r m else 0) / (occFact14 v : ℝ) :=
          Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
        rw [ha, ← Finset.sum_div]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
      rw [h2a, div_right_comm, ← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [h1, h2, ← sub_div, Finset.sum_sub_distrib]
  rw [hrew, abs_div, abs_of_pos hfact_pos]
  unfold switchBoxError14
  refine div_le_div_of_nonneg_right ?_ hfact_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hrlen : r.length = v.length := rawBoxGrid14_length (Finset.mem_filter.mp hr).1
  cases r with
  | nil => simp at hrlen; omega
  | cons j₀ tail =>
    have hU_tail : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        (tail.map (cellInterval N)) (tail.map (cellM2 N)) := by
      clear hr hrlen hv hmem
      induction tail with
      | nil => exact List.Forall₂.nil
      | cons j tl ih => exact List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
    have hU_full : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        ((j₀ :: tail).map (cellInterval N)) ((j₀ :: tail).map (cellM2 N)) :=
      List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) hU_tail
    let M := cellM2 N j₀
    let K := (tail.map (cellM2 N)).prod
    have hMK : M * K ≤ 2 * N := by
      simpa [M, K, List.map_cons, List.prod_cons] using box_prod_cellM2_le_two_mul14 N hv hr
    have hsum_restrict : ∀ f : ℕ → ℝ,
        ∑ m ∈ Finset.Icc 1 (2 * N), f m * boxWeight N (j₀ :: tail) m =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          f (p * n) * (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) := fun f => by
      have h1 : ∑ m ∈ Finset.Icc 1 (2 * N), f m * boxWeight N (j₀ :: tail) m =
          ∑ m ∈ Finset.Icc 1 (M * K), f m * (countPrimeTuples ((j₀ :: tail).map (cellInterval N)) m : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMK) fun m hm hnot => ?_
        have hgt : ((j₀ :: tail).map (cellM2 N)).prod < m := by
          simp only [Finset.mem_Icc, not_and, not_le] at hnot
          simpa [M, K, List.map_cons, List.prod_cons] using hnot (Finset.mem_Icc.mp hm).1
        rw [countPrimeTuples_eq_zero_of_gt hU_full hgt]; simp
      rw [h1]
      exact sum_countPrimeTuples_mul (cellInterval N j₀) (tail.map (cellInterval N))
        (fun p hp => (Finset.mem_Ioc.mp hp).2)
        (fun n hn => countPrimeTuples_eq_zero_of_gt hU_tail hn) f
    have hL : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then boxWeight N (j₀ :: tail) m else 0) =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.mod (p * n) q = c then (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) else 0 := by
      simpa only [ite_mul, one_mul, zero_mul] using hsum_restrict (fun m => if Nat.mod m q = c then 1 else 0)
    have hR : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then boxWeight N (j₀ :: tail) m else 0) =
        ∑ p ∈ (cellInterval N j₀).filter Nat.Prime, ∑ n ∈ Finset.Icc 1 K,
          if Nat.Coprime (p * n) q then (countPrimeTuples (tail.map (cellInterval N)) n : ℝ) else 0 := by
      simpa only [ite_mul, one_mul, zero_mul] using hsum_restrict (fun m => if Nat.Coprime m q then 1 else 0)
    rw [hL, hR]
    unfold boxConvError
    exact ConvBV.abs_conv_sub_main_le_convAPError (cellInterval N j₀) K
      (fun n => (countPrimeTuples (tail.map (cellInterval N)) n : ℝ)) hc hcop

private theorem abs_totalSwitchWeight14_ap_sub_coprime_le {N q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
      - totalSwitchCoprimeMass14 N q / (q.totient : ℝ)| ≤
      switchBoxErrorSum14 N q := by
  have hrew :
      (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0) -
        totalSwitchCoprimeMass14 N q / (q.totient : ℝ) =
      (posSwitchOccs14.map (fun v => weightW v *
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0) -
          switchBoxCoprimeMass14 N v q / (q.totient : ℝ)))).sum := by
    unfold totalSwitchCoprimeMass14 totalSwitchWeight14
    have hswap : ∀ (L : List (List ℕ)) (P : ℕ → Prop) [DecidablePred P],
        (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
          (L.map (fun v => weightW v * switchWeight14 N v m)).sum else 0) =
        (L.map (fun v => weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if P m then switchWeight14 N v m else 0)).sum := by
      intro L P _; induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hsplit : (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
            weightW v * switchWeight14 N v m +
              (vs.map (fun u => weightW u * switchWeight14 N u m)).sum else 0) =
            (∑ m ∈ Finset.Icc 1 (2 * N), if P m then weightW v * switchWeight14 N v m else 0) +
            (∑ m ∈ Finset.Icc 1 (2 * N), if P m then
              (vs.map (fun u => weightW u * switchWeight14 N u m)).sum else 0) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
        rw [hsplit, ih]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hswap posSwitchOccs14 (fun m => Nat.mod m q = c), hswap posSwitchOccs14 (fun m => Nat.Coprime m q)]
    have hsub_list : ∀ L : List (List ℕ),
        (L.map (fun v => weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0)).sum -
        (L.map (fun v => weightW v *
          ∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then switchWeight14 N v m else 0)).sum /
          (q.totient : ℝ) =
        (L.map (fun v => weightW v *
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0) -
            switchBoxCoprimeMass14 N v q / (q.totient : ℝ)))).sum := by
      intro L; induction L with
      | nil => simp
      | cons v vs ih => simp only [List.map_cons, List.sum_cons]; rw [add_div, ← ih]; unfold switchBoxCoprimeMass14; ring
    exact hsub_list posSwitchOccs14
  rw [hrew]; unfold switchBoxErrorSum14
  have hlist_abs : ∀ (l : List (List ℕ)), (∀ v ∈ l, v ∈ posSwitchOccs14) →
      |(l.map (fun v => weightW v *
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0) -
          switchBoxCoprimeMass14 N v q / (q.totient : ℝ)))).sum| ≤
      (l.map (fun v => weightW v * switchBoxError14 N v q)).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hv := hl v List.mem_cons_self
      have hW := posSwitchOccs14_weightW_pos hv
      have h1 := abs_switchWeight14_ap_sub_coprime_le (N := N) (posSwitchOccs14_mem_allSwitchOccs14 hv) hc hcop
      have h2 := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
      have htri := abs_add_le
        (weightW v * ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N v m else 0) -
          switchBoxCoprimeMass14 N v q / (q.totient : ℝ)))
        ((vs.map (fun u => weightW u *
          ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then switchWeight14 N u m else 0) -
            switchBoxCoprimeMass14 N u q / (q.totient : ℝ)))).sum)
      rw [abs_mul, abs_of_pos hW] at htri
      linarith [mul_le_mul_of_nonneg_left h1 hW.le]
  exact hlist_abs posSwitchOccs14 fun _ h => h

private lemma primeFactors_card_le_log_div14 {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ Real.log (q : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by
    calc (2 : ℝ) ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, (2 : ℝ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by norm_num)
            (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
      _ = ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ q.primeFactors.card) hpow
  rwa [Real.log_pow] at hlog

private lemma list_sum_eraseIdx14 {l : List ℕ} {a : ℕ} (ha : a < l.length) :
    (l.eraseIdx a).sum + l[a]'ha = l.sum := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    cases a with
    | zero => simp [add_comm]
    | succ a' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
      simp only [List.eraseIdx_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih ha; omega

private lemma map_eraseIdx_eq14 {α β : Type*} (f : α → β) (l : List α) (a : ℕ) :
    (l.map f).eraseIdx a = (l.eraseIdx a).map f := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => cases a <;> simp [List.eraseIdx_cons_succ, ih]

private theorem switch_coprime_mass_replace14 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ v ∈ allSwitchOccs14, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) →
        |switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q| / (q.totient : ℝ) ≤
          C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
  let C : ℝ := (2000 : ℝ) ^ 15 * (15 / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2))] with N hNe
  intro v hv q hq1 hqN
  have hmem := mem_allSwitchOccs14_props hv
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (1 : ℝ) ≤ Real.exp 2).trans hNeR
  have hN1_nat : 1 ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNeR; rwa [Real.log_exp] at h
  have hstep_le : gridStep N ≤ ChenCore.t0 / 30 := by
    unfold gridStep gridDiv ChenCore.t0
    have hM : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
    push_cast; rw [one_div_le (by positivity) (by norm_num)]; linarith
  have hdiff_eq : switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q =
      (∑ r ∈ switchBoxes14 N v,
        ∑ m ∈ Finset.Icc 1 (2 * N),
          if ¬ Nat.Coprime m q then boxWeight N r m else 0) / (occFact14 v : ℝ) := by
    unfold switchBoxTotalMass14 switchBoxCoprimeMass14 switchWeight14
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ m ∈ Finset.Icc 1 (2 * N),
        ((∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) -
          if Nat.Coprime m q then (∑ r ∈ switchBoxes14 N v, boxWeight N r m) / (occFact14 v : ℝ) else 0)) =
        ∑ m ∈ Finset.Icc 1 (2 * N),
          (if ¬ Nat.Coprime m q then ∑ r ∈ switchBoxes14 N v, boxWeight N r m else 0) /
            (occFact14 v : ℝ) := Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    rw [h1, ← Finset.sum_div]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
  have hsum_nn : 0 ≤ ∑ r ∈ switchBoxes14 N v, ∑ m ∈ Finset.Icc 1 (2 * N),
      if ¬ Nat.Coprime m q then boxWeight N r m else 0 :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => by
      by_cases h : Nat.Coprime m q <;> simp [h, boxWeight_nonneg N r m]
  rw [abs_of_nonneg (by rw [hdiff_eq]; exact div_nonneg hsum_nn (Nat.cast_nonneg _))]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hfact_ge1 : (1 : ℝ) ≤ (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  have hqpf : (q.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (primeFactors_card_le_log_div14 hq1).trans
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hqN) hlog2_pos.le)
  have hper_box : ∀ r ∈ switchBoxes14 N v,
      (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) ≤
      (15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ) := by
    intro r hr
    have hrraw : r ∈ rawBoxGrid14 (gridScale N) v := (Finset.mem_filter.mp hr).1
    have hrsum : r.sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
    have hrlen : r.length = v.length := rawBoxGrid14_length hrraw
    have hU : List.Forall₂ (fun I u => ∀ p ∈ I, p ≤ u)
        (r.map (cellInterval N)) (r.map (cellM2 N)) := by
      clear hr hrraw hrsum hrlen hv hmem
      induction r with
      | nil => exact List.Forall₂.nil
      | cons j tl ih => exact List.Forall₂.cons (fun p hp => (Finset.mem_Ioc.mp hp).2) ih
    have hUcard : List.Forall₂ (fun I u => (I.filter Nat.Prime).card ≤ u)
        (r.map (cellInterval N)) (r.map (cellM2 N)) := by
      clear hr hrraw hrsum hrlen hv hmem hU
      induction r with
      | nil => exact List.Forall₂.nil
      | cons j tl ih =>
        refine List.Forall₂.cons ?_ ih
        calc ((cellInterval N j).filter Nat.Prime).card ≤ (cellInterval N j).card := Finset.card_filter_le _ _
          _ = cellM2 N j - cellM1 N j := by unfold cellInterval; simp
          _ ≤ cellM2 N j := Nat.sub_le _ _
    have hrestrict :
        (∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) =
        ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
          if ¬ Nat.Coprime m q then (countPrimeTuples (r.map (cellInterval N)) m : ℝ) else 0 := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (box_prod_cellM2_le_two_mul14 N hv hr))
        fun m hm hnot => ?_
      have hgt : (r.map (cellM2 N)).prod < m := by
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        exact hnot (Finset.mem_Icc.mp hm).1
      rw [countPrimeTuples_eq_zero_of_gt hU hgt]; simp
    rw [hrestrict]
    have hnc := sum_countPrimeTuples_not_coprime_le _ _ hU hUcard hq1
    have hslot_bound : ∀ a ∈ Finset.range (r.map (cellM2 N)).length,
        (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
      intro a ha
      have ha' : a < r.length := by simpa using Finset.mem_range.mp ha
      rw [map_eraseIdx_eq14]
      have hj_t0 : ChenCore.t0 ≤ ((r[a]'ha' : ℕ) : ℝ) * gridStep N :=
        box_coord_ge_t0_14 hv hr (List.getElem_mem ha')
      have hsum_er := list_sum_eraseIdx14 ha'
      have hlen_er : (r.eraseIdx a).length = r.length - 1 := List.length_eraseIdx_of_lt ha'
      have hsum_r_le1 : (r.sum : ℝ) * gridStep N ≤ 1 := by
        have h1 : (r.sum : ℝ) ≤ (gridDiv N : ℝ) := by
          have := gridDiv_pos N; exact_mod_cast (by omega : r.sum ≤ gridDiv N)
        exact (mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le).trans_eq (gridDiv_mul_step N)
      have hexp : ((((r.eraseIdx a).sum + (r.eraseIdx a).length : ℕ) : ℝ) * gridStep N) ≤
          1 - ChenCore.t0 / 2 := by
        have hsum_eqR : ((r.eraseIdx a).sum : ℝ) + ((r[a]'ha' : ℕ) : ℝ) = (r.sum : ℝ) := by
          exact_mod_cast hsum_er
        have hlen14 : ((r.eraseIdx a).length : ℝ) ≤ 14 := by
          exact_mod_cast (by omega : (r.eraseIdx a).length ≤ 14)
        have hstep_pos := gridStep_pos N
        rw [Nat.cast_add, add_mul]; nlinarith
      exact (list_prod_cellM2_le hN1_nat (r.eraseIdx a)).trans (Real.rpow_le_rpow_of_exponent_le hN1 hexp)
    have hsum_slots :
        ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) ≤
        15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
      calc ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ)
          ≤ ∑ _a ∈ Finset.range (r.map (cellM2 N)).length, (N : ℝ) ^ (1 - ChenCore.t0 / 2) :=
            Finset.sum_le_sum hslot_bound
        _ = ((r.map (cellM2 N)).length : ℝ) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
            rw [List.length_map, hrlen]; exact_mod_cast hmem.2.1
    calc ∑ m ∈ Finset.Icc 1 (r.map (cellM2 N)).prod,
            (if ¬ Nat.Coprime m q then (countPrimeTuples (r.map (cellInterval N)) m : ℝ) else 0)
        ≤ (q.primeFactors.card : ℝ) *
            ∑ a ∈ Finset.range (r.map (cellM2 N)).length, (((r.map (cellM2 N)).eraseIdx a).prod : ℝ) := hnc
      _ ≤ (Real.log (N : ℝ) / Real.log 2) * (15 * (N : ℝ) ^ (1 - ChenCore.t0 / 2)) :=
          mul_le_mul hqpf hsum_slots (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ) := by ring
  have hcard_box := switchBoxes14_card_le_of_log_ge_one hv (by linarith : 1 ≤ Real.log (N : ℝ))
  rw [hdiff_eq]
  calc (∑ r ∈ switchBoxes14 N v,
          ∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0) / (occFact14 v : ℝ)
      ≤ ∑ r ∈ switchBoxes14 N v,
          ∑ m ∈ Finset.Icc 1 (2 * N), if ¬ Nat.Coprime m q then boxWeight N r m else 0 :=
        div_le_self hsum_nn hfact_ge1
    _ ≤ ∑ _r ∈ switchBoxes14 N v,
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) :=
        Finset.sum_le_sum hper_box
    _ = ((switchBoxes14 N v).card : ℝ) *
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2000 : ℝ) ^ 15 * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
          ((15 / Real.log 2) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_box (by positivity)
    _ = C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) * (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) := by
        dsimp [C]; rw [pow_succ]; ring

private theorem totalSwitchWeight14_ap_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ q c : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) → c < q → Nat.Coprime c q →
        |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
          - totalSwitchMass14 N / (q.totient : ℝ)| ≤
          switchBoxErrorSum14 N q +
            C * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
              (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
  obtain ⟨C₀, hC₀, hev⟩ := switch_coprime_mass_replace14
  obtain ⟨Wsum, hWsum_eq, hWsum_nn⟩ : ∃ W : ℝ,
      W = (posSwitchOccs14.map weightW).sum ∧ 0 ≤ W :=
    ⟨(posSwitchOccs14.map weightW).sum, rfl, List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact (posSwitchOccs14_weightW_pos hv).le⟩
  refine ⟨C₀ * (Wsum + 1), by positivity, ?_⟩
  filter_upwards [hev] with N hrep
  intro q c hq1 hqN hc hcop
  have h1 := abs_totalSwitchWeight14_ap_sub_coprime_le (N := N) hc hcop
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
  have hcop_diff :
      |totalSwitchMass14 N - totalSwitchCoprimeMass14 N q| / (q.totient : ℝ) ≤
      (C₀ * Wsum) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
    have hrew : totalSwitchMass14 N - totalSwitchCoprimeMass14 N q =
        (posSwitchOccs14.map (fun v => weightW v *
          (switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q))).sum := by
      unfold totalSwitchMass14 totalSwitchCoprimeMass14 totalSwitchWeight14
      have hswap : ∀ L : List (List ℕ),
          (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
            (L.map (fun v => weightW v * switchWeight14 N v m)).sum else 0) =
          (L.map (fun v => weightW v * switchBoxCoprimeMass14 N v q)).sum := by
        intro L; unfold switchBoxCoprimeMass14
        induction L with
        | nil => simp
        | cons v vs ih =>
          simp only [List.map_cons, List.sum_cons]
          have hsplit : (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
              weightW v * switchWeight14 N v m +
                (vs.map (fun u => weightW u * switchWeight14 N u m)).sum else 0) =
              (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then weightW v * switchWeight14 N v m else 0) +
              (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.Coprime m q then
                (vs.map (fun u => weightW u * switchWeight14 N u m)).sum else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
          rw [hsplit, ih]; congr 1; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hswap posSwitchOccs14]
      have hsub_list : ∀ L : List (List ℕ),
          (L.map (fun v => weightW v * switchBoxTotalMass14 N v)).sum -
          (L.map (fun v => weightW v * switchBoxCoprimeMass14 N v q)).sum =
          (L.map (fun v => weightW v * (switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q))).sum := by
        intro L; induction L with
        | nil => simp
        | cons v vs ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      exact hsub_list posSwitchOccs14
    rw [hrew]
    have hlist : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs14) →
        |(l.map (fun v => weightW v * (switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q))).sum| /
          (q.totient : ℝ) ≤
        (l.map weightW).sum *
          (C₀ * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ)) := by
      intro l hl; induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hv := hl v List.mem_cons_self
        have hW := posSwitchOccs14_weightW_pos hv
        have hv_rep := hrep v (posSwitchOccs14_mem_allSwitchOccs14 hv) q hq1 hqN
        have hih := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
        have htri := abs_add_le
          (weightW v * (switchBoxTotalMass14 N v - switchBoxCoprimeMass14 N v q))
          ((vs.map (fun u => weightW u * (switchBoxTotalMass14 N u - switchBoxCoprimeMass14 N u q))).sum)
        rw [abs_mul, abs_of_pos hW] at htri
        have hdiv_le := div_le_div_of_nonneg_right htri hphi_pos.le
        rw [add_div, mul_div_assoc] at hdiv_le
        have hmul_v := mul_le_mul_of_nonneg_left hv_rep hW.le
        rw [add_mul]; linarith only [hdiv_le, hmul_v, hih]
    have hl := hlist posSwitchOccs14 fun _ h => h
    rw [← hWsum_eq] at hl
    exact hl.trans_eq (by ring)
  have htri :
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
        - totalSwitchMass14 N / (q.totient : ℝ)| ≤
      |(∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
        - totalSwitchCoprimeMass14 N q / (q.totient : ℝ)| +
      |totalSwitchMass14 N - totalSwitchCoprimeMass14 N q| / (q.totient : ℝ) := by
    have hEq :
        (∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
          - totalSwitchMass14 N / (q.totient : ℝ) =
        ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
          - totalSwitchCoprimeMass14 N q / (q.totient : ℝ)) -
        ((totalSwitchMass14 N - totalSwitchCoprimeMass14 N q) / (q.totient : ℝ)) := by ring
    rw [hEq]
    have hsub := abs_sub
      ((∑ m ∈ Finset.Icc 1 (2 * N), if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
        - totalSwitchCoprimeMass14 N q / (q.totient : ℝ))
      ((totalSwitchMass14 N - totalSwitchCoprimeMass14 N q) / (q.totient : ℝ))
    rwa [abs_div, abs_of_pos hphi_pos] at hsub
  have hmono :
      (C₀ * Wsum) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) ≤
      (C₀ * (Wsum + 1)) * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      linarith)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    linarith only [hC₀]
  linarith only [htri, h1, hcop_diff, hmono]

private lemma list_prod_pos_of_pos14 {f : ℕ → ℕ} {l : List ℕ} (hl : ∀ x ∈ l, 1 ≤ f x) :
    1 ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private lemma box_admissible_bounds14 :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ v ∈ allSwitchOccs14, ∀ j₀ : ℕ, ∀ tail : List ℕ,
        j₀ :: tail ∈ switchBoxes14 N v →
        let η : ℝ := ChenCore.t0 / 2
        let M₁ := cellM1 N j₀
        let M₂ := cellM2 N j₀
        let K := (tail.map (cellM2 N)).prod
        (M₁ = 0 ∨ (N : ℝ) ^ η ≤ (M₁ : ℝ)) ∧
        (N : ℝ) ^ η ≤ (M₂ : ℝ) ∧
        (M₂ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) ∧
        (N : ℝ) ^ η ≤ (K : ℝ) ∧
        (K : ℝ) ≤ 2 * (N : ℝ) ^ (1 - η) ∧
        (M₂ : ℝ) * (K : ℝ) ≤ 2 * (N : ℝ) ∧
        (∀ n ∈ Finset.Icc 1 K,
          |(countPrimeTuples (tail.map (cellInterval N)) n : ℝ)| ≤ (Nat.factorial 14 : ℝ)) := by
  have hη : (0 : ℝ) < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  have hN_cast : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpow : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) :=
    ((tendsto_rpow_atTop hη).comp hN_cast).eventually_ge_atTop 2
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2)), hpow] with N hNe hNpow
  intro v hv j₀ tail hr
  have hmem := mem_allSwitchOccs14_props hv
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) :=
    (by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hNeR
  have hN1_nat : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (N : ℝ))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrraw : j₀ :: tail ∈ rawBoxGrid14 (gridScale N) v := (Finset.mem_filter.mp hr).1
  have hrsum : (j₀ :: tail).sum ≤ gridDiv N - 1 := (Finset.mem_filter.mp hr).2
  have hlen : (j₀ :: tail).length = v.length := rawBoxGrid14_length hrraw
  have htail_len1 : 1 ≤ tail.length := by simp at hlen; omega
  have htail_len14 : tail.length ≤ 14 := by simp at hlen; omega
  have hstep_le : gridStep N ≤ ChenCore.t0 / 30 := by
    unfold gridStep gridDiv ChenCore.t0
    have hM : (1 : ℝ) ≤ (gridScale N : ℝ) := by exact_mod_cast gridScale_pos N
    push_cast; rw [one_div_le (by positivity) (by norm_num)]; linarith
  have hj_ge_t0 : ∀ j ∈ j₀ :: tail, ChenCore.t0 ≤ (j : ℝ) * gridStep N :=
    fun j hj => box_coord_ge_t0_14 hv hr hj
  have hM1_ge : ∀ j ∈ j₀ :: tail, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM1 N j : ℝ) := by
    intro j hj
    have hlo : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j := Real.rpow_le_rpow_of_exponent_le hN1 (hj_ge_t0 j hj)
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have h2 : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ cellLoR N j := by nlinarith
    have hceil_ge : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ (Nat.ceil (cellLoR N j) : ℝ) := h2.trans (Nat.le_ceil _)
    have hceil1 : 1 ≤ Nat.ceil (cellLoR N j) := by
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (Nat.ceil (cellLoR N j) : ℝ))
    unfold cellM1; rw [Nat.cast_sub hceil1, Nat.cast_one]; linarith
  have hM1_le_M2 : ∀ j ∈ j₀ :: tail, cellM1 N j ≤ cellM2 N j := fun j _ => by
    have hlo_pos : 0 < cellLoR N j := Real.rpow_pos_of_pos hNpos _
    have hlt : cellLoR N j < cellHiR N j := by
      unfold cellLoR cellHiR
      refine Real.rpow_lt_rpow_of_exponent_lt (by linarith) ?_
      have hstep := gridStep_pos N; push_cast; linarith
    have hsub_lt : ((Nat.ceil (cellLoR N j) - 1 : ℕ) : ℝ) < cellLoR N j := by
      by_contra hge; push Not at hge; have := Nat.ceil_le.mpr hge
      have hceil_pos : 1 ≤ Nat.ceil (cellLoR N j) :=
        Nat.one_le_iff_ne_zero.mpr fun h0 => by have := Nat.ceil_eq_zero.mp h0; linarith
      omega
    exact Nat.le_floor (hsub_lt.trans hlt).le
  have hM2_ge : ∀ j ∈ j₀ :: tail, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j : ℝ) := fun j hj =>
    (hM1_ge j hj).trans (by exact_mod_cast hM1_le_M2 j hj)
  have hsum_tail_ge : (tail.length : ℝ) * ChenCore.t0 ≤ (tail.sum : ℝ) * gridStep N := by
    have haux : ∀ l : List ℕ, (∀ j ∈ l, ChenCore.t0 ≤ (j : ℝ) * gridStep N) →
        (l.length : ℝ) * ChenCore.t0 ≤ (l.sum : ℝ) * gridStep N := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ihl =>
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        linarith [hl a List.mem_cons_self, ihl fun x hx => hl x (List.mem_cons_of_mem a hx)]
    exact haux tail fun j hj => hj_ge_t0 j (List.mem_cons_of_mem j₀ hj)
  have hrsum_le1 : ((j₀ :: tail).sum : ℝ) * gridStep N ≤ 1 := by
    have h1 : ((j₀ :: tail).sum : ℝ) ≤ (gridDiv N : ℝ) := by
      have := gridDiv_pos N; exact_mod_cast (by omega : (j₀ :: tail).sum ≤ gridDiv N)
    exact (mul_le_mul_of_nonneg_right h1 (gridStep_pos N).le).trans_eq (gridDiv_mul_step N)
  have hM2_le : (cellM2 N j₀ : ℝ) ≤ 2 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
    have hexp : (((j₀ + 1 : ℕ) : ℝ) * gridStep N) ≤ 1 - ChenCore.t0 / 2 := by
      simp only [List.sum_cons, Nat.cast_add, add_mul] at hrsum_le1
      have h1t : ChenCore.t0 ≤ (tail.sum : ℝ) * gridStep N := by
        have htlR : (1 : ℝ) ≤ (tail.length : ℝ) := by exact_mod_cast htail_len1
        have ht0 : (0 : ℝ) < ChenCore.t0 := by unfold ChenCore.t0; norm_num
        nlinarith
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
    have h1 : (cellM2 N j₀ : ℝ) ≤ cellHiR N j₀ := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have h2 : cellHiR N j₀ ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have h3 : 0 ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_nonneg hNpos.le _
    linarith
  have hK_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ ((tail.map (cellM2 N)).prod : ℝ) := by
    cases tail with
    | nil => simp at htail_len1
    | cons j₁ tl =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      have h1 : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j₁ : ℝ) :=
        hM2_ge j₁ (List.mem_cons_of_mem j₀ List.mem_cons_self)
      have hprod1 : 1 ≤ (tl.map (cellM2 N)).prod := list_prod_pos_of_pos14 fun j hj => by
        have := hM2_ge j (List.mem_cons_of_mem j₀ (List.mem_cons_of_mem j₁ hj))
        exact_mod_cast (by linarith : (1 : ℝ) ≤ (cellM2 N j : ℝ))
      have h2 : (1 : ℝ) ≤ ((tl.map (cellM2 N)).prod : ℝ) := by exact_mod_cast hprod1
      nlinarith
  have hK_le : ((tail.map (cellM2 N)).prod : ℝ) ≤ 2 * (N : ℝ) ^ (1 - ChenCore.t0 / 2) := by
    have hexp : (((tail.sum + tail.length : ℕ) : ℝ) * gridStep N) ≤ 1 - ChenCore.t0 / 2 := by
      simp only [List.sum_cons, Nat.cast_add, add_mul] at hrsum_le1
      have hj0 := hj_ge_t0 j₀ List.mem_cons_self
      have htl14 : (tail.length : ℝ) ≤ 14 := by exact_mod_cast htail_len14
      have hstep_pos := gridStep_pos N
      rw [Nat.cast_add, add_mul]; nlinarith
    have h2 : (N : ℝ) ^ (((tail.sum + tail.length : ℕ) : ℝ) * gridStep N) ≤
        (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    have h3 : 0 ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) := Real.rpow_nonneg hNpos.le _
    linarith [list_prod_cellM2_le hN1_nat tail]
  have hMK : (cellM2 N j₀ : ℝ) * ((tail.map (cellM2 N)).prod : ℝ) ≤ 2 * (N : ℝ) := by
    have hnat := box_prod_cellM2_le_two_mul14 N hv hr
    simp only [List.map_cons, List.prod_cons] at hnat; exact_mod_cast hnat
  have hb_le : ∀ n ∈ Finset.Icc 1 (tail.map (cellM2 N)).prod,
      |(countPrimeTuples (tail.map (cellInterval N)) n : ℝ)| ≤ (Nat.factorial 14 : ℝ) := fun n _ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have h1 := countPrimeTuples_le_factorial (tail.map (cellInterval N)) n
    rw [List.length_map] at h1
    exact_mod_cast h1.trans (Nat.factorial_le htail_len14)
  exact ⟨Or.inr (hM1_ge j₀ List.mem_cons_self), hM2_ge j₀ List.mem_cons_self,
    hM2_le, hK_ge, hK_le, hMK, hb_le⟩

private theorem switch_box_conv_bv_sum_occ14 (v : List ℕ) (hv : v ∈ allSwitchOccs14)
    (σ : ℝ) (hσ : σ < 1 / 2) (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * switchBoxError14 N v q ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  let A_box : ℝ := A + (15 * (gridB + 1) : ℕ)
  have hA_box : 0 < A_box := by dsimp [A_box]; positivity
  have hη : (0 : ℝ) < ChenCore.t0 / 2 := by unfold ChenCore.t0; norm_num
  obtain ⟨C_bv, hCbv, hBV⟩ := ConvBV.rectangular_conv_bv
    (ChenCore.t0 / 2) σ 2 (Nat.factorial 14 : ℝ) hη hσ (by norm_num) (by positivity) j A_box hA_box
  obtain ⟨C_v, hCv, hcnt⟩ := switch_box14_count_polylog v hv
  refine ⟨C_v * C_bv, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1)),
    box_admissible_bounds14, hBV, hcnt] with N hNe hadm hBVN hcntN
  have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNeR; rw [Real.log_exp] at h; linarith
  have hfact_ge1 : (1 : ℝ) ≤ (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  have hswap :
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError14 N v q ≤
      ∑ r ∈ switchBoxes14 N v, ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := by
    unfold switchBoxError14
    have h1 : ∀ q, ((q.divisors.card : ℝ) ^ j) *
        ((∑ r ∈ switchBoxes14 N v, boxConvError N r q) / (occFact14 v : ℝ)) ≤
        ∑ r ∈ switchBoxes14 N v, ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := fun q => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (div_le_self (Finset.sum_nonneg fun _ _ => boxConvError_nonneg N _ q) hfact_ge1) (by positivity)
    exact (Finset.sum_le_sum fun q _ => h1 q).trans_eq Finset.sum_comm
  have hper_box : ∀ r ∈ switchBoxes14 N v,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * boxConvError N r q ≤
      C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box) := by
    intro r hr
    have hmem := mem_allSwitchOccs14_props hv
    have hrlen : r.length = v.length := rawBoxGrid14_length (Finset.mem_filter.mp hr).1
    cases r with
    | nil => simp at hrlen; omega
    | cons j₀ tail =>
      obtain ⟨hM1, hM2_ge, hM2_le, hK_ge, hK_le, hMK, hb⟩ := hadm v hv j₀ tail hr
      exact hBVN (cellM1 N j₀) (cellM2 N j₀) (cellM2 N j₀) ((tail.map (cellM2 N)).prod)
        (fun n => (countPrimeTuples (tail.map (cellInterval N)) n : ℝ))
        le_rfl hM1 hM2_ge hM2_le hK_ge hK_le hMK hb
  calc ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError14 N v q
      ≤ ∑ r ∈ switchBoxes14 N v, ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
          ((q.divisors.card : ℝ) ^ j) * boxConvError N r q := hswap
    _ ≤ ∑ _r ∈ switchBoxes14 N v, (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) :=
        Finset.sum_le_sum hper_box
    _ = ((switchBoxes14 N v).card : ℝ) * (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
          (C_bv * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) :=
        mul_le_mul_of_nonneg_right hcntN (by positivity)
    _ = (C_v * C_bv) * (N : ℝ) *
          ((Real.log (N : ℝ)) ^ ((15 * (gridB + 1) : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ (-A_box)) := by
        rw [Real.rpow_natCast]; ring
    _ = (C_v * C_bv) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
        rw [← Real.rpow_add hlog_pos]; congr 2; dsimp [A_box]; ring

theorem switch_box_conv_bv_sum14 (σ : ℝ) (hσ : σ < 1 / 2) (j : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
        ((q.divisors.card : ℝ) ^ j) * switchBoxErrorSum14 N q ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
  have haux : ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ posSwitchOccs14) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
          ((q.divisors.card : ℝ) ^ j) *
            (l.map (fun v => weightW v * switchBoxError14 N v q)).sum ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
    intro l hl; induction l with
    | nil =>
      refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1))] with N hNe
      have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
      have hlog : 0 ≤ Real.log (N : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos 1) hNeR; rw [Real.log_exp] at h; linarith
      simp only [List.map_nil, List.sum_nil, mul_zero, Finset.sum_const_zero]; positivity
    | cons v vs ih =>
      have hv := hl v List.mem_cons_self
      have hW := posSwitchOccs14_weightW_pos hv
      obtain ⟨C₁, hC₁, hev₁⟩ :=
        switch_box_conv_bv_sum_occ14 v (posSwitchOccs14_mem_allSwitchOccs14 hv) σ hσ j A hA
      obtain ⟨C₂, hC₂, hev₂⟩ := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
      refine ⟨weightW v * C₁ + C₂, by positivity, ?_⟩
      filter_upwards [hev₁, hev₂] with N h1 h2
      have hsplit :
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
            ((q.divisors.card : ℝ) ^ j) *
              ((v :: vs).map (fun u => weightW u * switchBoxError14 N u q)).sum =
          weightW v *
            (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊, ((q.divisors.card : ℝ) ^ j) * switchBoxError14 N v q) +
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ σ⌋₊,
            ((q.divisors.card : ℝ) ^ j) *
              (vs.map (fun u => weightW u * switchBoxError14 N u q)).sum := by
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_left h1 hW.le
      have hring : weightW v * (C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)) +
          C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) =
          (weightW v * C₁ + C₂) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by ring
      linarith only [hmul, h2, hring]
  exact haux posSwitchOccs14 fun _ h => h

/-! #### PNT + 1D Fubini + Lipschitz Asymptotic Box Mass -/

private lemma li2_sub_eq_integral_rpow14 {N : ℕ} {a b : ℝ} (hN : 2 ≤ N)
    (ha : 0 < a) (hab : a ≤ b) (hNa : 2 ≤ (N : ℝ) ^ a) :
    ChenCore.li2 ((N : ℝ) ^ b) - ChenCore.li2 ((N : ℝ) ^ a) =
      ∫ x in a..b, (N : ℝ) ^ x / x := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hNb : 2 ≤ (N : ℝ) ^ b := hNa.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
  rw [PrimeBV.li2_eq_integral hNb, PrimeBV.li2_eq_integral hNa]
  have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 ((N : ℝ) ^ a) :=
    (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hNa
  have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume ((N : ℝ) ^ a) ((N : ℝ) ^ b) :=
    (PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc
      (Real.rpow_le_rpow_of_exponent_le hN1.le hab)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hdiff : (∫ u in (2 : ℝ)..((N : ℝ) ^ b), (Real.log u)⁻¹) -
      (∫ u in (2 : ℝ)..((N : ℝ) ^ a), (Real.log u)⁻¹) =
      ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), (Real.log u)⁻¹ := by linarith
  rw [hdiff]
  let g : ℝ → ℝ := fun x => Real.exp (Real.log (N : ℝ) * x)
  let g' : ℝ → ℝ := fun x => Real.log (N : ℝ) * Real.exp (Real.log (N : ℝ) * x)
  let f : ℝ → ℝ := fun u => (Real.log (max 2 u))⁻¹
  have hg_eq : ∀ x : ℝ, g x = (N : ℝ) ^ x := fun x => by dsimp [g]; rw [Real.rpow_def_of_pos hNpos]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x := fun x _ => by
    have hmul : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.log (N : ℝ))
    exact hmul.exp.congr_deriv (by dsimp [g']; ring)
  have hg'_cont : ContinuousOn g' (Set.uIcc a b) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ ?_ ?_
    · refine Real.continuousOn_log.comp_continuous (continuous_const.max continuous_id) fun u => ?_
      show max (2 : ℝ) u ≠ 0; linarith [le_max_left (2 : ℝ) u]
    · intro u
      exact (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 u))).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hg'_cont hf_cont
  rw [hg_eq a, hg_eq b] at hsub
  have hf_eq : ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), (Real.log u)⁻¹ =
      ∫ u in ((N : ℝ) ^ a)..((N : ℝ) ^ b), f u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (Real.rpow_le_rpow_of_exponent_le hN1.le hab)] at hu
    dsimp [f]; rw [max_eq_right (hNa.trans hu.1)]
  rw [hf_eq, ← hsub]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hab] at hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le ha hx.1).ne'
  have hgx2 : 2 ≤ g x := by rw [hg_eq x]; exact hNa.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hx.1)
  dsimp [f, g, g']
  rw [max_eq_right hgx2, Real.log_exp, ← hg_eq x]; dsimp [g]
  field_simp [hlogN.ne', hx0]

private lemma li2_sub_le_div_log_two14 {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ChenCore.li2 y - ChenCore.li2 x ≤ (y - x) / Real.log 2 := by
  have hy : 2 ≤ y := hx.trans hxy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [PrimeBV.li2_eq_integral hy, PrimeBV.li2_eq_integral hx]
  have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 x :=
    (PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc hx
  have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume x y :=
    (PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hxy
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [show (∫ u in (2 : ℝ)..y, (Real.log u)⁻¹) - (∫ u in (2 : ℝ)..x, (Real.log u)⁻¹) =
      ∫ u in x..y, (Real.log u)⁻¹ by linarith]
  have hle : ∫ u in x..y, (Real.log u)⁻¹ ≤ ∫ _u in x..y, (Real.log 2)⁻¹ :=
    intervalIntegral.integral_mono_on hxy hi2 intervalIntegrable_const fun u hu =>
      inv_anti₀ hlog2 (Real.log_le_log (by norm_num) (hx.trans hu.1))
  rwa [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv] at hle

private lemma list_prod_le_prod14 {α : Type*} (g h : α → ℝ) (l : List α)
    (hg0 : ∀ x ∈ l, 0 ≤ g x) (hgh : ∀ x ∈ l, g x ≤ h x) :
    (l.map g).prod ≤ (l.map h).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul (hgh a List.mem_cons_self)
      (ih (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
          (fun x hx => hgh x (List.mem_cons_of_mem a hx)))
      (List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hg0 x (List.mem_cons_of_mem a hx))
      ((hg0 a List.mem_cons_self).trans (hgh a List.mem_cons_self))

private lemma list_prod_perturbation_le14 {α : Type*} (f g h : α → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (l : List α)
    (hf0 : ∀ x ∈ l, 0 ≤ f x) (hg0 : ∀ x ∈ l, 0 ≤ g x)
    (hfg : ∀ x ∈ l, f x ≤ g x + ε * h x) (hgh : ∀ x ∈ l, g x ≤ h x) :
    (l.map f).prod ≤ (l.map g).prod + ((2 : ℝ) ^ l.length - 1) * ε * (l.map h).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hfa := hf0 a List.mem_cons_self; have hga := hg0 a List.mem_cons_self
    have hfga := hfg a List.mem_cons_self; have hgha := hgh a List.mem_cons_self
    have hha : 0 ≤ h a := hga.trans hgha
    have hih := ih (fun x hx => hf0 x (List.mem_cons_of_mem a hx))
      (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
      (fun x hx => hfg x (List.mem_cons_of_mem a hx))
      (fun x hx => hgh x (List.mem_cons_of_mem a hx))
    have hprod_g_nn : 0 ≤ (tl.map g).prod :=
      List.prod_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hg0 x (List.mem_cons_of_mem a hx)
    have hprod_g_le_h : (tl.map g).prod ≤ (tl.map h).prod :=
      list_prod_le_prod14 g h tl (fun x hx => hg0 x (List.mem_cons_of_mem a hx))
        (fun x hx => hgh x (List.mem_cons_of_mem a hx))
    have hfa_le2h : f a ≤ 2 * h a := by nlinarith
    have hpow_nn : 0 ≤ ((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ tl.length := one_le_pow₀ (by norm_num)
      have hh_nn : 0 ≤ (tl.map h).prod := hprod_g_nn.trans hprod_g_le_h
      positivity
    calc f a * (tl.map f).prod
        ≤ f a * ((tl.map g).prod + ((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) :=
          mul_le_mul_of_nonneg_left hih hfa
      _ = f a * (tl.map g).prod + f a * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) := by ring
      _ ≤ (g a + ε * h a) * (tl.map g).prod +
            (2 * h a) * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) :=
          add_le_add (mul_le_mul_of_nonneg_right hfga hprod_g_nn)
            (mul_le_mul_of_nonneg_right hfa_le2h hpow_nn)
      _ ≤ g a * (tl.map g).prod + ε * h a * (tl.map h).prod +
            (2 * h a) * (((2 : ℝ) ^ tl.length - 1) * ε * (tl.map h).prod) := by
          have h1 : (g a + ε * h a) * (tl.map g).prod =
              g a * (tl.map g).prod + (ε * h a) * (tl.map g).prod := by ring
          have h2 := mul_le_mul_of_nonneg_left hprod_g_le_h (mul_nonneg hε0 hha)
          linarith
      _ = g a * (tl.map g).prod + ((2 : ℝ) ^ (tl.length + 1) - 1) * ε * (h a * (tl.map h).prod) := by
          rw [pow_succ]; ring

private lemma switchSliceIntegral14_basic :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 14) → ∀ z : ℝ,
      0 ≤ switchSliceIntegral14 v z ∧
      switchSliceIntegral14 v z ≤ (1 / ChenCore.t0) ^ v.length ∧
      (z ≤ 0 → switchSliceIntegral14 v z = 0) := by
  intro v; induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv z
    have hi14 : i < 14 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    have hi_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
    have hi_lt : cutR i < cutR (i + 1) := cutR_lt_succ hi14
    have hi_hi : cutR (i + 1) ≤ 1 := cutR_le_one (i + 1)
    cases rest with
    | nil =>
      simp only [switchSliceIntegral14, List.length_singleton, pow_one]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h
        · have hz_pos : 0 < z := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) h.1; positivity
        · exact le_rfl
      · split_ifs with h
        · exact one_div_le_one_div_of_le ht0_pos (hi_lo.trans h.1)
        · positivity
      · intro hz0
        have hnot : ¬ (cutR i ≤ z ∧ z ≤ cutR (i + 1)) := fun h => by linarith
        simp [hnot]
    | cons j tl =>
      have hne' : j :: tl ≠ [] := List.cons_ne_nil j tl
      simp only [switchSliceIntegral14, List.length_cons, pow_succ']
      have hbd := fun x => ih hne' hrest (z - x)
      refine ⟨?_, ?_, ?_⟩
      · refine intervalIntegral.integral_nonneg hi_lt.le fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1
        exact mul_nonneg (by positivity) (hbd x).1
      · have hconst : ∫ _x in cutR i..cutR (i + 1),
            (1 / ChenCore.t0) * (1 / ChenCore.t0) ^ (j :: tl).length ≤
            (1 / ChenCore.t0) * (1 / ChenCore.t0) ^ (j :: tl).length := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by positivity) (by linarith)
        by_cases hint : IntervalIntegrable
            (fun x => (1 / x) * switchSliceIntegral14 (j :: tl) (z - x)) volume (cutR i) (cutR (i + 1))
        · refine (intervalIntegral.integral_mono_on hi_lt.le hint intervalIntegrable_const fun x hx => ?_).trans
            (hconst.trans_eq (by simp only [List.length_cons, pow_succ']))
          exact mul_le_mul (one_div_le_one_div_of_le ht0_pos (hi_lo.trans hx.1))
            (hbd x).2.1 (hbd x).1 (by positivity)
        · rw [intervalIntegral.integral_undef hint]; positivity
      · intro hz0
        have heq0 : Set.EqOn (fun x => (1 / x) * switchSliceIntegral14 (j :: tl) (z - x))
            (fun _ => 0) (Set.uIcc (cutR i) (cutR (i + 1))) := fun x hx => by
          rw [Set.uIcc_of_le hi_lt.le] at hx; dsimp only
          rw [(hbd x).2.2 (by linarith [hx.1]), mul_zero]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

private lemma integrableOn_indicator_const_Icc14 {a b u v C : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hC : 0 ≤ C) :
    IntervalIntegrable ((Set.Icc u v).indicator (fun _ => C)) volume a b ∧
    ∫ x in a..b, (Set.Icc u v).indicator (fun _ => C) x ≤ C * (v - u) := by
  have hint_full : IntegrableOn ((Set.Icc u v).indicator (fun _ => C)) (Set.Ioc a b) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint_full, ?_⟩
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, smul_eq_mul]
  have hmeas_le : volume.real (Set.Ioc a b ∩ Set.Icc u v) ≤ v - u := by
    have hm1 : volume (Set.Ioc a b ∩ Set.Icc u v) ≤ volume (Set.Icc u v) := measure_mono Set.inter_subset_right
    have hm2 : volume (Set.Icc u v) = ENNReal.ofReal (v - u) := Real.volume_Icc
    have hfin : volume (Set.Icc u v) ≠ ⊤ := by rw [hm2]; exact ENNReal.ofReal_ne_top
    rw [Measure.real, ← ENNReal.toReal_ofReal (sub_nonneg.mpr huv), ← hm2]
    exact ENNReal.toReal_mono hfin hm1
  have hcomm : volume.real (Set.Ioc a b ∩ Set.Icc u v) * C ≤ C * (v - u) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_le hC
  simpa [Measure.restrict_restrict measurableSet_Icc, Set.inter_comm] using hcomm

private lemma switchSliceIntegral14_pair_lipschitz {i j : ℕ} (hi : i < 14) (_hj : j < 14) :
    ∀ z w : ℝ, |switchSliceIntegral14 [i, j] z - switchSliceIntegral14 [i, j] w| ≤
      (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * |z - w| := by
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have a_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
  have a_lt : cutR i < cutR (i + 1) := cutR_lt_succ hi
  have a_hi : cutR (i + 1) ≤ 1 := cutR_le_one (i + 1)
  have c_lo : ChenCore.t0 ≤ cutR j := cutR_ge_t0 j
  let a := cutR i; let b := cutR (i + 1); let c := cutR j; let d := cutR (j + 1)
  let F : ℝ → ℝ → ℝ := fun z x => (1 / x) * (if c ≤ z - x ∧ z - x ≤ d then 1 / (z - x) else 0)
  have hF_int : ∀ z : ℝ, IntervalIntegrable (F z) volume a b := fun z => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a_lt.le]
    have hmeas : Measurable (F z) := by
      refine (measurable_const.div measurable_id).mul ?_
      have hs : MeasurableSet {x : ℝ | c ≤ z - x ∧ z - x ≤ d} :=
        (measurableSet_le measurable_const (measurable_const.sub measurable_id)).inter
          (measurableSet_le (measurable_const.sub measurable_id) measurable_const)
      exact (measurable_const.div (measurable_const.sub measurable_id)).ite hs measurable_const
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound hmeas.aestronglyMeasurable (1 / ChenCore.t0 ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]; dsimp [F]
    have hx_ge : ChenCore.t0 ≤ x := a_lo.trans hx.1.le
    have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
    split_ifs with h
    · have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans h.1
      have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
      rw [abs_of_nonneg (by positivity)]
      calc (1 / x) * (1 / (z - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
            mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
              (one_div_le_one_div_of_le ht0_pos hzx_ge) (by positivity) (by positivity)
        _ = 1 / ChenCore.t0 ^ 2 := by ring
    · rw [mul_zero, abs_zero]; positivity
  have hw_le_z : ∀ w z : ℝ, w ≤ z →
      |switchSliceIntegral14 [i, j] z - switchSliceIntegral14 [i, j] w| ≤
        (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * (z - w) := fun w z hwz => by
    have heq : switchSliceIntegral14 [i, j] z - switchSliceIntegral14 [i, j] w =
        ∫ x in a..b, (F z x - F w x) := by
      simp only [switchSliceIntegral14]
      exact (intervalIntegral.integral_sub (hF_int z) (hF_int w)).symm
    rw [heq]
    let g1 : ℝ → ℝ := fun _ => (z - w) / ChenCore.t0 ^ 3
    let g2 : ℝ → ℝ := (Set.Icc (w - d) (z - d)).indicator (fun _ => 1 / ChenCore.t0 ^ 2)
    let g3 : ℝ → ℝ := (Set.Icc (w - c) (z - c)).indicator (fun _ => 1 / ChenCore.t0 ^ 2)
    have hpt : ∀ x ∈ Set.Icc a b, |F z x - F w x| ≤ g1 x + g2 x + g3 x := fun x hx => by
      have hx_ge : ChenCore.t0 ≤ x := a_lo.trans hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
      have hg1_nn : 0 ≤ g1 x := div_nonneg (by linarith) (by positivity)
      have hg2_nn : 0 ≤ g2 x := Set.indicator_nonneg (fun _ _ => by positivity) x
      have hg3_nn : 0 ≤ g3 x := Set.indicator_nonneg (fun _ _ => by positivity) x
      dsimp [F]
      by_cases hz : c ≤ z - x ∧ z - x ≤ d <;> by_cases hw : c ≤ w - x ∧ w - x ≤ d
      · simp only [hz, hw, and_self, ↓reduceIte]
        have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans hz.1
        have hwx_ge : ChenCore.t0 ≤ w - x := c_lo.trans hw.1
        have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
        have hwx_pos : 0 < w - x := lt_of_lt_of_le ht0_pos hwx_ge
        have hdiff : (1 / x) * (1 / (z - x)) - (1 / x) * (1 / (w - x)) =
            -((z - w) / (x * (z - x) * (w - x))) := by
          field_simp [hx_pos.ne', hzx_pos.ne', hwx_pos.ne']; ring
        rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
        have hden : ChenCore.t0 ^ 3 ≤ x * (z - x) * (w - x) := by
          have h1 := mul_le_mul hx_ge hzx_ge ht0_pos.le hx_pos.le
          have h2 := mul_le_mul h1 hwx_ge ht0_pos.le (by positivity)
          linarith [show ChenCore.t0 ^ 3 = ChenCore.t0 * ChenCore.t0 * ChenCore.t0 by ring]
        linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ z - w) (by positivity) hden]
      · simp only [hz, hw, and_self, ↓reduceIte, mul_zero, sub_zero]
        have hzx_ge : ChenCore.t0 ≤ z - x := c_lo.trans hz.1
        have hzx_pos : 0 < z - x := lt_of_lt_of_le ht0_pos hzx_ge
        have hwx_lt : w - x < c := by by_contra hge; push Not at hge; exact hw ⟨hge, by linarith [hz.2]⟩
        have hg3_eq : g3 x = 1 / ChenCore.t0 ^ 2 :=
          Set.indicator_of_mem (show x ∈ Set.Icc (w - c) (z - c) from ⟨by linarith, by linarith [hz.1]⟩) _
        have hle3 : |(1 / x) * (1 / (z - x))| ≤ 1 / ChenCore.t0 ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          calc (1 / x) * (1 / (z - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
                mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
                  (one_div_le_one_div_of_le ht0_pos hzx_ge) (by positivity) (by positivity)
            _ = 1 / ChenCore.t0 ^ 2 := by ring
        linarith
      · simp only [hz, hw, and_self, ↓reduceIte, mul_zero, zero_sub, abs_neg]
        have hwx_ge : ChenCore.t0 ≤ w - x := c_lo.trans hw.1
        have hwx_pos : 0 < w - x := lt_of_lt_of_le ht0_pos hwx_ge
        have hzx_gt : d < z - x := by by_contra hle; push Not at hle; exact hz ⟨by linarith [hw.1], hle⟩
        have hg2_eq : g2 x = 1 / ChenCore.t0 ^ 2 :=
          Set.indicator_of_mem (show x ∈ Set.Icc (w - d) (z - d) from ⟨by linarith [hw.2], by linarith⟩) _
        have hle2 : |(1 / x) * (1 / (w - x))| ≤ 1 / ChenCore.t0 ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          calc (1 / x) * (1 / (w - x)) ≤ (1 / ChenCore.t0) * (1 / ChenCore.t0) :=
                mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge)
                  (one_div_le_one_div_of_le ht0_pos hwx_ge) (by positivity) (by positivity)
            _ = 1 / ChenCore.t0 ^ 2 := by ring
        linarith
      · simp only [hz, hw, ↓reduceIte, mul_zero, sub_zero, abs_zero]; linarith
    have hi2 := integrableOn_indicator_const_Icc14 a_lt.le (by linarith : w - d ≤ z - d)
      (by positivity : 0 ≤ 1 / ChenCore.t0 ^ 2)
    have hi3 := integrableOn_indicator_const_Icc14 a_lt.le (by linarith : w - c ≤ z - c)
      (by positivity : 0 ≤ 1 / ChenCore.t0 ^ 2)
    have hstep3 : ∫ x in a..b, (g1 x + g2 x + g3 x) =
        (∫ x in a..b, g1 x) + (∫ x in a..b, g2 x) + (∫ x in a..b, g3 x) := by
      rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi2.1) hi3.1,
        intervalIntegral.integral_add intervalIntegrable_const hi2.1]
    have hg1_int : ∫ x in a..b, g1 x ≤ (z - w) / ChenCore.t0 ^ 3 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (div_nonneg (by linarith) (by positivity)) (by dsimp [a, b]; linarith)
    have hg2_int : ∫ x in a..b, g2 x ≤ (1 / ChenCore.t0 ^ 2) * (z - w) := by
      have h := hi2.2; rwa [show z - d - (w - d) = z - w by ring] at h
    have hg3_int : ∫ x in a..b, g3 x ≤ (1 / ChenCore.t0 ^ 2) * (z - w) := by
      have h := hi3.2; rwa [show z - c - (w - c) = z - w by ring] at h
    calc |∫ x in a..b, (F z x - F w x)|
        ≤ ∫ x in a..b, |F z x - F w x| := intervalIntegral.abs_integral_le_integral_abs (μ := volume) a_lt.le
      _ ≤ ∫ x in a..b, (g1 x + g2 x + g3 x) :=
          intervalIntegral.integral_mono_on a_lt.le ((hF_int z).sub (hF_int w)).abs
            ((intervalIntegrable_const.add hi2.1).add hi3.1) hpt
      _ = (∫ x in a..b, g1 x) + (∫ x in a..b, g2 x) + (∫ x in a..b, g3 x) := hstep3
      _ ≤ (z - w) / ChenCore.t0 ^ 3 + (1 / ChenCore.t0 ^ 2) * (z - w) +
          (1 / ChenCore.t0 ^ 2) * (z - w) := add_le_add (add_le_add hg1_int hg2_int) hg3_int
      _ = (1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2) * (z - w) := by ring
  intro z w
  rcases le_total w z with hwz | hzw
  · rw [abs_of_nonneg (sub_nonneg.mpr hwz)]; exact hw_le_z w z hwz
  · rw [abs_sub_comm (switchSliceIntegral14 [i, j] z), abs_sub_comm z w,
      abs_of_nonneg (sub_nonneg.mpr hzw)]
    exact hw_le_z z w hzw

private theorem switchSliceIntegral14_lipschitz :
    ∀ v : List ℕ, 2 ≤ v.length → (∀ i ∈ v, i < 14) →
      ∃ K : ℝ, 0 < K ∧ ∀ z w : ℝ,
        |switchSliceIntegral14 v z - switchSliceIntegral14 v w| ≤ K * |z - w| := by
  intro v; induction v with
  | nil => intro h; simp at h
  | cons i rest ih =>
    intro hlen hv
    have hi14 : i < 14 := hv i List.mem_cons_self
    have hrest : ∀ x ∈ rest, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    cases rest with
    | nil => simp at hlen
    | cons j rest' =>
      cases rest' with
      | nil =>
        exact ⟨1 / ChenCore.t0 ^ 3 + 2 / ChenCore.t0 ^ 2, by positivity,
          switchSliceIntegral14_pair_lipschitz hi14 (hrest j List.mem_cons_self)⟩
      | cons k tl =>
        obtain ⟨K', hK', hLip⟩ := ih (by simp) hrest
        have hcont' : Continuous (switchSliceIntegral14 (j :: k :: tl)) := by
          rw [Metric.continuous_iff]; intro z ε hε
          refine ⟨ε / K', div_pos hε hK', fun w hw => ?_⟩
          rw [Real.dist_eq] at hw ⊢
          have h2 : K' * |w - z| < K' * (ε / K') := mul_lt_mul_of_pos_left hw hK'
          rw [mul_div_cancel₀ _ hK'.ne'] at h2
          exact lt_of_le_of_lt (hLip w z) h2
        have hi_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
        have hi_lt : cutR i < cutR (i + 1) := cutR_lt_succ hi14
        have hi_hi : cutR (i + 1) ≤ 1 := cutR_le_one (i + 1)
        have hint_fn : ∀ z : ℝ, IntervalIntegrable
            (fun x => (1 / x) * switchSliceIntegral14 (j :: k :: tl) (z - x)) volume
            (cutR i) (cutR (i + 1)) := fun z => by
          refine ContinuousOn.intervalIntegrable_of_Icc hi_lt.le ?_
          refine ContinuousOn.mul ?_ (hcont'.comp (continuous_const.sub continuous_id)).continuousOn
          intro x hx
          exact (continuousAt_const.div continuousAt_id
            (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1).ne').continuousWithinAt
        refine ⟨K' / ChenCore.t0, div_pos hK' ht0_pos, fun z w => ?_⟩
        have heq : switchSliceIntegral14 (i :: j :: k :: tl) z -
            switchSliceIntegral14 (i :: j :: k :: tl) w =
            ∫ x in cutR i..cutR (i + 1),
              ((1 / x) * switchSliceIntegral14 (j :: k :: tl) (z - x) -
               (1 / x) * switchSliceIntegral14 (j :: k :: tl) (w - x)) := by
          simp only [switchSliceIntegral14]
          exact (intervalIntegral.integral_sub (hint_fn z) (hint_fn w)).symm
        rw [heq]
        calc |∫ x in cutR i..cutR (i + 1),
                ((1 / x) * switchSliceIntegral14 (j :: k :: tl) (z - x) -
                 (1 / x) * switchSliceIntegral14 (j :: k :: tl) (w - x))|
            ≤ ∫ x in cutR i..cutR (i + 1),
                |(1 / x) * switchSliceIntegral14 (j :: k :: tl) (z - x) -
                 (1 / x) * switchSliceIntegral14 (j :: k :: tl) (w - x)| :=
              intervalIntegral.abs_integral_le_integral_abs hi_lt.le
          _ ≤ ∫ _x in cutR i..cutR (i + 1), (K' / ChenCore.t0) * |z - w| := by
              refine intervalIntegral.integral_mono_on hi_lt.le
                ((hint_fn z).sub (hint_fn w)).abs intervalIntegrable_const fun x hx => ?_
              have hx_ge : ChenCore.t0 ≤ x := hi_lo.trans hx.1
              have hx_pos : 0 < x := lt_of_lt_of_le ht0_pos hx_ge
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / x)]
              have h2 := hLip (z - x) (w - x)
              rw [show (z - x) - (w - x) = z - w by ring] at h2
              calc (1 / x) * |switchSliceIntegral14 (j :: k :: tl) (z - x) -
                      switchSliceIntegral14 (j :: k :: tl) (w - x)|
                  ≤ (1 / ChenCore.t0) * (K' * |z - w|) :=
                    mul_le_mul (one_div_le_one_div_of_le ht0_pos hx_ge) h2 (abs_nonneg _) (by positivity)
                _ = (K' / ChenCore.t0) * |z - w| := by ring
          _ ≤ (K' / ChenCore.t0) * |z - w| := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              exact mul_le_of_le_one_left (by positivity) (by linarith)

private noncomputable def clippedBoxIntegral14 (N : ℕ) : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], Z => ∫ x in cutR i..cutR (i + 1), if x ≤ Z then (N : ℝ) ^ x / x else 0
  | i :: rest, Z => ∫ x in cutR i..cutR (i + 1),
      ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N rest (Z - x)

private lemma switchSliceIntegral14_measurable :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 14) → Measurable (switchSliceIntegral14 v) := by
  intro v hne hv
  match v with
  | [] => exact absurd rfl hne
  | [i] =>
    simp only [switchSliceIntegral14]
    have hs : MeasurableSet {z : ℝ | cutR i ≤ z ∧ z ≤ cutR (i + 1)} :=
      (measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
    exact (measurable_const.div measurable_id).ite hs measurable_const
  | i :: j :: tl =>
    obtain ⟨K, hK, hLip⟩ := switchSliceIntegral14_lipschitz (i :: j :: tl) (by simp) hv
    have hcont : Continuous (switchSliceIntegral14 (i :: j :: tl)) := by
      rw [Metric.continuous_iff]; intro z ε hε
      refine ⟨ε / K, div_pos hε hK, fun w hw => ?_⟩
      rw [Real.dist_eq] at hw ⊢
      have h2 : K * |w - z| < K * (ε / K) := mul_lt_mul_of_pos_left hw hK
      rw [mul_div_cancel₀ _ hK.ne'] at h2
      exact lt_of_le_of_lt (hLip w z) h2
    exact hcont.measurable

private lemma intervalIntegrable_rpow_mul_slice14 {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 14) {Z : ℝ} (hZ : 0 ≤ Z) :
    IntervalIntegrable (fun z => (N : ℝ) ^ z * switchSliceIntegral14 v z) volume 0 Z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZ]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmeas : Measurable (fun z : ℝ => (N : ℝ) ^ z * switchSliceIntegral14 v z) :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').measurable.mul
      (switchSliceIntegral14_measurable v hne hv)
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((N : ℝ) ^ Z * (1 / ChenCore.t0) ^ v.length) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hsb := switchSliceIntegral14_basic v hne hv z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) hsb.1)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 hz.2) hsb.2.1 hsb.1 (Real.rpow_nonneg hNpos.le _)

private lemma clippedBoxIntegral14_zero_of_nonpos {N : ℕ} :
    ∀ (v : List ℕ) (_hv : ∀ i ∈ v, i < 14) {Z : ℝ}, Z ≤ 0 → clippedBoxIntegral14 N v Z = 0 := by
  intro v; induction v with
  | nil => intro _ _ _; rfl
  | cons i rest ih =>
    intro hv Z hZ
    have hi_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
    have hi_lt : cutR i < cutR (i + 1) := cutR_lt_succ (hv i List.mem_cons_self)
    have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
    cases rest with
    | nil =>
      simp only [clippedBoxIntegral14]
      have heq0 : Set.EqOn (fun x => if x ≤ Z then (N : ℝ) ^ x / x else 0) (fun _ => 0)
          (Set.uIcc (cutR i) (cutR (i + 1))) := fun x hx => by
        rw [Set.uIcc_of_le hi_lt.le] at hx; simp [show ¬ x ≤ Z by linarith [hx.1]]
      rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
    | cons j tl =>
      simp only [clippedBoxIntegral14]
      have hrest : ∀ x ∈ j :: tl, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      have heq0 : Set.EqOn (fun x => ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N (j :: tl) (Z - x))
          (fun _ => 0) (Set.uIcc (cutR i) (cutR (i + 1))) := fun x hx => by
        rw [Set.uIcc_of_le hi_lt.le] at hx; dsimp only; rw [ih hrest (by linarith [hx.1]), mul_zero]
      rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

private theorem clippedBoxIntegral14_eq_integral_slice {N : ℕ} (hN : 1 ≤ N) :
    ∀ v : List ℕ, v ≠ [] → (∀ i ∈ v, i < 14) → ∀ Z : ℝ, 0 ≤ Z →
      clippedBoxIntegral14 N v Z = ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * switchSliceIntegral14 v z := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  intro v; induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv Z hZ
    have hi14 : i < 14 := hv i List.mem_cons_self
    have hi_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
    have hi_lt : cutR i < cutR (i + 1) := cutR_lt_succ hi14
    have hi_pos : 0 < cutR i := lt_of_lt_of_le ht0_pos hi_lo
    cases rest with
    | nil =>
      simp only [clippedBoxIntegral14, switchSliceIntegral14]
      rw [intervalIntegral.integral_of_le hi_lt.le, intervalIntegral.integral_of_le hZ]
      have hL : (∫ x in Set.Ioc (cutR i) (cutR (i + 1)), if x ≤ Z then (N : ℝ) ^ x / x else 0) =
          ∫ x in Set.Ioc (cutR i) (cutR (i + 1)) ∩ Set.Iic Z, (N : ℝ) ^ x / x := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Iic]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => by simp [Set.indicator]
      have hR : (∫ z in Set.Ioc (0 : ℝ) Z,
          (N : ℝ) ^ z * (if cutR i ≤ z ∧ z ≤ cutR (i + 1) then 1 / z else 0)) =
          ∫ z in Set.Ioc (0 : ℝ) Z ∩ Set.Icc (cutR i) (cutR (i + 1)), (N : ℝ) ^ z / z := by
        rw [← MeasureTheory.setIntegral_indicator measurableSet_Icc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
        by_cases h : cutR i ≤ z ∧ z ≤ cutR (i + 1) <;> simp [h, div_eq_mul_inv]
      rw [hL, hR]
      refine MeasureTheory.setIntegral_congr_set ?_
      refine MeasureTheory.ae_iff.mpr
        (measure_mono_null (fun x hx => ?_) (by simp : volume ({cutR i} : Set ℝ) = 0))
      by_contra hne
      have hne' : x ≠ cutR i := by simpa using hne
      apply hx
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨by linarith, h3⟩, ⟨h1.le, h2⟩⟩,
        fun ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨lt_of_le_of_ne h3 (Ne.symm hne'), h4⟩, h2⟩⟩
    | cons j tl =>
      have hne' : j :: tl ≠ [] := List.cons_ne_nil j tl
      have hrest : ∀ x ∈ j :: tl, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      let H : ℝ → ℝ → ℝ := fun z x => ((N : ℝ) ^ z / x) * switchSliceIntegral14 (j :: tl) (z - x)
      have hR_eq : (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * switchSliceIntegral14 (i :: j :: tl) z) =
          ∫ z in Set.Ioc (0 : ℝ) Z, ∫ x in Set.Ioc (cutR i) (cutR (i + 1)), H z x := by
        rw [intervalIntegral.integral_of_le hZ]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
        simp only [switchSliceIntegral14]
        rw [intervalIntegral.integral_of_le hi_lt.le, ← MeasureTheory.integral_const_mul]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ => by dsimp [H]; ring
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) Z)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (cutR i) (cutR (i + 1)))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      have hH_int : Integrable (Function.uncurry H)
          ((volume.restrict (Set.Ioc (0 : ℝ) Z)).prod
           (volume.restrict (Set.Ioc (cutR i) (cutR (i + 1))))) := by
        have hmeas_H : Measurable (Function.uncurry H) :=
          (((continuous_const.rpow continuous_fst fun _ => Or.inl hNpos.ne').measurable).div measurable_snd).mul
            ((switchSliceIntegral14_measurable (j :: tl) hne' hrest).comp (measurable_fst.sub measurable_snd))
        refine Integrable.of_bound hmeas_H.aestronglyMeasurable
          ((N : ℝ) ^ Z * (1 / ChenCore.t0) ^ ((j :: tl).length + 1)) ?_
        rw [MeasureTheory.Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        rcases hp with ⟨hzp, hxp⟩
        rw [Real.norm_eq_abs]; dsimp [Function.uncurry, H]
        have hsb := switchSliceIntegral14_basic (j :: tl) hne' hrest (p.1 - p.2)
        have hxp_ge : ChenCore.t0 ≤ p.2 := hi_lo.trans hxp.1.le
        have hxp_pos : 0 < p.2 := lt_of_lt_of_le ht0_pos hxp_ge
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) hxp_pos.le) hsb.1)]
        have hdiv : (N : ℝ) ^ p.1 / p.2 ≤ (N : ℝ) ^ Z * (1 / ChenCore.t0) := by
          rw [div_eq_mul_inv, one_div]
          exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hzp.2)
            (inv_anti₀ ht0_pos hxp_ge) (by positivity) (Real.rpow_nonneg hNpos.le _)
        calc (N : ℝ) ^ p.1 / p.2 * switchSliceIntegral14 (j :: tl) (p.1 - p.2)
            ≤ ((N : ℝ) ^ Z * (1 / ChenCore.t0)) * (1 / ChenCore.t0) ^ (j :: tl).length :=
              mul_le_mul hdiv hsb.2.1 hsb.1 (by positivity)
          _ = (N : ℝ) ^ Z * (1 / ChenCore.t0) ^ ((j :: tl).length + 1) := by rw [pow_succ']; ring
      rw [hR_eq, MeasureTheory.integral_integral_swap hH_int]
      simp only [clippedBoxIntegral14]; rw [intervalIntegral.integral_of_le hi_lt.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hinner : (∫ z in Set.Ioc (0 : ℝ) Z, H z x) =
          ((N : ℝ) ^ x / x) * ∫ w in (-x)..(Z - x), (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w := by
        rw [← intervalIntegral.integral_of_le hZ]
        have hfac : ∀ z : ℝ, H z x =
            ((N : ℝ) ^ x / x) * ((N : ℝ) ^ (z - x) * switchSliceIntegral14 (j :: tl) (z - x)) := fun z => by
          dsimp [H]
          have hpow : (N : ℝ) ^ x * (N : ℝ) ^ (z - x) = (N : ℝ) ^ z := by
            rw [← Real.rpow_add hNpos, add_sub_cancel]
          rw [← hpow]; ring
        simp_rw [hfac, intervalIntegral.integral_const_mul]
        apply congrArg (((N : ℝ) ^ x / x) * ·)
        simpa [zero_sub] using intervalIntegral.integral_comp_sub_right
          (fun w => (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w) x (a := (0 : ℝ)) (b := Z)
      rw [hinner]
      apply congrArg (((N : ℝ) ^ x / x) * ·)
      have hx_pos : 0 < x := lt_of_lt_of_le hi_pos hx.1.le
      by_cases hZx : 0 ≤ Z - x
      · rw [ih hne' hrest (Z - x) hZx]
        have heq0 : Set.EqOn (fun w => (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w)
            (fun _ => 0) (Set.uIcc (-x) 0) := fun w hw => by
          rw [Set.uIcc_of_le (by linarith)] at hw; dsimp only
          rw [(switchSliceIntegral14_basic (j :: tl) hne' hrest w).2.2 hw.2, mul_zero]
        have hzero : ∫ w in (-x)..(0 : ℝ), (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w = 0 := by
          rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]
        have hint_neg : IntervalIntegrable
            (fun w => (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w) volume (-x) 0 :=
          intervalIntegrable_const.congr fun w hw => (heq0 (Set.uIoc_subset_uIcc hw)).symm
        have hadj := intervalIntegral.integral_add_adjacent_intervals hint_neg
          (intervalIntegrable_rpow_mul_slice14 hN hne' hrest hZx)
        linarith
      · push Not at hZx
        rw [clippedBoxIntegral14_zero_of_nonpos (j :: tl) hrest hZx.le]
        have heq0 : Set.EqOn (fun w => (N : ℝ) ^ w * switchSliceIntegral14 (j :: tl) w)
            (fun _ => 0) (Set.uIcc (-x) (Z - x)) := fun w hw => by
          rw [Set.uIcc_of_le (by linarith)] at hw; dsimp only
          rw [(switchSliceIntegral14_basic (j :: tl) hne' hrest w).2.2 (by linarith [hw.2]), mul_zero]
        rw [intervalIntegral.integral_congr heq0, intervalIntegral.integral_zero]

private lemma clippedBoxIntegral14_nonneg_and_mono {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 14) :
    (∀ Z : ℝ, 0 ≤ clippedBoxIntegral14 N v Z) ∧
    (∀ Z₁ Z₂ : ℝ, Z₁ ≤ Z₂ → clippedBoxIntegral14 N v Z₁ ≤ clippedBoxIntegral14 N v Z₂) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnn : ∀ Z : ℝ, 0 ≤ clippedBoxIntegral14 N v Z := fun Z => by
    by_cases hZ : 0 ≤ Z
    · rw [clippedBoxIntegral14_eq_integral_slice hN v hne hv Z hZ]
      exact intervalIntegral.integral_nonneg hZ fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (switchSliceIntegral14_basic v hne hv z).1
    · rw [clippedBoxIntegral14_zero_of_nonpos v hv (le_of_not_ge hZ)]
  refine ⟨hnn, fun Z₁ Z₂ h12 => ?_⟩
  by_cases h1 : 0 ≤ Z₁
  · have h2 : 0 ≤ Z₂ := h1.trans h12
    rw [clippedBoxIntegral14_eq_integral_slice hN v hne hv Z₁ h1,
      clippedBoxIntegral14_eq_integral_slice hN v hne hv Z₂ h2]
    have hi_mid : IntervalIntegrable
        (fun z => (N : ℝ) ^ z * switchSliceIntegral14 v z) volume Z₁ Z₂ :=
      (intervalIntegrable_rpow_mul_slice14 hN hne hv h2).mono_set
        (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le h2]; exact ⟨h1, h12⟩) Set.right_mem_uIcc)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_rpow_mul_slice14 hN hne hv h1) hi_mid
    have hmid_nn : 0 ≤ ∫ z in Z₁..Z₂, (N : ℝ) ^ z * switchSliceIntegral14 v z :=
      intervalIntegral.integral_nonneg h12 fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (switchSliceIntegral14_basic v hne hv z).1
    linarith
  · rw [clippedBoxIntegral14_zero_of_nonpos v hv (le_of_not_ge h1)]; exact hnn Z₂

private lemma sum_integral_binCellRange14 {N i : ℕ} (_hi : i < 14) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume (cutR i) (cutR (i + 1))) :
    ∑ j ∈ binCellRange14 (gridScale N) i,
      ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), f x =
    ∫ x in cutR i..cutR (i + 1), f x := by
  let M := gridScale N
  let lo := cutAt i * M
  let hiN := cutAt (i + 1) * M
  have hlo_le : lo ≤ hiN := Nat.mul_le_mul_right M (cutAt_le_succ i)
  have hcut_eq : ∀ k : ℕ, ((cutAt k * M : ℕ) : ℝ) * gridStep N = cutR k := fun k => by
    unfold gridStep gridDiv; rw [cutR_eq_div]
    have hM0 : (gridScale N : ℝ) ≠ 0 := by have := gridScale_pos N; positivity
    dsimp [M]; push_cast; field_simp [hM0]
  have haux : ∀ n : ℕ, lo + n ≤ hiN →
      ∑ j ∈ Finset.Ico lo (lo + n),
        ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), f x =
      ∫ x in ((lo : ℝ) * gridStep N)..(((lo + n : ℕ) : ℝ) * gridStep N), f x := by
    intro n; induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnot, ih (by omega), add_comm]
      have hstep := gridStep_pos N
      have hpt_mem : ∀ m : ℕ, lo ≤ m → m ≤ hiN →
          (m : ℝ) * gridStep N ∈ Set.uIcc (cutR i) (cutR (i + 1)) := fun m hm1 hm2 => by
        rw [← hcut_eq i, ← hcut_eq (i + 1),
          Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo_le) hstep.le)]
        exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast hm1) hstep.le,
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm2) hstep.le⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf.mono_set (Set.uIcc_subset_uIcc (hpt_mem lo le_rfl hlo_le) (hpt_mem (lo + k) (by omega) (by omega))))
        (hf.mono_set (Set.uIcc_subset_uIcc (hpt_mem (lo + k) (by omega) (by omega))
          (hpt_mem (lo + (k + 1)) (by omega) hk)))
      simpa [Nat.add_assoc] using hadj
  have hres := haux (hiN - lo) (by omega)
  rw [Nat.add_sub_cancel' hlo_le] at hres
  unfold binCellRange14; dsimp [lo, hiN, M] at hres
  rw [hres, hcut_eq i, hcut_eq (i + 1)]

private lemma intervalIntegrable_rpow_div_mul_clipped14 {N : ℕ} (hN : 1 ≤ N)
    {v : List ℕ} (hne : v ≠ []) (hv : ∀ i ∈ v, i < 14) {a b Z : ℝ}
    (ha : ChenCore.t0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun x => ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N v (Z - x)) volume a b := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hcm := clippedBoxIntegral14_nonneg_and_mono hN hne hv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hmono_c : Monotone (clippedBoxIntegral14 N v) := fun _ _ h => hcm.2 _ _ h
  have hmeas : Measurable (fun x : ℝ => ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N v (Z - x)) :=
    (((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').measurable).div measurable_id).mul
      (hmono_c.measurable.comp (measurable_const.sub measurable_id))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (((N : ℝ) ^ (1 : ℝ) / ChenCore.t0) * clippedBoxIntegral14 N v Z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx_ge : ChenCore.t0 ≤ x := ha.trans hx.1.le
  have hx_le1 : x ≤ 1 := hx.2.trans hb
  have hdiv : (N : ℝ) ^ x / x ≤ (N : ℝ) ^ (1 : ℝ) / ChenCore.t0 :=
    div_le_div₀ (Real.rpow_nonneg hNpos.le _)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hx_le1) ht0_pos hx_ge
  have hc_le : clippedBoxIntegral14 N v (Z - x) ≤ clippedBoxIntegral14 N v Z := hcm.2 _ _ (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _)
    (lt_of_lt_of_le ht0_pos hx_ge).le) (hcm.1 _))]
  exact mul_le_mul hdiv hc_le (hcm.1 _) (by positivity)

private theorem sum_boxMassIntegral_le_clipped14 {N : ℕ} (hN : 1 ≤ N) :
    ∀ (v : List ℕ), v ≠ [] → (∀ i ∈ v, i < 14) → ∀ budget : ℕ,
      ∑ r ∈ switchBoxesBudget14 (gridScale N) v budget,
        (r.map (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
          (N : ℝ) ^ x / x)).prod ≤
      clippedBoxIntegral14 N v (((budget + v.length : ℕ) : ℝ) * gridStep N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hstep := gridStep_pos N
  intro v; induction v with
  | nil => intro hne; exact absurd rfl hne
  | cons i rest ih =>
    intro _ hv budget
    have hi14 : i < 14 := hv i List.mem_cons_self
    have hi_lo : ChenCore.t0 ≤ cutR i := cutR_ge_t0 i
    have hi_lt : cutR i < cutR (i + 1) := cutR_lt_succ hi14
    have hi_hi : cutR (i + 1) ≤ 1 := cutR_le_one (i + 1)
    have hcont_rpow_div : ContinuousOn (fun x : ℝ => (N : ℝ) ^ x / x)
        (Set.Icc (cutR i) (cutR (i + 1))) := fun x hx => by
      have hx0 : x ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) hx.1).ne'
      exact ((Continuous.continuousAt (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne')).div
        continuousAt_id hx0).continuousWithinAt
    have hcell_sub : ∀ j ∈ binCellRange14 (gridScale N) i,
        Set.Icc ((j : ℝ) * gridStep N) (((j + 1 : ℕ) : ℝ) * gridStep N) ⊆
          Set.Icc (cutR i) (cutR (i + 1)) := fun j hj => by
      have hjI := Finset.mem_Ico.mp hj
      have hcut_eq : ∀ k : ℕ, ((cutAt k * gridScale N : ℕ) : ℝ) * gridStep N = cutR k := fun k => by
        unfold gridStep gridDiv; rw [cutR_eq_div]
        have hM0 : (gridScale N : ℝ) ≠ 0 := by have := gridScale_pos N; positivity
        push_cast; field_simp
      intro x hx
      exact ⟨by rw [← hcut_eq i]; exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hjI.1) hstep.le).trans hx.1,
        by rw [← hcut_eq (i + 1)]; exact hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hjI.2) hstep.le)⟩
    cases rest with
    | nil =>
      rw [sum_switchBoxesBudget14_cons]
      have hfilt_le :
          ∑ j ∈ (binCellRange14 (gridScale N) i).filter (fun j => j ≤ budget),
            ∑ tl ∈ switchBoxesBudget14 (gridScale N) [] (budget - j),
              ((j :: tl).map (fun k : ℕ => ∫ x in ((k : ℝ) * gridStep N)..(((k + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod ≤
          ∑ j ∈ binCellRange14 (gridScale N) i,
            ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
              if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0 := by
        have hinner : ∀ j ∈ (binCellRange14 (gridScale N) i).filter (fun j => j ≤ budget),
            (∑ tl ∈ switchBoxesBudget14 (gridScale N) [] (budget - j),
              ((j :: tl).map (fun k : ℕ => ∫ x in ((k : ℝ) * gridStep N)..(((k + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) =
            ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
              if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0 := fun j hj => by
          have hj_le : j ≤ budget := (Finset.mem_filter.mp hj).2
          have hbox0 : switchBoxesBudget14 (gridScale N) [] (budget - j) = {[]} := by
            ext l; simp only [switchBoxesBudget14, rawBoxGrid14, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => by subst h; simp⟩
          rw [hbox0, Finset.sum_singleton]
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          refine intervalIntegral.integral_congr fun x hx => ?_
          have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
          rw [Set.uIcc_of_le hle] at hx
          have hxZ : x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N :=
            hx.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ budget + 1)) hstep.le)
          simp only [hxZ, ↓reduceIte]
        rw [Finset.sum_congr rfl hinner]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => ?_
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
        refine intervalIntegral.integral_nonneg hle fun x hx => ?_
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj hx).1
        split_ifs
        · exact div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le
        · exact le_rfl
      have hint_ind : IntervalIntegrable
          (fun x => if x ≤ ((budget + 1 : ℕ) : ℝ) * gridStep N then (N : ℝ) ^ x / x else 0)
          volume (cutR i) (cutR (i + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hi_lt.le]
        have h1 := ((hcont_rpow_div.integrableOn_Icc (μ := volume)).mono_set
            Set.Ioc_subset_Icc_self).indicator
          (measurableSet_Iic (a := ((budget + 1 : ℕ) : ℝ) * gridStep N))
        exact h1.congr_fun (fun x _ => by simp [Set.indicator]) measurableSet_Ioc
      simpa only [clippedBoxIntegral14, List.length_singleton] using
        hfilt_le.trans_eq (sum_integral_binCellRange14 hi14 _ hint_ind)
    | cons k tl =>
      have hne' : k :: tl ≠ [] := List.cons_ne_nil k tl
      have hrest : ∀ x ∈ k :: tl, x < 14 := fun x hx => hv x (List.mem_cons_of_mem i hx)
      have hcm := clippedBoxIntegral14_nonneg_and_mono hN hne' hrest
      rw [sum_switchBoxesBudget14_cons]
      have hZ_eq : ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N =
          ((budget + 1 + (k :: tl).length : ℕ) : ℝ) * gridStep N := by
        congr 1; simp only [List.length_cons]; push_cast; ring
      have hterm_le : ∀ j ∈ (binCellRange14 (gridScale N) i).filter (fun j => j ≤ budget),
          (∑ r_tl ∈ switchBoxesBudget14 (gridScale N) (k :: tl) (budget - j),
            ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
              (N : ℝ) ^ x / x)).prod) ≤
          ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
            ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N (k :: tl)
              (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) := by
        intro j hj
        have hj_bin : j ∈ binCellRange14 (gridScale N) i := (Finset.mem_filter.mp hj).1
        have hj_le : j ≤ budget := (Finset.mem_filter.mp hj).2
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
        have hfact :
            (∑ r_tl ∈ switchBoxesBudget14 (gridScale N) (k :: tl) (budget - j),
              ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) =
            (∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x) *
            (∑ r_tl ∈ switchBoxesBudget14 (gridScale N) (k :: tl) (budget - j),
              (r_tl.map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                (N : ℝ) ^ x / x)).prod) := by
          simp only [List.map_cons, List.prod_cons, Finset.mul_sum]
        rw [hfact]
        have hInt_nn : 0 ≤ ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x :=
          intervalIntegral.integral_nonneg hle fun x hx =>
            div_nonneg (Real.rpow_nonneg hNpos.le _)
              (lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj_bin hx).1).le
        have hstep1 := (mul_le_mul_of_nonneg_left (ih hne' hrest (budget - j)) hInt_nn).trans_eq
          (intervalIntegral.integral_mul_const _ _).symm
        have hint_L := ((hcont_rpow_div.mono (hcell_sub j hj_bin)).intervalIntegrable_of_Icc
          (μ := volume) hle).mul_const
          (clippedBoxIntegral14 N (k :: tl) (((budget - j + (k :: tl).length : ℕ) : ℝ) * gridStep N))
        have hsub_ends := hcell_sub j hj_bin
        have hint_R := intervalIntegrable_rpow_div_mul_clipped14 hN hne' hrest
          (hi_lo.trans (hsub_ends ⟨le_rfl, hle⟩).1) hle ((hsub_ends ⟨hle, le_rfl⟩).2.trans hi_hi)
          (Z := ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N)
        refine hstep1.trans (intervalIntegral.integral_mono_on hle hint_L hint_R fun x hx => ?_)
        have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hsub_ends hx).1
        refine mul_le_mul_of_nonneg_left (hcm.2 _ _ ?_) (div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le)
        rw [hZ_eq]
        have hsub_cast : ((budget - j + (k :: tl).length : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ) =
            ((budget + 1 + (k :: tl).length : ℕ) : ℝ) := by
          exact_mod_cast (by omega : budget - j + (k :: tl).length + (j + 1) = budget + 1 + (k :: tl).length)
        have hmul_step := congrArg (· * gridStep N) hsub_cast
        rw [add_mul] at hmul_step; linarith [hx.2]
      have hfull_int := intervalIntegrable_rpow_div_mul_clipped14 hN hne' hrest hi_lo hi_lt.le hi_hi
        (Z := ((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N)
      calc ∑ j ∈ (binCellRange14 (gridScale N) i).filter (fun j => j ≤ budget),
              ∑ r_tl ∈ switchBoxesBudget14 (gridScale N) (k :: tl) (budget - j),
                ((j :: r_tl).map (fun m : ℕ => ∫ x in ((m : ℝ) * gridStep N)..(((m + 1 : ℕ) : ℝ) * gridStep N),
                  (N : ℝ) ^ x / x)).prod
          ≤ ∑ j ∈ (binCellRange14 (gridScale N) i).filter (fun j => j ≤ budget),
              ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
                ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N (k :: tl)
                  (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ j ∈ binCellRange14 (gridScale N) i,
              ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
                ((N : ℝ) ^ x / x) * clippedBoxIntegral14 N (k :: tl)
                  (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N - x) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ => ?_
            have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by push_cast; nlinarith
            refine intervalIntegral.integral_nonneg hle fun x hx => ?_
            have hx_pos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le ht0_pos hi_lo) (hcell_sub j hj hx).1
            exact mul_nonneg (div_nonneg (Real.rpow_nonneg hNpos.le _) hx_pos.le) (hcm.1 _)
        _ = clippedBoxIntegral14 N (i :: k :: tl) (((budget + (i :: k :: tl).length : ℕ) : ℝ) * gridStep N) :=
            sum_integral_binCellRange14 hi14 _ hfull_int

private lemma integral_rpow_le14 {N : ℕ} (hN : 2 ≤ N) {Z : ℝ} (_hZ : 0 ≤ Z) :
    ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z ≤ (N : ℝ) ^ Z / Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) Z,
      HasDerivAt (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t) / Real.log (N : ℝ)) ((N : ℝ) ^ z) z := fun z _ => by
    have h1 : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) z := by
      simpa using (hasDerivAt_id z).const_mul (Real.log (N : ℝ))
    refine (h1.exp.div_const (Real.log (N : ℝ))).congr_deriv ?_
    rw [Real.rpow_def_of_pos hNpos]; field_simp [hL.ne']
  have hint : IntervalIntegrable (fun z : ℝ => (N : ℝ) ^ z) volume 0 Z :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').intervalIntegrable 0 Z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero,
    ← Real.rpow_def_of_pos hNpos]
  linarith [show 0 < 1 / Real.log (N : ℝ) by positivity]

private lemma integral_rpow_mul_one_sub_le14 {N : ℕ} (hN : 2 ≤ N) :
    ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * (1 - z) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  let F : ℝ → ℝ := fun t => ((1 - t) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2) *
    Real.exp (Real.log (N : ℝ) * t)
  have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) (1 : ℝ), HasDerivAt F ((N : ℝ) ^ z * (1 - z)) z := fun z _ => by
    have hd1 : HasDerivAt (fun t : ℝ => (1 - t) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2)
        (-1 / Real.log (N : ℝ)) z := by
      have h0 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
        (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      simpa using (h0.div_const (Real.log (N : ℝ))).add_const (1 / (Real.log (N : ℝ)) ^ 2)
    have hd2 : HasDerivAt (fun t : ℝ => Real.exp (Real.log (N : ℝ) * t))
        (Real.exp (Real.log (N : ℝ) * z) * Real.log (N : ℝ)) z := by
      have h0 : HasDerivAt (fun t : ℝ => Real.log (N : ℝ) * t) (Real.log (N : ℝ)) z := by
        simpa using (hasDerivAt_id z).const_mul (Real.log (N : ℝ))
      exact h0.exp
    refine (hd1.mul hd2).congr_deriv ?_
    rw [Real.rpow_def_of_pos hNpos]; field_simp [hL.ne']; ring
  have hint : IntervalIntegrable (fun z : ℝ => (N : ℝ) ^ z * (1 - z)) volume 0 1 :=
    ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
      (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [mul_one, mul_zero, Real.exp_zero, Real.exp_log hNpos]
  have h1 : 0 ≤ (1 - (0 : ℝ)) / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2 := by positivity
  ring_nf at h1 ⊢; linarith

private theorem switch_box_total_mass14_asymp (v : List ℕ) (hv : v ∈ allSwitchOccs14)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      switchBoxTotalMass14 N v ≤ (switchOccJ14 v + η) * (N : ℝ) / Real.log (N : ℝ) := by
  have hmem := mem_allSwitchOccs14_props hv
  have hne : v ≠ [] := by intro h; subst h; simp at hmem
  have hv14 : ∀ i ∈ v, i < 14 := hmem.2.2
  have ht0_pos : 0 < ChenCore.t0 := by unfold ChenCore.t0; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_lip, hKlip, hLip⟩ := switchSliceIntegral14_lipschitz v hmem.1 hv14
  let A_pnt : ℝ := (15 * (gridB + 1) + 2 : ℕ)
  have hApnt_pos : 0 < A_pnt := by dsimp [A_pnt]; positivity
  obtain ⟨C_pnt, hCpnt, hPNT_ev⟩ := PrimeBV.pnt_li2_error A_pnt hApnt_pos
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hPNT_ev
  obtain ⟨C_v, hCv, hcnt_ev⟩ := switch_box14_count_polylog v hv
  let C₁ : ℝ := 2 * C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) + 1
  let C_err : ℝ := C_v * ((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)
  have hN_cast : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hN_t02 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (ChenCore.t0 / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < ChenCore.t0 / 2)).comp hN_cast
  have hlog_atTop : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_cast
  have hPNT_small : ∀ᶠ N : ℕ in Filter.atTop,
      (2 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt ≤ (N : ℝ) ^ ChenCore.t0 := by
    have h1 := hN_cast.eventually (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A_pnt
      (by positivity : (0 : ℝ) < ChenCore.t0 / 2))
    filter_upwards [Filter.eventually_ge_atTop 2, h1, hN_t02.eventually_ge_atTop (2 / Real.log 2)] with N _ hL h2
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hsq]; exact mul_le_mul h2 hL (by positivity) (by positivity)
  have hε_le1 : ∀ᶠ N : ℕ in Filter.atTop, (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt) ≤ 1 := by
    have ht : Filter.Tendsto (fun N : ℕ => (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hApnt_pos).comp hlog_atTop).const_mul (C₁ / 2)
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with N h; exact h.le
  have htail_small : ∀ᶠ N : ℕ in Filter.atTop, C_err / Real.log (N : ℝ) ≤ η / 3 := by
    filter_upwards [(tendsto_const_nhds.div_atTop hlog_atTop).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  have hlip_small : ∀ᶠ N : ℕ in Filter.atTop,
      K_lip / Real.log (N : ℝ) + 450 * K_lip / (Real.log (N : ℝ)) ^ 2 ≤ η / 3 := by
    have ht1 : Filter.Tendsto (fun N : ℕ => K_lip / Real.log (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_atTop
    have ht2 : Filter.Tendsto (fun N : ℕ => 450 * K_lip / (Real.log (N : ℝ)) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_atTop)
    have htsum := ht1.add ht2; rw [add_zero] at htsum
    filter_upwards [htsum.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  have hexp_small : ∀ᶠ N : ℕ in Filter.atTop,
      switchOccJ14 v * (Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) - 1) ≤ η / 3 := by
    have ht0 : Filter.Tendsto (fun N : ℕ => (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_atTop)
    have hte : Filter.Tendsto (fun N : ℕ =>
        switchOccJ14 v * (Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) - 1))
        Filter.atTop (nhds 0) := by
      simpa using (((Real.continuous_exp.tendsto 0).comp ht0).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (switchOccJ14 v)
    filter_upwards [hte.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 3))] with N h; exact h.le
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 2)),
    hN_t02.eventually_ge_atTop (max X₀ 4), hcnt_ev, hPNT_small, hε_le1, htail_small, hlip_small,
    hexp_small] with N hNe hNt02 hcntN hPNTs hε1 htail hlip hexp
  have hNeR : Real.exp 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hN2 : 2 ≤ N := by
    exact_mod_cast ((by linarith [Real.add_one_le_exp (2 : ℝ)] : (2 : ℝ) ≤ Real.exp 2).trans hNeR)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNeR; rwa [Real.log_exp] at h
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hfact_pos : (0 : ℝ) < (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  have hfact_ge1 : (1 : ℝ) ≤ (occFact14 v : ℝ) := by exact_mod_cast occFact14_pos v
  have hslot_pnt : ∀ (i j : ℕ), i < 14 → j ∈ binCellRange14 (gridScale N) i →
      (((cellInterval N j).filter Nat.Prime).card : ℝ) ≤
        (∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x) +
        ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) * (2 * cellHiR N j) := by
    intro i j _ hj
    have hlo_t0 : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j := cellLoR_ge_t0_14 (by omega) hj
    have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hNt02_4 : (4 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) := (le_max_right X₀ 4).trans hNt02
    have hM1_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM1 N j : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hNt02_4 (by linarith only [hNt02_4] : 0 ≤ (N : ℝ) ^ (ChenCore.t0 / 2))
      have h2 : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ cellLoR N j := by linarith only [hmul, hsq, hlo_t0, hNt02_4]
      have hc : (N : ℝ) ^ (ChenCore.t0 / 2) + 1 ≤ (Nat.ceil (cellLoR N j) : ℝ) := h2.trans (Nat.le_ceil _)
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := by
        exact_mod_cast (by linarith only [hc, hNt02_4] : (1 : ℝ) ≤ (Nat.ceil (cellLoR N j) : ℝ))
      unfold cellM1; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith only [hc]
    have hlo_lt_hi : cellLoR N j < cellHiR N j := by
      unfold cellLoR cellHiR
      refine Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) ?_
      have hs := gridStep_pos N; push_cast; linarith
    have hlo_pos : 0 < cellLoR N j := Real.rpow_pos_of_pos hNpos _
    have hM1_le_lo : (cellM1 N j : ℝ) ≤ cellLoR N j := by
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.ceil_eq_zero.mp h0; linarith
      by_contra hgt; push Not at hgt; unfold cellM1 at hgt
      have := Nat.ceil_le.mpr hgt.le; omega
    have hM1_ge_sub1 : cellLoR N j - 1 ≤ (cellM1 N j : ℝ) := by
      have hc1 : 1 ≤ Nat.ceil (cellLoR N j) := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have := Nat.ceil_eq_zero.mp h0; linarith
      unfold cellM1; rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil (cellLoR N j)]
    have hM1_le_M2 : cellM1 N j ≤ cellM2 N j := Nat.le_floor (hM1_le_lo.trans hlo_lt_hi.le)
    have hM2_le_hi : (cellM2 N j : ℝ) ≤ cellHiR N j := Nat.floor_le (Real.rpow_nonneg hNpos.le _)
    have hM2_ge : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ (cellM2 N j : ℝ) := hM1_ge.trans (by exact_mod_cast hM1_le_M2)
    have hM1_ge2 : (2 : ℝ) ≤ (cellM1 N j : ℝ) := by linarith
    have hM2_ge2 : (2 : ℝ) ≤ (cellM2 N j : ℝ) := by linarith
    have hcard_eq : (((cellInterval N j).filter Nat.Prime).card : ℝ) =
        (((Finset.Icc 1 ⌊(cellM2 N j : ℝ)⌋₊).filter Nat.Prime).card : ℝ) -
        (((Finset.Icc 1 ⌊(cellM1 N j : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hIoc : (cellInterval N j).filter Nat.Prime =
          (Finset.Icc 1 (cellM2 N j)).filter Nat.Prime \ (Finset.Icc 1 (cellM1 N j)).filter Nat.Prime := by
        ext p; simp only [cellInterval, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_Icc]
        by_cases hp : p.Prime <;> simp [hp]; omega
      have hsub : (Finset.Icc 1 (cellM1 N j)).filter Nat.Prime ⊆ (Finset.Icc 1 (cellM2 N j)).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hM1_le_M2)
      rw [hIoc, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have hpnt_for : ∀ Y : ℝ, (N : ℝ) ^ (ChenCore.t0 / 2) ≤ Y → Y ≤ cellHiR N j →
        |(((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 Y| ≤
          C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      intro Y hY_ge hY_le
      have h1 := hX₀ Y ((le_max_left X₀ 4).trans (hNt02.trans hY_ge))
      have hlogY : (ChenCore.t0 / 2) * Real.log (N : ℝ) ≤ Real.log Y := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hY_ge; rwa [Real.log_rpow hNpos] at h
      have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (mul_pos (by positivity) hL_pos) hlogY
      have hrp : (Real.log Y) ^ (-A_pnt) ≤ (ChenCore.t0 / 2) ^ (-A_pnt) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
        rw [Real.rpow_neg hlogY_pos.le, Real.rpow_neg (by positivity), Real.rpow_neg hL_pos.le,
          ← mul_inv, ← Real.mul_rpow (by positivity) hL_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlogY hApnt_pos.le)
      calc |(((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ) - ChenCore.li2 Y|
          ≤ C_pnt * Y * (Real.log Y) ^ (-A_pnt) := h1
        _ ≤ C_pnt * cellHiR N j * ((ChenCore.t0 / 2) ^ (-A_pnt) * (Real.log (N : ℝ)) ^ (-A_pnt)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hY_le hCpnt.le) hrp (by positivity)
              (mul_nonneg hCpnt.le (Real.rpow_nonneg hNpos.le _))
        _ = C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by ring
    have hpnt2 := (abs_le.mp (hpnt_for (cellM2 N j : ℝ) hM2_ge hM2_le_hi)).2
    have hpnt1 := (abs_le.mp (hpnt_for (cellM1 N j : ℝ) hM1_ge (hM1_le_lo.trans hlo_lt_hi.le))).1
    have hli_M2 : ChenCore.li2 (cellM2 N j : ℝ) ≤ ChenCore.li2 (cellHiR N j) := by
      rw [PrimeBV.li2_eq_integral (hM2_ge2.trans hM2_le_hi), PrimeBV.li2_eq_integral hM2_ge2]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((PrimeBV.continuousOn_inv_log (by norm_num : (1 : ℝ) < 2)).intervalIntegrable_of_Icc (μ := volume) hM2_ge2)
        ((PrimeBV.continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc (μ := volume) hM2_le_hi)
      have hnn2 : 0 ≤ ∫ u in (cellM2 N j : ℝ)..(cellHiR N j), (Real.log u)⁻¹ :=
        intervalIntegral.integral_nonneg hM2_le_hi fun u hu => inv_nonneg.mpr (Real.log_nonneg (by linarith [hu.1]))
      linarith
    have hli_M1 : ChenCore.li2 (cellLoR N j) - ChenCore.li2 (cellM1 N j : ℝ) ≤ 1 / Real.log 2 :=
      (li2_sub_le_div_log_two14 hM1_ge2 hM1_le_lo).trans
        (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)
    have h1_log2 : 1 / Real.log 2 ≤ cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h1 : (1 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt ≤
          (2 / Real.log 2) * (Real.log (N : ℝ)) ^ A_pnt :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hlog2_pos.le) (by positivity)
      exact (h1.trans hPNTs).trans (hlo_t0.trans hlo_lt_hi.le)
    have hj_pos : 0 < (j : ℝ) * gridStep N := by
      have hlo := (Finset.mem_Ico.mp hj).1
      have hj1 : 1 ≤ j := le_trans
        (by simpa using Nat.mul_le_mul (cutAt_pos i) (gridScale_pos N)) hlo
      exact mul_pos (by exact_mod_cast (by omega : 0 < j)) (gridStep_pos N)
    have hj_le : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
      have hs := gridStep_pos N; push_cast; linarith
    have hli_int : ChenCore.li2 (cellHiR N j) - ChenCore.li2 (cellLoR N j) =
        ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x :=
      li2_sub_eq_integral_rpow14 hN2 hj_pos hj_le (hM1_ge2.trans hM1_le_lo)
    rw [hcard_eq, ← hli_int]
    have hring : ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) * (2 * cellHiR N j) =
        2 * (C_pnt * (ChenCore.t0 / 2) ^ (-A_pnt) * cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt)) +
        cellHiR N j * (Real.log (N : ℝ)) ^ (-A_pnt) := by dsimp [C₁]; ring
    linarith
  have hbox_step : ∀ r ∈ switchBoxes14 N v,
      (r.map (fun j : ℕ => (((cellInterval N j).filter Nat.Prime).card : ℝ))).prod ≤
      (r.map (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N),
        (N : ℝ) ^ x / x)).prod +
      (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
    intro r hr
    have hrraw : r ∈ rawBoxGrid14 (gridScale N) v := (Finset.mem_filter.mp hr).1
    have hrlen : r.length = v.length := rawBoxGrid14_length hrraw
    have hfa : List.Forall₂ (fun j i => j ∈ binCellRange14 (gridScale N) i) r v :=
      rawBoxGrid14_forall₂_binCellRange14.mp hrraw
    have hpert := list_prod_perturbation_le14
      (fun j : ℕ => (((cellInterval N j).filter Nat.Prime).card : ℝ))
      (fun j : ℕ => ∫ x in ((j : ℝ) * gridStep N)..(((j + 1 : ℕ) : ℝ) * gridStep N), (N : ℝ) ^ x / x)
      (fun j : ℕ => 2 * cellHiR N j)
      (ε := (C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt))
      (by dsimp [C₁]; positivity) hε1 r
      (fun _ _ => Nat.cast_nonneg _)
      (fun j hj => by
        have hj_pos : 0 < (j : ℝ) * gridStep N := lt_of_lt_of_le ht0_pos (box_coord_ge_t0_14 hv hr hj)
        have hle : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
          have := gridStep_pos N; push_cast; linarith
        exact intervalIntegral.integral_nonneg hle fun x hx =>
          div_nonneg (Real.rpow_nonneg hNpos.le _) (lt_of_lt_of_le hj_pos hx.1).le)
      (fun j hj => by
        obtain ⟨i, hi_mem, hji⟩ := forall₂_exists_right hfa hj
        exact hslot_pnt i j (hv14 i hi_mem) hji)
      (fun j hj => by
        have hj_pos : 0 < (j : ℝ) * gridStep N := lt_of_lt_of_le ht0_pos (box_coord_ge_t0_14 hv hr hj)
        have hlo_t0 : (N : ℝ) ^ ChenCore.t0 ≤ cellLoR N j :=
          Real.rpow_le_rpow_of_exponent_le hN1 (box_coord_ge_t0_14 hv hr hj)
        have hsq : (N : ℝ) ^ ChenCore.t0 = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
          rw [← Real.rpow_add hNpos]; congr 1; ring
        have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (ChenCore.t0 / 2) := (le_max_right X₀ 4).trans hNt02
        have hmul4 := mul_le_mul_of_nonneg_right h4 (by linarith only [h4] : 0 ≤ (N : ℝ) ^ (ChenCore.t0 / 2))
        have hlo2 : (2 : ℝ) ≤ cellLoR N j := by linarith only [hmul4, hsq, hlo_t0, h4]
        have hj_le : (j : ℝ) * gridStep N ≤ ((j + 1 : ℕ) : ℝ) * gridStep N := by
          have := gridStep_pos N; push_cast; linarith
        rw [← li2_sub_eq_integral_rpow14 hN2 hj_pos hj_le hlo2]
        have hhi_nn : 0 ≤ cellHiR N j := Real.rpow_nonneg hNpos.le _
        have hli_le : ChenCore.li2 (cellHiR N j) ≤ cellHiR N j / Real.log 2 := PrimeBV.li2_le_div_log_two hhi_nn
        have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hdiv2 : cellHiR N j / Real.log 2 ≤ 2 * cellHiR N j := by
          rw [div_le_iff₀ hlog2_pos]
          calc cellHiR N j = 2 * cellHiR N j * (1 / 2) := by ring
            _ ≤ 2 * cellHiR N j * Real.log 2 :=
                mul_le_mul_of_nonneg_left hlog2_half.le (by linarith only [hhi_nn])
        change ChenCore.li2 (cellHiR N j) - ChenCore.li2 (cellLoR N j) ≤ 2 * cellHiR N j
        linarith only [hli_le, hdiv2, PrimeBV.li2_nonneg (cellLoR N j)])
    have hprod2 : (r.map (fun j => 2 * cellHiR N j)).prod ≤ ((2 : ℝ) ^ 15 * 2) * (N : ℝ) := by
      have hfactor : ∀ l : List ℕ, (l.map (fun j => 2 * cellHiR N j)).prod =
          (2 : ℝ) ^ l.length * (l.map (cellHiR N)).prod := by
        intro l; induction l with
        | nil => simp
        | cons a t iht => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']; rw [iht]; ring
      rw [hfactor]
      have hmul := mul_le_mul
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := hmem.2.1; omega : r.length ≤ 15))
        (box_prod_cellHiR_le_two_mul14 N (by omega) hv hr)
        (List.prod_nonneg fun x hx => by
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Real.rpow_nonneg hNpos.le _)
        (by positivity)
      linarith
    have h2r : (2 : ℝ) ^ r.length - 1 ≤ (2 : ℝ) ^ 15 - 1 := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by have := hmem.2.1; omega : r.length ≤ 15)]
    have hprod_nn : 0 ≤ (r.map (fun j => 2 * cellHiR N j)).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have herr_le : ((2 : ℝ) ^ r.length - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
        (r.map (fun j => 2 * cellHiR N j)).prod ≤
        (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by
      calc ((2 : ℝ) ^ r.length - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
              (r.map (fun j => 2 * cellHiR N j)).prod
          ≤ ((2 : ℝ) ^ 15 - 1) * ((C₁ / 2) * (Real.log (N : ℝ)) ^ (-A_pnt)) *
              (((2 : ℝ) ^ 15 * 2) * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2r (by positivity)) hprod2 hprod_nn (by positivity)
        _ = (((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt) := by ring
    linarith
  let Z : ℝ := ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N
  have hsum_step : switchBoxTotalMass14 N v ≤
      clippedBoxIntegral14 N v Z / (occFact14 v : ℝ) +
      (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [switchBoxTotalMass14_eq_prod_sum N hv]
    have hsum1 := Finset.sum_le_sum hbox_step
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hclip := sum_boxMassIntegral_le_clipped14 (N := N) (by omega) v hne hv14 (gridDiv N - 1)
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have herr_sum : ((switchBoxes14 N v).card : ℝ) *
        ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt)) ≤
        (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
      calc ((switchBoxes14 N v).card : ℝ) *
              ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt))
          ≤ (C_v * (Real.log (N : ℝ)) ^ (15 * (gridB + 1))) *
              ((((2 : ℝ) ^ 15 - 1) * (C₁ / 2) * ((2 : ℝ) ^ 15 * 2)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A_pnt)) :=
            mul_le_mul_of_nonneg_right hcntN (by positivity)
        _ = C_err * (N : ℝ) * ((Real.log (N : ℝ)) ^ ((15 * (gridB + 1) : ℕ) : ℝ) *
              (Real.log (N : ℝ)) ^ (-A_pnt)) := by dsimp [C_err]; rw [Real.rpow_natCast]; ring
        _ = C_err * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_add hL_pos]; congr 2; dsimp [A_pnt]; push_cast; ring
        _ = (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) := by
            rw [Real.rpow_neg hL_pos.le, Real.rpow_two]; field_simp [hL_pos.ne']
    have hdiv1 := div_le_div_of_nonneg_right (hsum1.trans (add_le_add hclip herr_sum)) hfact_pos.le
    rw [add_div] at hdiv1
    have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
    have hdiv2 := div_le_self (show 0 ≤ (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) by positivity) hfact_ge1
    linarith
  have hZ_ge1 : 1 ≤ Z := by
    dsimp [Z]
    have h1 : gridDiv N ≤ gridDiv N - 1 + v.length := by have := gridDiv_pos N; have := hmem.1; omega
    calc (1 : ℝ) = (gridDiv N : ℝ) * gridStep N := (gridDiv_mul_step N).symm
      _ ≤ ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (gridStep_pos N).le
  have hZ_le : Z ≤ 1 + 15 * gridStep N := by
    dsimp [Z]
    have h1 : gridDiv N - 1 + v.length ≤ gridDiv N + 15 := by have := gridDiv_pos N; have := hmem.2.1; omega
    calc ((gridDiv N - 1 + v.length : ℕ) : ℝ) * gridStep N
        ≤ ((gridDiv N : ℝ) + 15) * gridStep N :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (gridStep_pos N).le
      _ = 1 + 15 * gridStep N := by rw [add_mul, gridDiv_mul_step N]
  have hstep_L : gridStep N ≤ 1 / (1000 * (Real.log (N : ℝ)) ^ 3) := by
    unfold gridStep gridDiv
    have h1 := gridScale_ge_log_pow N
    change (Real.log (N : ℝ)) ^ 3 ≤ (gridScale N : ℝ) at h1
    have h2 : (1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤ ((1000 * gridScale N : ℕ) : ℝ) := by push_cast; linarith
    exact one_div_le_one_div_of_le (by positivity) h2
  have hNZ : (N : ℝ) ^ Z ≤ (N : ℝ) * Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have h1 : (N : ℝ) ^ Z ≤ (N : ℝ) ^ (1 + 15 * gridStep N) := Real.rpow_le_rpow_of_exponent_le hN1 hZ_le
    rw [Real.rpow_add hNpos, Real.rpow_one, Real.rpow_def_of_pos hNpos (15 * gridStep N)] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hNpos.le)
    have h2 : Real.log (N : ℝ) * (15 * gridStep N) ≤
        Real.log (N : ℝ) * (15 * (1 / (1000 * (Real.log (N : ℝ)) ^ 3))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_L (by norm_num)) hL_pos.le
    refine h2.trans_eq ?_; field_simp [hL_pos.ne']
  have hNZ_le2N : (N : ℝ) ^ Z ≤ 2 * (N : ℝ) := by
    refine hNZ.trans ((mul_le_mul_of_nonneg_left ?_ hNpos.le).trans_eq (mul_comm _ _))
    have hle : (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ Real.log 2 := by
      have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hLsq : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
        rw [sq]; exact (mul_le_mul hL_ge2 hL_ge2 (by norm_num) hL_pos.le).trans_eq' (by norm_num)
      have hdiv : (15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (15 / 1000 : ℝ) / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLsq
      linarith only [hlog2_half, hdiv]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by norm_num))
  have hlip_bound : clippedBoxIntegral14 N v Z ≤
      switchSliceIntegral14 v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) +
      K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) := by
    rw [clippedBoxIntegral14_eq_integral_slice (by omega) v hne hv14 Z (by linarith)]
    have hdom_int : IntervalIntegrable
        (fun z => (N : ℝ) ^ z * (switchSliceIntegral14 v 1 + K_lip * |z - 1|)) volume 0 Z :=
      ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
        (continuous_const.add (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))))).intervalIntegrable 0 Z
    have hmono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ Z)
      (intervalIntegrable_rpow_mul_slice14 (by omega) hne hv14 (by linarith)) hdom_int
      fun z _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hLip z 1)).2]) (Real.rpow_nonneg hNpos.le _)
    have hsplit : ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * (switchSliceIntegral14 v 1 + K_lip * |z - 1|) =
        switchSliceIntegral14 v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) +
        K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) := by
      have hrw : ∀ z, (N : ℝ) ^ z * (switchSliceIntegral14 v 1 + K_lip * |z - 1|) =
          switchSliceIntegral14 v 1 * (N : ℝ) ^ z + K_lip * ((N : ℝ) ^ z * |z - 1|) := fun _ => by ring
      simp_rw [hrw]
      have hi1 : IntervalIntegrable (fun z : ℝ => switchSliceIntegral14 v 1 * (N : ℝ) ^ z) volume 0 Z :=
        (continuous_const.mul (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne')).intervalIntegrable 0 Z
      have hi2 : IntervalIntegrable (fun z : ℝ => K_lip * ((N : ℝ) ^ z * |z - 1|)) volume 0 Z :=
        (continuous_const.mul ((continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
          (continuous_abs.comp (continuous_id.sub continuous_const)))).intervalIntegrable 0 Z
      rw [intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have habs_int : ∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    have hc : Continuous (fun z : ℝ => (N : ℝ) ^ z * |z - 1|) :=
      (continuous_const.rpow continuous_id fun _ => Or.inl hNpos.ne').mul
        (continuous_abs.comp (continuous_id.sub continuous_const))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 1) (hc.intervalIntegrable (μ := volume) 1 Z)
    have h01 : ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * |z - 1| ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have heq : ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * |z - 1| =
          ∫ z in (0 : ℝ)..(1 : ℝ), (N : ℝ) ^ z * (1 - z) := by
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le zero_le_one] at hz
        rw [abs_of_nonpos (by linarith [hz.2]), neg_sub]
      rw [heq]; exact integral_rpow_mul_one_sub_le14 hN2
    have h1Z : ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤ 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
      have hle : ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1| ≤
          ∫ _z in (1 : ℝ)..Z, (2 * (N : ℝ)) * (15 * gridStep N) := by
        refine intervalIntegral.integral_mono_on hZ_ge1 (hc.intervalIntegrable 1 Z)
          intervalIntegrable_const fun z hz => ?_
        rw [abs_of_nonneg (by linarith [hz.1])]
        exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hN1 hz.2).trans hNZ_le2N)
          (by linarith [hz.2]) (by linarith [hz.1]) (by positivity)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hsq_step : (15 * gridStep N) * (15 * gridStep N) ≤ 225 / (Real.log (N : ℝ)) ^ 3 := by
        have hstep1 : gridStep N ≤ 1 / (Real.log (N : ℝ)) ^ 3 :=
          hstep_L.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_pos hL_pos 3]))
        have hstep2 : gridStep N ≤ 1 := by
          unfold gridStep gridDiv; have := gridScale_pos N
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 1000 * gridScale N)) (by positivity)
        calc (15 * gridStep N) * (15 * gridStep N) = 225 * (gridStep N * gridStep N) := by ring
          _ ≤ 225 * ((1 / (Real.log (N : ℝ)) ^ 3) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hstep1 hstep2 (gridStep_pos N).le (by positivity)) (by norm_num)
          _ = 225 / (Real.log (N : ℝ)) ^ 3 := by ring
      have hstep_pos := gridStep_pos N
      calc ∫ z in (1 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|
          ≤ (Z - 1) * (2 * (N : ℝ) * (15 * gridStep N)) := hle
        _ ≤ (15 * gridStep N) * (2 * (N : ℝ) * (15 * gridStep N)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (N : ℝ) * ((15 * gridStep N) * (15 * gridStep N)) := by ring
        _ ≤ 2 * (N : ℝ) * (225 / (Real.log (N : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left hsq_step (by positivity)
        _ = 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by ring
    linarith
  have hmain1 : switchSliceIntegral14 v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) / (occFact14 v : ℝ) ≤
      (switchOccJ14 v + η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    have h1 := integral_rpow_le14 hN2 (by linarith : 0 ≤ Z)
    have h2 : (N : ℝ) ^ Z / Real.log (N : ℝ) ≤
        Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
      rw [← mul_div_assoc, mul_comm (Real.exp _)]
      exact div_le_div_of_nonneg_right hNZ hL_pos.le
    have h3 : switchSliceIntegral14 v 1 * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z) / (occFact14 v : ℝ) ≤
        switchOccJ14 v * Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          ((N : ℝ) / Real.log (N : ℝ)) := by
      unfold switchOccJ14; rw [mul_div_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2)
        (div_nonneg (switchSliceIntegral14_basic v hne hv14 1).1 hfact_pos.le)
    have h5 := mul_le_mul_of_nonneg_right (show switchOccJ14 v *
        Real.exp ((15 / 1000 : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ switchOccJ14 v + η / 3 by linarith)
      (div_nonneg hNpos.le hL_pos.le)
    exact (h3.trans h5).trans_eq (mul_div_assoc _ _ _).symm
  have hmain2 : K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) / (occFact14 v : ℝ) ≤
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    have h1 : K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) / (occFact14 v : ℝ) ≤
        K_lip * (∫ z in (0 : ℝ)..Z, (N : ℝ) ^ z * |z - 1|) :=
      div_le_self (mul_nonneg hKlip.le (intervalIntegral.integral_nonneg (by linarith) fun z _ =>
        mul_nonneg (Real.rpow_nonneg hNpos.le _) (abs_nonneg _))) hfact_ge1
    have h2 := mul_le_mul_of_nonneg_left habs_int hKlip.le
    have h3 : K_lip * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 450 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3) =
        (K_lip / Real.log (N : ℝ) + 450 * K_lip / (Real.log (N : ℝ)) ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
      field_simp [hL_pos.ne']
    have h4 := (mul_le_mul_of_nonneg_right hlip (div_nonneg hNpos.le hL_pos.le)).trans_eq
      (mul_div_assoc _ _ _).symm
    linarith
  have hmain3 : (C_err / Real.log (N : ℝ)) * (N : ℝ) / Real.log (N : ℝ) ≤
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) := by
    simpa only [← mul_div_assoc] using mul_le_mul_of_nonneg_right htail (div_nonneg hNpos.le hL_pos.le)
  have hclip_div := div_le_div_of_nonneg_right hlip_bound hfact_pos.le
  rw [add_div] at hclip_div
  have hsum_eta : (switchOccJ14 v + η / 3) * (N : ℝ) / Real.log (N : ℝ) +
      (η / 3) * (N : ℝ) / Real.log (N : ℝ) + (η / 3) * (N : ℝ) / Real.log (N : ℝ) =
      (switchOccJ14 v + η) * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma list_switch_mass14_asymp (δ : ℝ) (hδ : 0 < δ) :
    ∀ l : List (List ℕ), (∀ v ∈ l, v ∈ allSwitchOccs14 ∧ 0 < weightW v) →
      ∀ᶠ N : ℕ in Filter.atTop,
        (l.map (fun v => weightW v * switchBoxTotalMass14 N v)).sum ≤
          ((l.map (fun v => weightW v * switchOccJ14 v)).sum +
            δ * (l.map weightW).sum) * (N : ℝ) / Real.log (N : ℝ) := by
  intro l hl; induction l with
  | nil => filter_upwards with N; simp
  | cons v vs ih =>
    have hv := hl v List.mem_cons_self
    have hev1 := switch_box_total_mass14_asymp v hv.1 δ hδ
    have hev2 := ih fun u hu => hl u (List.mem_cons_of_mem v hu)
    filter_upwards [hev1, hev2] with N h1 h2
    simp only [List.map_cons, List.sum_cons]
    have hm1 := mul_le_mul_of_nonneg_left h1 hv.2.le
    have hring : weightW v * ((switchOccJ14 v + δ) * (N : ℝ) / Real.log (N : ℝ)) +
        ((vs.map (fun u => weightW u * switchOccJ14 u)).sum +
          δ * (vs.map weightW).sum) * (N : ℝ) / Real.log (N : ℝ) =
        (weightW v * switchOccJ14 v +
          (vs.map (fun u => weightW u * switchOccJ14 u)).sum +
          δ * (weightW v + (vs.map weightW).sum)) * (N : ℝ) / Real.log (N : ℝ) := by ring
    linarith only [hm1, h2, hring]

private theorem total_switch_mass14_asymp (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (4 / θ) * totalSwitchMass14 N ≤
        (realSwitchIntegral14 + η) * (N : ℝ) / Real.log (N : ℝ) := by
  have hθ_pos : 0 < θ := by unfold θ; norm_num
  have h4θ_pos : 0 < 4 / θ := by positivity
  obtain ⟨Wsum, hWsum_eq, hWsum_nn⟩ : ∃ W : ℝ,
      W = (posSwitchOccs14.map weightW).sum ∧ 0 ≤ W :=
    ⟨(posSwitchOccs14.map weightW).sum, rfl, List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact (posSwitchOccs14_weightW_pos hv).le⟩
  obtain ⟨Ssum, hSsum_eq⟩ : ∃ S : ℝ,
      S = (posSwitchOccs14.map (fun v => weightW v * switchOccJ14 v)).sum :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδ_eq, hδ⟩ : ∃ δ : ℝ, δ = η / ((4 / θ) * (Wsum + 1)) ∧ 0 < δ :=
    ⟨η / ((4 / θ) * (Wsum + 1)), rfl, by positivity⟩
  have htot_ev := list_switch_mass14_asymp δ hδ posSwitchOccs14
    fun v hv => ⟨posSwitchOccs14_mem_allSwitchOccs14 hv, posSwitchOccs14_weightW_pos hv⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1)), htot_ev] with N hNe htot
  have hNeR : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hL_pos : 0 < Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNeR; rw [Real.log_exp] at h; linarith
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [realSwitchIntegral14_eq_sum_pos, ← hSsum_eq]
  unfold totalSwitchMass14
  rw [← hWsum_eq, ← hSsum_eq] at htot
  have hm := mul_le_mul_of_nonneg_left htot h4θ_pos.le
  have h4δ : (4 / θ) * (δ * Wsum) ≤ η := by
    rw [hδ_eq]
    have hne1 : (4 / θ) ≠ 0 := h4θ_pos.ne'
    have hne2 : Wsum + 1 ≠ 0 := by linarith only [hWsum_nn]
    rw [show (4 / θ) * (η / ((4 / θ) * (Wsum + 1)) * Wsum) = η * (Wsum / (Wsum + 1)) by
      field_simp [hne1, hne2]]
    exact mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have hcoef : (4 / θ) * (Ssum + δ * Wsum) ≤ (4 / θ) * Ssum + η := by rw [mul_add]; linarith only [h4δ]
  have hscale := mul_le_mul_of_nonneg_right hcoef (div_nonneg hN_nn hL_pos.le)
  have hring1 : (4 / θ) * ((Ssum + δ * Wsum) * (N : ℝ) / Real.log (N : ℝ)) =
      ((4 / θ) * (Ssum + δ * Wsum)) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
  have hring2 : ((4 / θ) * Ssum + η) * ((N : ℝ) / Real.log (N : ℝ)) =
      ((4 / θ) * Ssum + η) * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith only [hm, hring1, hscale, hring2]

/-! #### Switched Upper Linear Sieve on `ModOneSieveCtx` (`d = 1`) -/

private lemma realSwitchIntegral14_nonneg : 0 ≤ realSwitchIntegral14 := by
  unfold realSwitchIntegral14
  have hθ : 0 < θ := by unfold θ; norm_num
  refine mul_nonneg (by positivity) (List.sum_nonneg fun x hx => ?_)
  rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
  have hmem := mem_allSwitchOccs14_props hv
  have hne : v ≠ [] := by intro h; subst h; simp at hmem
  have hJ : 0 ≤ switchOccJ14 v :=
    div_nonneg (switchSliceIntegral14_basic v hne hmem.2.2 1).1 (Nat.cast_nonneg _)
  exact mul_nonneg (le_max_right _ _) hJ

private noncomputable def switchFiberWeight14 {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) (n : ℕ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => ctx.distFn m = n),
    totalSwitchWeight14 N m

private lemma switchFiberWeight14_nonneg {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀) (n : ℕ) :
    0 ≤ switchFiberWeight14 ctx n :=
  Finset.sum_nonneg fun m _ => totalSwitchWeight14_nonneg N m

private lemma sum_switchFiberWeight14_filter {N : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ (Finset.range (2 * N + 1)).filter P, switchFiberWeight14 ctx n =
      ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => P (ctx.distFn m)),
        totalSwitchWeight14 N m := by
  let S := (Finset.Icc 1 (2 * N)).filter (fun m => P (ctx.distFn m))
  have hmaps : ∀ m ∈ S, ctx.distFn m ∈ (Finset.range (2 * N + 1)).filter P := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hmI, hP⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (ctx.hdist_le m (Finset.mem_Icc.mp hmI).2)), hP⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun m => totalSwitchWeight14 N m)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hPn : P n := (Finset.mem_filter.mp hn).2
  unfold switchFiberWeight14
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m; simp only [S, Finset.mem_filter]
  exact ⟨fun ⟨hmI, hdist⟩ => ⟨⟨hmI, hdist.symm ▸ hPn⟩, hdist⟩,
    fun ⟨⟨hmI, _⟩, hdist⟩ => ⟨hmI, hdist⟩⟩

private lemma sieveDivMass_switchFiberWeight14_eq {N k c : ℕ} {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀)
    (hciff : ∀ m : ℕ, k ∣ ctx.distFn m ↔ Nat.mod m k = c) :
    sieveDivMass (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) k =
      ∑ m ∈ Finset.Icc 1 (2 * N),
        if Nat.mod m k = c then totalSwitchWeight14 N m else 0 := by
  unfold sieveDivMass
  rw [sum_switchFiberWeight14_filter ctx (fun n => k ∣ n), Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : Nat.mod m k = c <;> simp [hciff m, h]

private lemma sieveCount_switchFiberWeight14_ge {N : ℕ} {E₀ z : ℝ} (ctx : ModOneSieveCtx N E₀) :
    ∑ m ∈ (roughMainSwitchCtx ctx).filter (fun m => z ≤ (ctx.distFn m : ℝ)),
        max (weightW (occVec14 N m)) 0 ≤
      sieveCount (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) (ChenCore.siftPrimes N 1 z) := by
  let S := (roughMainSwitchCtx ctx).filter (fun m => z ≤ (ctx.distFn m : ℝ))
  let T := (Finset.Icc 1 (2 * N)).filter
    (fun m => ∀ q ∈ ChenCore.siftPrimes N 1 z, ¬ q ∣ ctx.distFn m)
  have hsub : S ⊆ T := fun m hm => by
    rcases Finset.mem_filter.mp hm with ⟨hm_sw, hzle⟩
    have hmC : m ∈ ctx.Cand :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm_sw).1).1).1
    have hbd := ctx.hcand_bounds m hmC
    have hpP : (ctx.distFn m).Prime := ctx.hdist_prime m hmC
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun q hq hqdiv => ?_⟩
    rcases Finset.mem_filter.mp hq with ⟨hqR, hqP, _, _⟩
    have hqlt : (q : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hqR)
    have hqp : q = ctx.distFn m := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqdiv
    subst hqp; linarith
  have hstep1 : ∑ m ∈ S, max (weightW (occVec14 N m)) 0 ≤ ∑ m ∈ S, totalSwitchWeight14 N m :=
    Finset.sum_le_sum fun m hm => max_weightW_le_totalSwitchWeight14 ctx (Finset.mem_filter.mp hm).1
  have hstep2 : ∑ m ∈ S, totalSwitchWeight14 N m ≤ ∑ m ∈ T, totalSwitchWeight14 N m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => totalSwitchWeight14_nonneg N m
  have hstep3 : sieveCount (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx)
      (ChenCore.siftPrimes N 1 z) = ∑ m ∈ T, totalSwitchWeight14 N m := by
    unfold sieveCount
    exact sum_switchFiberWeight14_filter ctx (fun n => ∀ q ∈ ChenCore.siftPrimes N 1 z, ¬ q ∣ n)
  linarith

private lemma small_prime_sum_small14 {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N : ℕ) {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀),
      N₀ ≤ N →
      ∑ m ∈ (roughMainSwitchCtx ctx).filter (fun m => (ctx.distFn m : ℝ) < (N : ℝ) ^ (θ / 2)),
          max (weightW (occVec14 N m)) 0 ≤
        δ * ChenCore.mainScale N 1 := by
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (4 * 180000)) (α := 1 - θ / 2)
    (by positivity) (by unfold θ; norm_num) 2
  refine ⟨N₀, hN₀4, fun N {E₀} ctx hN => ?_⟩
  have hN4 : 4 ≤ N := ctx.hN4
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (θ / 2)
  have hz_ge1 : 1 ≤ z := Real.one_le_rpow hN1.le (by unfold θ; norm_num)
  let S := (roughMainSwitchCtx ctx).filter (fun m => (ctx.distFn m : ℝ) < z)
  have hS_cand : ∀ m ∈ S, m ∈ ctx.Cand := fun m hm =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).1
  have hterm : ∀ m ∈ S, max (weightW (occVec14 N m)) 0 ≤ 180000 := fun m hm => by
    have hmR : m ∈ roughCandCtx ctx :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1
    exact max_le ((le_abs_self _).trans (abs_weightW_le (ctx_occVec14_length_le_15 ctx hmR))) (by norm_num)
  have hcard : S.card ≤ Nat.ceil z := by
    refine (Finset.card_le_card_of_injOn ctx.distFn
      (s := S) (t := Finset.range (Nat.ceil z))
      (fun m hm => Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hm).2))
      (fun m₁ hm₁ m₂ hm₂ heq => ctx.hdist_inj (hS_cand m₁ hm₁) (hS_cand m₂ hm₂) heq)).trans (by simp)
  have hcardR : (S.card : ℝ) ≤ 2 * z := by
    have h1 : (S.card : ℝ) ≤ (Nat.ceil z : ℝ) := by exact_mod_cast hcard
    have h2 : (Nat.ceil z : ℝ) < z + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hsum : ∑ m ∈ S, max (weightW (occVec14 N m)) 0 ≤ 360000 * z := by
    calc ∑ m ∈ S, max (weightW (occVec14 N m)) 0
        ≤ ∑ _m ∈ S, (180000 : ℝ) := Finset.sum_le_sum hterm
      _ = 180000 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 180000 * (2 * z) := mul_le_mul_of_nonneg_left hcardR (by norm_num)
      _ = 360000 * z := by ring
  have hmul : 360000 * (Real.log (N : ℝ)) ^ 2 ≤ (δ / 2) * (N : ℝ) ^ (1 - θ / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₀ N hN) (by norm_num : (0 : ℝ) ≤ 360000)
    linarith [show (360000 : ℝ) * (δ / (4 * 180000) * (N : ℝ) ^ (1 - θ / 2)) =
      (δ / 2) * (N : ℝ) ^ (1 - θ / 2) by ring]
  have hbd : 360000 * z ≤ δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos hlog)]
    calc 360000 * z * (Real.log (N : ℝ)) ^ 2
        = z * (360000 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ z * ((δ / 2) * (N : ℝ) ^ (1 - θ / 2)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (θ / 2) * (N : ℝ) ^ (1 - θ / 2)) := by dsimp [z]; ring
      _ = (δ / 2) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show θ / 2 + (1 - θ / 2) = 1 by ring, Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  exact hsum.trans (hbd.trans (mul_le_mul_of_nonneg_left hms hδ.le))

private lemma coprime_tail_sum_small14 {C_ap δ : ℝ} (hCap : 0 < C_ap) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) ≤
        δ * ChenCore.mainScale N 1 := by
  let K_c : ℝ := C_ap * (2 * Real.exp 1)
  have hKc : 0 < K_c := by dsimp [K_c]; positivity
  obtain ⟨N₀, hN₀4, hN₀⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := δ / (2 * K_c)) (α := ChenCore.t0 / 2)
    (by positivity) (by unfold ChenCore.t0; norm_num) (15 * (gridB + 1) + 4)
  refine ⟨N₀, hN₀4, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := hN₀4.trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1)
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans (by exact_mod_cast hN4)))
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set D : ℕ := ⌊(N : ℝ) ^ θ⌋₊
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hN1.le (by unfold θ; norm_num))
  have hD_leN : (D : ℝ) ≤ (N : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hN1.le (by unfold θ; norm_num))
  have hlogD : 1 + Real.log (D : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D : ℝ)) hD_leN]
  have hsum_tot : ∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ) ≤
      (2 * Real.exp 1) * Real.log (N : ℝ) := by
    have h := ExceptionalModuli.sum_inv_totient_mul_le 1 D le_rfl hD1
    simp only [one_mul, Nat.totient_one, Nat.cast_one, div_one] at h
    exact h.trans (by nlinarith [Real.exp_pos 1])
  have hmul : K_c * (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 4) ≤
      (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
    have h := mul_le_mul_of_nonneg_left (hN₀ N hN) hKc.le
    have hid : K_c * (δ / (2 * K_c) * (N : ℝ) ^ (ChenCore.t0 / 2)) =
        (δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by field_simp [hKc.ne']
    linarith
  have hstep1 : C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
        (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ)) ≤
      K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 2) := by
    calc C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
            (∑ k ∈ Finset.Icc 1 D, (1 : ℝ) / (k.totient : ℝ))
        ≤ C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
            ((2 * Real.exp 1) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_tot (by positivity)
      _ = K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 2) := by dsimp [K_c]; rw [pow_succ]; ring
  have hstep2 : K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 2) ≤
      (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have hpow4 : (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 2) * (Real.log (N : ℝ)) ^ 2 =
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 4) := by rw [← pow_add]
    calc K_c * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 2) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (K_c * (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 4)) := by rw [← hpow4]; ring
      _ ≤ (N : ℝ) ^ (1 - ChenCore.t0 / 2) * ((δ / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (δ / 2) * ((N : ℝ) ^ (1 - ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2)) := by ring
      _ = (δ / 2) * (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show (1 - ChenCore.t0 / 2) + ChenCore.t0 / 2 = 1 by ring,
            Real.rpow_one]
  have hms := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
  simp only [Nat.cast_one, one_mul] at hms
  have hstep3 : (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ δ * ChenCore.mainScale N 1 := by
    have := mul_le_mul_of_nonneg_left hms hδ.le
    linarith [show δ * ((1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
      (δ / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]
  exact hstep1.trans (hstep2.trans hstep3)

private lemma riRem_switch14_le {N : ℕ} {E₀ u₀ z D_sieve C_ap : ℝ}
    (ctx : ModOneSieveCtx N E₀)
    {Q P' : Finset ℕ} (hdisj : Disjoint Q P') (hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z)
    (hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀)
    (hD_eq : D_sieve = (N : ℝ) ^ θ / SieveDirect.prodSmallPrimes u₀)
    (_hCap : 0 ≤ C_ap)
    (hap : ∀ q c : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) → c < q → Nat.Coprime c q →
      |(∑ m ∈ Finset.Icc 1 (2 * N),
          if Nat.mod m q = c then totalSwitchWeight14 N m else 0)
        - totalSwitchMass14 N / (q.totient : ℝ)| ≤
        switchBoxErrorSum14 N q +
          C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
            (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (q.totient : ℝ))
    (hW_bound : ∀ S ∈ Q.powerset, ∀ T ∈ P'.powerset.filter (DPlus D_sieve),
      ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve) :
    SieveDirect.riRemX (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) (gProd ChenCore.chenG)
        (totalSwitchMass14 N) Q P' (DPlus D_sieve) ≤
      switchRemError14 N +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
  have hN4 := ctx.hN4
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hQ_le : (∏ q ∈ Q, (q : ℝ)) ≤ SieveDirect.prodSmallPrimes u₀ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hQ_sub
      (fun q hq => by exact_mod_cast (Finset.mem_filter.mp (hQ_sub hq)).2.1.pos.le)
      (fun q hq _ => by exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le)
  have hD_nn : 0 ≤ D_sieve := by rw [hD_eq]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  set dom := Q.powerset ×ˢ P'.powerset.filter (DPlus D_sieve)
  set F : ℕ → ℝ := fun k =>
    switchBoxErrorSum14 N k +
      C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
        (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) / (k.totient : ℝ)
  have hmaps : ∀ ST ∈ dom, (∏ p ∈ ST.1 ∪ ST.2, p) ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊ := fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    have hk_pos : 1 ≤ ∏ p ∈ ST.1 ∪ ST.2, p := Finset.prod_pos fun p hp =>
      (hprime p (Finset.union_subset_union
        (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp)).pos
    have hk_lt : ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (N : ℝ) ^ θ :=
      calc ((∏ p ∈ ST.1 ∪ ST.2, p : ℕ) : ℝ) < (∏ q ∈ Q, (q : ℝ)) * D_sieve := hW_bound ST.1 hS ST.2 hT
        _ ≤ SieveDirect.prodSmallPrimes u₀ * D_sieve := mul_le_mul_of_nonneg_right hQ_le hD_nn
        _ = (N : ℝ) ^ θ := by rw [hD_eq]; field_simp [(SieveDirect.prodSmallPrimes_pos u₀).ne']
    exact Finset.mem_Icc.mpr ⟨hk_pos, Nat.le_floor hk_lt.le⟩
  have hterm : ∀ ST ∈ dom,
      |sieveDivMass (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) (∏ p ∈ ST.1 ∪ ST.2, p) -
        gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p) * totalSwitchMass14 N| ≤
      F (∏ p ∈ ST.1 ∪ ST.2, p) := fun ST hST => by
    rcases Finset.mem_product.mp hST with ⟨hS, hT⟩
    set R := ST.1 ∪ ST.2
    set k := ∏ p ∈ R, p
    have hR_prop : ∀ p ∈ R, p.Prime ∧ 2 < p ∧ ¬ p ∣ N := fun p hp => by
      have hpS : p ∈ ChenCore.siftPrimes N 1 z :=
        hQP ▸ Finset.union_subset_union
          (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hp
      rcases Finset.mem_filter.mp hpS with ⟨_, hpP, hp2, hpnd⟩
      rw [mul_one] at hpnd; exact ⟨hpP, hp2, hpnd⟩
    have hk_pos : 1 ≤ k := Finset.prod_pos fun p hp => (hR_prop p hp).1.pos
    have hcop_Nk : Nat.Coprime N k := Nat.Coprime.prod_right fun p hp =>
      ((hR_prop p hp).1.coprime_iff_not_dvd.mpr (hR_prop p hp).2.2).symm
    obtain ⟨c, hclt, hccop, hciff⟩ := ctx.hswitch_ap k hk_pos hcop_Nk
    have hdiv_eq := sieveDivMass_switchFiberWeight14_eq ctx hciff
    have hmain_eq : gProd ChenCore.chenG k * totalSwitchMass14 N =
        totalSwitchMass14 N / (k.totient : ℝ) := by
      rw [gProd_chenG_eq_inv_totient14 (fun p hp => ⟨(hR_prop p hp).1, (hR_prop p hp).2.1⟩)]; ring
    have hk_leN : (k : ℝ) ≤ (N : ℝ) :=
      ((by exact_mod_cast (Finset.mem_Icc.mp (hmaps ST hST)).2 : (k : ℝ) ≤ (⌊(N : ℝ) ^ θ⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))).trans
        (Real.rpow_le_self_of_one_le hN1 (by unfold θ; norm_num))
    rw [hdiv_eq, hmain_eq]
    exact hap k c hk_pos hk_leN hclt hccop
  have hF_nn : ∀ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, 0 ≤ F k := fun k _ => by
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    exact add_nonneg (switchBoxErrorSum14_nonneg N k) (by positivity)
  have hsum_F : ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, F k =
      switchRemError14 N +
        C_ap * (N : ℝ) ^ (1 - ChenCore.t0 / 2) *
          (Real.log (N : ℝ)) ^ (15 * (gridB + 1) + 1) *
          (∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (1 : ℝ) / (k.totient : ℝ)) := by
    unfold switchRemError14; dsimp [F]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [SieveDirect.riRemX, ← Finset.sum_product', ← hsum_F]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_image (prod_union_injOn14 hdisj hprime (DPlus D_sieve))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
    fun k hk _ => hF_nn k hk

/-- Uniform 14-bin switched linear sieve upper bound (`N₂` depends ONLY on `η`, independent of
`E₀` or `h`!). -/
theorem ctx_switched_sieve_upper_bound (η : ℝ) (hη : 0 < η) :
    ∃ N₂ : ℕ, 4 ≤ N₂ ∧ ∀ (N : ℕ) {E₀ : ℝ} (ctx : ModOneSieveCtx N E₀),
      N₂ ≤ N →
      (∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0) ≤
        (realSwitchIntegral14 + η) * ChenCore.mainScale N 1 + switchRemError14 N := by
  have hθ_pos : 0 < θ := by unfold θ; norm_num
  obtain ⟨I_sw, hIsw_eq, hIsw_nn⟩ : ∃ I : ℝ, I = realSwitchIntegral14 ∧ 0 ≤ I :=
    ⟨realSwitchIntegral14, rfl, realSwitchIntegral14_nonneg⟩
  set B_sw : ℝ := I_sw + η / 8 + 1
  have hBsw_pos : 0 < B_sw := by dsimp [B_sw]; linarith
  set α : ℝ := min (1 / 2) ((η / 8) / (4 * B_sw))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_B : 4 * α * B_sw ≤ η / 8 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right _ _ : α ≤ (η / 8) / (4 * B_sw))
      (by positivity : 0 ≤ 4 * B_sw)
    have hid : 4 * B_sw * ((η / 8) / (4 * B_sw)) = η / 8 := by field_simp [hBsw_pos.ne']
    linarith
  set ε : ℝ := min (1 / 74) (α / (SieveDirect.bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_bjs : ε * SieveDirect.bjsLyapBound ≤ α := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have hmul := mul_le_mul_of_nonneg_left
      (min_le_right _ _ : ε ≤ α / (SieveDirect.bjsLyapBound + 1)) hb
    have hle : SieveDirect.bjsLyapBound * (α / (SieveDirect.bjsLyapBound + 1)) ≤ α := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  obtain ⟨u₀, _, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hε0
  obtain ⟨N_V, hNV⟩ := ChenMertens.chen_eulerProd_asymp_mul α hα_pos
  obtain ⟨C_ap, hCap, hAP_ev⟩ := totalSwitchWeight14_ap_approx
  obtain ⟨N_ap, hNap⟩ := Filter.eventually_atTop.mp hAP_ev
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp (total_switch_mass14_asymp (η / 8) (by positivity))
  obtain ⟨N_sp, hNsp4, hNsp⟩ := small_prime_sum_small14 (δ := η / 4) (by positivity)
  obtain ⟨N_ct, _, hNct⟩ := coprime_tail_sum_small14 hCap (δ := η / 4) (by positivity)
  set Δ_lim : ℝ := (α / 2) * θ
  have hΔlim_pos : 0 < Δ_lim := by dsimp [Δ_lim]; positivity
  set N_Q : ℕ := max 4 (Nat.ceil (Real.exp ((Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim)))
  set N₂ : ℕ := max (max (max N_V N_ap) (max N_m N_Q)) (max N_sp N_ct)
  refine ⟨N₂, le_trans hNsp4 ((le_max_left _ _).trans (le_max_right _ _)),
    fun N {E₀} ctx hN => ?_⟩
  have hN_V : N_V ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_ap : N_ap ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_m : N_m ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_Q : N_Q ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_sp : N_sp ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_ct : N_ct ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := ctx.hN4
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  set z : ℝ := (N : ℝ) ^ (θ / 2)
  have hz1 : 1 < z := Real.one_lt_rpow hN1 (by positivity)
  have hz_lo : (N : ℝ) ^ (ChenCore.t0 / 2) ≤ z :=
    Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold ChenCore.t0 θ; norm_num)
  have hz_hi : z ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1.le (by unfold θ; norm_num : θ / 2 ≤ 1)
  set Δ_Q : ℝ := Real.log (SieveDirect.prodSmallPrimes u₀) / Real.log (N : ℝ)
  have hΔQ_nn : 0 ≤ Δ_Q := div_nonneg (Real.log_nonneg (SieveDirect.prodSmallPrimes_ge_one u₀)) hlogN.le
  have hΔQ_lt : Δ_Q < Δ_lim := by
    have hlog_ge : (Real.log (SieveDirect.prodSmallPrimes u₀) + 1) / Δ_lim ≤ Real.log (N : ℝ) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN_Q)))
    dsimp [Δ_Q]; rw [div_lt_iff₀ hlogN]
    have h := mul_le_mul_of_nonneg_left hlog_ge hΔlim_pos.le
    rw [mul_div_cancel₀ _ hΔlim_pos.ne'] at h; linarith
  have hΔQ_quarter : Δ_Q ≤ θ / 4 := by
    dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_half, hθ_pos]
  set D_sieve : ℝ := (N : ℝ) ^ θ / SieveDirect.prodSmallPrimes u₀
  have hD_pos : 0 < D_sieve := by dsimp [D_sieve]; have := SieveDirect.prodSmallPrimes_pos u₀; positivity
  have hlogD : Real.log D_sieve = (θ - Δ_Q) * Real.log (N : ℝ) := by
    dsimp [D_sieve, Δ_Q]
    rw [Real.log_div (Real.rpow_pos_of_pos hNpos θ).ne' (SieveDirect.prodSmallPrimes_pos u₀).ne',
      Real.log_rpow hNpos θ]
    field_simp [hlogN.ne']
  have hlogz : Real.log z = (θ / 2) * Real.log (N : ℝ) := Real.log_rpow hNpos (θ / 2)
  set s : ℝ := Real.log D_sieve / Real.log z
  have hs_eq : s = (θ - Δ_Q) / (θ / 2) := by
    dsimp [s]; rw [hlogD, hlogz]; field_simp [hlogN.ne', hθ_pos.ne']
  have hs_ge1 : 1 ≤ s := by rw [hs_eq, one_le_div (by positivity)]; linarith
  have hs_le3 : s ≤ 3 := by rw [hs_eq, div_le_iff₀ (by positivity)]; linarith
  have hDz : z ≤ D_sieve := by
    rw [← Real.log_le_log_iff (by linarith) hD_pos, hlogz, hlogD]
    exact mul_le_mul_of_nonneg_right (by linarith) hlogN.le
  set Q : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => (p : ℝ) < u₀)
  set P' : Finset ℕ := (ChenCore.siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))
  have hdisj : Disjoint Q P' := Finset.disjoint_left.mpr fun p h1 h2 => by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hQP : Q ∪ P' = ChenCore.siftPrimes N 1 z := by
    ext p; simp only [Q, P', Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
      fun h => (lt_or_ge (p : ℝ) u₀).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩
  have hQ_sub : Q ⊆ SieveDirect.smallPrimeSet u₀ := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hs, hpu⟩; rcases Finset.mem_filter.mp hs with ⟨_, hpP, hp2, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hpu), hpP, hp2⟩
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := fun p hp => (Finset.mem_filter.mp (hQP ▸ hp)).2.1
  have hQ_V : 0 ≤ eulerProd ChenCore.chenG Q := Finset.prod_nonneg fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    have : 1 / ((p : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
    Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
    have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
  -- Split `roughMainSwitchCtx` into small-prime (`distFn m < z`) and main sifted (`z ≤ distFn m`)
  have hsplit_all :
      (∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0) =
      (∑ m ∈ (roughMainSwitchCtx ctx).filter (fun m => (ctx.distFn m : ℝ) < z),
          max (weightW (occVec14 N m)) 0) +
      (∑ m ∈ (roughMainSwitchCtx ctx).filter (fun m => z ≤ (ctx.distFn m : ℝ)),
          max (weightW (occVec14 N m)) 0) := by
    have h := (Finset.sum_filter_add_sum_filter_not (roughMainSwitchCtx ctx)
      (fun m => (ctx.distFn m : ℝ) < z)
      (fun m => max (weightW (occVec14 N m)) 0)).symm
    simpa only [not_lt] using h
  have hpart_sp := hNsp N ctx hN_sp
  have hpart_main_le := sieveCount_switchFiberWeight14_ge (z := z) ctx
  set X : ℝ := totalSwitchMass14 N
  have hX_nn : 0 ≤ X := totalSwitchMass14_nonneg N
  have hub := SieveDirect.upper_explicit_with_X (I := Finset.range (2 * N + 1)) hdisj
    (switchFiberWeight14 ctx) ChenCore.chenG hX_nn hz1 hDz hε0 hε74
    (fun n _ => switchFiberWeight14_nonneg ctx n) hprime hQ_V hP'_lt hg (hMert N 1 z)
  dsimp only at hub; rw [hQP] at hub
  change sieveCount (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) (ChenCore.siftPrimes N 1 z) ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) +
      SieveDirect.riRemX (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx) (gProd ChenCore.chenG)
        X Q P' (DPlus D_sieve) at hub
  have hrem_le : SieveDirect.riRemX (Finset.range (2 * N + 1)) (switchFiberWeight14 ctx)
        (gProd ChenCore.chenG) X Q P' (DPlus D_sieve) ≤
      switchRemError14 N + (η / 4) * ChenCore.mainScale N 1 := by
    have h1 := riRem_switch14_le ctx hdisj hQP hQ_sub rfl hCap.le (hNap N hN_ap)
      fun S hS T hT => (riRemPlus_modulus_bounds hdisj hprime (lt_of_lt_of_le hz1 hDz) hS hT).2.2
    have h2 := hNct N hN_ct
    linarith
  set V_base : ℝ := 2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z
  have hV_le : eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤ (1 + α) * V_base := by
    have h := (abs_le.mp (hNV N 1 z hN_V ctx.hEven le_rfl (by simpa using (by omega : 1 ≤ N)) hz_lo hz_hi)).2
    linarith
  have hF_gamma : buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 + α := by
    rw [BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
      BjsBridge.u_F_on_zero_three (by linarith) hs_le3, mul_one, hs_eq]
    have hsimp : 2 / ((θ - Δ_Q) / (θ / 2)) = θ / (θ - Δ_Q) := by
      field_simp [hθ_pos.ne', (show θ - Δ_Q ≠ 0 by linarith)]
    rw [hsimp, div_le_iff₀ (by linarith)]
    have hα_Δ : (1 + α) * Δ_Q ≤ α * θ := by
      dsimp [Δ_lim] at hΔQ_lt; nlinarith only [hΔQ_lt, hα_pos, hα_half, hΔQ_nn, hθ_pos]
    linarith
  have hC1_nn : 0 ≤ C1_bjs constDecaySeq ε :=
    tsum_nonneg fun _ => tauBJS_nonneg hε0.le (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
  have hbjs_err : (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
      Real.exp (-Real.eulerMascheroniConstant) ≤ α := by
    have hexp1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (by linarith : 0 ≤ s)
    have hC1_le := SieveDirect.C1_bjs_le_lyapBound hε0 hε74
    have h1 : ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s ≤ ε * SieveDirect.bjsLyapBound := by
      rw [mul_assoc (ε * C1_bjs constDecaySeq ε)]
      exact (mul_le_mul_of_nonneg_left hh_le (mul_nonneg hε0.le hC1_nn)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hC1_le hε0.le)
    have h2 : (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
        Real.exp (-Real.eulerMascheroniConstant) ≤
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have hnn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
        have := h_bjs_nonneg s; positivity
      exact mul_le_of_le_one_right hnn hexp1
    linarith
  have hcoef_nn : 0 ≤ buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
    have hF_nn : 0 ≤ buchstabF cBuchstab s := by
      have h := BjsBridge.buchstabF_cBuchstab_mul_exp_neg_gamma (s := s) (by linarith only [hs_ge1])
      rw [BjsBridge.u_F_on_zero_three (by linarith only [hs_ge1]) hs_le3, mul_one] at h
      exact nonneg_of_mul_nonneg_left
        (h.symm ▸ div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by linarith only [hs_ge1])) (Real.exp_pos _)
    have herr_nn : 0 ≤ ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s := by
      have := h_bjs_nonneg s; positivity
    linarith
  have hmain_step1 : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤
      (1 + α) * (1 + 2 * α) * ((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hV_le (mul_nonneg hcoef_nn hX_nn)
    have hrew : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
          ((1 + α) * V_base) =
        (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) *
          ((4 / θ) * totalSwitchMass14 N) *
          (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) := by
      dsimp [X, V_base]; rw [hlogz]
      field_simp [hθ_pos.ne', hlogN.ne']; ring
    rw [hrew] at h1
    have hfac_nn : 0 ≤ ((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) :=
      mul_nonneg (mul_nonneg (by positivity) (totalSwitchMass14_nonneg N))
        (div_nonneg (ChenCore.singularFactor_pos N 1).le hlogN.le)
    have h2 : (1 + α) *
          (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
            (ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
              Real.exp (-Real.eulerMascheroniConstant)) ≤
        (1 + α) * (1 + 2 * α) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 hfac_nn
    linarith [show (1 + α) * (1 + 2 * α) * (((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ))) =
      (1 + α) * (1 + 2 * α) * ((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) by ring,
      show (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        (((4 / θ) * totalSwitchMass14 N) *
          (ChenCore.singularFactor N 1 / Real.log (N : ℝ))) =
      (1 + α) * (buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) +
        ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s *
          Real.exp (-Real.eulerMascheroniConstant)) *
        ((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) by ring]
  have hmass_asymp : (4 / θ) * totalSwitchMass14 N ≤ (I_sw + η / 8) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [hIsw_eq]; exact hNm N hN_m
  have hmain_step2 : (1 + α) * (1 + 2 * α) * ((4 / θ) * totalSwitchMass14 N) *
        (ChenCore.singularFactor N 1 / Real.log (N : ℝ)) ≤
      (1 + α) * (1 + 2 * α) * (I_sw + η / 8) * ChenCore.mainScale N 1 := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass_asymp (by positivity : 0 ≤ (1 + α) * (1 + 2 * α)))
      (div_nonneg (ChenCore.singularFactor_pos N 1).le hlogN.le)
    refine h1.trans_eq ?_
    unfold ChenCore.mainScale; simp only [Nat.totient_one, Nat.cast_one, one_mul]
    field_simp [hlogN.ne']
  have hconst_le : (1 + α) * (1 + 2 * α) * (I_sw + η / 8) ≤ I_sw + η / 4 := by
    have h1 : (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by nlinarith only [hα_pos, hα_half]
    have h2 : 0 ≤ I_sw + η / 8 := by linarith
    have h3 : I_sw + η / 8 ≤ B_sw := by dsimp [B_sw]; linarith
    have h4 := mul_le_mul_of_nonneg_right h1 h2
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * α)
    linarith
  have hmain_le : (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) * X *
        eulerProd ChenCore.chenG (ChenCore.siftPrimes N 1 z) ≤
      (I_sw + η / 4) * ChenCore.mainScale N 1 :=
    hmain_step1.trans (hmain_step2.trans
      (mul_le_mul_of_nonneg_right hconst_le (SieveDirect.mainScale_pos (by omega) le_rfl).le))
  have hcomb : (∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0) ≤
      (I_sw + η) * ChenCore.mainScale N 1 + switchRemError14 N := by
    have hms_pos : 0 < ChenCore.mainScale N 1 := SieveDirect.mainScale_pos (by omega) le_rfl
    have hη4_nn : 0 ≤ (η / 4) * ChenCore.mainScale N 1 := by positivity
    have hη_ring : (I_sw + η / 4) * ChenCore.mainScale N 1 +
        (η / 4) * ChenCore.mainScale N 1 +
        (η / 4) * ChenCore.mainScale N 1 +
        (η / 4) * ChenCore.mainScale N 1 =
        (I_sw + η) * ChenCore.mainScale N 1 := by ring
    dsimp only [z] at hsplit_all hpart_main_le
    linarith only [hsplit_all, hpart_sp, hpart_main_le, hub, hrem_le, hmain_le, hη4_nn, hη_ring]
  rwa [hIsw_eq] at hcomb

private lemma rpow_neg_nine_eq_div14 {x : ℝ} (hx : 0 < x) :
    x ^ (-(9 : ℝ)) = 1 / x ^ (9 : ℕ) := by
  rw [Real.rpow_neg hx.le, one_div, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Unconditional 1965 Bombieri-Vinogradov + Rectangular Convolution BV total remainder bound at
`θ = 2499 / 5000 < 1 / 2`. -/
theorem total_rem14_bound :
    ∃ C_tot : ℝ, 0 < C_tot ∧ ∃ N_bv : ℕ, 4 ≤ N_bv ∧ ∀ N : ℕ, N_bv ≤ N →
      51 * directRemError14 N + switchRemError14 N ≤
        C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
  have hθ : θ < 1 / 2 := by unfold θ; norm_num
  obtain ⟨C_p, hCp, hBVp⟩ := PrimeBV.max_prime_bv_weighted θ hθ 3 9 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hBVp
  obtain ⟨C_s, hCs, hBVs⟩ := switch_box_conv_bv_sum14 θ hθ 0 9 (by norm_num)
  obtain ⟨N_s, hNs⟩ := Filter.eventually_atTop.mp hBVs
  refine ⟨51 * C_p + C_s, by positivity, max 4 (max (Nat.ceil X₀) N_s), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_X : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hN_s : N_s ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdir : directRemError14 N ≤ C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hbv := hX₀ (N : ℝ) hN_X
    rw [rpow_neg_nine_eq_div14 hlog_pos, mul_one_div] at hbv
    simpa [directRemError14] using hbv
  have hsw : switchRemError14 N ≤ C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hbv := hNs N hN_s
    rw [rpow_neg_nine_eq_div14 hlog_pos, mul_one_div] at hbv
    simpa [switchRemError14] using hbv
  have h1 := mul_le_mul_of_nonneg_left hdir (by norm_num : (0 : ℝ) ≤ 51)
  have hring : 51 * (C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) +
      C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 =
      (51 * C_p + C_s) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by ring
  linarith only [h1, hsw, hring]

end Switch14
/-! ### Section 4. Goldbach & Shifted-Twin Context Instantiations and Unconditional Main Theorems -/

private lemma mod_coprime14 {a k : ℕ} (hk : 1 ≤ k) (hcop : Nat.Coprime a k) :
    a % k < k ∧ Nat.Coprime (a % k) k := by
  refine ⟨Nat.mod_lt a (by omega), ?_⟩
  by_contra hnot
  obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hnot
  have hrm : r ∣ a % k := dvd_trans hrdvd (Nat.gcd_dvd_left _ _)
  have hrk : r ∣ k := dvd_trans hrdvd (Nat.gcd_dvd_right _ _)
  have hra : r ∣ a := by
    rw [← Nat.div_add_mod a k]
    exact dvd_add (dvd_mul_of_dvd_left hrk _) hrm
  exact hrP.not_dvd_one (hcop ▸ Nat.dvd_gcd hra hrk)

private def distToN14 (N m : ℕ) : ℕ :=
  if m ≤ N then N - m else m - N

private lemma dvd_distToN14_iff (N m k : ℕ) :
    k ∣ distToN14 N m ↔ m ≡ N [MOD k] := by
  unfold distToN14
  split_ifs with h
  · constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
      rw [Nat.sub_add_cancel h, zero_add] at h1
      exact h1.symm
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' m
        (by rw [Nat.sub_add_cancel h, zero_add]; exact hm.symm))
  · have hle : N ≤ m := by omega
    constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right N
      rw [Nat.sub_add_cancel hle, zero_add] at h1
      exact h1
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' N
        (by rw [Nat.sub_add_cancel hle, zero_add]; exact hm))

private lemma goldbach_shiftedCand_bounds14 {N m : ℕ} (_hN4 : 4 ≤ N)
    (hm : m ∈ ChenCore.shiftedCand N 1 0) :
    2 ≤ m ∧ m < N ∧ Nat.Coprime m N := by
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpP, _, hpndvd⟩
  have hI := Finset.mem_Icc.mp hIcc
  refine ⟨by omega, by omega, ?_⟩
  by_contra hnot
  obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hnot
  have hr1 : r ∣ N - p := dvd_trans hrdvd (Nat.gcd_dvd_left _ _)
  have hrN : r ∣ N := dvd_trans hrdvd (Nat.gcd_dvd_right _ _)
  have hrp : r ∣ p :=
    (Nat.dvd_add_right hr1).mp (by rw [Nat.sub_add_cancel (by omega)]; exact hrN)
  have hr_eq : r = p := (Nat.prime_dvd_prime_iff_eq hrP hpP).mp hrp
  subst hr_eq
  exact hpndvd hrN

private lemma goldbach_direct_ap14 {N k : ℕ} (hN4 : 4 ≤ N) (hk1 : 1 ≤ k) (hNk : Nat.Coprime N k) :
    |((((ChenCore.shiftedCand N 1 0).filter (fun n => k ∣ n)).card : ℝ) -
      ChenCore.li2 (N : ℝ) / (k.totient : ℝ))| ≤
      ChenCore.maxPrimeAPError (N : ℝ) k + (2 + (Nat.log 2 N : ℝ)) := by
  have hcard_cand : ((ChenCore.shiftedCand N 1 0).filter (fun n => k ∣ n)).card =
      ((ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)).card := by
    have himg : (ChenCore.shiftedCand N 1 0).filter (fun n => k ∣ n) =
        ((ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)).image (fun p => N - p) := by
      ext n; simp only [ChenCore.shiftedCand, Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, h⟩, rfl⟩,
        by rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h⟩⟩
    rw [himg]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
    have h1 : p₁ ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2; omega
    have h2 : p₂ ≤ N := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2; omega
    omega
  rw [hcard_cand]
  obtain ⟨hclt, hccop⟩ := mod_coprime14 hk1 hNk
  set c := N % k
  have hmod_iff : ∀ p : ℕ, p ≤ N → (k ∣ N - p ↔ Nat.mod p k = c) := fun p hpN => by
    constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right p
      rw [Nat.sub_add_cancel hpN, zero_add] at h1
      exact h1.symm
    · intro hm
      have hm' : p ≡ N [MOD k] := hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' p
        (by rw [Nat.sub_add_cancel hpN, zero_add]; exact hm'.symm))
  set A := (ChenCore.candPrimes N 1 0).filter (fun p => k ∣ N - p)
  set B := (Finset.Icc 1 (Nat.floor (N : ℝ))).filter (fun p => p.Prime ∧ Nat.mod p k = c)
  have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hAB : A ⊆ B := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpC, hkp⟩
    rcases Finset.mem_filter.mp hpC with ⟨hIcc, hpP, _, _⟩
    have hI := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by rw [hflN]; omega⟩, hpP, (hmod_iff p (by omega)).mp hkp⟩
  have hsdiff : B \ A ⊆ ({N - 1, N} : Finset ℕ) ∪ N.primeFactors := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hnpA⟩
    rcases Finset.mem_filter.mp hpB with ⟨hIcc, hpP, hpc⟩
    rw [hflN] at hIcc; have hI := Finset.mem_Icc.mp hIcc
    by_cases hbig : p = N - 1 ∨ p = N
    · exact Finset.mem_union_left _ (by rcases hbig with rfl | rfl <;> simp)
    · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
      by_contra hpndvd
      have hpmod1 : Nat.mod p 1 = 0 := by change p % 1 = 0; exact Nat.mod_one p
      exact hnpA (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hpmod1, hpndvd⟩,
          (hmod_iff p hI.2).mpr hpc⟩)
  have hcard_diff : B.card - A.card ≤ 2 + Nat.log 2 N := by
    have hsd : (B \ A).card = B.card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
    rw [← hsd]
    exact (Finset.card_le_card hsdiff).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
        (SieveDirect.primeFactors_card_le_log2 (by omega))))
  have hAB_card := Finset.card_le_card hAB
  have hdiff_R : |(A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ)| ≤
      2 + (Nat.log 2 N : ℝ) := by
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)),
      ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff
  have herr_B := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ)) (x := (N : ℝ))
    (Nat.cast_nonneg N) le_rfl hclt hccop
  have htri := abs_add_le
    ((A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ))
    ((ChenCore.primeAPCount (N : ℝ) k c : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ))
  rw [sub_add_sub_cancel] at htri
  linarith

noncomputable def goldbachCtx14 {N : ℕ} (hEven : Even N) (hN4 : 4 ≤ N) :
    ModOneSieveCtx N 2 where
  Cand := ChenCore.shiftedCand N 1 0
  distFn := distToN14 N
  hEven := hEven
  hN4 := hN4
  hE₀ := by norm_num
  hcand_bounds := fun _ hm => goldbach_shiftedCand_bounds14 hN4 hm
  hdirect_ap := fun _ hk1 hNk => goldbach_direct_ap14 hN4 hk1 hNk
  hdist_le := fun _ hm => by unfold distToN14; split_ifs <;> omega
  hdist_prime := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    rcases Finset.mem_filter.mp hp with ⟨hIcc, hpP, _, _⟩
    have hI := Finset.mem_Icc.mp hIcc
    have heq : distToN14 N (N - p) = p := by
      unfold distToN14; simp only [Nat.sub_le N p, ↓reduceIte]; omega
    rwa [heq]
  hdist_inj := fun m₁ hm₁ m₂ hm₂ heq => by
    have h1 := (goldbach_shiftedCand_bounds14 hN4 hm₁).2.1
    have h2 := (goldbach_shiftedCand_bounds14 hN4 hm₂).2.1
    unfold distToN14 at heq
    simp only [h1.le, h2.le, ↓reduceIte] at heq
    omega
  hswitch_ap := fun k hk1 hNk => by
    obtain ⟨hclt, hccop⟩ := mod_coprime14 hk1 hNk
    refine ⟨N % k, hclt, hccop, fun m => ?_⟩
    rw [dvd_distToN14_iff]
    change m % k = N % k ↔ m % k = N % k; rfl

private lemma card_good188_goldbach_le {N : ℕ} (hEven : Even N) (hN4 : 4 ≤ N)
    {inst : DecidablePred (fun p : ℕ =>
      p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))} :
    (good188CandCtx (goldbachCtx14 hEven hN4)).card ≤
      (@Finset.filter ℕ _ inst (Finset.Icc 2 (N - 2))).card := by
  let S := good188CandCtx (goldbachCtx14 hEven hN4)
  have hinj : Set.InjOn (fun m => N - m) (S : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq => by
    have h1 := ((goldbachCtx14 hEven hN4).hcand_bounds m₁ (Finset.mem_filter.mp hm₁).1).2.1
    have h2 := ((goldbachCtx14 hEven hN4).hcand_bounds m₂ (Finset.mem_filter.mp hm₂).1).2.1
    dsimp only at heq
    omega
  have hsub : S.image (fun m => N - m) ⊆ @Finset.filter ℕ _ inst (Finset.Icc 2 (N - 2)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hmS, rfl⟩
    rcases Finset.mem_filter.mp hmS with ⟨hmC, hgood⟩
    rcases Finset.mem_image.mp hmC with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_filter.mp hp₀ with ⟨hIcc, hp₀P, _, _⟩
    have hp₀N : p₀ ≤ N := by have := (Finset.mem_Icc.mp hIcc).2; omega
    have hsub_sub : N - (N - p₀) = p₀ := by omega
    rw [hsub_sub]
    exact (@Finset.mem_filter ℕ _ inst _ p₀).mpr ⟨hIcc, hp₀P, hgood⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

private lemma neg_mod_coprime14 {a k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime a k) :
    let c := (k - a % k) % k
    c < k ∧ Nat.Coprime c k ∧ ∀ p : ℕ, k ∣ p + a ↔ p % k = c := by
  intro c
  have hlt : c < k := Nat.mod_lt _ hk
  have hsum_dvd : k ∣ c + a := by
    have h1 : a % k < k := Nat.mod_lt a hk
    by_cases ha0 : a % k = 0
    · have hc0 : c = 0 := by dsimp [c]; rw [ha0, Nat.sub_zero, Nat.mod_self]
      rw [hc0, zero_add]; exact Nat.dvd_of_mod_eq_zero ha0
    · have hc_eq : c = k - a % k := Nat.mod_eq_of_lt (by omega)
      rw [hc_eq]
      have hdiv : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
      refine ⟨a / k + 1, ?_⟩
      rw [Nat.mul_add, mul_one]; omega
  have hcop_c : Nat.Coprime c k := by
    by_contra hnot
    obtain ⟨r, hrP, hrdvd⟩ := Nat.exists_prime_and_dvd hnot
    have hrc : r ∣ c := dvd_trans hrdvd (Nat.gcd_dvd_left c k)
    have hrk : r ∣ k := dvd_trans hrdvd (Nat.gcd_dvd_right c k)
    have hra : r ∣ a := (Nat.dvd_add_right hrc).mp (dvd_trans hrk hsum_dvd)
    exact hrP.not_dvd_one (hcop ▸ Nat.dvd_gcd hra hrk)
  refine ⟨hlt, hcop_c, fun p => ?_⟩
  constructor
  · intro hd
    have h1 : p + a ≡ c + a [MOD k] :=
      (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hsum_dvd).symm
    have h2 : p ≡ c [MOD k] := Nat.ModEq.add_right_cancel' a h1
    change p % k = c % k at h2
    rwa [Nat.mod_eq_of_lt hlt] at h2
  · intro hmod
    have h1 : p ≡ c [MOD k] := by change p % k = c % k; rwa [Nat.mod_eq_of_lt hlt]
    exact Nat.modEq_zero_iff_dvd.mp ((h1.add_right a).trans (Nat.modEq_zero_iff_dvd.mpr hsum_dvd))

private def distTo2h14 (h m : ℕ) : ℕ :=
  if 2 * h ≤ m then m - 2 * h else 2 * h - m

private lemma dvd_distTo2h14_iff (h m k : ℕ) :
    k ∣ distTo2h14 h m ↔ m ≡ 2 * h [MOD k] := by
  unfold distTo2h14
  split_ifs with hle
  · constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (2 * h)
      rw [Nat.sub_add_cancel hle, zero_add] at h1
      exact h1
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' (2 * h)
        (by rw [Nat.sub_add_cancel hle, zero_add]; exact hm))
  · have hge : m ≤ 2 * h := by omega
    constructor
    · intro hd
      have h1 := (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
      rw [Nat.sub_add_cancel hge, zero_add] at h1
      exact h1.symm
    · intro hm
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' m
        (by rw [Nat.sub_add_cancel hge, zero_add]; exact hm.symm))

private lemma twin_direct_ap14 {N h k : ℕ} (h2h : 2 * h + 4 ≤ N)
    (hS : ChenTwin2h.SamePrimes2h N h) (hk1 : 1 ≤ k) (hNk : Nat.Coprime N k) :
    |((((ChenTwin2h.twinShiftedCand N h).filter (fun n => k ∣ n)).card : ℝ) -
      ChenCore.li2 (N : ℝ) / (k.totient : ℝ))| ≤
      ChenCore.maxPrimeAPError (N : ℝ) k + ((2 * (h : ℝ) + 1) + (Nat.log 2 N : ℝ)) := by
  have hcard_cand : ((ChenTwin2h.twinShiftedCand N h).filter (fun n => k ∣ n)).card =
      ((ChenTwin2h.twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)).card := by
    have himg : (ChenTwin2h.twinShiftedCand N h).filter (fun n => k ∣ n) =
        ((ChenTwin2h.twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)).image
          (fun p => p + 2 * h) := by
      ext n; simp only [ChenTwin2h.twinShiftedCand, Finset.mem_filter, Finset.mem_image]
      exact ⟨by rintro ⟨⟨p, hp, rfl⟩, h0⟩; exact ⟨p, ⟨hp, h0⟩, rfl⟩,
        by rintro ⟨p, ⟨hp, h0⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h0⟩⟩
    rw [himg]
    exact Finset.card_image_of_injOn fun p₁ _ p₂ _ heq => by omega
  rw [hcard_cand]
  have hcop_2hk : Nat.Coprime (2 * h) k := hS.coprime_iff.mp hNk
  obtain ⟨hclt, hccop, hmod_iff⟩ := neg_mod_coprime14 (by omega : 0 < k) hcop_2hk
  set c := (k - (2 * h) % k) % k
  set A := (ChenTwin2h.twinCandPrimes N h).filter (fun p => k ∣ p + 2 * h)
  set B := (Finset.Icc 1 (Nat.floor (N : ℝ))).filter (fun p => p.Prime ∧ Nat.mod p k = c)
  have hflN : Nat.floor (N : ℝ) = N := Nat.floor_natCast N
  have hAB : A ⊆ B := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpC, hkp⟩
    rcases Finset.mem_filter.mp hpC with ⟨hIcc, hpP, _⟩
    have hI := Finset.mem_Icc.mp hIcc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by rw [hflN]; omega⟩, hpP, (hmod_iff p).mp hkp⟩
  have hsdiff : B \ A ⊆ Finset.Ioc (N - 2 * h - 1) N ∪ N.primeFactors := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hnpA⟩
    rcases Finset.mem_filter.mp hpB with ⟨hIcc, hpP, hpc⟩
    rw [hflN] at hIcc; have hI := Finset.mem_Icc.mp hIcc
    by_cases hbig : N - 2 * h - 1 < p
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hbig, hI.2⟩)
    · refine Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpP, ?_, by omega⟩)
      by_contra hpndvd
      exact hnpA (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, by omega⟩, hpP, hpndvd⟩,
          (hmod_iff p).mpr hpc⟩)
  have hcard_diff : B.card - A.card ≤ 2 * h + 1 + Nat.log 2 N := by
    have hsd : (B \ A).card = B.card - A.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAB]
    rw [← hsd]
    have hIoc_card : (Finset.Ioc (N - 2 * h - 1) N).card ≤ 2 * h + 1 := by
      rw [Nat.card_Ioc]; omega
    exact (Finset.card_le_card hsdiff).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hIoc_card (SieveDirect.primeFactors_card_le_log2 (by omega))))
  have hAB_card := Finset.card_le_card hAB
  have hdiff_R : |(A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ)| ≤
      2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ) := by
    change |(A.card : ℝ) - (B.card : ℝ)| ≤ 2 * (h : ℝ) + 1 + (Nat.log 2 N : ℝ)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB_card)),
      ← Nat.cast_sub hAB_card]
    exact_mod_cast hcard_diff
  have herr_B := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := (N : ℝ)) (x := (N : ℝ))
    (Nat.cast_nonneg N) le_rfl hclt hccop
  have htri := abs_add_le
    ((A.card : ℝ) - (ChenCore.primeAPCount (N : ℝ) k c : ℝ))
    ((ChenCore.primeAPCount (N : ℝ) k c : ℝ) - ChenCore.li2 (N : ℝ) / (k.totient : ℝ))
  rw [sub_add_sub_cancel] at htri
  linarith

noncomputable def twinCtx14 {N h : ℕ} (h2h : 2 * h + 4 ≤ N)
    (hS : ChenTwin2h.SamePrimes2h N h) :
    ModOneSieveCtx N (2 * (h : ℝ) + 1) where
  Cand := ChenTwin2h.twinShiftedCand N h
  distFn := distTo2h14 h
  hEven := hS.even
  hN4 := by omega
  hE₀ := by positivity
  hcand_bounds := fun _ hm =>
    ⟨(ChenTwin2h.twinShiftedCand_mem_bounds h2h hm).1,
     (ChenTwin2h.twinShiftedCand_mem_bounds h2h hm).2,
     ChenTwin2h.twinShiftedCand_coprime_N hS hm⟩
  hdirect_ap := fun _ hk1 hNk => twin_direct_ap14 h2h hS hk1 hNk
  hdist_le := fun _ hm => by unfold distTo2h14; split_ifs <;> omega
  hdist_prime := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hle : 2 * h ≤ p + 2 * h := by omega
    have heq : distTo2h14 h (p + 2 * h) = p := by
      unfold distTo2h14; simp only [hle, ↓reduceIte]; omega
    rw [heq]; exact (Finset.mem_filter.mp hp).2.1
  hdist_inj := fun m₁ hm₁ m₂ hm₂ heq => by
    rcases Finset.mem_image.mp hm₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨p₂, _, rfl⟩
    have hle₁ : 2 * h ≤ p₁ + 2 * h := by omega
    have hle₂ : 2 * h ≤ p₂ + 2 * h := by omega
    unfold distTo2h14 at heq
    simp only [hle₁, hle₂, ↓reduceIte] at heq
    omega
  hswitch_ap := fun k hk1 hNk => by
    have hcop_2hk : Nat.Coprime (2 * h) k := hS.coprime_iff.mp hNk
    obtain ⟨hclt, hccop⟩ := mod_coprime14 hk1 hcop_2hk
    refine ⟨(2 * h) % k, hclt, hccop, fun m => ?_⟩
    rw [dvd_distTo2h14_iff]
    change m % k = (2 * h) % k ↔ m % k = (2 * h) % k; rfl

private lemma card_good188_twin_le {N h M : ℕ} (h2h : 2 * h + 4 ≤ N)
    (hS : ChenTwin2h.SamePrimes2h N h) (hNM : N ≤ M)
    {inst : DecidablePred (fun p : ℕ =>
      p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
        q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))} :
    (good188CandCtx (twinCtx14 h2h hS)).card ≤
      (@Finset.filter ℕ _ inst (Finset.Icc 2 M)).card := by
  let S := good188CandCtx (twinCtx14 h2h hS)
  have hinj : Set.InjOn (fun m => m - 2 * h) (S : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq => by
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hm₁).1 with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hm₂).1 with ⟨p₂, _, rfl⟩
    dsimp only at heq
    omega
  have hsub : S.image (fun m => m - 2 * h) ⊆ @Finset.filter ℕ _ inst (Finset.Icc 2 M) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hmS, rfl⟩
    rcases Finset.mem_filter.mp hmS with ⟨hmC, hgood⟩
    rcases Finset.mem_image.mp hmC with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_filter.mp hp₀ with ⟨hIcc, hp₀P, _⟩
    have hI := Finset.mem_Icc.mp hIcc
    have hadd_sub : p₀ + 2 * h - 2 * h = p₀ := by omega
    rw [hadd_sub]
    exact (@Finset.mem_filter ℕ _ inst _ p₀).mpr
      ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hp₀P, hgood⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

/-- Combines the `28 / 1000` analytic margin with the four `1 / 200` error budgets and the
`≤ (6 / 1000) * mainScale` pure Bombieri-Vinogradov remainder bound to leave `(1 / 500) * mainScale`. -/
private theorem ctx_good188_ge_one_500th_mainScale
    {N : ℕ} {E₀ C_tot : ℝ} (ctx : ModOneSieveCtx N E₀)
    (hlog : max 20 C_tot ≤ Real.log (N : ℝ))
    (hdir : (realDirectIntegral14 - 1 / 200) * ChenCore.mainScale N 1 - 51 * directRemError14 N ≤
      ∑ m ∈ roughCandCtx ctx, weightW (occVec14 N m))
    (hsw : (∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0) ≤
      (realSwitchIntegral14 + 1 / 200) * ChenCore.mainScale N 1 + switchRemError14 N)
    (hnsq : 180000 * ((roughNonSqfreeCtx ctx).card : ℝ) ≤ (1 / 200) * ChenCore.mainScale N 1)
    (hsm : 180000 * ((roughSmallCtx ctx).card : ℝ) ≤ (1 / 200) * ChenCore.mainScale N 1)
    (hrem : 51 * directRemError14 N + switchRemError14 N ≤
      C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) :
    (1 / 500 : ℝ) * ChenCore.mainScale N 1 ≤ ((good188CandCtx ctx).card : ℝ) := by
  have hN4 := ctx.hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨I_D, hID⟩ : ∃ x : ℝ, x = realDirectIntegral14 := ⟨_, rfl⟩
  obtain ⟨I_S, hIS⟩ : ∃ x : ℝ, x = realSwitchIntegral14 := ⟨_, rfl⟩
  have hmargin : (28 / 1000 : ℝ) ≤ I_D - I_S := by
    rw [hID, hIS]; exact real_margin_188_ge
  rw [← hID] at hdir
  rw [← hIS] at hsw
  have hlog20 : 20 ≤ Real.log (N : ℝ) := (le_max_left 20 C_tot).trans hlog
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hms_pos : 0 < ChenCore.mainScale N 1 := SieveDirect.mainScale_pos (by omega) le_rfl
  let R14 : ℝ := 51 * directRemError14 N + switchRemError14 N
  have hRle : R14 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
    dsimp [R14]
    refine hrem.trans ?_
    have h5 : C_tot ≤ (Real.log (N : ℝ)) ^ 5 :=
      ((le_max_right 20 C_tot).trans hlog).trans (le_self_pow₀ (by linarith) (by norm_num))
    calc C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ 9
        ≤ (Real.log (N : ℝ)) ^ 5 * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by gcongr
      _ = (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by field_simp [hlog_pos.ne']
  have hRem_le_ms : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤
      (6 / 1000 : ℝ) * ChenCore.mainScale N 1 := by
    have hlogsq : (400 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog20]
    have hstep1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤
        (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hrew : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 =
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((Real.log (N : ℝ)) ^ 2)⁻¹ := by
        field_simp [hlog_pos.ne']
      rw [hrew, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by rw [one_div]; exact inv_anti₀ (by norm_num) hlogsq) (by positivity)
    have hms_div := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
    simp only [Nat.cast_one, one_mul] at hms_div
    have hms_div' : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ ChenCore.mainScale N 1 := by
      have hmul_div : (1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
          (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      linarith only [hms_div, hmul_div]
    have hnn : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    linarith only [hstep1, hms_div', hnn]
  have hpw := ctx_pointwise_188_ineq ctx
  obtain ⟨S_dir, hSdir⟩ : ∃ x : ℝ, x = ∑ m ∈ roughCandCtx ctx, weightW (occVec14 N m) := ⟨_, rfl⟩
  obtain ⟨S_sw, hSsw⟩ : ∃ x : ℝ,
      x = ∑ m ∈ roughMainSwitchCtx ctx, max (weightW (occVec14 N m)) 0 := ⟨_, rfl⟩
  obtain ⟨C_nsq, hCnsq⟩ : ∃ x : ℝ, x = ((roughNonSqfreeCtx ctx).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_sm, hCsm⟩ : ∃ x : ℝ, x = ((roughSmallCtx ctx).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨C_gd, hCgd⟩ : ∃ x : ℝ, x = ((good188CandCtx ctx).card : ℝ) := ⟨_, rfl⟩
  rw [← hSdir, ← hSsw, ← hCnsq, ← hCsm, ← hCgd] at hpw
  rw [← hSdir] at hdir
  rw [← hSsw] at hsw
  rw [← hCnsq] at hnsq
  rw [← hCsm] at hsm
  rw [← hCgd]
  have hcoef_ge : (8 / 1000 : ℝ) * ChenCore.mainScale N 1 ≤
      (I_D - I_S - 4 / 200) * ChenCore.mainScale N 1 :=
    mul_le_mul_of_nonneg_right (by linarith only [hmargin]) hms_pos.le
  have hring_ms : (I_D - 1 / 200) * ChenCore.mainScale N 1 -
      (I_S + 1 / 200) * ChenCore.mainScale N 1 -
      (1 / 200) * ChenCore.mainScale N 1 -
      (1 / 200) * ChenCore.mainScale N 1 =
      (I_D - I_S - 4 / 200) * ChenCore.mainScale N 1 := by ring
  have hsplit : (1 / 500 : ℝ) * ChenCore.mainScale N 1 +
      (6 / 1000 : ℝ) * ChenCore.mainScale N 1 =
      (8 / 1000 : ℝ) * ChenCore.mainScale N 1 := by ring
  dsimp [R14] at hRle
  linarith only [hpw, hdir, hsw, hnsq, hsm, hcoef_ge, hring_ms, hsplit, hRle, hRem_le_ms]

end PureBV188

/-! ### Top-Level Unconditional Asymmetric `(1 ± 1.88)` and `(1 ± 1.887)` Main Theorems -/

/-- **Unconditional Asymmetric Binary Goldbach Theorem `(1 + 1.88)`** (via 1965 Bombieri-Vinogradov):
There exist `c_gb > 0` and `N₀ ≥ 6` such that every even `N ≥ N₀` has at least
`c_gb * ∏_{p ∣ N, p > 2} ((p - 1) / (p - 2)) * N / (log N)^2` representations `N = p + m`
with `p` prime and either `m` prime or `m = q₁ * q₂` with `q₁, q₂` prime and `q₁ ≤ q₂ ^ (88 / 100)`. -/
theorem unconditional_binary_goldbach_one_plus_188 : (letI := Classical.propDecidable;
∃ (c_gb : ℝ) (N₀ : ℕ),
  0 < c_gb ∧ 6 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → N % 2 = 0 →
    c_gb *
      (∏ r ∈ (Finset.Icc 3 N).filter (fun r : ℕ => r.Prime ∧ (r ∣ N)),
        (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
      (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
      ((((Finset.Icc 2 (N - 2)).filter
          (fun p : ℕ =>
            p.Prime ∧
            ((N - p).Prime ∨
             ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p ∧
               (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))).card : ℝ))) := by
  classical
  change ∃ (c : ℝ) (T : ℕ), 0 < c ∧ 6 ≤ T ∧ _
  obtain ⟨N₁, hN₁4, hDirect⟩ :=
    PureBV188.ctx_direct_sieve_lower_bound 2 (by norm_num) (1 / 200) (by norm_num)
  obtain ⟨N₂, hN₂4, hSwitch⟩ :=
    PureBV188.ctx_switched_sieve_upper_bound (1 / 200) (by norm_num)
  obtain ⟨N₃, _, hNonSq⟩ :=
    PureBV188.ctx_nonSquarefree_small (1 / 200) (by norm_num)
  obtain ⟨N₄, _, hSmall⟩ :=
    PureBV188.ctx_roughSmall_small (1 / 200) (by norm_num)
  obtain ⟨C_tot, hCtot, N_bv, hNbv4, hRem⟩ := PureBV188.total_rem14_bound
  let N_log : ℕ := ⌈Real.exp (max 20 C_tot)⌉₊
  let T : ℕ := max 6 (max (max N_bv N_log) (max (max N₁ N₂) (max N₃ N₄)))
  refine ⟨ChenCore.twinConst / 500, T,
    div_pos (lt_of_lt_of_le (by norm_num) ChenCore.twinConst_ge_half) (by norm_num),
    le_max_left .., ?_⟩
  intro N hN he
  have hEven : Even N := Nat.even_iff.mpr he
  have hNlim := (le_max_right 6 _).trans hN
  have hN_bv : N_bv ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNlim
  have hN_log : N_log ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNlim
  have hN₁ : N₁ ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hNlim
  have hN₂ : N₂ ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hNlim
  have hN₃ : N₃ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNlim
  have hN₄ : N₄ ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNlim
  have hN4 : 4 ≤ N := hNbv4.trans hN_bv
  have hlog : max 20 C_tot ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (max 20 C_tot)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hN_log))
  let ctx := PureBV188.goldbachCtx14 hEven hN4
  have hgood := PureBV188.ctx_good188_ge_one_500th_mainScale ctx hlog
    (hDirect N ctx hN₁) (hSwitch N ctx hN₂) (hNonSq N hN₃ ctx) (hSmall N hN₄ ctx) (hRem N hN_bv)
  have hprod : ∀ {inst_r : DecidablePred (fun r : ℕ => r.Prime ∧ r ∣ N)},
      @Finset.filter ℕ (fun r : ℕ => r.Prime ∧ r ∣ N) inst_r (Finset.Icc 3 N) =
      N.primeFactors.filter (2 < ·) := by
    intro inst_r; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hlo, _⟩, hp, hd⟩ => ⟨⟨hp, hd, by omega⟩, by omega⟩,
      fun ⟨⟨hp, hd, _⟩, hlo⟩ => ⟨⟨by omega, Nat.le_of_dvd (by omega) hd⟩, hp, hd⟩⟩
  refine le_trans ?_ (hgood.trans ((Nat.cast_le (α := ℝ)).mpr (PureBV188.card_good188_goldbach_le hEven hN4)))
  simp only [ChenCore.mainScale, ChenCore.singularFactor, mul_one, Nat.totient_one, Nat.cast_one, one_mul]
  rw [hprod]
  exact le_of_eq (by ring)

/-- **Unconditional Asymmetric Binary Goldbach Corollary `(1 + 1.887)`**:
Direct monotonicity corollary upgrading `(88 / 100)` to `(887 / 1000)` (surpassing Chen 1973
`(1 + 2)` and Li-Liu Aug 2026 unconditional `(1 + 1.90)` / `(1 + 1.894)`). -/
theorem unconditional_binary_goldbach_one_plus_1887 : (letI := Classical.propDecidable;
∃ (c_gb : ℝ) (N₀ : ℕ),
  0 < c_gb ∧ 6 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → N % 2 = 0 →
    c_gb *
      (∏ r ∈ (Finset.Icc 3 N).filter (fun r : ℕ => r.Prime ∧ (r ∣ N)),
        (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
      (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
      ((((Finset.Icc 2 (N - 2)).filter
          (fun p : ℕ =>
            p.Prime ∧
            ((N - p).Prime ∨
             ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p ∧
               (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((887 : ℝ) / 1000)))).card : ℝ))) := by
  obtain ⟨c_gb, N₀, hc, hN₀, hmain⟩ := unconditional_binary_goldbach_one_plus_188
  refine ⟨c_gb, N₀, hc, hN₀, fun N hN he => (hmain N hN he).trans ?_⟩
  have hsub : ∀ {inst₁ : DecidablePred (fun p : ℕ =>
        p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))}
      {inst₂ : DecidablePred (fun p : ℕ =>
        p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((887 : ℝ) / 1000)))},
      (@Finset.filter ℕ _ inst₁ (Finset.Icc 2 (N - 2))).card ≤
      (@Finset.filter ℕ _ inst₂ (Finset.Icc 2 (N - 2))).card := by
    intro inst₁ inst₂
    refine Finset.card_le_card fun p hp => ?_
    rcases (@Finset.mem_filter ℕ _ inst₁ _ p).mp hp with ⟨hI, hpP, hrep⟩
    refine (@Finset.mem_filter ℕ _ inst₂ _ p).mpr ⟨hI, hpP, hrep.imp_right ?_⟩
    rintro ⟨q₁, q₂, hq₁, hq₂, hmul, hle⟩
    have hq₂1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.one_le
    exact ⟨q₁, q₂, hq₁, hq₂, hmul,
      hle.trans (Real.rpow_le_rpow_of_exponent_le hq₂1 (by norm_num))⟩
  exact (Nat.cast_le (α := ℝ)).mpr hsub

/-- **Unconditional Asymmetric Shifted Twin Prime Theorem `(1 - 1.88)`** (via 1965 Bombieri-Vinogradov):
There exists an absolute constant `c_tw > 0` such that for every `h ≥ 1` and all sufficiently large `X`,
there are at least `c_tw * ∏_{p ∣ h, p > 2} ((p - 1) / (p - 2)) * X / (log X)^2` primes `p ≤ X`
for which `p + 2h` is either prime or `q₁ * q₂` with `q₁, q₂` prime and `q₁ ≤ q₂ ^ (88 / 100)`. -/
theorem unconditional_shifted_twin_prime_one_minus_188 : (letI := Classical.propDecidable;
∃ c_tw : ℝ, 0 < c_tw ∧
  ∀ h : ℕ, 1 ≤ h →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c_tw *
          (∏ r ∈ (Finset.Icc 3 (2 * h)).filter (fun r : ℕ => r.Prime ∧ (r ∣ h)),
            (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
          X / ((Real.log X) ^ 2) ≤
          ((((Finset.Icc 2 ⌊X⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧
                ((p + 2 * h).Prime ∨
                 ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h ∧
                   (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))).card : ℝ))) := by
  obtain ⟨N₂, _, hSwitch⟩ := PureBV188.ctx_switched_sieve_upper_bound (1 / 200) (by norm_num)
  obtain ⟨N₃, hN₃65, hNonSq⟩ := PureBV188.ctx_nonSquarefree_small (1 / 200) (by norm_num)
  obtain ⟨N₄, _, hSmall⟩ := PureBV188.ctx_roughSmall_small (1 / 200) (by norm_num)
  obtain ⟨C_tot, hCtot, N_bv, hNbv4, hRem⟩ := PureBV188.total_rem14_bound
  let N_log : ℕ := ⌈Real.exp (max 20 C_tot)⌉₊
  refine ⟨ChenCore.twinConst / 1500,
    div_pos (lt_of_lt_of_le (by norm_num) ChenCore.twinConst_ge_half) (by norm_num), ?_⟩
  intro h hh
  obtain ⟨N₁, _, hDirect⟩ :=
    PureBV188.ctx_direct_sieve_lower_bound (2 * (h : ℝ) + 1) (by positivity) (1 / 200) (by norm_num)
  let N_min : ℕ := max (max N₁ N₂) (max (max N₃ N₄) (max (max N_bv N_log) (4 * h + 4)))
  refine ⟨max 4 (3 * (N_min : ℝ)), le_max_left _ _, ?_⟩
  intro X hX
  have hX_min : 3 * (N_min : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hNmin_4h : 4 * h + 4 ≤ N_min :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hflX_ge : 3 * N_min ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX_min)
  have h2h_pos : 0 < 2 * h := by omega
  set q : ℕ := ⌊X⌋₊ / (2 * h) with hq_def
  have hq_ge2 : 2 ≤ q := by rw [hq_def, Nat.le_div_iff_mul_le h2h_pos]; omega
  set k : ℕ := Nat.log 2 q with hk_def
  set N : ℕ := 2 * h * 2 ^ k with hN_def
  have hS : ChenTwin2h.SamePrimes2h N h := ChenTwin2h.samePrimes2h_mul_two_pow h k
  have hN_le_flX : N ≤ ⌊X⌋₊ := by
    have hpow : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    calc N = 2 * h * 2 ^ k := rfl
      _ ≤ 2 * h * q := Nat.mul_le_mul_left (2 * h) hpow
      _ ≤ ⌊X⌋₊ := Nat.mul_div_le ⌊X⌋₊ (2 * h)
  have hflX_lt_2N : ⌊X⌋₊ < 2 * N := by
    have hpow_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hdiv_lt : ⌊X⌋₊ < 2 * h * (q + 1) := by
      have h0 : 2 * h * q + ⌊X⌋₊ % (2 * h) = ⌊X⌋₊ := Nat.div_add_mod ⌊X⌋₊ (2 * h)
      have h1 := Nat.mod_lt ⌊X⌋₊ h2h_pos
      rw [mul_add, mul_one]; omega
    have hmul_le : 2 * h * (q + 1) ≤ 2 * N := by
      calc 2 * h * (q + 1) ≤ 2 * h * 2 ^ (k + 1) := Nat.mul_le_mul_left (2 * h) hpow_lt
        _ = 2 * N := by rw [hN_def, pow_succ]; ring
    omega
  have hN_pos : 1 ≤ N := Nat.mul_pos h2h_pos (Nat.pow_pos (by norm_num))
  have hX_lt_3N : X ≤ 3 * (N : ℝ) := by
    have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (⌊X⌋₊ : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hflX_lt_2N
    have h3 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  have hN_ge_min : N_min ≤ N := by
    have h1 : 3 * (N_min : ℝ) ≤ 3 * (N : ℝ) := hX_min.trans hX_lt_3N
    exact_mod_cast (by linarith : (N_min : ℝ) ≤ (N : ℝ))
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge_min
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge_min
  have hN₃ : N₃ ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_min
  have hN₄ : N₄ ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_min
  have hN_bv : N_bv ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_min
  have hN_log : N_log ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hN_ge_min
  have h2hN : 2 * h + 4 ≤ N := by omega
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_le_X : (N : ℝ) ≤ X :=
    (by exact_mod_cast hN_le_flX : (N : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hlog : max 20 C_tot ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (max 20 C_tot)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hN_log))
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left 20 C_tot).trans hlog)
  have hlogX_ge : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log hN_posR hN_le_X
  let ctx := PureBV188.twinCtx14 h2hN hS
  have hgood := PureBV188.ctx_good188_ge_one_500th_mainScale ctx hlog
    (hDirect N ctx hN₁) (hSwitch N ctx hN₂) (hNonSq N hN₃ ctx) (hSmall N hN₄ ctx) (hRem N hN_bv)
  have hprod_eq : ∀ {inst_r : DecidablePred (fun r : ℕ => r.Prime ∧ r ∣ h)},
      @Finset.filter ℕ (fun r : ℕ => r.Prime ∧ r ∣ h) inst_r (Finset.Icc 3 (2 * h)) =
      N.primeFactors.filter (2 < ·) := by
    intro inst_r
    rw [hS.odd_primeFactors_eq hN_pos hh]
    ext r; simp
  have hprod_pos : 0 < ∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
    refine Finset.prod_pos fun r hr => ?_
    have hr2 : (2 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hr).2
    exact div_pos (by linarith) (by linarith)
  have hscale_cmp : (ChenCore.twinConst / 1500) *
        (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
        X / (Real.log X) ^ 2 ≤ (1 / 500 : ℝ) * ChenCore.mainScale N 1 := by
    simp only [ChenCore.mainScale, ChenCore.singularFactor, mul_one, Nat.totient_one, Nat.cast_one, one_mul]
    have hX_over : X / (Real.log X) ^ 2 ≤ 3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log X) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlogX_ge 2
      exact div_le_div₀ (by linarith) hX_lt_3N (sq_pos_of_pos hlog_pos) hsq
    have hfac_nn : 0 ≤ ChenCore.twinConst *
        (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) :=
      mul_nonneg ChenCore.twinConst_pos.le hprod_pos.le
    calc (ChenCore.twinConst / 1500) *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
            X / (Real.log X) ^ 2
        = (1 / 1500 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)))) *
            (X / (Real.log X) ^ 2) := by ring
      _ ≤ (1 / 1500 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)))) *
            (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hX_over (by positivity)
      _ = (1 / 500 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
  rw [hprod_eq]
  exact hscale_cmp.trans (hgood.trans ((Nat.cast_le (α := ℝ)).mpr (PureBV188.card_good188_twin_le h2hN hS hN_le_flX)))

/-- **Unconditional Asymmetric Shifted Twin Prime Corollary `(1 - 1.887)`**:
Direct monotonicity corollary upgrading `(88 / 100)` to `(887 / 1000)` for every shift `2h` (`h ≥ 1`). -/
theorem unconditional_shifted_twin_prime_one_minus_1887 : (letI := Classical.propDecidable;
∃ c_tw : ℝ, 0 < c_tw ∧
  ∀ h : ℕ, 1 ≤ h →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c_tw *
          (∏ r ∈ (Finset.Icc 3 (2 * h)).filter (fun r : ℕ => r.Prime ∧ (r ∣ h)),
            (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
          X / ((Real.log X) ^ 2) ≤
          ((((Finset.Icc 2 ⌊X⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧
                ((p + 2 * h).Prime ∨
                 ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h ∧
                   (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((887 : ℝ) / 1000)))).card : ℝ))) := by
  obtain ⟨c_tw, hc, hmain⟩ := unconditional_shifted_twin_prime_one_minus_188
  refine ⟨c_tw, hc, fun h hh => ?_⟩
  obtain ⟨X₀, hX₀, hX⟩ := hmain h hh
  refine ⟨X₀, hX₀, fun X hXle => (hX X hXle).trans ?_⟩
  have hsub : ∀ {inst₁ : DecidablePred (fun p : ℕ =>
        p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((88 : ℝ) / 100)))}
      {inst₂ : DecidablePred (fun p : ℕ =>
        p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ ((887 : ℝ) / 1000)))},
      (@Finset.filter ℕ _ inst₁ (Finset.Icc 2 ⌊X⌋₊)).card ≤
      (@Finset.filter ℕ _ inst₂ (Finset.Icc 2 ⌊X⌋₊)).card := by
    intro inst₁ inst₂
    refine Finset.card_le_card fun p hp => ?_
    rcases (@Finset.mem_filter ℕ _ inst₁ _ p).mp hp with ⟨hI, hpP, hrep⟩
    refine (@Finset.mem_filter ℕ _ inst₂ _ p).mpr ⟨hI, hpP, hrep.imp_right ?_⟩
    rintro ⟨q₁, q₂, hq₁, hq₂, hmul, hle⟩
    have hq₂1 : (1 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.one_le
    exact ⟨q₁, q₂, hq₁, hq₂, hmul,
      hle.trans (Real.rpow_le_rpow_of_exponent_le hq₂1 (by norm_num))⟩
  exact (Nat.cast_le (α := ℝ)).mpr hsub
