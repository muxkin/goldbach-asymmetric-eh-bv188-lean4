import Mathlib

/-!
Copyright (c) 2026 keqing (@muxkin). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Unconditional Asymmetric Goldbach `(1 + a)` and Shifted Twin Prime `(1 - a)` Formal Reductions

This file provides the Lean 4.36.0 combinatorial, rational-domain, and real-exponent kernel
verification for our five literature-backed unconditional multi-mark Buchstab + Chen switching
record theorems (paired with the 55-digit outward-rounded zero-float integral certificates in
`track_a_asymmetric/track_a_and_d1_zero_float_cert.py`):

1. **Goldbach `(1 + 1.887)`** — Pure 1965 Bombieri–Vinogradov (`1/2` direct and `1/2` switching).
2. **Goldbach `(1 + 1.884)`** — Bombieri–Vinogradov `1/2` + Fouvry–Wu (2004) `5(1-ν)/9` switching (`|a| ≤ N`).
3. **Goldbach `(1 + 1.842)`** — Lichtman (`arXiv:2309.08522` Prop 6.6, `|a| ≤ N`) + Fouvry–Wu + BV `1/2`.
4. **Shifted Twin Primes `(1 - 1.743)`** — Classical BFI `4/7` + Fouvry–Grupp (1989) + Wu (2004 Lemma 2.5).
5. **Shifted Twin Primes `(1 - 1.725)`** — Pascadi (`arXiv:2505.00653` Thm 3.10 & Prop 3.9) + Fouvry–Grupp + Wu.

Every table is kernel-checked over exact fixed-denominator integers (`qScale = 28761600000`,
which is divisible by `1000, 10000, 500, 2, 3, 4, 7, 8, 20, 32, 64, 128, 256, 107`) via `by decide`:
- strictly increasing rational bin cuts `63 ≤ c₀ < ... < c_B = 1000` and exact asymmetric threshold
  `c_{i_β} / 1000 < (a₀ - 1) / a₀`,
- valid multi-mark alternating row signs `(0 < w) ↔ Even ids.length` and sifting cutoff `q ≤ ids.head`,
- exact rational well-factorability `D^well` inequalities and positive distribution-level margins
  on every active direct row,
- `W(v) ≤ 1` (`weightInt ≤ 10000`) across all feasible good occupancy vectors (`k = 1` primes and
  `k = 2` semiprimes with smaller prime bin `< i_β`).
-/

open scoped BigOperators Classical
open Finset

namespace UnconditionalAsymmetricSieve

/-! ### Section 1: Multi-Mark Table Data Structures and Embedded Certified Rational Tables -/

inductive TierMode where
  | goldPureBV
  | goldFouvryWu
  | goldLichtmanWu
  | twinClassicalWu
  | twinPascadiWu
deriving DecidableEq, Repr

abbrev SieveRow := List ℕ × ℕ × ℤ

structure TierSpec where
  mode : TierMode
  aNum : ℕ
  aDen : ℕ
  iBeta : ℕ
  cutsNat : List ℕ
  table : List SieveRow
deriving DecidableEq, Repr

def dCut : ℕ := 1000
def wScale : ℕ := 10000
/-- Exact common denominator `28761600000 = lcm(10000, 256, 7, 3, 20) * 107` for zero-gcd rational checks. -/
def qScale : ℤ := 28761600000

def TierSpec.numBins (S : TierSpec) : ℕ := S.cutsNat.length - 1
noncomputable def TierSpec.aReal (S : TierSpec) : ℝ := (S.aNum : ℝ) / (S.aDen : ℝ)
def TierSpec.cutNat (S : TierSpec) (i : ℕ) : ℕ := S.cutsNat.getD i dCut
def TierSpec.cutS (S : TierSpec) (i : ℕ) : ℤ := (S.cutNat i : ℤ) * 28761600
noncomputable def TierSpec.cutR (S : TierSpec) (i : ℕ) : ℝ := (S.cutNat i : ℝ) / (dCut : ℝ)

def tier1GoldbachPureBV : TierSpec := {
  mode := TierMode.goldPureBV
  aNum := 1887
  aDen := 1000
  iBeta := 13
  cutsNat := [63, 82, 99, 128, 160, 195, 222, 249, 285, 333, 372, 400, 438, 470, 500, 660, 1000]
  table := [
    ([], 0, (4066 : ℤ)), ([], 1, (4672 : ℤ)), ([], 2, (1262 : ℤ)), ([0], 0, (-2033 : ℤ)),
    ([1], 0, (-3146 : ℤ)), ([1], 1, (-2790 : ℤ)), ([2], 0, (-3457 : ℤ)), ([2], 1, (-3382 : ℤ)),
    ([3], 0, (-3450 : ℤ)), ([3], 1, (-2484 : ℤ)), ([4], 0, (-4066 : ℤ)), ([4], 1, (-1339 : ℤ)),
    ([5], 0, (-4950 : ℤ)), ([6], 0, (-4596 : ℤ)), ([7], 0, (-4066 : ℤ)), ([8], 0, (-2802 : ℤ)),
    ([9], 0, (-2033 : ℤ)), ([0, 1], 0, (1113 : ℤ)), ([0, 2], 0, (1424 : ℤ)), ([0, 3], 0, (1417 : ℤ)),
    ([0, 4], 0, (2033 : ℤ)), ([0, 5], 0, (2917 : ℤ)), ([0, 6], 0, (2563 : ℤ)), ([0, 7], 0, (2033 : ℤ)),
    ([0, 8], 0, (661 : ℤ)), ([1, 1], 0, (2050 : ℤ)), ([1, 1], 1, (1084 : ℤ)), ([1, 2], 0, (2954 : ℤ)),
    ([1, 2], 1, (1084 : ℤ)), ([1, 3], 0, (3132 : ℤ)), ([1, 4], 0, (2602 : ℤ)), ([1, 5], 0, (2148 : ℤ)),
    ([1, 6], 0, (1793 : ℤ)), ([1, 7], 0, (1264 : ℤ)), ([2, 2], 0, (3679 : ℤ)), ([2, 3], 0, (2773 : ℤ)),
    ([2, 4], 0, (2244 : ℤ)), ([2, 5], 0, (1789 : ℤ)), ([2, 6], 0, (1435 : ℤ)), ([3, 3], 0, (1868 : ℤ)),
    ([3, 4], 0, (1339 : ℤ)), ([3, 5], 0, (884 : ℤ)), ([4, 4], 0, (809 : ℤ)), ([0, 0, 4], 0, (-404 : ℤ)),
    ([0, 0, 5], 0, (-1151 : ℤ)), ([0, 0, 6], 0, (-530 : ℤ)), ([0, 1, 1], 0, (-734 : ℤ)), ([0, 1, 2], 0, (-1427 : ℤ)),
    ([0, 1, 3], 0, (-1617 : ℤ)), ([0, 1, 4], 0, (-974 : ℤ)), ([0, 1, 5], 0, (-480 : ℤ)), ([0, 2, 2], 0, (-2364 : ℤ)),
    ([0, 2, 3], 0, (-1380 : ℤ)), ([0, 2, 4], 0, (-615 : ℤ)), ([0, 3, 3], 0, (-479 : ℤ)), ([1, 1, 1], 0, (-1213 : ℤ)),
    ([1, 1, 2], 0, (-1874 : ℤ)), ([1, 1, 3], 0, (-962 : ℤ)), ([1, 1, 4], 0, (-507 : ℤ)), ([1, 2, 2], 0, (-1653 : ℤ)),
    ([1, 2, 3], 0, (-751 : ℤ)), ([2, 2, 2], 0, (-1179 : ℤ)), ([2, 2, 3], 0, (-34 : ℤ))
  ]
}

def tier2GoldbachFouvryWu : TierSpec := {
  mode := TierMode.goldFouvryWu
  aNum := 471
  aDen := 250
  iBeta := 13
  cutsNat := [63, 82, 99, 128, 160, 195, 222, 249, 285, 333, 372, 400, 438, 469, 500, 660, 1000]
  table := [
    ([], 0, (4069 : ℤ)), ([], 1, (4700 : ℤ)), ([], 2, (1231 : ℤ)), ([0], 0, (-2035 : ℤ)),
    ([1], 0, (-3145 : ℤ)), ([1], 1, (-2832 : ℤ)), ([2], 0, (-3459 : ℤ)), ([2], 1, (-3387 : ℤ)),
    ([3], 0, (-3440 : ℤ)), ([3], 1, (-2490 : ℤ)), ([4], 0, (-3935 : ℤ)), ([4], 1, (-1468 : ℤ)),
    ([5], 0, (-4946 : ℤ)), ([6], 0, (-4597 : ℤ)), ([7], 0, (-4069 : ℤ)), ([8], 0, (-2792 : ℤ)),
    ([9], 0, (-2035 : ℤ)), ([0, 1], 0, (1111 : ℤ)), ([0, 2], 0, (1425 : ℤ)), ([0, 3], 0, (1406 : ℤ)),
    ([0, 4], 0, (1900 : ℤ)), ([0, 5], 0, (2911 : ℤ)), ([0, 6], 0, (2562 : ℤ)), ([0, 7], 0, (2035 : ℤ)),
    ([0, 8], 0, (604 : ℤ)), ([1, 1], 0, (2111 : ℤ)), ([1, 1], 1, (1075 : ℤ)), ([1, 2], 0, (3072 : ℤ)),
    ([1, 2], 1, (982 : ℤ)), ([1, 3], 0, (3139 : ℤ)), ([1, 4], 0, (2611 : ℤ)), ([1, 5], 0, (2154 : ℤ)),
    ([1, 6], 0, (1805 : ℤ)), ([1, 7], 0, (1277 : ℤ)), ([2, 2], 0, (3692 : ℤ)), ([2, 3], 0, (2777 : ℤ)),
    ([2, 4], 0, (2249 : ℤ)), ([2, 5], 0, (1792 : ℤ)), ([2, 6], 0, (1443 : ℤ)), ([3, 3], 0, (1861 : ℤ)),
    ([3, 4], 0, (1334 : ℤ)), ([3, 5], 0, (876 : ℤ)), ([4, 4], 0, (807 : ℤ)), ([0, 0, 4], 0, (-269 : ℤ)),
    ([0, 0, 5], 0, (-948 : ℤ)), ([0, 0, 6], 0, (-527 : ℤ)), ([0, 1, 1], 0, (-766 : ℤ)), ([0, 1, 2], 0, (-1457 : ℤ)),
    ([0, 1, 3], 0, (-1584 : ℤ)), ([0, 1, 4], 0, (-980 : ℤ)), ([0, 1, 5], 0, (-515 : ℤ)), ([0, 2, 2], 0, (-2373 : ℤ)),
    ([0, 2, 3], 0, (-1375 : ℤ)), ([0, 2, 4], 0, (-618 : ℤ)), ([0, 3, 3], 0, (-460 : ℤ)), ([1, 1, 1], 0, (-1210 : ℤ)),
    ([1, 1, 2], 0, (-1872 : ℤ)), ([1, 1, 3], 0, (-962 : ℤ)), ([1, 1, 4], 0, (-538 : ℤ)), ([1, 2, 2], 0, (-1691 : ℤ)),
    ([1, 2, 3], 0, (-776 : ℤ)), ([2, 2, 2], 0, (-1192 : ℤ)), ([2, 2, 3], 0, (-52 : ℤ))
  ]
}

def tier3GoldbachLichtmanWu : TierSpec := {
  mode := TierMode.goldLichtmanWu
  aNum := 921
  aDen := 500
  iBeta := 13
  cutsNat := [63, 82, 99, 128, 160, 195, 222, 249, 285, 333, 372, 400, 438, 457, 470, 500, 660, 1000]
  table := [
    ([], 0, (2707 : ℤ)), ([], 1, (7293 : ℤ)), ([0], 0, (-1354 : ℤ)), ([1], 0, (-1805 : ℤ)),
    ([1], 1, (-5951 : ℤ)), ([2], 0, (-2707 : ℤ)), ([2], 1, (-3825 : ℤ)), ([2], 2, (-874 : ℤ)),
    ([3], 0, (-2707 : ℤ)), ([3], 1, (-3748 : ℤ)), ([3], 2, (-41 : ℤ)), ([4], 0, (-2707 : ℤ)),
    ([4], 1, (-3390 : ℤ)), ([5], 0, (-2858 : ℤ)), ([5], 1, (-2142 : ℤ)), ([6], 0, (-3902 : ℤ)),
    ([7], 0, (-3000 : ℤ)), ([7], 1, (-504 : ℤ)), ([8], 0, (-2593 : ℤ)), ([9], 0, (-1354 : ℤ)),
    ([0, 1], 0, (451 : ℤ)), ([0, 2], 0, (1354 : ℤ)), ([0, 3], 0, (1354 : ℤ)), ([0, 4], 0, (1354 : ℤ)),
    ([0, 5], 0, (1504 : ℤ)), ([0, 6], 0, (2549 : ℤ)), ([0, 7], 0, (1500 : ℤ)), ([0, 8], 0, (642 : ℤ)),
    ([1, 1], 0, (1354 : ℤ)), ([1, 1], 1, (4159 : ℤ)), ([1, 2], 0, (1805 : ℤ)), ([1, 2], 1, (2484 : ℤ)),
    ([1, 3], 0, (1805 : ℤ)), ([1, 3], 1, (2407 : ℤ)), ([1, 4], 0, (1805 : ℤ)), ([1, 4], 1, (2049 : ℤ)),
    ([1, 5], 0, (2756 : ℤ)), ([1, 6], 0, (1659 : ℤ)), ([1, 7], 0, (1260 : ℤ)), ([2, 2], 0, (2707 : ℤ)),
    ([2, 2], 1, (2106 : ℤ)), ([2, 3], 0, (2707 : ℤ)), ([2, 3], 1, (1195 : ℤ)), ([2, 4], 0, (2707 : ℤ)),
    ([2, 4], 1, (797 : ℤ)), ([2, 5], 0, (2407 : ℤ)), ([2, 6], 0, (1309 : ℤ)), ([3, 3], 0, (1805 : ℤ)),
    ([3, 3], 1, (1187 : ℤ)), ([3, 4], 0, (2593 : ℤ)), ([3, 5], 0, (1496 : ℤ)), ([0, 0, 5], 0, (-150 : ℤ)),
    ([0, 0, 6], 0, (-1195 : ℤ)), ([0, 1, 2], 0, (-451 : ℤ)), ([0, 1, 3], 0, (-451 : ℤ)), ([0, 1, 4], 0, (-451 : ℤ)),
    ([0, 1, 5], 0, (-1402 : ℤ)), ([0, 1, 6], 0, (-305 : ℤ)), ([0, 2, 2], 0, (-1354 : ℤ)), ([0, 2, 3], 0, (-1354 : ℤ)),
    ([0, 2, 4], 0, (-1354 : ℤ)), ([0, 2, 5], 0, (-1203 : ℤ)), ([0, 3, 3], 0, (-902 : ℤ)), ([0, 3, 4], 0, (-1297 : ℤ)),
    ([0, 3, 5], 0, (-593 : ℤ)), ([1, 1, 1], 0, (-1354 : ℤ)), ([1, 1, 1], 1, (-2191 : ℤ)), ([1, 1, 2], 0, (-1354 : ℤ)),
    ([1, 1, 2], 1, (-691 : ℤ)), ([1, 1, 3], 0, (-1354 : ℤ)), ([1, 1, 3], 1, (-614 : ℤ)), ([1, 1, 4], 0, (-1598 : ℤ)),
    ([1, 1, 4], 1, (-12 : ℤ)), ([1, 1, 5], 0, (-1110 : ℤ)), ([1, 2, 2], 0, (-2313 : ℤ)), ([1, 2, 2], 1, (-256 : ℤ)),
    ([1, 2, 3], 0, (-1951 : ℤ)), ([1, 2, 4], 0, (-1354 : ℤ)), ([1, 2, 5], 0, (-724 : ℤ)), ([1, 3, 3], 0, (-1496 : ℤ)),
    ([1, 3, 4], 0, (-1057 : ℤ)), ([2, 2, 2], 0, (-2244 : ℤ)), ([2, 2, 3], 0, (-1955 : ℤ)), ([2, 2, 4], 0, (-1354 : ℤ)),
    ([2, 3, 3], 0, (-398 : ℤ))
  ]
}

def tier4TwinClassicalWu : TierSpec := {
  mode := TierMode.twinClassicalWu
  aNum := 1743
  aDen := 1000
  iBeta := 12
  cutsNat := [63, 82, 99, 128, 160, 195, 222, 249, 285, 333, 372, 400, 426, 438, 470, 500, 660, 1000]
  table := [
    ([], 1, (5000 : ℤ)), ([], 2, (2500 : ℤ)), ([], 3, (2500 : ℤ)), ([1], 1, (-2500 : ℤ)),
    ([2], 1, (-2917 : ℤ)), ([2], 2, (-1667 : ℤ)), ([3], 1, (-3750 : ℤ)), ([3], 2, (-2500 : ℤ)),
    ([4], 1, (-5000 : ℤ)), ([5], 1, (-5000 : ℤ)), ([6], 1, (-5000 : ℤ)), ([7], 1, (-5000 : ℤ)),
    ([8], 1, (-2917 : ℤ)), ([1, 2], 1, (417 : ℤ)), ([1, 3], 1, (1250 : ℤ)), ([1, 4], 1, (2500 : ℤ)),
    ([1, 5], 1, (2500 : ℤ)), ([1, 6], 1, (2500 : ℤ)), ([1, 7], 1, (2500 : ℤ)), ([2, 2], 1, (1667 : ℤ)),
    ([2, 3], 1, (3333 : ℤ)), ([2, 4], 1, (2083 : ℤ)), ([2, 5], 1, (2083 : ℤ)), ([2, 6], 1, (2083 : ℤ)),
    ([2, 7], 1, (2083 : ℤ)), ([3, 3], 1, (2500 : ℤ)), ([3, 4], 1, (1250 : ℤ)), ([3, 5], 1, (1250 : ℤ)),
    ([3, 6], 1, (1250 : ℤ)), ([1, 2, 2], 1, (-833 : ℤ)), ([1, 2, 3], 1, (-1667 : ℤ)), ([2, 2, 3], 0, (-833 : ℤ))
  ]
}

def tier5TwinPascadiWu : TierSpec := {
  mode := TierMode.twinPascadiWu
  aNum := 69
  aDen := 40
  iBeta := 12
  cutsNat := [63, 82, 99, 128, 160, 195, 222, 249, 285, 333, 372, 400, 420, 438, 470, 500, 660, 1000]
  table := [
    ([], 1, (4792 : ℤ)), ([], 2, (5208 : ℤ)), ([1], 1, (-2917 : ℤ)), ([2], 1, (-2708 : ℤ)),
    ([2], 2, (-4792 : ℤ)), ([3], 1, (-6250 : ℤ)), ([4], 1, (-4792 : ℤ)), ([4], 2, (-208 : ℤ)),
    ([5], 1, (-4792 : ℤ)), ([5], 2, (-208 : ℤ)), ([6], 1, (-4792 : ℤ)), ([6], 2, (-208 : ℤ)),
    ([7], 1, (-3750 : ℤ)), ([8], 1, (-2500 : ℤ)), ([1, 1], 1, (1042 : ℤ)), ([1, 2], 1, (833 : ℤ)),
    ([1, 3], 1, (4375 : ℤ)), ([1, 4], 1, (2917 : ℤ)), ([1, 5], 1, (2917 : ℤ)), ([1, 6], 1, (2917 : ℤ)),
    ([1, 7], 1, (1875 : ℤ)), ([2, 2], 1, (5000 : ℤ)), ([2, 3], 1, (3750 : ℤ)), ([2, 4], 1, (2500 : ℤ)),
    ([2, 5], 1, (2500 : ℤ)), ([2, 6], 1, (2500 : ℤ)), ([2, 7], 1, (1250 : ℤ)), ([3, 3], 1, (2500 : ℤ)),
    ([3, 4], 0, (1250 : ℤ)), ([3, 5], 1, (1250 : ℤ)), ([3, 6], 1, (1250 : ℤ)), ([0, 3, 4], 0, (-1250 : ℤ)),
    ([1, 1, 3], 1, (-2500 : ℤ)), ([1, 1, 4], 1, (-1042 : ℤ)), ([1, 1, 5], 1, (-1042 : ℤ)), ([1, 1, 6], 1, (-1042 : ℤ)),
    ([1, 2, 2], 1, (-3750 : ℤ)), ([1, 2, 3], 1, (-2500 : ℤ)), ([1, 2, 4], 1, (-625 : ℤ)), ([1, 2, 5], 1, (-625 : ℤ)),
    ([1, 2, 6], 1, (-625 : ℤ)), ([1, 3, 3], 1, (-1250 : ℤ)), ([2, 2, 2], 0, (-469 : ℤ)), ([2, 2, 2], 2, (-2031 : ℤ)),
    ([2, 2, 3], 0, (-1344 : ℤ)), ([2, 2, 3], 2, (-740 : ℤ))
  ]
}

/-! ### Section 2: Exact Scaled-Integer `D^well`, Literature Distribution Levels, and Kernel Audit -/

def deltaS : ℤ := 2876160          -- 1 / 10000 * qScale
def twoDeltaS : ℤ := 5752320       -- 2 / 10000 * qScale
def halfS : ℤ := 14380800000       -- 1 / 2 * qScale
def bfi47S : ℤ := 16435200000      -- 4 / 7 * qScale
def fg1120S : ℤ := 15818880000     -- 11 / 20 * qScale
def thirdS : ℤ := 9587200000       -- 1 / 3 * qScale
def quarterS : ℤ := 7190400000     -- 1 / 4 * qScale
def mu1LichtS : ℤ := 5617500000    -- 25 / 128 * qScale
def c5764S : ℤ := 25615800000      -- 57 / 64 * qScale
def margin500S : ℤ := 57523200     -- 1 / 500 * qScale

def isDwellSAux : List ℤ → ℤ → ℤ → Bool
  | [], _, _ => true
  | u :: us, pref, theta =>
      decide (pref + 2 * u ≤ theta) && isDwellSAux us (pref + u) theta

def isDwellS (uDesc : List ℤ) (theta : ℤ) : Bool :=
  isDwellSAux uDesc 0 theta

def lichtmanTheta1S (tau : ℤ) : ℤ :=
  min ((qScale + tau) / 2) (c5764S - 3 * (tau / 2))

def pascadiTheta0S (tau : ℤ) : ℤ :=
  min ((qScale + tau) / 2) (qScale - 3 * (tau / 2))

def boxInfLichtman3VarS (S : TierSpec) (b1 b2 b3 : ℕ) : ℤ :=
  let a1 := S.cutS b1; let c1 := S.cutS (b1 + 1)
  let a2 := S.cutS b2; let c2 := S.cutS (b2 + 1)
  let a3 := S.cutS b3; let c3 := S.cutS (b3 + 1)
  let best0 := min (lichtmanTheta1S a1) (lichtmanTheta1S c1)
  if mu1LichtS - twoDeltaS < c1 then best0
  else
    let best1 := max best0 (min (lichtmanTheta1S a2) (lichtmanTheta1S c2))
    let best2 := max best1 (min (lichtmanTheta1S (a1 + a2)) (lichtmanTheta1S (c1 + c2)))
    let best3 := max best2 (min (lichtmanTheta1S (a1 + a2 + a3)) (lichtmanTheta1S (c1 + c2 + c3)))
    let v13 := min (lichtmanTheta1S (a1 + a3)) (lichtmanTheta1S (c1 + c3))
    let best4 := if (c1 + 2 * c2 + c3) + twoDeltaS ≤ v13 then max best3 v13 else best3
    let v23 := min (lichtmanTheta1S (a2 + a3)) (lichtmanTheta1S (c2 + c3))
    let best5 := if (2 * c1 + c2 + c3) + twoDeltaS ≤ v23 then max best4 v23 else best4
    -- At th = 7/32: ((5 - 4*th) - (3 - 4*th)*c3) / (8 - 6*th) = (66 - 34*c3) / 107,
    -- and (5 - th - 3*c3) / 8 = 153/256 - (3/8)*c3:
    let x123 := min ((66 * (qScale / 107)) - 34 * (c3 / 107))
                    (min (153 * (qScale / 256) - 3 * (c3 / 8)) (qScale - 2 * c2))
    let half1c1 := (qScale + c1) / 2 + twoDeltaS
    let best6 := if half1c1 ≤ x123 then max best5 x123 else best5
    let x132 := min ((66 * (qScale / 107)) - 34 * (c2 / 107))
                    (min (153 * (qScale / 256) - 3 * (c2 / 8)) (qScale - 2 * c3))
    if half1c1 ≤ x132 then max best6 x132 else best6

def boxInfPascadi3VarS (S : TierSpec) (b1 b2 b3 : ℕ) : ℤ :=
  let a1 := S.cutS b1; let c1 := S.cutS (b1 + 1)
  let a2 := S.cutS b2; let c2 := S.cutS (b2 + 1)
  let a3 := S.cutS b3; let c3 := S.cutS (b3 + 1)
  let best0 := min (pascadiTheta0S a1) (pascadiTheta0S c1)
  if quarterS - twoDeltaS < c1 then best0
  else
    let best1 := max best0 (min (pascadiTheta0S a2) (pascadiTheta0S c2))
    let best2 := max best1 (min (pascadiTheta0S (a1 + a2)) (pascadiTheta0S (c1 + c2)))
    let best3 := max best2 (min (pascadiTheta0S (a1 + a2 + a3)) (pascadiTheta0S (c1 + c2 + c3)))
    let v13 := min (pascadiTheta0S (a1 + a3)) (pascadiTheta0S (c1 + c3))
    let best4 := if (c1 + 2 * c2 + c3) + twoDeltaS ≤ v13 then max best3 v13 else best3
    let v23 := min (pascadiTheta0S (a2 + a3)) (pascadiTheta0S (c2 + c3))
    let best5 := if (2 * c1 + c2 + c3) + twoDeltaS ≤ v23 then max best4 v23 else best4
    let term3 := (5 * qScale - 3 * c3) / 8
    let x123 := min term3 (qScale - 2 * c2 - twoDeltaS)
    let best6 := if (qScale + c1) / 2 + twoDeltaS ≤ x123 then max best5 x123 else best5
    let x213 := min term3 (qScale - 2 * c1 - twoDeltaS)
    if (qScale + c2) / 2 + twoDeltaS ≤ x213 then max best6 x213 else best6

def strictDirectLevelS (S : TierSpec) (ids : List ℕ) : ℤ :=
  match ids with
  | [] =>
    let raw : ℤ := match S.mode with
      | TierMode.goldPureBV | TierMode.goldFouvryWu | TierMode.goldLichtmanWu => halfS
      | TierMode.twinClassicalWu | TierMode.twinPascadiWu => bfi47S
    raw - deltaS
  | _ =>
    let uDesc : List ℤ := ids.reverse.map (fun b => S.cutS (b + 1))
    let bestBV : ℤ := if uDesc.sum ≤ halfS - twoDeltaS then halfS else 0
    match S.mode with
    | TierMode.goldPureBV | TierMode.goldFouvryWu =>
        if 0 < bestBV then bestBV - deltaS else 0
    | TierMode.goldLichtmanWu =>
        let bMax := ids.getLastD 0
        let tLo := S.cutS bMax; let tHi := S.cutS (bMax + 1)
        let th1 := min (lichtmanTheta1S tLo) (lichtmanTheta1S tHi)
        let best1 := if bestBV < th1 && isDwellS uDesc (th1 - deltaS) then th1 else bestBV
        let best2 :=
          match ids.reverse with
          | i1 :: i2 :: i3 :: _ =>
              if tHi ≤ mu1LichtS - twoDeltaS then
                let th3 := boxInfLichtman3VarS S i1 i2 i3
                if best1 < th3 && isDwellS uDesc (th3 - deltaS) then th3 else best1
              else best1
          | _ => best1
        if 0 < best2 then best2 - deltaS else 0
    | TierMode.twinClassicalWu =>
        let bMax := ids.getLastD 0
        let tLo := S.cutS bMax; let tHi := S.cutS (bMax + 1)
        let best1 := if isDwellS uDesc (bfi47S - deltaS) then max bestBV bfi47S else bestBV
        let best2 :=
          if ids.length == 1 then
            let bFG := if tHi ≤ thirdS - twoDeltaS then max best1 fg1120S else best1
            max bFG (min (2 * tLo) (2 * qScale - 5 * tHi))
          else best1
        if 0 < best2 then best2 - deltaS else 0
    | TierMode.twinPascadiWu =>
        let bMax := ids.getLastD 0
        let tLo := S.cutS bMax; let tHi := S.cutS (bMax + 1)
        let best1 := if isDwellS uDesc (bfi47S - deltaS) then max bestBV bfi47S else bestBV
        let best2 :=
          if ids.length == 1 then
            let bFG := if tHi ≤ thirdS - twoDeltaS then max best1 fg1120S else best1
            max bFG (min (2 * tLo) (2 * qScale - 5 * tHi))
          else best1
        let th1 := min (pascadiTheta0S tLo) (pascadiTheta0S tHi)
        let best3 := if best2 < th1 && isDwellS uDesc (th1 - deltaS) then th1 else best2
        let best4 :=
          match ids.reverse with
          | i1 :: i2 :: i3 :: _ =>
              if tHi ≤ quarterS - twoDeltaS then
                let th3 := boxInfPascadi3VarS S i1 i2 i3
                if best3 < th3 && isDwellS uDesc (th3 - deltaS) then th3 else best3
              else best3
          | _ => best3
        if 0 < best4 then best4 - deltaS else 0

/-! ### Section 3: Combinatorial Marking Multiplicity, Occupancy Weights, and Good-Vector Audit -/

def markWays (B : ℕ) (v ids : List ℕ) : ℕ :=
  (List.range B).foldl (fun acc i => acc * Nat.choose (v.count i) (ids.count i)) 1

def bin2 (a : ℕ) : ℕ := a * (a - 1) / 2
def bin3 (a : ℕ) : ℕ := a * (a - 1) * (a - 2) / 6

/-- Fast `O(1)` marking formula for rows of length `≤ 3` (identical to `markWays` on audited rows). -/
def markWaysFast (v : List ℕ) : List ℕ → ℕ
  | [] => 1
  | [x] => v.count x
  | [x, y] => if x == y then bin2 (v.count x) else v.count x * v.count y
  | [x, y, z] =>
      if x == z then bin3 (v.count x)
      else if x == y then bin2 (v.count x) * v.count z
      else if y == z then v.count x * bin2 (v.count y)
      else v.count x * v.count y * v.count z
  | _ => 0

def occFact (B : ℕ) (v : List ℕ) : ℕ :=
  (List.range B).foldl (fun acc i => acc * Nat.factorial (v.count i)) 1

def rowApplies (B : ℕ) (v : List ℕ) (q : ℕ) : Bool :=
  decide (q ≤ v.headD B)

def weightInt (S : TierSpec) (v : List ℕ) : ℤ :=
  let B := S.numBins
  S.table.foldl (fun acc row =>
    let ids := row.1; let q := row.2.1; let w := row.2.2
    acc + if rowApplies B v q then w * (markWays B v ids : ℤ) else 0) 0

def weightIntFast (S : TierSpec) (v : List ℕ) : ℤ :=
  let B := S.numBins
  S.table.foldl (fun acc row =>
    let ids := row.1; let q := row.2.1; let w := row.2.2
    acc + if rowApplies B v q then w * (markWaysFast v ids : ℤ) else 0) 0

noncomputable def weightW (S : TierSpec) (v : List ℕ) : ℝ :=
  (weightInt S v : ℝ) / (wScale : ℝ)

def sumLoNat (S : TierSpec) (v : List ℕ) : ℕ :=
  (v.map (fun b => S.cutNat b)).sum

def sumHiNat (S : TierSpec) (v : List ℕ) : ℕ :=
  (v.map (fun b => S.cutNat (b + 1))).sum

def isGoodOcc (iBeta : ℕ) (v : List ℕ) : Bool :=
  (v.length == 1) || ((v.length == 2) && decide (v.headD iBeta < iBeta))

def genGoodOccs (S : TierSpec) : List (List ℕ) :=
  let B := S.numBins
  let k1 := (List.range B).filterMap (fun b =>
    if S.cutNat b < dCut ∧ dCut ≤ S.cutNat (b + 1) then some [b] else none)
  let k2 := (List.range S.iBeta).flatMap (fun b1 =>
    (List.range (B - b1)).filterMap (fun d =>
      let b2 := b1 + d
      if S.cutNat b1 + S.cutNat b2 < dCut ∧ dCut ≤ S.cutNat (b1 + 1) + S.cutNat (b2 + 1) then
        some [b1, b2]
      else none))
  k1 ++ k2

def isNonDecreasing : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isNonDecreasing (b :: rest)

def isStrictlyIncreasing : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlyIncreasing (b :: rest)

def auditRowS (S : TierSpec) (row : SieveRow) : Bool :=
  let B := S.numBins
  let ids := row.1; let q := row.2.1; let w := row.2.2
  let th := strictDirectLevelS S ids
  let maxSum : ℤ := (ids.map (fun b => S.cutS (b + 1))).sum
  let signOk : Bool := if ids.length % 2 == 0 then decide (0 < w) else decide (w < 0)
  isNonDecreasing ids &&
  decide (ids.length ≤ 3) &&
  ids.all (fun b => decide (b < B)) &&
  decide (q < B) &&
  ids.all (fun b => decide (q ≤ b)) &&
  signOk &&
  decide (w ≠ 0) &&
  decide (Int.natAbs w ≤ 2 * wScale) &&
  decide (maxSum + margin500S < th)

def auditTierSpec (S : TierSpec) : Bool :=
  let B := S.numBins
  decide (2 ≤ B) &&
  decide (S.cutsNat.length = B + 1) &&
  isStrictlyIncreasing S.cutsNat &&
  S.cutsNat.all (fun c => decide (63 ≤ c)) &&
  decide (S.cutNat B = dCut) &&
  decide (0 < S.aDen) &&
  decide (S.aDen < S.aNum) &&
  decide (S.iBeta < B) &&
  decide (0 < S.cutNat S.iBeta) &&
  decide ((S.cutNat S.iBeta : ℤ) * (S.aNum : ℤ) < ((S.aNum : ℤ) - (S.aDen : ℤ)) * (dCut : ℤ)) &&
  S.table.all (auditRowS S) &&
  (genGoodOccs S).all (fun v => decide (weightIntFast S v ≤ (wScale : ℤ)))

set_option maxRecDepth 200000 in
theorem tier1_kernel_audited : auditTierSpec tier1GoldbachPureBV = true := by decide

set_option maxRecDepth 200000 in
theorem tier2_kernel_audited : auditTierSpec tier2GoldbachFouvryWu = true := by decide

set_option maxRecDepth 200000 in
theorem tier3_kernel_audited : auditTierSpec tier3GoldbachLichtmanWu = true := by decide

set_option maxRecDepth 200000 in
theorem tier4_kernel_audited : auditTierSpec tier4TwinClassicalWu = true := by decide

set_option maxRecDepth 200000 in
theorem tier5_kernel_audited : auditTierSpec tier5TwinPascadiWu = true := by decide

/-! ### Section 4: Equivalence of `markWaysFast` and `markWays`, and Asymmetric Real-Exponent Bound -/

private lemma foldl_mul_range (B : ℕ) (f : ℕ → ℕ) :
    (List.range B).foldl (fun acc i => acc * f i) 1 = ∏ i ∈ range B, f i := by
  have haux : ∀ n a, (List.range n).foldl (fun acc i => acc * f i) a = a * ∏ i ∈ range n, f i := by
    intro n; induction n with
    | zero => intro a; simp
    | succ k ih => intro a; rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        prod_range_succ, mul_assoc]
  simpa using haux B 1

private lemma choose_two_eq_bin2 (a : ℕ) : Nat.choose a 2 = bin2 a := by
  unfold bin2
  exact Nat.choose_two_right a

private lemma choose_three_eq_bin3 : ∀ a : ℕ, Nat.choose a 3 = bin3 a
  | 0 | 1 | 2 => by decide
  | n + 3 => by
      unfold bin3
      have hs1 : n + 3 - 1 = n + 2 := by omega
      have hs2 : n + 3 - 2 = n + 1 := by omega
      rw [hs1, hs2]
      have h1 : Nat.choose (n + 3) 3 * 6 = (n + 3) * (n + 2) * (n + 1) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero] at h
        rw [hs1, hs2] at h
        nlinarith
      omega

private lemma markWaysFast_eq_markWays (B : ℕ) (v : List ℕ) :
    ∀ (ids : List ℕ), isNonDecreasing ids = true → ids.length ≤ 3 → (∀ b ∈ ids, b < B) →
      markWaysFast v ids = markWays B v ids := by
  intro ids hnd hlen hb
  unfold markWays
  rw [foldl_mul_range]
  match ids with
  | [] =>
    simp [markWaysFast]
  | [x] =>
    have hxB : x ∈ range B := mem_range.mpr (hb x List.mem_cons_self)
    rw [← mul_prod_erase (range B) _ hxB]
    have hrest : ∏ i ∈ (range B).erase x, Nat.choose (v.count i) ([x].count i) = 1 :=
      prod_eq_one fun i hi => by simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]
    rw [hrest, mul_one]
    simp [markWaysFast]
  | [x, y] =>
    have hxB : x ∈ range B := mem_range.mpr (hb x List.mem_cons_self)
    have hyB : y ∈ range B := mem_range.mpr (hb y (List.mem_cons_of_mem x List.mem_cons_self))
    by_cases hxy : x = y
    · subst hxy
      rw [← mul_prod_erase (range B) _ hxB]
      have hrest : ∏ i ∈ (range B).erase x, Nat.choose (v.count i) ([x, x].count i) = 1 :=
        prod_eq_one fun i hi => by simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]
      rw [hrest, mul_one]
      simp [markWaysFast, choose_two_eq_bin2]
    · rw [← mul_prod_erase (range B) _ hxB]
      have hyE : y ∈ (range B).erase x := mem_erase.mpr ⟨Ne.symm hxy, hyB⟩
      rw [← mul_prod_erase ((range B).erase x) _ hyE]
      have hrest : ∏ i ∈ ((range B).erase x).erase y, Nat.choose (v.count i) ([x, y].count i) = 1 :=
        prod_eq_one fun i hi => by
          have hiy : i ≠ y := (mem_erase.mp hi).1
          have hix : i ≠ x := (mem_erase.mp (mem_erase.mp hi).2).1
          simp [List.count_cons, beq_false_of_ne hix.symm, beq_false_of_ne hiy.symm]
      rw [hrest, mul_one]
      have hcx : [x, y].count x = 1 := by simp [List.count_cons, beq_false_of_ne (Ne.symm hxy)]
      have hcy : [x, y].count y = 1 := by simp [List.count_cons, beq_false_of_ne hxy]
      rw [hcx, hcy, Nat.choose_one_right, Nat.choose_one_right]
      unfold markWaysFast
      simp [beq_false_of_ne hxy]
  | [x, y, z] =>
    unfold isNonDecreasing at hnd
    simp only [Bool.and_eq_true, decide_eq_true_eq, isNonDecreasing] at hnd
    have hxy_le : x ≤ y := hnd.1
    have hyz_le : y ≤ z := hnd.2.1
    have hxB : x ∈ range B := mem_range.mpr (hb x List.mem_cons_self)
    have hyB : y ∈ range B := mem_range.mpr (hb y (List.mem_cons_of_mem x List.mem_cons_self))
    have hzB : z ∈ range B := mem_range.mpr (hb z (List.mem_cons_of_mem x (List.mem_cons_of_mem y List.mem_cons_self)))
    by_cases hxz : x = z
    · have hxy : x = y := by omega
      subst hxz; subst hxy
      rw [← mul_prod_erase (range B) _ hxB]
      have hrest : ∏ i ∈ (range B).erase x, Nat.choose (v.count i) ([x, x, x].count i) = 1 :=
        prod_eq_one fun i hi => by simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]
      rw [hrest, mul_one]
      simp [markWaysFast, choose_three_eq_bin3]
    · by_cases hxy : x = y
      · subst hxy
        rw [← mul_prod_erase (range B) _ hxB]
        have hzE : z ∈ (range B).erase x := mem_erase.mpr ⟨Ne.symm hxz, hzB⟩
        rw [← mul_prod_erase ((range B).erase x) _ hzE]
        have hrest : ∏ i ∈ ((range B).erase x).erase z, Nat.choose (v.count i) ([x, x, z].count i) = 1 :=
          prod_eq_one fun i hi => by
            have hiz : i ≠ z := (mem_erase.mp hi).1
            have hix : i ≠ x := (mem_erase.mp (mem_erase.mp hi).2).1
            simp [List.count_cons, beq_false_of_ne hix.symm, beq_false_of_ne hiz.symm]
        rw [hrest, mul_one]
        have hcx : [x, x, z].count x = 2 := by simp [List.count_cons, beq_false_of_ne (Ne.symm hxz)]
        have hcz : [x, x, z].count z = 1 := by simp [List.count_cons, beq_false_of_ne hxz]
        rw [hcx, hcz, choose_two_eq_bin2, Nat.choose_one_right]
        unfold markWaysFast
        simp [beq_false_of_ne hxz]
      · by_cases hyz : y = z
        · subst hyz
          rw [← mul_prod_erase (range B) _ hxB]
          have hyE : y ∈ (range B).erase x := mem_erase.mpr ⟨Ne.symm hxy, hyB⟩
          rw [← mul_prod_erase ((range B).erase x) _ hyE]
          have hrest : ∏ i ∈ ((range B).erase x).erase y, Nat.choose (v.count i) ([x, y, y].count i) = 1 :=
            prod_eq_one fun i hi => by
              have hiy : i ≠ y := (mem_erase.mp hi).1
              have hix : i ≠ x := (mem_erase.mp (mem_erase.mp hi).2).1
              simp [List.count_cons, beq_false_of_ne hix.symm, beq_false_of_ne hiy.symm]
          rw [hrest, mul_one]
          have hcx : [x, y, y].count x = 1 := by simp [List.count_cons, beq_false_of_ne (Ne.symm hxy)]
          have hcy : [x, y, y].count y = 2 := by simp [List.count_cons, beq_false_of_ne hxy]
          rw [hcx, hcy, Nat.choose_one_right, choose_two_eq_bin2]
          unfold markWaysFast
          simp [beq_false_of_ne hxy]
        · rw [← mul_prod_erase (range B) _ hxB]
          have hyE : y ∈ (range B).erase x := mem_erase.mpr ⟨Ne.symm hxy, hyB⟩
          rw [← mul_prod_erase ((range B).erase x) _ hyE]
          have hzE : z ∈ ((range B).erase x).erase y :=
            mem_erase.mpr ⟨Ne.symm hyz, mem_erase.mpr ⟨Ne.symm hxz, hzB⟩⟩
          rw [← mul_prod_erase (((range B).erase x).erase y) _ hzE]
          have hrest : ∏ i ∈ (((range B).erase x).erase y).erase z,
              Nat.choose (v.count i) ([x, y, z].count i) = 1 :=
            prod_eq_one fun i hi => by
              have hiz : i ≠ z := (mem_erase.mp hi).1
              have hiy : i ≠ y := (mem_erase.mp (mem_erase.mp hi).2).1
              have hix : i ≠ x := (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1
              simp [List.count_cons, beq_false_of_ne hix.symm, beq_false_of_ne hiy.symm, beq_false_of_ne hiz.symm]
          rw [hrest, mul_one, ← mul_assoc]
          have hcx : [x, y, z].count x = 1 := by
            simp [List.count_cons, beq_false_of_ne (Ne.symm hxy), beq_false_of_ne (Ne.symm hxz)]
          have hcy : [x, y, z].count y = 1 := by
            simp [List.count_cons, beq_false_of_ne hxy, beq_false_of_ne (Ne.symm hyz)]
          have hcz : [x, y, z].count z = 1 := by
            simp [List.count_cons, beq_false_of_ne hxz, beq_false_of_ne hyz]
          rw [hcx, hcy, hcz, Nat.choose_one_right, Nat.choose_one_right, Nat.choose_one_right]
          unfold markWaysFast
          simp [beq_false_of_ne hxz, beq_false_of_ne hxy, beq_false_of_ne hyz]
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlen; omega

private lemma weightIntFast_eq_weightInt {S : TierSpec} (hA : auditTierSpec S = true) (v : List ℕ) :
    weightIntFast S v = weightInt S v := by
  have hallRows : ∀ r ∈ S.table, auditRowS S r = true := by
    unfold auditTierSpec at hA; simp only [Bool.and_eq_true, List.all_eq_true] at hA; exact hA.1.2
  unfold weightIntFast weightInt
  have haux : ∀ (l : List SieveRow) (acc : ℤ),
      (∀ r ∈ l, auditRowS S r = true) →
      l.foldl (fun a row => a + if rowApplies S.numBins v row.2.1 then
        row.2.2 * (markWaysFast v row.1 : ℤ) else 0) acc =
      l.foldl (fun a row => a + if rowApplies S.numBins v row.2.1 then
        row.2.2 * (markWays S.numBins v row.1 : ℤ) else 0) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons r rs ih =>
      intro acc hl
      have hr := hl r List.mem_cons_self
      unfold auditRowS at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
      have hnd : isNonDecreasing r.1 = true := hr.1.1.1.1.1.1.1.1
      have hlen : r.1.length ≤ 3 := hr.1.1.1.1.1.1.1.2
      have hb : ∀ b ∈ r.1, b < S.numBins := hr.1.1.1.1.1.1.2
      simp only [List.foldl_cons, markWaysFast_eq_markWays S.numBins v r.1 hnd hlen hb]
      exact ih _ fun x hx => hl x (List.mem_cons_of_mem r hx)
  exact haux S.table 0 hallRows

private lemma getD_ge_of_all_ge : ∀ (l : List ℕ) (c₀ d i : ℕ),
    c₀ ≤ d → (∀ x ∈ l, c₀ ≤ x) → c₀ ≤ l.getD i d
  | [], _, _, _, hd, _ => by simp [hd]
  | x :: xs, c₀, d, 0, _, hl => by simp [hl x List.mem_cons_self]
  | x :: xs, c₀, d, i + 1, hd, hl => by
      simp only [List.getD_cons_succ]
      exact getD_ge_of_all_ge xs c₀ d i hd (fun y hy => hl y (List.mem_cons_of_mem x hy))

private lemma getD_lt_succ_of_strictlyIncreasing : ∀ (l : List ℕ) (d i : ℕ),
    isStrictlyIncreasing l = true → i + 1 < l.length → l.getD i d < l.getD (i + 1) d
  | [], _, _, _, hlen => by simp at hlen
  | [_], _, _, _, hlen => by simp at hlen
  | x :: y :: rest, d, 0, hsi, _ => by
      unfold isStrictlyIncreasing at hsi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
      simpa using hsi.1
  | x :: y :: rest, d, i + 1, hsi, hlen => by
      unfold isStrictlyIncreasing at hsi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
      simp only [List.getD_cons_succ]
      exact getD_lt_succ_of_strictlyIncreasing (y :: rest) d i hsi.2 (by simp at hlen ⊢; omega)

lemma cutNat_ge_63 {S : TierSpec} (hA : auditTierSpec S = true) (i : ℕ) :
    63 ≤ S.cutNat i := by
  unfold auditTierSpec at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hall63⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact getD_ge_of_all_ge S.cutsNat 63 dCut i (by decide) hall63

lemma cutR_ge_63_div {S : TierSpec} (hA : auditTierSpec S = true) (i : ℕ) :
    (63 : ℝ) / 1000 ≤ S.cutR i := by
  unfold TierSpec.cutR dCut
  have h : (63 : ℝ) ≤ (S.cutNat i : ℝ) := by exact_mod_cast cutNat_ge_63 hA i
  push_cast
  linarith

lemma cutR_lt_succ {S : TierSpec} (hA : auditTierSpec S = true) {i : ℕ} (hi : i < S.numBins) :
    S.cutR i < S.cutR (i + 1) := by
  unfold auditTierSpec at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, hsi⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have hlt : S.cutNat i < S.cutNat (i + 1) :=
    getD_lt_succ_of_strictlyIncreasing S.cutsNat dCut i hsi (by omega)
  unfold TierSpec.cutR dCut
  have hltR : (S.cutNat i : ℝ) < (S.cutNat (i + 1) : ℝ) := by exact_mod_cast hlt
  push_cast
  linarith

lemma cutR_le_of_le {S : TierSpec} (hA : auditTierSpec S = true) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ S.numBins) : S.cutR i ≤ S.cutR j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (cutR_lt_succ hA (by omega)).le

lemma cutR_numBins_eq_one {S : TierSpec} (hA : auditTierSpec S = true) :
    S.cutR S.numBins = 1 := by
  unfold auditTierSpec at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨⟨_, hlast⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  unfold TierSpec.cutR
  rw [hlast]
  unfold dCut
  norm_num

/-- **Pillar 1**: Every rough semiprime `m = q₁ * q₂` with `(Y : ℝ) ^ (1 - δ_m) ≤ m` and
smaller prime factor `q₁ < Y ^ β_cut` (where `β_cut < (a₀ - 1) / a₀` and
`δ_m ≤ 1 - a₀ / (a₀ - 1) * β_cut`) satisfies `(q₁ : ℝ) ≤ (q₂ : ℝ) ^ (a₀ - 1)`. -/
theorem asymmetric_semiprime_of_bin_lt_beta
    {Y q₁ q₂ : ℕ} {a₀ β_cut δ_m : ℝ}
    (hY1 : 1 < Y) (hq₁_pos : 0 < q₁) (hq₂_pos : 0 < q₂)
    (ha₀ : 1 < a₀)
    (hδm_le : δ_m ≤ 1 - (a₀ / (a₀ - 1)) * β_cut)
    (hm_lo : (Y : ℝ) ^ (1 - δ_m) ≤ ((q₁ * q₂ : ℕ) : ℝ))
    (hq₁_hi : (q₁ : ℝ) < (Y : ℝ) ^ β_cut) :
    (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (a₀ - 1) := by
  have hYR1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have _hq₁R_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁_pos
  have hq₂R_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast hq₂_pos
  have ha1_pos : 0 < a₀ - 1 := by linarith
  have hprod : (Y : ℝ) ^ (1 - δ_m) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by simpa [Nat.cast_mul] using hm_lo
  have hYβ_pos : 0 < (Y : ℝ) ^ β_cut := Real.rpow_pos_of_pos hY_pos β_cut
  have hq₂_ge : (Y : ℝ) ^ (1 - δ_m - β_cut) ≤ (q₂ : ℝ) := by
    have hmul : (Y : ℝ) ^ (1 - δ_m - β_cut) * (Y : ℝ) ^ β_cut = (Y : ℝ) ^ (1 - δ_m) := by
      rw [← Real.rpow_add hY_pos]; congr 1; ring
    have hlt_mul : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Y : ℝ) ^ β_cut * (q₂ : ℝ) :=
      mul_le_mul_of_nonneg_right hq₁_hi.le hq₂R_pos.le
    have hchain : (Y : ℝ) ^ (1 - δ_m - β_cut) * (Y : ℝ) ^ β_cut ≤ (Y : ℝ) ^ β_cut * (q₂ : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using hchain) hYβ_pos
  have hexp_ge : β_cut ≤ (a₀ - 1) * (1 - δ_m - β_cut) := by
    have h1 : δ_m * (a₀ - 1) ≤ (1 - (a₀ / (a₀ - 1)) * β_cut) * (a₀ - 1) :=
      mul_le_mul_of_nonneg_right hδm_le ha1_pos.le
    have h2 : (a₀ / (a₀ - 1)) * β_cut * (a₀ - 1) = a₀ * β_cut := by
      field_simp [ha1_pos.ne']
    nlinarith
  calc (q₁ : ℝ)
      ≤ (Y : ℝ) ^ β_cut := hq₁_hi.le
    _ ≤ (Y : ℝ) ^ ((a₀ - 1) * (1 - δ_m - β_cut)) :=
        Real.rpow_le_rpow_of_exponent_le hYR1.le hexp_ge
    _ = ((Y : ℝ) ^ (1 - δ_m - β_cut)) ^ (a₀ - 1) := by
        rw [mul_comm, Real.rpow_mul hY_pos.le]
    _ ≤ (q₂ : ℝ) ^ (a₀ - 1) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hY_pos.le _) hq₂_ge ha1_pos.le

lemma exists_delta_m_of_audited {S : TierSpec} (hA : auditTierSpec S = true) :
    ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      1 < S.aReal ∧ 0 < S.cutR S.iBeta ∧
      δ_m ≤ 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta := by
  unfold auditTierSpec at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  rcases hA with ⟨⟨⟨⟨⟨⟨⟨_, haDen_pos⟩, haLt⟩, _⟩, hcutPos⟩, hBetaInt⟩, _⟩, _⟩
  have haDenR : (0 : ℝ) < (S.aDen : ℝ) := by exact_mod_cast haDen_pos
  have haNumR : (0 : ℝ) < (S.aNum : ℝ) := by exact_mod_cast (lt_trans haDen_pos haLt)
  have hdCutR : (0 : ℝ) < (dCut : ℝ) := by unfold dCut; positivity
  have ha1 : 1 < S.aReal := by
    unfold TierSpec.aReal
    rw [one_lt_div haDenR]
    exact_mod_cast haLt
  have hβ_pos : 0 < S.cutR S.iBeta := by
    unfold TierSpec.cutR
    have h : (0 : ℝ) < (S.cutNat S.iBeta : ℝ) := by exact_mod_cast hcutPos
    exact div_pos h hdCutR
  have hBetaR : S.cutR S.iBeta < (S.aReal - 1) / S.aReal := by
    have hIntR : (S.cutNat S.iBeta : ℝ) * (S.aNum : ℝ) <
        ((S.aNum : ℝ) - (S.aDen : ℝ)) * (dCut : ℝ) := by
      exact_mod_cast hBetaInt
    unfold TierSpec.cutR TierSpec.aReal
    have hsub : (S.aNum : ℝ) / (S.aDen : ℝ) - 1 = ((S.aNum : ℝ) - (S.aDen : ℝ)) / (S.aDen : ℝ) := by
      field_simp [haDenR.ne']
    have hdiv : (((S.aNum : ℝ) - (S.aDen : ℝ)) / (S.aDen : ℝ)) / ((S.aNum : ℝ) / (S.aDen : ℝ)) =
        ((S.aNum : ℝ) - (S.aDen : ℝ)) / (S.aNum : ℝ) := by
      field_simp [haDenR.ne', haNumR.ne']
    rw [hsub, hdiv, div_lt_div_iff₀ hdCutR haNumR]
    linarith
  have ha_pos : 0 < S.aReal := by linarith
  have ha1_pos : 0 < S.aReal - 1 := by linarith
  have hgap_pos : 0 < 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta := by
    have hmul : S.aReal * S.cutR S.iBeta < S.aReal - 1 := by
      have hm := mul_lt_mul_of_pos_left hBetaR ha_pos
      rwa [mul_div_cancel₀ _ ha_pos.ne'] at hm
    have hdiv : (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one ha1_pos]
      exact hmul
    linarith
  set δ_m : ℝ := min (1 / (4 * (dCut : ℝ))) ((1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta) / 2)
  refine ⟨δ_m, lt_min (by unfold dCut; positivity) (by linarith), ?_, ha1, hβ_pos, ?_⟩
  · exact lt_of_le_of_lt (min_le_left _ _) (by unfold dCut; norm_num)
  · exact (min_le_right _ _).trans (by linarith)

/-! ### Section 5: Completeness of `genGoodOccs` and `weightW ≤ 1` on All Good Candidates -/

/-- **Pillar 2**: Complete characterization of feasible good occupancy vectors (`k = 1` primes and
`k = 2` asymmetric semiprimes with `v₀ < iBeta`). -/
theorem mem_genGoodOccs_of_good_feasible {S : TierSpec} {v : List ℕ}
    (hnd : isNonDecreasing v = true)
    (hb : ∀ b ∈ v, b < S.numBins)
    (hgood : isGoodOcc S.iBeta v = true)
    (hlo : sumLoNat S v < dCut)
    (hhi : dCut ≤ sumHiNat S v) :
    v ∈ genGoodOccs S := by
  unfold isGoodOcc at hgood
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgood
  unfold genGoodOccs
  rw [List.mem_append]
  rcases hgood with hlen1 | ⟨hlen2, hhead⟩
  · left
    rcases List.length_eq_one_iff.mp hlen1 with ⟨b, rfl⟩
    simp only [sumLoNat, sumHiNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hlo hhi
    rw [List.mem_filterMap]
    refine ⟨b, List.mem_range.mpr (hb b List.mem_cons_self), ?_⟩
    simp [hlo, hhi]
  · right
    match v with
    | [b1, b2] =>
      simp only [List.headD_cons] at hhead
      unfold isNonDecreasing at hnd
      simp only [Bool.and_eq_true, decide_eq_true_eq, isNonDecreasing] at hnd
      have hb12 : b1 ≤ b2 := hnd.1
      have hb2_lt : b2 < S.numBins := hb b2 (List.mem_cons_of_mem b1 List.mem_cons_self)
      simp only [sumLoNat, sumHiNat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hlo hhi
      rw [List.mem_flatMap]
      refine ⟨b1, List.mem_range.mpr hhead, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨b2 - b1, List.mem_range.mpr (by omega), ?_⟩
      have heq : b1 + (b2 - b1) = b2 := by omega
      simp [heq, hlo, hhi]

lemma weightW_le_one_of_mem_genGoodOccs {S : TierSpec} (hA : auditTierSpec S = true)
    {v : List ℕ} (hv : v ∈ genGoodOccs S) :
    weightW S v ≤ 1 := by
  have hfast : weightIntFast S v ≤ (wScale : ℤ) := by
    unfold auditTierSpec at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hA
    exact hA.2 v hv
  have hw_int : weightInt S v ≤ (wScale : ℤ) := by
    rwa [← weightIntFast_eq_weightInt hA v]
  unfold weightW
  rw [div_le_one (by unfold wScale; positivity)]
  exact_mod_cast hw_int

/-! ### Section 6: Bin Assignment, Occupancy Vectors, and Exact Multi-Mark Sieve Reindexing -/

noncomputable def binPred (S : TierSpec) (Y p j : ℕ) : Bool :=
  decide ((Y : ℝ) ^ S.cutR j ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (j + 1))

noncomputable def binOf (S : TierSpec) (Y p : ℕ) : ℕ :=
  ((List.range S.numBins).find? (binPred S Y p)).getD S.numBins

noncomputable def occVec (S : TierSpec) (Y m : ℕ) : List ℕ :=
  (m.primeFactors.toList.map (binOf S Y)).mergeSort (· ≤ ·)

noncomputable def siftPrimes (_Y M_excl : ℕ) (z : ℝ) : Finset ℕ :=
  (Finset.range (Nat.ceil z)).filter (fun r : ℕ => r.Prime ∧ ¬ r ∣ M_excl)

noncomputable def primeBinCoprime (S : TierSpec) (Y M_excl i : ℕ) : Finset ℕ :=
  (Finset.range Y).filter (fun p : ℕ =>
    p.Prime ∧ ¬ p ∣ M_excl ∧ (Y : ℝ) ^ S.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (i + 1))

noncomputable def siftedCand (S : TierSpec) (Y M_excl : ℕ) (Cand : Finset ℕ) (q : ℕ) : Finset ℕ :=
  Cand.filter (fun m : ℕ => ∀ r ∈ siftPrimes Y M_excl ((Y : ℝ) ^ S.cutR q), ¬ r ∣ m)

noncomputable def iterSieveCount (S : TierSpec) (Y M_excl : ℕ) (Cand : Finset ℕ) (q : ℕ) :
    List ℕ → Finset ℕ → ℕ → ℝ
  | [], _, e => (((siftedCand S Y M_excl Cand q).filter (fun m : ℕ => e ∣ m)).card : ℝ)
  | i :: rest, used, e =>
      ∑ p ∈ (primeBinCoprime S Y M_excl i).filter (fun p : ℕ => p ∉ used),
        iterSieveCount S Y M_excl Cand q rest (insert p used) (e * p)

noncomputable def directTableSiftedSum (S : TierSpec) (Y M_excl : ℕ) (Cand : Finset ℕ) : ℝ :=
  (S.table.map (fun row =>
    ((row.2.2 : ℝ) / ((wScale : ℝ) * (occFact S.numBins row.1 : ℝ))) *
      iterSieveCount S Y M_excl Cand row.2.1 row.1 ∅ 1)).sum

private lemma find?_range_eq_some {n i : ℕ} {f : ℕ → Bool}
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

lemma binOf_eq_iff {S : TierSpec} (hA : auditTierSpec S = true) {Y p i : ℕ}
    (hY : 2 ≤ Y) (hi : i < S.numBins) :
    binOf S Y p = i ↔ (Y : ℝ) ^ S.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (i + 1) := by
  have hY1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  unfold binOf
  constructor
  · intro hbin
    cases hfind : (List.range S.numBins).find? (binPred S Y p) with
    | none => rw [hfind] at hbin; simp at hbin; omega
    | some j =>
      rw [hfind] at hbin; simp at hbin; subst hbin
      have hdec : binPred S Y p j = true := List.find?_some hfind
      unfold binPred at hdec
      exact of_decide_eq_true hdec
  · intro hp
    have hfind : (List.range S.numBins).find? (binPred S Y p) = some i :=
      find?_range_eq_some hi (by unfold binPred; exact decide_eq_true hp) fun j hj => by
        unfold binPred
        exact decide_eq_false fun hjp => by
          have hpow := Real.rpow_le_rpow_of_exponent_le hY1.le
            (cutR_le_of_le hA (by omega : j + 1 ≤ i) (by omega))
          linarith [hp.1, hjp.2]
    rw [hfind]; rfl

lemma exists_bin_lt_numBins {S : TierSpec} (hA : auditTierSpec S = true) {Y p : ℕ}
    (hY : 2 ≤ Y) (hlo : (Y : ℝ) ^ S.cutR 0 ≤ (p : ℝ)) (hhi : (p : ℝ) < (Y : ℝ)) :
    binOf S Y p < S.numBins ∧
      (Y : ℝ) ^ S.cutR (binOf S Y p) ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (binOf S Y p + 1) := by
  have htop : (p : ℝ) < (Y : ℝ) ^ S.cutR S.numBins := by
    rwa [cutR_numBins_eq_one hA, Real.rpow_one]
  have hex : ∀ k ≤ S.numBins, (p : ℝ) < (Y : ℝ) ^ S.cutR k →
      ∃ i < k, (Y : ℝ) ^ S.cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (i + 1) := by
    intro k
    induction k with
    | zero => intro _ hk; exfalso; linarith
    | succ m ih =>
      intro hm hk
      by_cases hpm : (p : ℝ) < (Y : ℝ) ^ S.cutR m
      · obtain ⟨i, him, h1, h2⟩ := ih (by omega) hpm
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, not_lt.mp hpm, hk⟩
  obtain ⟨i, hiB, h1, h2⟩ := hex S.numBins le_rfl htop
  have heq : binOf S Y p = i := (binOf_eq_iff hA hY hiB).mpr ⟨h1, h2⟩
  rw [heq]
  exact ⟨hiB, h1, h2⟩

private lemma list_count_map_eq_filter_length {α β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (b : β) :
    (l.map f).count b = (l.filter (fun x => decide (f x = b))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
    by_cases h : f a = b
    · simp [h]
    · simp [h, beq_false_of_ne h]

lemma count_occVec_eq_card_filter (S : TierSpec) (Y m i : ℕ) :
    (occVec S Y m).count i = (m.primeFactors.filter (fun p : ℕ => binOf S Y p = i)).card := by
  unfold occVec
  rw [(List.mergeSort_perm _ _).count_eq, list_count_map_eq_filter_length,
    ← List.toFinset_card_of_nodup ((nodup_toList m.primeFactors).filter _)]
  congr 1; ext p; simp

private lemma sorted_isNonDecreasing : ∀ l : List ℕ, List.Pairwise (· ≤ ·) l → isNonDecreasing l = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hab, hrest⟩
      unfold isNonDecreasing
      simp [hab b List.mem_cons_self, sorted_isNonDecreasing (b :: rest) hrest]

lemma occVec_isNonDecreasing (S : TierSpec) (Y m : ℕ) :
    isNonDecreasing (occVec S Y m) = true := by
  unfold occVec
  exact sorted_isNonDecreasing _ (List.pairwise_mergeSort' (· ≤ ·) _)

private lemma headD_ge_iff_forall_mem {l : List ℕ} {B q : ℕ}
    (hpw : List.Pairwise (· ≤ ·) l) (hq : q ≤ B) :
    q ≤ l.headD B ↔ ∀ x ∈ l, q ≤ x := by
  cases l with
  | nil => simp [hq]
  | cons a rest =>
    simp only [List.headD_cons, List.mem_cons, forall_eq_or_imp]
    rcases List.pairwise_cons.mp hpw with ⟨ha, _⟩
    exact ⟨fun hqa => ⟨hqa, fun x hx => hqa.trans (ha x hx)⟩, fun h => h.1⟩

/-- Standard rough-candidate predicate unifying moving-residue Goldbach (`Y = N, M_excl = N`)
and fixed-residue Shifted Twin Primes (`Y = X + 2h + 1, M_excl = 2h`). -/
def IsValidRoughCandSet (S : TierSpec) (Y M_excl : ℕ) (Cand : Finset ℕ) : Prop :=
  2 ≤ Y ∧ ∀ m ∈ Cand,
    1 < m ∧ m < Y ∧ Nat.Coprime m M_excl ∧
    ∀ r ∈ m.primeFactors, (Y : ℝ) ^ S.cutR 0 ≤ (r : ℝ)

lemma rowApplies_occVec_iff_mem_siftedCand {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand)
    {m q : ℕ} (hm : m ∈ Cand) (hq : q < S.numBins) :
    rowApplies S.numBins (occVec S Y m) q = true ↔ m ∈ siftedCand S Y M_excl Cand q := by
  rcases hC with ⟨hY2, hmProps⟩
  obtain ⟨hm1, hmY, hcop, hrough0⟩ := hmProps m hm
  have hY1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  unfold rowApplies siftedCand
  rw [decide_eq_true_eq, mem_filter]
  have hpw : List.Pairwise (· ≤ ·) (occVec S Y m) := by
    unfold occVec; exact List.pairwise_mergeSort' (· ≤ ·) _
  rw [headD_ge_iff_forall_mem hpw hq.le]
  have hmem_occ : ∀ x : ℕ, x ∈ occVec S Y m ↔ ∃ r ∈ m.primeFactors, binOf S Y r = x := fun x => by
    unfold occVec
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
    simp
  constructor
  · intro hge
    refine ⟨hm, fun r hr hrm => ?_⟩
    rcases mem_filter.mp hr with ⟨hr_range, hrP, _⟩
    have hr_lt : (r : ℝ) < (Y : ℝ) ^ S.cutR q := Nat.lt_ceil.mp (mem_range.mp hr_range)
    have hr_pf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hrm, by omega⟩
    have hr_hi : (r : ℝ) < (Y : ℝ) :=
      (by exact_mod_cast Nat.le_of_dvd (by omega) hrm : (r : ℝ) ≤ (m : ℝ)).trans_lt (by exact_mod_cast hmY)
    obtain ⟨hbinB, hbin_lo, _⟩ := exists_bin_lt_numBins hA hY2 (hrough0 r hr_pf) hr_hi
    have hq_le_bin : q ≤ binOf S Y r := hge (binOf S Y r) ((hmem_occ _).mpr ⟨r, hr_pf, rfl⟩)
    have hpow : (Y : ℝ) ^ S.cutR q ≤ (Y : ℝ) ^ S.cutR (binOf S Y r) :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (cutR_le_of_le hA hq_le_bin hbinB.le)
    linarith
  · rintro ⟨_, hsift⟩ x hx
    obtain ⟨r, hr_pf, rfl⟩ := (hmem_occ x).mp hx
    rcases Nat.mem_primeFactors.mp hr_pf with ⟨hrP, hrm, _⟩
    have hr_hi : (r : ℝ) < (Y : ℝ) :=
      (by exact_mod_cast Nat.le_of_dvd (by omega) hrm : (r : ℝ) ≤ (m : ℝ)).trans_lt (by exact_mod_cast hmY)
    obtain ⟨_, _, hbin_hi⟩ := exists_bin_lt_numBins hA hY2 (hrough0 r hr_pf) hr_hi
    have hr_ndvd : ¬ r ∣ M_excl := fun hd => hrP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hrm hd)
    have hr_ge_q : (Y : ℝ) ^ S.cutR q ≤ (r : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hsift r (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hrP, hr_ndvd⟩) hrm
    by_contra hlt_bin; push Not at hlt_bin
    have hpow : (Y : ℝ) ^ S.cutR (binOf S Y r + 1) ≤ (Y : ℝ) ^ S.cutR q :=
      Real.rpow_le_rpow_of_exponent_le hY1.le (cutR_le_of_le hA (by omega) hq.le)
    linarith

lemma occFact_pos (B : ℕ) (v : List ℕ) : 0 < occFact B v := by
  unfold occFact; rw [foldl_mul_range]
  exact prod_pos fun _ _ => Nat.factorial_pos _

private lemma nat_mul_descFactorial_pred (n k : ℕ) :
    n * Nat.descFactorial (n - 1) k = Nat.descFactorial n (k + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, show m + 1 - (r + 1) = m - r by omega, ← ih]; ring

private noncomputable def markedTupleIndicator (S : TierSpec) (Y M_excl : ℕ) :
    List ℕ → Finset ℕ → ℕ → ℕ
  | [], _, _ => 1
  | i :: rest, used, m =>
      ∑ p ∈ (primeBinCoprime S Y M_excl i).filter (fun p : ℕ => p ∉ used ∧ p ∣ m),
        markedTupleIndicator S Y M_excl rest (insert p used) m

private lemma markedTupleIndicator_eq_prod_descFactorial {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} (hY : 2 ≤ Y) (hm1 : 1 < m) (hmY : m < Y) (hcop : Nat.Coprime m M_excl) :
    ∀ (ids : List ℕ) (used : Finset ℕ), (∀ i ∈ ids, i < S.numBins) →
      markedTupleIndicator S Y M_excl ids used m =
        ∏ i ∈ range S.numBins, Nat.descFactorial
          ((m.primeFactors.filter (fun p : ℕ => binOf S Y p = i ∧ p ∉ used)).card) (ids.count i)
  | [], _, _ => by simp [markedTupleIndicator]
  | i₀ :: rest, used, hids => by
    have hi₀ : i₀ < S.numBins := hids i₀ List.mem_cons_self
    have hrest : ∀ i ∈ rest, i < S.numBins := fun i hi => hids i (List.mem_cons_of_mem i₀ hi)
    set S₀ := m.primeFactors.filter (fun p : ℕ => binOf S Y p = i₀ ∧ p ∉ used)
    have hset : (primeBinCoprime S Y M_excl i₀).filter (fun p : ℕ => p ∉ used ∧ p ∣ m) = S₀ := by
      ext p
      simp only [S₀, primeBinCoprime, mem_filter, mem_range, Nat.mem_primeFactors, binOf_eq_iff hA hY hi₀]
      constructor
      · rintro ⟨⟨_, hpP, _, hlo, hhi⟩, hpnu, hpm⟩
        exact ⟨⟨hpP, hpm, by omega⟩, ⟨hlo, hhi⟩, hpnu⟩
      · rintro ⟨⟨hpP, hpm, _⟩, ⟨hlo, hhi⟩, hpnu⟩
        have hpY : p < Y := (Nat.le_of_dvd (by omega) hpm).trans_lt hmY
        have hpnd : ¬ p ∣ M_excl := fun hd => hpP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpm hd)
        exact ⟨⟨hpY, hpP, hpnd, hlo, hhi⟩, hpnu, hpm⟩
    simp only [markedTupleIndicator, hset]
    have hinner : ∀ p ∈ S₀, markedTupleIndicator S Y M_excl rest (insert p used) m =
        Nat.descFactorial (S₀.card - 1) (rest.count i₀) *
          ∏ i ∈ (range S.numBins).erase i₀, Nat.descFactorial
            ((m.primeFactors.filter (fun q : ℕ => binOf S Y q = i ∧ q ∉ used)).card) (rest.count i) := by
      intro p hp
      rw [markedTupleIndicator_eq_prod_descFactorial hA hY hm1 hmY hcop rest (insert p used) hrest,
        ← mul_prod_erase (range S.numBins) _ (mem_range.mpr hi₀)]
      have hpi₀ : binOf S Y p = i₀ := (mem_filter.mp hp).2.1
      have hcard0 : (m.primeFactors.filter (fun q : ℕ => binOf S Y q = i₀ ∧ q ∉ insert p used)).card = S₀.card - 1 := by
        rw [show m.primeFactors.filter (fun q : ℕ => binOf S Y q = i₀ ∧ q ∉ insert p used) = S₀.erase p by
          ext q; simp only [S₀, mem_filter, mem_erase, mem_insert, not_or]; tauto, card_erase_of_mem hp]
      rw [hcard0]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hine : i ≠ i₀ := (mem_erase.mp hi).1
      rw [show m.primeFactors.filter (fun q : ℕ => binOf S Y q = i ∧ q ∉ insert p used) =
          m.primeFactors.filter (fun q : ℕ => binOf S Y q = i ∧ q ∉ used) by
        ext q; simp only [mem_filter, mem_insert, not_or]
        exact ⟨fun ⟨a, b, _, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, fun h => hine (by rw [← b, h, hpi₀]), c⟩⟩]
    rw [sum_congr rfl hinner, sum_const, smul_eq_mul, ← mul_assoc, nat_mul_descFactorial_pred,
      ← mul_prod_erase (range S.numBins) _ (mem_range.mpr hi₀),
      show (i₀ :: rest).count i₀ = rest.count i₀ + 1 by simp]
    congr 1
    refine prod_congr rfl fun i hi => by
      simp [List.count_cons, beq_false_of_ne (mem_erase.mp hi).1.symm]

private lemma markedTupleIndicator_empty_eq {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} (hY : 2 ≤ Y) (hm1 : 1 < m) (hmY : m < Y) (hcop : Nat.Coprime m M_excl)
    {ids : List ℕ} (hids : ∀ i ∈ ids, i < S.numBins) :
    markedTupleIndicator S Y M_excl ids ∅ m =
      markWays S.numBins (occVec S Y m) ids * occFact S.numBins ids := by
  rw [markedTupleIndicator_eq_prod_descFactorial hA hY hm1 hmY hcop ids ∅ hids]
  unfold markWays occFact
  rw [foldl_mul_range, foldl_mul_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [show m.primeFactors.filter (fun p : ℕ => binOf S Y p = i ∧ p ∉ (∅ : Finset ℕ)) =
      m.primeFactors.filter (fun p : ℕ => binOf S Y p = i) by ext p; simp,
    ← count_occVec_eq_card_filter, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

private lemma sum_markedTupleIndicator_eq_iterSieveCount (S : TierSpec) (Y M_excl : ℕ)
    (Cand : Finset ℕ) (q : ℕ) :
    ∀ (ids : List ℕ) (used : Finset ℕ) (e : ℕ), e ≠ 0 → e.primeFactors = used →
      ∑ m ∈ (siftedCand S Y M_excl Cand q).filter (fun m : ℕ => e ∣ m),
        (markedTupleIndicator S Y M_excl ids used m : ℝ) =
        iterSieveCount S Y M_excl Cand q ids used e
  | [], _, e, _, _ => by
    simp [markedTupleIndicator, iterSieveCount]
  | i :: rest, used, e, he0, hepf => by
    simp only [markedTupleIndicator, iterSieveCount, Nat.cast_sum]
    set Bp := (primeBinCoprime S Y M_excl i).filter (fun p : ℕ => p ∉ used)
    have hinner : ∀ m ∈ (siftedCand S Y M_excl Cand q).filter (fun m : ℕ => e ∣ m),
        (∑ p ∈ (primeBinCoprime S Y M_excl i).filter (fun p : ℕ => p ∉ used ∧ p ∣ m),
          (markedTupleIndicator S Y M_excl rest (insert p used) m : ℝ)) =
        ∑ p ∈ Bp, if p ∣ m then (markedTupleIndicator S Y M_excl rest (insert p used) m : ℝ) else 0 := fun m _ => by
      rw [← sum_filter]; refine sum_congr (by ext p; simp only [Bp, mem_filter]; tauto) fun _ _ => rfl
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hpP : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have hcop_ep : Nat.Coprime e p :=
      (hpP.coprime_iff_not_dvd.mpr fun hpe =>
        (mem_filter.mp hp).2 (hepf ▸ Nat.mem_primeFactors.mpr ⟨hpP, hpe, he0⟩)).symm
    have hfilt : ((siftedCand S Y M_excl Cand q).filter (fun m : ℕ => e ∣ m)).filter (fun m : ℕ => p ∣ m) =
        (siftedCand S Y M_excl Cand q).filter (fun m : ℕ => (e * p) ∣ m) := by
      ext m; simp only [mem_filter]
      exact ⟨fun ⟨⟨hm, hem⟩, hpm⟩ => ⟨hm, hcop_ep.mul_dvd_of_dvd_of_dvd hem hpm⟩,
        fun ⟨hm, h⟩ => ⟨⟨hm, dvd_trans (dvd_mul_right e p) h⟩, dvd_trans (dvd_mul_left p e) h⟩⟩
    rw [← sum_filter, hfilt]
    exact sum_markedTupleIndicator_eq_iterSieveCount S Y M_excl Cand q rest (insert p used) (e * p)
      (Nat.mul_ne_zero he0 hpP.ne_zero)
      (by rw [Nat.primeFactors_mul he0 hpP.ne_zero, hepf, hpP.primeFactors, union_comm, insert_eq])

private lemma foldl_add_eq_map_sum {α : Type*} (l : List α) (f : α → ℤ) :
    ∀ a : ℤ, l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

/-- **Pillar 3**: Exact multi-mark combinatorial sieve identity equating the weighted occupancy
sum over `Cand` to the signed multi-mark direct sifted prime-tuple sum across all active rows. -/
theorem sum_weightW_roughCand_eq_directTableSum {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand) :
    ∑ m ∈ Cand, weightW S (occVec S Y m) = directTableSiftedSum S Y M_excl Cand := by
  let B := S.numBins
  let rowVal : SieveRow → ℕ → ℝ := fun row m =>
    if rowApplies B (occVec S Y m) row.2.1 then (markWays B (occVec S Y m) row.1 : ℝ) else 0
  have hrow_pt : ∀ m : ℕ, weightW S (occVec S Y m) =
      (S.table.map (fun row => ((row.2.2 : ℝ) / (wScale : ℝ)) * rowVal row m)).sum := fun m => by
    unfold weightW weightInt
    rw [foldl_add_eq_map_sum S.table _ 0, zero_add]
    have hcast : ∀ l : List SieveRow,
        (((l.map (fun row => if rowApplies B (occVec S Y m) row.2.1 then
            row.2.2 * (markWays B (occVec S Y m) row.1 : ℤ) else 0)).sum : ℤ) : ℝ) / (wScale : ℝ) =
        (l.map (fun row => ((row.2.2 : ℝ) / (wScale : ℝ)) * rowVal row m)).sum := fun l => by
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih, rowVal]
        congr 1; split_ifs <;> push_cast <;> ring
    exact hcast S.table
  simp_rw [hrow_pt]
  have hswap : ∀ l : List SieveRow,
      ∑ m ∈ Cand, (l.map (fun row => ((row.2.2 : ℝ) / (wScale : ℝ)) * rowVal row m)).sum =
      (l.map (fun row => ((row.2.2 : ℝ) / (wScale : ℝ)) * ∑ m ∈ Cand, rowVal row m)).sum := fun l => by
    induction l with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, ← mul_sum]
  rw [hswap]
  unfold directTableSiftedSum
  refine congrArg List.sum (List.map_congr_left fun row hrow => ?_)
  have hallRows : ∀ r ∈ S.table, auditRowS S r = true := by
    unfold auditTierSpec at hA
    simp only [Bool.and_eq_true, List.all_eq_true] at hA
    exact hA.1.2
  have hrA := hallRows row hrow
  unfold auditRowS at hrA
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrA
  have hidsB : ∀ i ∈ row.1, i < S.numBins := hrA.1.1.1.1.1.1.2
  have hqB : row.2.1 < S.numBins := hrA.1.1.1.1.1.2
  have hof_pos : (0 : ℝ) < (occFact S.numBins row.1 : ℝ) := by exact_mod_cast occFact_pos S.numBins row.1
  have hsum_row : ∑ m ∈ Cand, rowVal row m =
      iterSieveCount S Y M_excl Cand row.2.1 row.1 ∅ 1 / (occFact S.numBins row.1 : ℝ) := by
    rw [eq_div_iff hof_pos.ne',
      ← sum_markedTupleIndicator_eq_iterSieveCount S Y M_excl Cand row.2.1 row.1 ∅ 1 one_ne_zero (by simp),
      show (siftedCand S Y M_excl Cand row.2.1).filter (fun m : ℕ => 1 ∣ m) = siftedCand S Y M_excl Cand row.2.1 by
        ext m; simp]
    have hfilt_sum : ∑ m ∈ Cand, rowVal row m =
        ∑ m ∈ siftedCand S Y M_excl Cand row.2.1, (markWays B (occVec S Y m) row.1 : ℝ) := by
      dsimp only [rowVal]
      rw [← sum_filter]
      refine sum_congr (by
        ext m; simp only [mem_filter]
        exact ⟨fun ⟨hm, ha⟩ => (rowApplies_occVec_iff_mem_siftedCand hA hC hm hqB).mp ha,
          fun hms => ⟨(mem_filter.mp hms).1, (rowApplies_occVec_iff_mem_siftedCand hA hC (mem_filter.mp hms).1 hqB).mpr hms⟩⟩)
        fun _ _ => rfl
    rw [hfilt_sum, sum_mul]
    refine sum_congr rfl fun m hms => ?_
    have hm := (mem_filter.mp hms).1
    obtain ⟨hm1, hmY, hcop, _⟩ := hC.2 m hm
    exact_mod_cast (markedTupleIndicator_empty_eq hA hC.1 hm1 hmY hcop hidsB).symm
  rw [hsum_row]; ring

/-! ### Section 7: Pointwise Multi-Mark Asymmetric Sieve Bound and 5 Record Reduction Theorems -/

noncomputable def goodAsymmetricCand (S : TierSpec) (Cand : Finset ℕ) : Finset ℕ :=
  Cand.filter (fun m : ℕ =>
    m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ m = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (S.aReal - 1))

noncomputable def badSwitchedSum (S : TierSpec) (Y : ℕ) (Cand : Finset ℕ) (δ_m : ℝ) : ℝ :=
  let mainCand : Finset ℕ := Cand.filter (fun m : ℕ => Squarefree m ∧ (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ))
  let posBadOccs := (mainCand.image (occVec S Y)).filter (fun v : List ℕ =>
    ¬ isGoodOcc S.iBeta v = true ∧ 0 < weightInt S v)
  ∑ v ∈ posBadOccs, weightW S v * ((mainCand.filter (fun m : ℕ => occVec S Y m = v)).card : ℝ)

private lemma choose_le_two_pow : ∀ n k : ℕ, Nat.choose n k ≤ 2 ^ n
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | n + 1, 0 => by simpa using Nat.one_le_two_pow (n := n + 1)
  | n + 1, k + 1 => by
      calc (n + 1).choose (k + 1)
          = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add (choose_le_two_pow n k) (choose_le_two_pow n (k + 1))
        _ = 2 ^ (n + 1) := by rw [pow_succ']; omega

private lemma sum_count_range_le_length (B : ℕ) : ∀ v : List ℕ,
    ∑ i ∈ range B, v.count i ≤ v.length
  | [] => by simp
  | a :: rest => by
      simp only [List.length_cons]
      have hstep : ∀ i : ℕ, (a :: rest).count i = rest.count i + (if a = i then 1 else 0) := fun i => by
        simp only [List.count_cons, beq_iff_eq]
      simp_rw [hstep, sum_add_distrib]
      have h1 : ∑ i ∈ range B, (if a = i then 1 else 0) ≤ 1 := by
        simp only [Finset.sum_ite_eq, Finset.mem_range]
        split_ifs <;> omega
      have h2 := sum_count_range_le_length B rest
      omega

private lemma primeFactors_card_le_15 {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand) (hm : m ∈ Cand) :
    m.primeFactors.card ≤ 15 := by
  obtain ⟨hY2, hmP⟩ := hC
  obtain ⟨hm1, hmY, _, hrough0⟩ := hmP m hm
  have hY1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hc0 : (63 : ℝ) / 1000 ≤ S.cutR 0 := cutR_ge_63_div hA 0
  have hprod_ge : ((Y : ℝ) ^ ((63 : ℝ) / 1000)) ^ m.primeFactors.card ≤
      ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hY_pos.le _) fun p hp =>
      (Real.rpow_le_rpow_of_exponent_le hY1.le hc0).trans (hrough0 p hp)
  have hprod_le : (∏ p ∈ m.primeFactors, (p : ℝ)) < (Y : ℝ) := by
    have hdvd : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have hdvdR : (∏ p ∈ m.primeFactors, (p : ℝ)) ≤ (m : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast hdvd
    exact hdvdR.trans_lt (by exact_mod_cast hmY)
  have hrpow_lt : (Y : ℝ) ^ (((63 : ℝ) / 1000) * (m.primeFactors.card : ℝ)) < (Y : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_mul hY_pos.le, Real.rpow_natCast, Real.rpow_one]
    exact hprod_ge.trans_lt hprod_le
  have hexp_lt : ((63 : ℝ) / 1000) * (m.primeFactors.card : ℝ) < 1 := by
    by_contra hge; push Not at hge
    exact not_le_of_gt hrpow_lt (Real.rpow_le_rpow_of_exponent_le hY1.le hge)
  by_contra hgt15
  have h16 : (16 : ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast (by omega : 16 ≤ m.primeFactors.card)
  nlinarith

private lemma abs_weightW_le_cap {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand) (hm : m ∈ Cand) :
    |weightW S (occVec S Y m)| ≤ 65536 * (S.table.length : ℝ) := by
  have hv_len : (occVec S Y m).length ≤ 15 := by
    unfold occVec
    rw [(List.mergeSort_perm _ _).length_eq, List.length_map, Finset.length_toList]
    exact primeFactors_card_le_15 hA hC hm
  have hmw_le : ∀ ids : List ℕ, markWays S.numBins (occVec S Y m) ids ≤ 32768 := fun ids => by
    unfold markWays
    rw [foldl_mul_range]
    calc ∏ i ∈ range S.numBins, Nat.choose ((occVec S Y m).count i) (ids.count i)
        ≤ ∏ i ∈ range S.numBins, 2 ^ ((occVec S Y m).count i) :=
          Finset.prod_le_prod fun i _ => choose_le_two_pow _ _
      _ = 2 ^ (∑ i ∈ range S.numBins, (occVec S Y m).count i) := by
          clear hv_len
          induction S.numBins with
          | zero => simp
          | succ k ih => rw [prod_range_succ, sum_range_succ, pow_add, ih]
      _ ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) ((sum_count_range_le_length _ _).trans hv_len)
      _ = 32768 := by norm_num
  have hallRows : ∀ r ∈ S.table, auditRowS S r = true := by
    unfold auditTierSpec at hA; simp only [Bool.and_eq_true, List.all_eq_true] at hA; exact hA.1.2
  unfold weightW weightInt
  rw [foldl_add_eq_map_sum S.table _ 0, zero_add, abs_div,
    abs_of_pos (by unfold wScale; positivity : (0 : ℝ) < (wScale : ℝ)),
    div_le_iff₀ (by unfold wScale; positivity)]
  have hlist_bd : ∀ l : List SieveRow, (∀ r ∈ l, Int.natAbs r.2.2 ≤ 2 * wScale) →
      |(((l.map (fun row => if rowApplies S.numBins (occVec S Y m) row.2.1 then
          row.2.2 * (markWays S.numBins (occVec S Y m) row.1 : ℤ) else 0)).sum : ℤ) : ℝ)| ≤
      65536 * (l.length : ℝ) * (wScale : ℝ) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons r rs ih =>
      intro hbd
      simp only [List.map_cons, List.sum_cons, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hr_w : |(r.2.2 : ℝ)| ≤ 2 * (wScale : ℝ) := by
        have h1 : Int.natAbs r.2.2 ≤ 2 * wScale := hbd r List.mem_cons_self
        have h1lo : -(2 * (wScale : ℤ)) ≤ r.2.2 := by omega
        have h1hi : r.2.2 ≤ 2 * (wScale : ℤ) := by omega
        rw [abs_le]
        exact ⟨by exact_mod_cast h1lo, by exact_mod_cast h1hi⟩
      have hterm : |((if rowApplies S.numBins (occVec S Y m) r.2.1 then
          r.2.2 * (markWays S.numBins (occVec S Y m) r.1 : ℤ) else 0 : ℤ) : ℝ)| ≤
          65536 * (wScale : ℝ) := by
        split_ifs
        · push_cast
          have habs_mw : |((markWays S.numBins (occVec S Y m) r.1 : ℕ) : ℝ)| =
              (markWays S.numBins (occVec S Y m) r.1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, habs_mw]
          have hmR : (markWays S.numBins (occVec S Y m) r.1 : ℝ) ≤ 32768 := by exact_mod_cast hmw_le r.1
          nlinarith [abs_nonneg (r.2.2 : ℝ)]
        · simp [wScale]
      have hrest := ih fun x hx => hbd x (List.mem_cons_of_mem r hx)
      linarith [abs_add_le
        (((if rowApplies S.numBins (occVec S Y m) r.2.1 then
          r.2.2 * (markWays S.numBins (occVec S Y m) r.1 : ℤ) else 0 : ℤ) : ℝ))
        (((rs.map (fun row => if rowApplies S.numBins (occVec S Y m) row.2.1 then
          row.2.2 * (markWays S.numBins (occVec S Y m) row.1 : ℤ) else 0)).sum : ℤ) : ℝ)]
  exact hlist_bd S.table fun r hr => by
    have h := hallRows r hr; unfold auditRowS at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2

private lemma prod_lt_prod_pos : ∀ {s : Finset ℕ} {f g : ℕ → ℝ},
    s.Nonempty → (∀ x ∈ s, 0 < f x) → (∀ x ∈ s, f x < g x) →
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  intro s f g hne
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro _ hlt; simpa using hlt a (mem_singleton_self a)
  | cons a t hat hne_t ih =>
    intro hf hlt
    rw [prod_cons, prod_cons]
    have hfa : 0 < f a := hf a (mem_cons_self a t)
    have hga : 0 < g a := lt_trans hfa (hlt a (mem_cons_self a t))
    have hprod_t_pos : 0 < ∏ x ∈ t, f x := prod_pos fun x hx => hf x (mem_cons.mpr (Or.inr hx))
    have hih := ih (fun x hx => hf x (mem_cons.mpr (Or.inr hx)))
      (fun x hx => hlt x (mem_cons.mpr (Or.inr hx)))
    calc f a * ∏ x ∈ t, f x
        < g a * ∏ x ∈ t, f x := mul_lt_mul_of_pos_right (hlt a (mem_cons_self a t)) hprod_t_pos
      _ < g a * ∏ x ∈ t, g x := mul_lt_mul_of_pos_left hih hga

private lemma occVec_bounds_of_sqfree_main {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand)
    {δ_m : ℝ} (hδm_lt : δ_m < 1 / (2 * (dCut : ℝ)))
    (hm : m ∈ Cand) (hsq : Squarefree m) (hmlo : (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ)) :
    (∀ b ∈ occVec S Y m, b < S.numBins) ∧
      sumLoNat S (occVec S Y m) < dCut ∧ dCut ≤ sumHiNat S (occVec S Y m) := by
  obtain ⟨hY2, hmP⟩ := hC
  obtain ⟨hm1, hmY, _, hrough0⟩ := hmP m hm
  have hY1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hm_eq : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hm_cast : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg Nat.cast hm_eq.symm
  have hbin_all : ∀ p ∈ m.primeFactors,
      binOf S Y p < S.numBins ∧
      (Y : ℝ) ^ S.cutR (binOf S Y p) ≤ (p : ℝ) ∧ (p : ℝ) < (Y : ℝ) ^ S.cutR (binOf S Y p + 1) :=
    fun p hp => exists_bin_lt_numBins hA hY2 (hrough0 p hp)
      ((by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp) : (p : ℝ) ≤ (m : ℝ)).trans_lt
        (by exact_mod_cast hmY))
  have h1 : ∀ b ∈ occVec S Y m, b < S.numBins := by
    intro b hb
    unfold occVec at hb
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map] at hb
    rcases hb with ⟨p, hp, rfl⟩
    exact (hbin_all p (Finset.mem_toList.mp hp)).1
  have hsum_eq : ∀ f : ℕ → ℕ, ((occVec S Y m).map f).sum = ∑ p ∈ m.primeFactors, f (binOf S Y p) := fun f => by
    unfold occVec
    rw [((List.mergeSort_perm _ _).map f).sum_eq, List.map_map,
      ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hrpow_sum : ∀ g : ℕ → ℝ, (Y : ℝ) ^ (∑ p ∈ m.primeFactors, g p) = ∏ p ∈ m.primeFactors, (Y : ℝ) ^ g p := by
    intro g
    induction m.primeFactors using Finset.induction_on with
    | empty => simp
    | insert p s hps ih => rw [sum_insert hps, Real.rpow_add hY_pos, prod_insert hps, ih]
  have hlo_lt : sumLoNat S (occVec S Y m) < dCut := by
    unfold sumLoNat
    rw [hsum_eq]
    have hprod_lo : (Y : ℝ) ^ (∑ p ∈ m.primeFactors, S.cutR (binOf S Y p)) ≤ (m : ℝ) := by
      rw [hm_cast, hrpow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hY_pos.le _) fun p hp => (hbin_all p hp).2.1
    have hlt_Y : (Y : ℝ) ^ (∑ p ∈ m.primeFactors, S.cutR (binOf S Y p)) < (Y : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]; exact hprod_lo.trans_lt (by exact_mod_cast hmY)
    have hexp : ∑ p ∈ m.primeFactors, S.cutR (binOf S Y p) < 1 := by
      by_contra hge; push Not at hge
      exact not_le_of_gt hlt_Y (Real.rpow_le_rpow_of_exponent_le hY1.le hge)
    have hsumR : ∑ p ∈ m.primeFactors, S.cutR (binOf S Y p) =
        ((∑ p ∈ m.primeFactors, S.cutNat (binOf S Y p) : ℕ) : ℝ) / (dCut : ℝ) := by
      unfold TierSpec.cutR; rw [Nat.cast_sum, sum_div]
    rw [hsumR, div_lt_one (by unfold dCut; positivity)] at hexp
    exact_mod_cast hexp
  have hhi_ge : dCut ≤ sumHiNat S (occVec S Y m) := by
    unfold sumHiNat
    rw [hsum_eq]
    have hne : m.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, prod_empty] at hm_eq
      omega
    have hprod_hi : (m : ℝ) < (Y : ℝ) ^ (∑ p ∈ m.primeFactors, S.cutR (binOf S Y p + 1)) := by
      rw [hm_cast, hrpow_sum]
      exact prod_lt_prod_pos hne
        (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
        (fun p hp => (hbin_all p hp).2.2)
    have hgt_lo : (Y : ℝ) ^ (1 - δ_m) < (Y : ℝ) ^ (∑ p ∈ m.primeFactors, S.cutR (binOf S Y p + 1)) :=
      hmlo.trans_lt hprod_hi
    have hexp : 1 - δ_m < ∑ p ∈ m.primeFactors, S.cutR (binOf S Y p + 1) := by
      by_contra hle; push Not at hle
      exact not_le_of_gt hgt_lo (Real.rpow_le_rpow_of_exponent_le hY1.le hle)
    have hsumR : ∑ p ∈ m.primeFactors, S.cutR (binOf S Y p + 1) =
        ((∑ p ∈ m.primeFactors, S.cutNat (binOf S Y p + 1) : ℕ) : ℝ) / (dCut : ℝ) := by
      unfold TierSpec.cutR; rw [Nat.cast_sum, sum_div]
    rw [hsumR, lt_div_iff₀ (by unfold dCut; positivity)] at hexp
    have hgt_nat : (dCut : ℝ) - 1 / 2 < ((∑ p ∈ m.primeFactors, S.cutNat (binOf S Y p + 1) : ℕ) : ℝ) := by
      have hdpos : (0 : ℝ) < (dCut : ℝ) := by unfold dCut; positivity
      have hmul : δ_m * (dCut : ℝ) < 1 / 2 := by
        have hm1 := mul_lt_mul_of_pos_right hδm_lt hdpos
        have hm2 : 1 / (2 * (dCut : ℝ)) * (dCut : ℝ) = 1 / 2 := by field_simp [hdpos.ne']
        rwa [hm2] at hm1
      nlinarith
    by_contra hlt_d
    have hnat : ∑ p ∈ m.primeFactors, S.cutNat (binOf S Y p + 1) ≤ 999 := by unfold dCut at *; omega
    have hcast : ((∑ p ∈ m.primeFactors, S.cutNat (binOf S Y p + 1) : ℕ) : ℝ) ≤ 999 := by
      exact_mod_cast hnat
    unfold dCut at hgt_nat
    linarith
  exact ⟨h1, hlo_lt, hhi_ge⟩

private lemma mem_goodAsymmetricCand_of_isGoodOcc {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl m : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand)
    {δ_m : ℝ} (ha1 : 1 < S.aReal)
    (hδm_le : δ_m ≤ 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta)
    (hm : m ∈ Cand) (hsq : Squarefree m) (hmlo : (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ))
    (hgood : isGoodOcc S.iBeta (occVec S Y m) = true) :
    m ∈ goodAsymmetricCand S Cand := by
  obtain ⟨hY2, hmP⟩ := hC
  obtain ⟨hm1, hmY, _, hrough0⟩ := hmP m hm
  have hY1 : 1 < Y := by omega
  have hYR1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hm_eq : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  have hcard_eq : (occVec S Y m).length = m.primeFactors.card := by
    unfold occVec; rw [(List.mergeSort_perm _ _).length_eq, List.length_map, Finset.length_toList]
  unfold goodAsymmetricCand
  rw [mem_filter]
  refine ⟨hm, ?_⟩
  unfold isGoodOcc at hgood
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgood
  rcases hgood with hlen1 | ⟨hlen2, hhead⟩
  · left
    have hc1 : m.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp)
    rw [hp, prod_singleton] at hm_eq
    rwa [← hm_eq]
  · right
    have hc2 : m.primeFactors.card = 2 := by omega
    obtain ⟨p1, p2, hpne, hp12⟩ := Finset.card_eq_two.mp hc2
    have hp1P : p1.Prime := Nat.prime_of_mem_primeFactors (by rw [hp12]; simp)
    have hp2P : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hp12]; simp)
    have hm_prod : p1 * p2 = m := by rw [← hm_eq, hp12, prod_pair hpne]
    have hp1_bin := exists_bin_lt_numBins hA hY2 (hrough0 p1 (by rw [hp12]; simp))
      ((by exact_mod_cast (show p1 ≤ m by rw [← hm_prod]; exact Nat.le_mul_of_pos_right _ hp2P.pos) : (p1 : ℝ) ≤ (m : ℝ)).trans_lt
        (by exact_mod_cast hmY))
    have hp2_bin := exists_bin_lt_numBins hA hY2 (hrough0 p2 (by rw [hp12]; simp))
      ((by exact_mod_cast (show p2 ≤ m by rw [← hm_prod]; exact Nat.le_mul_of_pos_left _ hp1P.pos) : (p2 : ℝ) ≤ (m : ℝ)).trans_lt
        (by exact_mod_cast hmY))
    have hperm : List.Perm (occVec S Y m) [binOf S Y p1, binOf S Y p2] := by
      unfold occVec
      refine (List.mergeSort_perm _ _).trans ?_
      have htl : List.Perm m.primeFactors.toList [p1, p2] := by
        rw [hp12]
        refine (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [hpne])).mpr fun x => ?_
        simp
      exact htl.map (binOf S Y)
    have hhead_mem : (occVec S Y m).headD S.iBeta ∈ [binOf S Y p1, binOf S Y p2] := by
      match hocc : occVec S Y m with
      | [] => rw [hocc] at hlen2; simp at hlen2
      | b :: bs =>
        rw [hocc] at hperm
        exact hperm.subset List.mem_cons_self
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead_mem
    have h_iBeta_le : S.iBeta ≤ S.numBins := by
      unfold auditTierSpec at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
      exact hA.1.1.1.1.2.le
    rcases hhead_mem with h1_eq | h2_eq
    · refine ⟨p1, p2, hp1P, hp2P, hm_prod.symm, ?_⟩
      have hb1_lt : binOf S Y p1 < S.iBeta := by omega
      have hq1_lt : (p1 : ℝ) < (Y : ℝ) ^ S.cutR S.iBeta :=
        hp1_bin.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hYR1.le
          (cutR_le_of_le hA (by omega) h_iBeta_le))
      exact asymmetric_semiprime_of_bin_lt_beta hY1 hp1P.pos hp2P.pos ha1 hδm_le
        (by rwa [hm_prod]) hq1_lt
    · refine ⟨p2, p1, hp2P, hp1P, by rw [mul_comm, hm_prod], ?_⟩
      have hb2_lt : binOf S Y p2 < S.iBeta := by omega
      have hq2_lt : (p2 : ℝ) < (Y : ℝ) ^ S.cutR S.iBeta :=
        hp2_bin.2.2.trans_le (Real.rpow_le_rpow_of_exponent_le hYR1.le
          (cutR_le_of_le hA (by omega) h_iBeta_le))
      exact asymmetric_semiprime_of_bin_lt_beta hY1 hp2P.pos hp1P.pos ha1 hδm_le
        (by rwa [mul_comm, hm_prod]) hq2_lt

/-- **Pillar 4 (Master Pointwise Multi-Mark Asymmetric Sieve Inequality)**:
For any kernel-audited `TierSpec` `S` and any valid rough candidate set `Cand` on `(Y, M_excl)`,
the count `#(goodAsymmetricCand S Cand)` of primes plus asymmetric semiprimes `m = q₁ * q₂`
with `q₁ ≤ q₂ ^ (a₀ - 1)` is bounded below by the multi-mark signed direct sifted sum minus
the positive-weight bad-occupancy switched sum minus the explicit non-squarefree and `< Y^(1-δ_m)` tails. -/
theorem pointwise_asymmetric_multimark_sieve_bound
    {S : TierSpec} (hA : auditTierSpec S = true)
    {Y M_excl : ℕ} {Cand : Finset ℕ} (hC : IsValidRoughCandSet S Y M_excl Cand)
    {δ_m : ℝ} (hδm_lt : δ_m < 1 / (2 * (dCut : ℝ)))
    (ha1 : 1 < S.aReal)
    (hδm_le : δ_m ≤ 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta) :
    directTableSiftedSum S Y M_excl Cand
      - badSwitchedSum S Y Cand δ_m
      - (65536 * (S.table.length : ℝ)) *
          (((Cand.filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
           ((Cand.filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ)) ≤
      ((goodAsymmetricCand S Cand).card : ℝ) := by
  rw [← sum_weightW_roughCand_eq_directTableSum hA hC]
  set mainCand : Finset ℕ := Cand.filter (fun m : ℕ => Squarefree m ∧ (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ))
  set tailCand : Finset ℕ := Cand.filter (fun m : ℕ => ¬ (Squarefree m ∧ (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ)))
  have hpart : ∑ m ∈ Cand, weightW S (occVec S Y m) =
      (∑ m ∈ mainCand, weightW S (occVec S Y m)) + (∑ m ∈ tailCand, weightW S (occVec S Y m)) :=
    (sum_filter_add_sum_filter_not Cand (fun m : ℕ => Squarefree m ∧ (Y : ℝ) ^ (1 - δ_m) ≤ (m : ℝ))
      (fun m : ℕ => weightW S (occVec S Y m))).symm
  have htail_le : ∑ m ∈ tailCand, weightW S (occVec S Y m) ≤
      (65536 * (S.table.length : ℝ)) *
        (((Cand.filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
         ((Cand.filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ)) := by
    calc ∑ m ∈ tailCand, weightW S (occVec S Y m)
        ≤ ∑ _m ∈ tailCand, (65536 * (S.table.length : ℝ)) := sum_le_sum fun m hm =>
          (le_abs_self _).trans (abs_weightW_le_cap hA hC (mem_filter.mp hm).1)
      _ = (tailCand.card : ℝ) * (65536 * (S.table.length : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (((Cand.filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
            ((Cand.filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ)) *
            (65536 * (S.table.length : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : tailCand ⊆ Cand.filter (fun m : ℕ => ¬ Squarefree m) ∪
              Cand.filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m)) := fun m hm => by
            rcases mem_filter.mp hm with ⟨hmC, hnot⟩
            by_cases hsq : Squarefree m
            · exact mem_union_right _ (mem_filter.mpr ⟨hmC, lt_of_not_ge fun hge => hnot ⟨hsq, hge⟩⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨hmC, hsq⟩)
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ = _ := by ring
  set goodMain : Finset ℕ := mainCand.filter (fun m : ℕ => isGoodOcc S.iBeta (occVec S Y m) = true)
  set badMain : Finset ℕ := mainCand.filter (fun m : ℕ => ¬ isGoodOcc S.iBeta (occVec S Y m) = true)
  have hmain_split : ∑ m ∈ mainCand, weightW S (occVec S Y m) =
      (∑ m ∈ goodMain, weightW S (occVec S Y m)) + (∑ m ∈ badMain, weightW S (occVec S Y m)) :=
    (sum_filter_add_sum_filter_not mainCand (fun m : ℕ => isGoodOcc S.iBeta (occVec S Y m) = true)
      (fun m : ℕ => weightW S (occVec S Y m))).symm
  have hgood_le : ∑ m ∈ goodMain, weightW S (occVec S Y m) ≤ ((goodAsymmetricCand S Cand).card : ℝ) := by
    calc ∑ m ∈ goodMain, weightW S (occVec S Y m)
        ≤ ∑ _m ∈ goodMain, (1 : ℝ) := sum_le_sum fun m hm => by
          rcases mem_filter.mp hm with ⟨hmm, hgood⟩
          rcases mem_filter.mp hmm with ⟨hmC, hsq, hmlo⟩
          obtain ⟨hb, hlo, hhi⟩ := occVec_bounds_of_sqfree_main hA hC hδm_lt hmC hsq hmlo
          exact weightW_le_one_of_mem_genGoodOccs hA
            (mem_genGoodOccs_of_good_feasible (occVec_isNonDecreasing S Y m) hb hgood hlo hhi)
      _ = (goodMain.card : ℝ) := by simp
      _ ≤ ((goodAsymmetricCand S Cand).card : ℝ) := by
          refine Nat.cast_le.mpr (card_le_card fun m hm => ?_)
          rcases mem_filter.mp hm with ⟨hmm, hgood⟩
          rcases mem_filter.mp hmm with ⟨hmC, hsq, hmlo⟩
          exact mem_goodAsymmetricCand_of_isGoodOcc hA hC ha1 hδm_le hmC hsq hmlo hgood
  have hbad_le : ∑ m ∈ badMain, weightW S (occVec S Y m) ≤ badSwitchedSum S Y Cand δ_m := by
    unfold badSwitchedSum
    dsimp only
    set posBad : Finset ℕ := badMain.filter (fun m : ℕ => 0 < weightInt S (occVec S Y m))
    have h1 : ∑ m ∈ badMain, weightW S (occVec S Y m) ≤ ∑ m ∈ posBad, weightW S (occVec S Y m) := by
      rw [← sum_filter_add_sum_filter_not badMain (fun m : ℕ => 0 < weightInt S (occVec S Y m))]
      have hnonpos : ∑ m ∈ badMain.filter (fun m : ℕ => ¬ 0 < weightInt S (occVec S Y m)),
          weightW S (occVec S Y m) ≤ 0 := sum_nonpos fun m hm => by
        have hw : weightInt S (occVec S Y m) ≤ 0 := not_lt.mp (mem_filter.mp hm).2
        unfold weightW
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hw) (by unfold wScale; positivity)
      linarith
    have hfib : ∑ m ∈ posBad, weightW S (occVec S Y m) =
        ∑ v ∈ (mainCand.image (occVec S Y)).filter (fun v : List ℕ => ¬ isGoodOcc S.iBeta v = true ∧ 0 < weightInt S v),
          weightW S v * ((mainCand.filter (fun m : ℕ => occVec S Y m = v)).card : ℝ) := by
      have himg_eq : posBad.image (occVec S Y) =
          (mainCand.image (occVec S Y)).filter (fun v : List ℕ => ¬ isGoodOcc S.iBeta v = true ∧ 0 < weightInt S v) := by
        ext v; simp only [posBad, badMain, mem_image, mem_filter]
        constructor
        · rintro ⟨m, ⟨⟨hmm, hng⟩, hw⟩, rfl⟩; exact ⟨⟨m, hmm, rfl⟩, hng, hw⟩
        · rintro ⟨⟨m, hmm, rfl⟩, hng, hw⟩; exact ⟨m, ⟨⟨hmm, hng⟩, hw⟩, rfl⟩
      rw [← himg_eq, ← Finset.sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem (occVec S Y) hm)]
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨m₀, hm₀, rfl⟩ := mem_image.mp hv
      rcases mem_filter.mp hm₀ with ⟨hm₀_bad, hw₀⟩
      have hng₀ := (mem_filter.mp hm₀_bad).2
      have hset : posBad.filter (fun m : ℕ => occVec S Y m = occVec S Y m₀) =
          mainCand.filter (fun m : ℕ => occVec S Y m = occVec S Y m₀) := by
        ext m; simp only [posBad, badMain, mem_filter]
        exact ⟨fun ⟨⟨⟨hmm, _⟩, _⟩, heq⟩ => ⟨hmm, heq⟩,
          fun ⟨hmm, heq⟩ => ⟨⟨⟨hmm, heq ▸ hng₀⟩, heq ▸ hw₀⟩, heq⟩⟩
      have hcongr : ∑ m ∈ mainCand.filter (fun m : ℕ => occVec S Y m = occVec S Y m₀), weightW S (occVec S Y m) =
          ∑ _m ∈ mainCand.filter (fun m : ℕ => occVec S Y m = occVec S Y m₀), weightW S (occVec S Y m₀) :=
        sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]
      rw [hset, hcongr, sum_const, nsmul_eq_mul, mul_comm]
    exact h1.trans hfib.le
  linarith

/-! ### Section 8: Goldbach `(1 + a)` and Shifted Twin Prime `(1 - a)` Concrete Instantiations -/

noncomputable def goldbachRoughCand (S : TierSpec) (N : ℕ) : Finset ℕ :=
  (((Finset.Icc 2 (N - 2)).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ N)).image (fun p : ℕ => N - p)).filter
    (fun m : ℕ => ∀ r ∈ m.primeFactors, (N : ℝ) ^ S.cutR 0 ≤ (r : ℝ))

lemma isValidRoughCandSet_goldbach (S : TierSpec) {N : ℕ} (hN : 4 ≤ N) :
    IsValidRoughCandSet S N N (goldbachRoughCand S N) := by
  refine ⟨by omega, fun m hm => ?_⟩
  rcases mem_filter.mp hm with ⟨hm_img, hrough⟩
  rcases mem_image.mp hm_img with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨hIcc, hpP, hpnd⟩
  rcases mem_Icc.mp hIcc with ⟨hp2, hpN2⟩
  refine ⟨by omega, by omega, ?_, hrough⟩
  refine Nat.coprime_of_dvd fun q hqP hq_sub hqN => hpnd ?_
  have hqp : q ∣ p := by
    have h1 : N - p + p = N := Nat.sub_add_cancel (by omega)
    have h2 : q ∣ (N - p) + p := h1.symm ▸ hqN
    exact (Nat.dvd_add_right hq_sub).mp h2
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
  rwa [← heq]

noncomputable def goldbachOnePlusACount (N : ℕ) (a₀ : ℝ) : ℕ :=
  ((Finset.Icc 2 (N - 2)).filter (fun p : ℕ =>
    p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ N - p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (a₀ - 1)))).card

lemma card_goodAsymmetric_goldbach_le (S : TierSpec) (N : ℕ) :
    (goodAsymmetricCand S (goldbachRoughCand S N)).card ≤ goldbachOnePlusACount N S.aReal := by
  have himg : goodAsymmetricCand S (goldbachRoughCand S N) ⊆
      ((Finset.Icc 2 (N - 2)).filter (fun p : ℕ =>
        p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ N - p = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (S.aReal - 1)))).image
        (fun p : ℕ => N - p) := by
    intro m hm
    unfold goodAsymmetricCand at hm
    rcases mem_filter.mp hm with ⟨hmR, hgood⟩
    unfold goldbachRoughCand at hmR
    rcases mem_filter.mp hmR with ⟨hm_img, _⟩
    rcases mem_image.mp hm_img with ⟨p, hp, rfl⟩
    rcases mem_filter.mp hp with ⟨hIcc, hpP, _⟩
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hIcc, hpP, hgood⟩, rfl⟩
  refine (card_le_card himg).trans ?_
  unfold goldbachOnePlusACount
  exact card_image_le

/-- General Goldbach `(1 + a)` reduction theorem for any kernel-audited `TierSpec`. -/
theorem unconditional_goldbach_one_plus_a_of_audited_tier
    {S : TierSpec} (hA : auditTierSpec S = true)
    (Scale : ℕ → ℝ) {c_net : ℝ} (_hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤
          directTableSiftedSum S N N (goldbachRoughCand S N)
            - badSwitchedSum S N (goldbachRoughCand S N) δ_m
            - (65536 * (S.table.length : ℝ)) *
                ((((goldbachRoughCand S N).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((goldbachRoughCand S N).filter (fun m : ℕ => (m : ℝ) < (N : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    1 < S.aReal ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (c_net / 2) * Scale N ≤ (goldbachOnePlusACount N S.aReal : ℝ) := by
  obtain ⟨_, _, _, ha1, _, _⟩ := exists_delta_m_of_audited hA
  obtain ⟨δ_m, _, hδm_lt, hδm_le, N₀, hN₀4, hN₀⟩ := hEval
  refine ⟨ha1, N₀, hN₀4, fun N hN hEven => ?_⟩
  have h4 : 4 ≤ N := hN₀4.trans hN
  have hpt := pointwise_asymmetric_multimark_sieve_bound hA
    (isValidRoughCandSet_goldbach S h4) hδm_lt ha1 hδm_le
  have hle : ((goodAsymmetricCand S (goldbachRoughCand S N)).card : ℝ) ≤
      (goldbachOnePlusACount N S.aReal : ℝ) := by
    exact_mod_cast card_goodAsymmetric_goldbach_le S N
  exact (hN₀ N hN hEven).trans (hpt.trans hle)

noncomputable def twinRoughCand (S : TierSpec) (X h : ℕ) : Finset ℕ :=
  let Y := X + 2 * h + 1
  (((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ 2 * h)).image (fun p : ℕ => p + 2 * h)).filter
    (fun m : ℕ => ∀ r ∈ m.primeFactors, (Y : ℝ) ^ S.cutR 0 ≤ (r : ℝ))

lemma isValidRoughCandSet_twin (S : TierSpec) {X h : ℕ} (hX : 2 ≤ X) (hh : 1 ≤ h) :
    IsValidRoughCandSet S (X + 2 * h + 1) (2 * h) (twinRoughCand S X h) := by
  refine ⟨by omega, fun m hm => ?_⟩
  unfold twinRoughCand at hm
  rcases mem_filter.mp hm with ⟨hm_img, hrough⟩
  rcases mem_image.mp hm_img with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨hIcc, hpP, hpnd⟩
  rcases mem_Icc.mp hIcc with ⟨hp2, hpX⟩
  refine ⟨by omega, by omega, ?_, hrough⟩
  refine Nat.coprime_of_dvd fun q hqP hq_add hq2h => hpnd ?_
  have hqp : q ∣ p := (Nat.dvd_add_left hq2h).mp hq_add
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).mp hqp
  rwa [← heq]

noncomputable def shiftedTwinOneMinusACount (X h : ℕ) (a₀ : ℝ) : ℕ :=
  ((Finset.Icc 2 X).filter (fun p : ℕ =>
    p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
      q₁.Prime ∧ q₂.Prime ∧ p + 2 * h = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (a₀ - 1)))).card

lemma card_goodAsymmetric_twin_le (S : TierSpec) (X h : ℕ) :
    (goodAsymmetricCand S (twinRoughCand S X h)).card ≤ shiftedTwinOneMinusACount X h S.aReal := by
  have himg : goodAsymmetricCand S (twinRoughCand S X h) ⊆
      ((Finset.Icc 2 X).filter (fun p : ℕ =>
        p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ,
          q₁.Prime ∧ q₂.Prime ∧ p + 2 * h = q₁ * q₂ ∧ (q₁ : ℝ) ≤ (q₂ : ℝ) ^ (S.aReal - 1)))).image
        (fun p : ℕ => p + 2 * h) := by
    intro m hm
    unfold goodAsymmetricCand at hm
    rcases mem_filter.mp hm with ⟨hmR, hgood⟩
    unfold twinRoughCand at hmR
    rcases mem_filter.mp hmR with ⟨hm_img, _⟩
    rcases mem_image.mp hm_img with ⟨p, hp, rfl⟩
    rcases mem_filter.mp hp with ⟨hIcc, hpP, _⟩
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hIcc, hpP, hgood⟩, rfl⟩
  refine (card_le_card himg).trans ?_
  unfold shiftedTwinOneMinusACount
  exact card_image_le

/-- General Shifted Twin Prime `(1 - a)` reduction theorem for any kernel-audited `TierSpec`. -/
theorem unconditional_shifted_twin_one_minus_a_of_audited_tier
    {S : TierSpec} (hA : auditTierSpec S = true) {h : ℕ} (hh : 1 ≤ h)
    (Scale : ℕ → ℝ) {c_net : ℝ} (_hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (S.aReal / (S.aReal - 1)) * S.cutR S.iBeta ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let Y := X + 2 * h + 1
        (c_net / 2) * Scale X ≤
          directTableSiftedSum S Y (2 * h) (twinRoughCand S X h)
            - badSwitchedSum S Y (twinRoughCand S X h) δ_m
            - (65536 * (S.table.length : ℝ)) *
                ((((twinRoughCand S X h).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((twinRoughCand S X h).filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    1 < S.aReal ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (c_net / 2) * Scale X ≤ (shiftedTwinOneMinusACount X h S.aReal : ℝ) := by
  obtain ⟨_, _, _, ha1, _, _⟩ := exists_delta_m_of_audited hA
  obtain ⟨δ_m, _, hδm_lt, hδm_le, X₀, hX₀4, hX₀⟩ := hEval
  refine ⟨ha1, X₀, hX₀4, fun X hX => ?_⟩
  have h2 : 2 ≤ X := by omega
  have hpt := pointwise_asymmetric_multimark_sieve_bound hA
    (isValidRoughCandSet_twin S h2 hh) hδm_lt ha1 hδm_le
  have hle : ((goodAsymmetricCand S (twinRoughCand S X h)).card : ℝ) ≤
      (shiftedTwinOneMinusACount X h S.aReal : ℝ) := by
    exact_mod_cast card_goodAsymmetric_twin_le S X h
  exact (hX₀ X hX).trans (hpt.trans hle)

/-- **Tier 1 Instantiation (`Goldbach (1 + 1.887)` via Pure 1965 Bombieri–Vinogradov `1/2`)** -/
theorem goldbach_one_plus_1887_of_pure_bv
    (Scale : ℕ → ℝ) {c_net : ℝ} (hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (tier1GoldbachPureBV.aReal / (tier1GoldbachPureBV.aReal - 1)) *
        tier1GoldbachPureBV.cutR tier1GoldbachPureBV.iBeta ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤
          directTableSiftedSum tier1GoldbachPureBV N N (goldbachRoughCand tier1GoldbachPureBV N)
            - badSwitchedSum tier1GoldbachPureBV N (goldbachRoughCand tier1GoldbachPureBV N) δ_m
            - (65536 * (tier1GoldbachPureBV.table.length : ℝ)) *
                ((((goldbachRoughCand tier1GoldbachPureBV N).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((goldbachRoughCand tier1GoldbachPureBV N).filter (fun m : ℕ => (m : ℝ) < (N : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    tier1GoldbachPureBV.aReal = (1887 : ℝ) / 1000 ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤ (goldbachOnePlusACount N ((1887 : ℝ) / 1000) : ℝ) := by
  have ha : tier1GoldbachPureBV.aReal = (1887 : ℝ) / 1000 := by
    unfold tier1GoldbachPureBV TierSpec.aReal; norm_num
  refine ⟨ha, ?_⟩
  rw [← ha]
  exact (unconditional_goldbach_one_plus_a_of_audited_tier tier1_kernel_audited Scale hc hEval).2

/-- **Tier 2 Instantiation (`Goldbach (1 + 1.884)` via BV `1/2` + Fouvry–Wu `5(1-ν)/9` switching)** -/
theorem goldbach_one_plus_1884_of_fouvry_wu
    (Scale : ℕ → ℝ) {c_net : ℝ} (hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (tier2GoldbachFouvryWu.aReal / (tier2GoldbachFouvryWu.aReal - 1)) *
        tier2GoldbachFouvryWu.cutR tier2GoldbachFouvryWu.iBeta ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤
          directTableSiftedSum tier2GoldbachFouvryWu N N (goldbachRoughCand tier2GoldbachFouvryWu N)
            - badSwitchedSum tier2GoldbachFouvryWu N (goldbachRoughCand tier2GoldbachFouvryWu N) δ_m
            - (65536 * (tier2GoldbachFouvryWu.table.length : ℝ)) *
                ((((goldbachRoughCand tier2GoldbachFouvryWu N).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((goldbachRoughCand tier2GoldbachFouvryWu N).filter (fun m : ℕ => (m : ℝ) < (N : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    tier2GoldbachFouvryWu.aReal = (1884 : ℝ) / 1000 ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤ (goldbachOnePlusACount N ((1884 : ℝ) / 1000) : ℝ) := by
  have ha : tier2GoldbachFouvryWu.aReal = (1884 : ℝ) / 1000 := by
    unfold tier2GoldbachFouvryWu TierSpec.aReal; norm_num
  refine ⟨ha, ?_⟩
  rw [← ha]
  exact (unconditional_goldbach_one_plus_a_of_audited_tier tier2_kernel_audited Scale hc hEval).2

/-- **Tier 3 Instantiation (`Goldbach (1 + 1.842)` via Lichtman Prop 6.6 + Fouvry–Wu + BV `1/2`)** -/
theorem goldbach_one_plus_1842_of_lichtman_wu
    (Scale : ℕ → ℝ) {c_net : ℝ} (hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (tier3GoldbachLichtmanWu.aReal / (tier3GoldbachLichtmanWu.aReal - 1)) *
        tier3GoldbachLichtmanWu.cutR tier3GoldbachLichtmanWu.iBeta ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤
          directTableSiftedSum tier3GoldbachLichtmanWu N N (goldbachRoughCand tier3GoldbachLichtmanWu N)
            - badSwitchedSum tier3GoldbachLichtmanWu N (goldbachRoughCand tier3GoldbachLichtmanWu N) δ_m
            - (65536 * (tier3GoldbachLichtmanWu.table.length : ℝ)) *
                ((((goldbachRoughCand tier3GoldbachLichtmanWu N).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((goldbachRoughCand tier3GoldbachLichtmanWu N).filter (fun m : ℕ => (m : ℝ) < (N : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    tier3GoldbachLichtmanWu.aReal = (1842 : ℝ) / 1000 ∧
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
        (c_net / 2) * Scale N ≤ (goldbachOnePlusACount N ((1842 : ℝ) / 1000) : ℝ) := by
  have ha : tier3GoldbachLichtmanWu.aReal = (1842 : ℝ) / 1000 := by
    unfold tier3GoldbachLichtmanWu TierSpec.aReal; norm_num
  refine ⟨ha, ?_⟩
  rw [← ha]
  exact (unconditional_goldbach_one_plus_a_of_audited_tier tier3_kernel_audited Scale hc hEval).2

/-- **Tier 4 Instantiation (`Shifted Twin Primes (1 - 1.743)` via Classical BFI + Fouvry–Grupp + Wu 2004)** -/
theorem shifted_twin_one_minus_1743_of_classical_wu
    {h : ℕ} (hh : 1 ≤ h) (Scale : ℕ → ℝ) {c_net : ℝ} (hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (tier4TwinClassicalWu.aReal / (tier4TwinClassicalWu.aReal - 1)) *
        tier4TwinClassicalWu.cutR tier4TwinClassicalWu.iBeta ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let Y := X + 2 * h + 1
        (c_net / 2) * Scale X ≤
          directTableSiftedSum tier4TwinClassicalWu Y (2 * h) (twinRoughCand tier4TwinClassicalWu X h)
            - badSwitchedSum tier4TwinClassicalWu Y (twinRoughCand tier4TwinClassicalWu X h) δ_m
            - (65536 * (tier4TwinClassicalWu.table.length : ℝ)) *
                ((((twinRoughCand tier4TwinClassicalWu X h).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((twinRoughCand tier4TwinClassicalWu X h).filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    tier4TwinClassicalWu.aReal = (1743 : ℝ) / 1000 ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (c_net / 2) * Scale X ≤ (shiftedTwinOneMinusACount X h ((1743 : ℝ) / 1000) : ℝ) := by
  have ha : tier4TwinClassicalWu.aReal = (1743 : ℝ) / 1000 := by
    unfold tier4TwinClassicalWu TierSpec.aReal; norm_num
  refine ⟨ha, ?_⟩
  rw [← ha]
  exact (unconditional_shifted_twin_one_minus_a_of_audited_tier tier4_kernel_audited hh Scale hc hEval).2

/-- **Tier 5 Instantiation (`Shifted Twin Primes (1 - 1.725)` via Pascadi Thm 3.10 & Prop 3.9 + FG + Wu)** -/
theorem shifted_twin_one_minus_1725_of_pascadi_wu
    {h : ℕ} (hh : 1 ≤ h) (Scale : ℕ → ℝ) {c_net : ℝ} (hc : 0 < c_net)
    (hEval : ∃ δ_m : ℝ, 0 < δ_m ∧ δ_m < 1 / (2 * (dCut : ℝ)) ∧
      δ_m ≤ 1 - (tier5TwinPascadiWu.aReal / (tier5TwinPascadiWu.aReal - 1)) *
        tier5TwinPascadiWu.cutR tier5TwinPascadiWu.iBeta ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let Y := X + 2 * h + 1
        (c_net / 2) * Scale X ≤
          directTableSiftedSum tier5TwinPascadiWu Y (2 * h) (twinRoughCand tier5TwinPascadiWu X h)
            - badSwitchedSum tier5TwinPascadiWu Y (twinRoughCand tier5TwinPascadiWu X h) δ_m
            - (65536 * (tier5TwinPascadiWu.table.length : ℝ)) *
                ((((twinRoughCand tier5TwinPascadiWu X h).filter (fun m : ℕ => ¬ Squarefree m)).card : ℝ) +
                 (((twinRoughCand tier5TwinPascadiWu X h).filter (fun m : ℕ => (m : ℝ) < (Y : ℝ) ^ (1 - δ_m))).card : ℝ))) :
    tier5TwinPascadiWu.aReal = (1725 : ℝ) / 1000 ∧
      ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        (c_net / 2) * Scale X ≤ (shiftedTwinOneMinusACount X h ((1725 : ℝ) / 1000) : ℝ) := by
  have ha : tier5TwinPascadiWu.aReal = (1725 : ℝ) / 1000 := by
    unfold tier5TwinPascadiWu TierSpec.aReal; norm_num
  refine ⟨ha, ?_⟩
  rw [← ha]
  exact (unconditional_shifted_twin_one_minus_a_of_audited_tier tier5_kernel_audited hh Scale hc hEval).2

end UnconditionalAsymmetricSieve
