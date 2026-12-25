import Mathlib

namespace SunFourFinite

abbrev Represents (a b c n : ℕ) : Prop :=
  ∃ x y z w : ℕ, 5 * n = 5 * (a * x ^ 4 + b * y ^ 2) + c * z ^ 4 + w ^ 2

def shiftUnion (base : ℕ) (offsets : List ℕ) : ℕ :=
  offsets.foldl (fun acc u => acc ||| (base <<< u)) 0

/-- Every set bit in a union of shifts comes from one of the given offsets. -/
theorem shiftUnion_sound {base : ℕ} {offsets : List ℕ} {n : ℕ}
    (h : (shiftUnion base offsets).testBit n = true) :
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ n = j + u := by
  let Q := fun (offsets : List ℕ) (i : ℕ) =>
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ i = j + u
  have step (us : List ℕ) (acc : ℕ)
      (ha : ∀ i, acc.testBit i = true → Q offsets i) (hs : ∀ u ∈ us, u ∈ offsets) :
      ∀ i, (us.foldl (fun t u => t ||| (base <<< u)) acc).testBit i = true → Q offsets i := by
    induction us generalizing acc with
    | nil => exact ha
    | cons u us ih =>
      apply ih
      · intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_iff] at hi
        rcases hi with hi | ⟨hu, hb⟩
        · exact ha _ hi
        · exact ⟨u, hs u (by simp), i - u, hb, by omega⟩
      · exact fun v hv => hs v (List.mem_cons_of_mem _ hv)
  exact step offsets 0 (by simp) (fun _ => id) n h

def blockWidth : ℕ := 8192

def blockOffsets (b m block : ℕ) (rows : List (ℕ × ℕ)) : List ℕ :=
  rows.filterMap fun (z, w) =>
    let t := b * z ^ 4 + w ^ 2
    let q := t / m
    if t % m = 0 ∧ q / blockWidth = block then some (q % blockWidth) else none

def blocksBits (b m : ℕ) (blocks : List (ℕ × List (ℕ × ℕ))) : ℕ :=
  blocks.foldl (fun acc (block, rows) =>
    acc ||| (shiftUnion 1 (blockOffsets b m block rows) <<< (block * blockWidth))) 0

theorem blocksBits_sound {b m n : ℕ} {blocks : List (ℕ × List (ℕ × ℕ))}
    (h : (blocksBits b m blocks).testBit n = true) :
    ∃ z w : ℕ, m ∣ b * z ^ 4 + w ^ 2 ∧ n = (b * z ^ 4 + w ^ 2) / m := by
  let Q := fun (i : ℕ) => ∃ z w : ℕ, m ∣ b * z ^ 4 + w ^ 2 ∧ i = (b * z ^ 4 + w ^ 2) / m
  have step (bs : List (ℕ × List (ℕ × ℕ))) (acc : ℕ)
      (ha : ∀ i, acc.testBit i = true → Q i) :
      ∀ i, (bs.foldl (fun acc (block, rows) =>
        acc ||| (shiftUnion 1 (blockOffsets b m block rows) <<< (block * blockWidth))) acc).testBit i =
          true → Q i := by
    induction bs generalizing acc with
    | nil => exact ha
    | cons pair bs ih =>
      rcases pair with ⟨block, rows⟩
      apply ih
      intro i hi
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_iff] at hi
      rcases hi with hi | ⟨hlo, hbit⟩
      · exact ha _ hi
      · obtain ⟨q, hq, j, hj, hsum⟩ := shiftUnion_sound hbit
        rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hj
        subst j
        obtain ⟨⟨z, w⟩, _, hw⟩ := List.mem_filterMap.mp hq
        dsimp only at hw
        split at hw <;> rename_i hs
        · have hquot : (b * z ^ 4 + w ^ 2) / m % blockWidth = q :=
            Option.some.inj hw
          have htotal := Nat.mod_add_div ((b * z ^ 4 + w ^ 2) / m) blockWidth
          rw [hquot, hs.2, mul_comm blockWidth block] at htotal
          exact ⟨z, w, Nat.dvd_of_mod_eq_zero hs.1, by omega⟩
        · contradiction
  exact step blocks 0 (by simp) n h

def verifiedBits (a b c nX nY : ℕ) (blocks : List (ℕ × List (ℕ × ℕ))) : ℕ :=
  shiftUnion (shiftUnion (blocksBits c 5 blocks) ((List.range nY).map fun y => b * y ^ 2))
    ((List.range nX).map fun x => a * x ^ 4)

theorem certify (a b c nX nY limit : ℕ) (blocks : List (ℕ × List (ℕ × ℕ)))
    (h : verifiedBits a b c nX nY blocks &&& (2 ^ limit - 1) = 2 ^ limit - 1) :
    ∀ n < limit, Represents a b c n := by
  intro n hn
  have hb := congrArg (fun v : ℕ => v.testBit n) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true] at hb
  obtain ⟨ax, hx, y2, hy, rfl⟩ := shiftUnion_sound hb
  obtain ⟨by2, hby, q, hq, rfl⟩ := shiftUnion_sound hy
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hby
  obtain ⟨z, w, hd, rfl⟩ := blocksBits_sound hq
  refine ⟨x, y, z, w, ?_⟩
  rw [mul_add, mul_add, Nat.mul_div_cancel' hd]
  ring

end SunFourFinite
