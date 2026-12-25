import Mathlib.Init

def wishpool_target_prop : Prop :=
  ∀ a b c : Nat, (a, b, c) ∈ ([(1, 2, 4), (2, 1, 1), (6, 1, 1), (6, 1, 6)] : List (Nat × Nat × Nat)) →
    ∀ n : Nat, ∃ x y z w : Nat,
      5 * n = 5 * (a * x ^ 4 + b * y ^ 2) + c * z ^ 4 + w ^ 2
