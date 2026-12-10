import Mathlib.Data.Nat.Digits.Lemmas

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ bound : ℕ, ∃ k : ℕ,
        bound < k ∧ n ∣ Nat.ofDigits 10 (Nat.digits 10 (k * n)).reverse) ↔
      ¬ (10 ∣ n))
