import Mathlib

def wishpool_target_prop : Prop := (
let fullPart (r m : ℕ) : ℕ :=
  (m.factorization.support.filter (fun p => r ≤ m.factorization p)).prod
    (fun p => p ^ m.factorization p)
let block (r n k : ℕ) : ℕ :=
  (Finset.range k).prod (fun i => fullPart r (n + i + 1))
∀ r k : ℕ, 3 ≤ r → 2 ≤ k →
  ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      M * (n : ℝ) ^ (1 + ε) < (block r n k : ℝ)

)
