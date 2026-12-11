import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (r m : ℕ) (hr : 3 < r), 0 < m → (m < r ∨ r < m) →
    ∀ a : Fin r → Fin m → ℝ,
      ∃ d : ℕ, 0 < d ∧ d < ((m + r - 1) / r) * r ^ 2 ∧
        ∃ b : Fin d → ℝ,
          ∀ q : ℕ → ℝ,
            (∀ n : ℕ, m ≤ n →
              q n = ∑ j : Fin m,
                a ⟨n % r, Nat.mod_lt n (Nat.lt_trans (by decide : 0 < 3) hr)⟩ j *
                  q (n - (j.val + 1))) →
            ∀ n : ℕ, q (n + d) = ∑ j : Fin d, b j * q (n + j.val)
