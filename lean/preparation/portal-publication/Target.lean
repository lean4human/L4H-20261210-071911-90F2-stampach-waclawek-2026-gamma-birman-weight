import Mathlib

noncomputable def gammaBirmanRisingFactorial (a : ℝ) (ℓ : ℕ) : ℝ :=
  (Finset.range ℓ).prod (fun j => a + (j : ℝ))

/-- The original Birman weight in Theorem 2.11, equation (2.11). -/
noncomputable def gammaBirmanWeight (ℓ : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  let a : ℝ := 1 - 1 / p
  let m : ℝ := (n : ℝ) - (ℓ : ℝ)
  let prefactor :=
    gammaBirmanRisingFactorial a ℓ * (Real.Gamma (m + 1) / Real.Gamma ((n : ℝ) + a))
  prefactor ^ (p - 1) *
    (Finset.range (ℓ + 1)).sum (fun j =>
      (-1 : ℝ) ^ j * (Nat.choose ℓ j : ℝ) *
        (Real.Gamma (m + (j : ℝ) + a) / Real.Gamma (m + (j : ℝ) + 1)) ^ (p - 1))

/-- Remark 2.14, equation (2.15). The value at index k is the paper's coefficient A_{k+1}. -/
def wishpool_target_prop : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ p : ℝ, 1 < p →
    ∃ A : ℕ → ℝ, (∀ k, 0 < A k) ∧
      ∀ n : ℕ, ℓ ≤ n →
        HasSum (fun k => A k / (n : ℝ) ^ (k + 1))
          ((n : ℝ) ^ ((ℓ : ℝ) * p) * gammaBirmanWeight ℓ p n /
            (gammaBirmanRisingFactorial (1 - 1 / p) ℓ) ^ p - 1)
