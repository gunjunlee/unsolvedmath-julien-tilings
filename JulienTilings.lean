import Mathlib.Data.Int.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel

namespace UnsolvedMath.JulienTilings

/-- Translating a sufficiently high-level row by a fixed offset preserves the
exact 4-divisibility level of three times that offset. -/
theorem translated_row_level (j i : ℤ) (b : ℕ)
    (high : (4 : ℤ) ^ (b + 1) ∣ 3 * j + 1)
    (low : (4 : ℤ) ^ b ∣ 3 * i)
    (exactLevel : ¬ (4 : ℤ) ^ (b + 1) ∣ 3 * i) :
    ((4 : ℤ) ^ b ∣ 3 * (j + i) + 1) ∧
      ¬ (4 : ℤ) ^ (b + 1) ∣ 3 * (j + i) + 1 := by
  have powerDivides : (4 : ℤ) ^ b ∣ (4 : ℤ) ^ (b + 1) := ⟨4, by rw [pow_succ]⟩
  have translate : 3 * (j + i) + 1 = (3 * j + 1) + 3 * i := by omega
  rw [translate]
  refine ⟨Int.dvd_add (dvd_trans powerDivides high) low, ?_⟩
  intro h
  apply exactLevel
  simpa using Int.dvd_sub h high


/-- A difference supported at a single index cannot be the first difference of a
sequence that vanishes sufficiently far in both directions. -/
theorem single_impulse_zero (d : ℤ → ℚ) (c : ℚ) (r : ℕ)
    (vanishes : ∀ i, i < -(r : ℤ) ∨ (r : ℤ) < i → d i = 0)
    (difference : ∀ i, d (i + 1) - d i = if i = 0 then c else 0) :
    c = 0 := by
  have step {i : ℤ} (hi : i ≠ 0) : d (i + 1) = d i := by
    apply sub_eq_zero.mp
    rw [difference, if_neg hi]
  have right (n : ℕ) : d (1 + (n : ℤ)) = d 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, step (by omega), ih]
  have left (n : ℕ) : d (-(n : ℤ)) = d 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) := by omega
      rw [← step (i := -(↑(n + 1) : ℤ)) (by omega), he, ih]
  have h₁ : d 1 = 0 := (right r).symm.trans (vanishes _ (Or.inr (by omega)))
  have h₀ : d 0 = 0 := (left (r + 1)).symm.trans (vanishes _ (Or.inl (by omega)))
  simpa [h₁, h₀] using (difference 0).symm

/-- The endpoint comparison for local primitives on the hull configurations.
Each configuration has its own type at row zero and common rows elsewhere.
A primitive with radius r gives equal values when those r-neighborhoods agree. -/
theorem row_coefficients_equal (rows : ℕ → ℤ → ℕ) (primitive : ℕ → ℤ → ℚ)
    (coeff : ℕ → ℚ) (r : ℕ) (center : ∀ a, rows a 0 = a)
    (offCenter : ∀ a b i, i ≠ 0 → rows a i = rows b i)
    (locality : ∀ a b i, (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) →
      rows a (i + j) = rows b (i + j)) → primitive a i = primitive b i)
    (gradient : ∀ a i, primitive a (i + 1) - primitive a i = coeff (rows a i))
    (a b : ℕ) : coeff a = coeff b := by
  apply sub_eq_zero.mp
  apply single_impulse_zero (fun i => primitive a i - primitive b i) _ r
  · intro i hi
    apply sub_eq_zero.mpr
    apply locality
    intro j hj₁ hj₂
    apply offCenter
    omega
  · intro i
    calc
      (primitive a (i + 1) - primitive b (i + 1)) - (primitive a i - primitive b i)
          = (primitive a (i + 1) - primitive a i) -
              (primitive b (i + 1) - primitive b i) := by abel
      _ = coeff (rows a i) - coeff (rows b i) := by rw [gradient, gradient]
      _ = if i = 0 then coeff a - coeff b else 0 := by
        by_cases hi : i = 0
        · simp [hi, center]
        · rw [if_neg hi, offCenter a b i hi, sub_self]

/-- Finite support makes equal row-type coefficients vanish. -/
theorem row_coefficients_zero (rows : ℕ → ℤ → ℕ) (primitive : ℕ → ℤ → ℚ)
    (coeff : ℕ → ℚ) (r : ℕ) (center : ∀ a, rows a 0 = a)
    (offCenter : ∀ a b i, i ≠ 0 → rows a i = rows b i)
    (locality : ∀ a b i, (∀ j : ℤ, -(r : ℤ) ≤ j → j ≤ (r : ℤ) →
      rows a (i + j) = rows b (i + j)) → primitive a i = primitive b i)
    (gradient : ∀ a i, primitive a (i + 1) - primitive a i = coeff (rows a i))
    (support : ∃ N, ∀ a ≥ N, coeff a = 0) (a : ℕ) : coeff a = 0 := by
  obtain ⟨N, hN⟩ := support
  exact (row_coefficients_equal rows primitive coeff r center offCenter locality gradient a N).trans
    (hN N le_rfl)

end UnsolvedMath.JulienTilings
