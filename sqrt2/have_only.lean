import Mathlib

theorem no_sq_eq_two_sq : ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro h
    have ha : 2 ∣ a := sorry
    obtain ⟨c, rfl⟩ := ha
    have hb : b ^ 2 = 2 * c ^ 2 := sorry
    rcases Nat.eq_zero_or_pos c with hc | hc
    · sorry
    · have hbc : b < 2 * c := sorry
      exact absurd (ih b hbc c hb) (by omega)

/--
theorem sqrt_two_irrational : (√2 ∈ Set.range (fun q : ℚ => (q : ℝ))) → False := by
-/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have hq2   : (q : ℝ) ^ 2 = 2 := sorry
  have hq2'  : q ^ 2 = 2 := sorry
  have hden  : (q.den : ℚ) ≠ 0 := sorry
  have key   : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := sorry
  have keyZ  : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := sorry
  have keyN  : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := sorry
  have h0    : q.den = 0 := no_sq_eq_two_sq _ _ keyN
  have hpos  : 0 < q.den := q.den_pos
  omega

/-- The Mathlib one-liner, for comparison. -/
example : Irrational (Real.sqrt 2) := irrational_sqrt_two
