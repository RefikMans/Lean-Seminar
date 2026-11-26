import Mathlib

theorem no_sq_eq_two_sq : ∀ a b : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro a b
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    intro h
    have ha : 2 ∣ a := by
      have h2 : 2 ∣ a^2 := ⟨b^2, h⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2 -- p.Prime → p ∣ m ^ n → p ∣ m
    obtain ⟨c, rfl⟩ := ha
    have hb : b ^ 2 = 2 * c ^ 2 := by nlinarith [h]  -- nlinarith: linear arithmetic in ℕ, ℤ, ℚ, ℝ
    rcases Nat.eq_zero_or_pos c with hc | hc
    · -- c=0 forces b = 0
      subst hc -- eliminates hc from the context and replaces it with 0
      simpa using hb -- simpa: simplify and close the goal
    ·
      -- c > 0: then b < 2c, so the induction hypothesis applies to (b, c)
      have hbc : b < 2 * c := by
        by_contra hcon -- assume the negation of the goal
        push Not at hcon -- push Not: move negation inside logical connectives
        have := Nat.pow_le_pow_left hcon 2 -- apply monotonicity of x ↦ x^2
        nlinarith -- linear arithmetic in ℕ, ℤ, ℚ, ℝ
      exact absurd (ih b hbc c hb) (by omega) -- omega: linear arithmetic in ℕ, ℤ, ℚ, ℝ

/--
theorem sqrt_two_irrational : (√2 ∈ Set.range (fun q : ℚ => (q : ℝ))) → False := by
-/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  rintro ⟨q, hq⟩
  have hq2   : (q : ℝ) ^ 2 = 2 := by
    rw [hq] -- rewrite using the assumption
    exact Real.sq_sqrt (by norm_num) -- norm_num: normalize numerical expressions
  have hq2'  : q ^ 2 = 2 := by exact_mod_cast hq2 -- exact_mod_cast: cast the goal to a different type and apply the same proof
  have hden  : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  /-
  q.den_pos: denominator is positive
  .ne : not equal
  ' : swap the sides of the equality
  --/
  have key   : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q] at hq2' -- Rat.num_div_den: q = q.num / q.den
    field_simp at hq2' -- field_simp: simplify expressions in a field
    linarith -- linear arithmetic in ℕ, ℤ, ℚ, ℝ
  have keyZ  : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast key
  have keyN  : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs keyZ
    /- simpa: simplify and close the goal
    Int.natAbs_pow: |x|^n = |x^n|
    Int.natAbs_mul: |x * y| = |x| * |y|
    congrArg: congruence for arguments
    -/
  have h0    : q.den = 0 := no_sq_eq_two_sq _ _ keyN
  have hpos  : 0 < q.den := q.den_pos
  omega

/-- The Mathlib one-liner, for comparison. -/
example : Irrational (Real.sqrt 2) := irrational_sqrt_two
