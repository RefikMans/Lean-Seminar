# Lean for Quantum Information — Seminar Outline

1. **Why formalize? The generalized quantum Stein's lemma.**
   The success story: the theorem, the gap found in the 2010 proof, the 2024 repair, and the Lean formalization, ending with a live `#print axioms` check.

2. **How Lean works.**
   Propositions as types and proofs as terms; the pipeline from parser to elaborator to kernel, and why only the kernel needs to be trusted; `rfl` and definitional equality; ∧, ∨ and ∃ as inductive types; `sorry` and the standard axioms. Second half: hands-on first steps (Infoview, basic tactics, Natural Number Game).

3. **Types and pitfalls.**
   Coercions between ℕ, ℤ and ℝ, truncated subtraction, `1/0 = 0`, and how to state a theorem so that it says what you mean.

4. **Computation-style proofs.**
   `ring`, `field_simp`, `linarith`, `positivity`, finite sums and induction. The workflow where a computer algebra system finds an identity and Lean certifies it, with a worked example that exposes a hidden domain assumption.

5. **Navigating Mathlib.**
   Naming conventions, Loogle, LeanSearch, `exact?`, and the Lean Zulip.

6. **Linear algebra for quantum information.**
   Matrices over ℂ, Hermitian and positive semidefinite matrices, trace, Kronecker products, the spectral theorem, and the continuous functional calculus for √ρ and log ρ.

7. **Tour of the quantum information libraries.**
   Physlib, Lean-Quantum, Lean-QIT and LeanQuantum, and how their design choices differ. Includes setting up your own project that depends on Physlib, pinned to a fixed commit.

8. **Reading a large formalization.**
   The Stein's lemma code itself: the definitions, the formal statement, how the proof is organized, and where the imprecisions found during formalization show up.

9. **AI and Lean.**
   LLM-based provers, autoformalization, and Lean as a checker for AI-generated mathematics, plus the caveat that a verified proof of a wrongly formalized statement is worthless.

10. **Your own lemma, and where things break (open-ended).**
    Participants pick a small result from their own work and formalize it in pairs. This session runs as long as needed: it can extend over several meetings and be rescheduled to fit progress. It ends with short presentations of what each pair got through and where they got stuck, leading into a discussion of current limits: infinite dimensions, thermodynamic limits, asymptotics and complexity classes.