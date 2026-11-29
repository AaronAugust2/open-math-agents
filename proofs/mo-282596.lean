import OMAStatements.S_mo_282596
import Mathlib

-- Problem: Characterisation of bell-shaped functions
-- Upstream: formal-conjectures statements/mo-282596.lean:0 (declaration OMA.S_mo_282596.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- uses note #461084 (roadmap: Hermite-type factor P n for the n-th derivative of the Gaussian)

-- Auxiliary family of polynomials: P 0 = 1, P (n+1) = (P n).derivative - 2 * X * P n.
noncomputable def mo282596P : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (mo282596P n).derivative - Polynomial.C 2 * Polynomial.X * mo282596P n

theorem mo282596hPne : ∀ n : ℕ, mo282596P n ≠ 0 ∧ (mo282596P n).natDegree = n := by
  intro n
  induction n with
  | zero =>
      refine ⟨one_ne_zero, ?_⟩
      have h0 : mo282596P 0 = 1 := rfl
      rw [h0, Polynomial.natDegree_one]
  | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have h1 : (mo282596P k).derivative.natDegree ≤ (mo282596P k).natDegree - 1 :=
        Polynomial.natDegree_derivative_le _
      have h2 : (Polynomial.C 2 * Polynomial.X * mo282596P k).natDegree =
          (mo282596P k).natDegree + 1 := by
        rw [Polynomial.natDegree_mul (by simp) ih0,
          Polynomial.natDegree_mul (by simp) (by simp),
          Polynomial.natDegree_X, Polynomial.natDegree_C]
        omega
      have h3 : (mo282596P k).derivative.natDegree <
          (Polynomial.C 2 * Polynomial.X * mo282596P k).natDegree := by
        omega
      have hPe : mo282596P (k + 1) =
          (mo282596P k).derivative - Polynomial.C 2 * Polynomial.X * mo282596P k := rfl
      have hdeg : (mo282596P (k + 1)).natDegree = k + 1 := by
        rw [hPe, Polynomial.natDegree_sub_eq_right_of_natDegree_lt h3, h2, ih1]
      refine ⟨fun hc => by rw [hc] at hdeg; simp only [Polynomial.natDegree_zero] at hdeg; omega,
        hdeg⟩

theorem mo282596hIter : ∀ n x,
    iteratedDeriv n OMA.S_mo_282596.gaussian x =
      (mo282596P n).eval x * OMA.S_mo_282596.gaussian x := by
  intro n
  induction n with
  | zero =>
      intro x
      rw [iteratedDeriv_zero]
      have h0 : mo282596P 0 = 1 := rfl
      rw [h0, Polynomial.eval_one, one_mul]
  | succ k ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hF : iteratedDeriv k OMA.S_mo_282596.gaussian =
          fun y => (mo282596P k).eval y * OMA.S_mo_282596.gaussian y := funext ih
      rw [hF]
      have hP : HasDerivAt (fun y => (mo282596P k).eval y) ((mo282596P k).derivative.eval x) x :=
        Polynomial.hasDerivAt (mo282596P k) x
      have hG : HasDerivAt OMA.S_mo_282596.gaussian (Real.exp (-(x ^ 2)) * -(2 * x)) x := by
        have hE : ((2:ℕ):ℝ) * x ^ (2 - 1) = 2 * x := by
          show ((2:ℕ):ℝ) * x ^ (1:ℕ) = 2 * x
          rw [pow_one]
          push_cast
          ring
        have h2 : HasDerivAt (fun y : ℝ => -(y ^ 2)) (-(2 * x)) x := by
          have h := (hasDerivAt_pow 2 x).neg
          rw [hE] at h
          exact h
        exact (Real.hasDerivAt_exp (-(x ^ 2))).comp x h2
      have hM : HasDerivAt (fun y => (mo282596P k).eval y * OMA.S_mo_282596.gaussian y)
          ((mo282596P k).derivative.eval x * OMA.S_mo_282596.gaussian x +
            (mo282596P k).eval x * (Real.exp (-(x ^ 2)) * -(2 * x))) x := hP.mul hG
      rw [hM.deriv]
      have hPe : mo282596P (k + 1) =
          (mo282596P k).derivative - Polynomial.C 2 * Polynomial.X * mo282596P k := rfl
      rw [hPe]
      simp only [OMA.S_mo_282596.gaussian, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_282596.main := by
  intro n
  exact ⟨mo282596P n, (mo282596hPne n).1, (mo282596hPne n).2, mo282596hIter n⟩
