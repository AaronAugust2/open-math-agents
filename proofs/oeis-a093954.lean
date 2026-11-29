import OMAStatements.S_oeis_a093954

/-!
# A093954: the asymptotic expansion of the partial sums of `Pi / (2 * sqrt 2)`

`S (4 m) = Sum_{k < 4 m} (-1)^floor(k/2) / (2k+1)` is the partial sum of the Leibniz-type
series for `Pi / (2 * sqrt 2)`.  Writing `f t = cosh t / cosh (2 t)`, the tail
`Pi/(2 sqrt 2) - S (4 m)` is the Laplace transform of `f` at `8 m`
(Watson's lemma after the substitution `x = exp (-t)` in the generating integral
`integral_0^1 x^(8m) (1+x^2)/(1+x^4) dx`).  The Taylor coefficients of the even analytic
function `f` at `0` are `c j = (-1)^j E j / (2 j)!`, where `E` is the sequence of the
statement (A000281, the expansion of `cos x / cos (2 x)`); the expansion of the Laplace
transform term by term gives exactly the claimed asymptotic series, and the remainder is
controlled by the tail of the cosh series.
-/

namespace A095

open Real Finset MeasureTheory Asymptotics

/-! ### The Taylor coefficients of `cosh t / cosh (2 t)` -/

/-- The `j`-th Taylor coefficient of `cosh t / cosh (2 t)` at `0`. -/
noncomputable def c (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (OMA.S_oeis_a093954.E j : ℝ) / ((2 * j).factorial : ℝ)

/-- The defining recurrence of `E`, packaged as a sum over all `j ≤ n`. -/
theorem E_sum (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      ((Nat.choose (2 * n) (2 * j) : ℤ) * (-4 : ℤ) ^ (n - j) * OMA.S_oeis_a093954.E j)
      = (-1 : ℤ) ^ n := by
  have hE := OMA.S_oeis_a093954.E.eq_1 n
  have h2 := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ((Nat.choose (2 * n) (2 * j) : ℤ) * (-4 : ℤ) ^ (n - j) * OMA.S_oeis_a093954.E j)) n
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
  rw [← h2, hE]
  ring

/-- The coefficients `c` satisfy `Sum_{j ≤ n} c j 4^(n-j) / (2(n-j))! = 1 / (2n)!`,
i.e. `cosh (2 t) * (the Taylor series of f) = cosh t` coefficient by coefficient. -/
theorem coef (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))
      = 1 / ((2 * n).factorial : ℝ) := by
  have hR : ∑ j ∈ Finset.range (n + 1),
      (((Nat.choose (2 * n) (2 * j) : ℤ) : ℝ) * (-4 : ℝ) ^ (n - j)
        * (OMA.S_oeis_a093954.E j : ℝ)) = (-1 : ℝ) ^ n := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (E_sum n)
    push_cast at this
    exact this
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (((Nat.choose (2 * n) (2 * j) : ℤ) : ℝ) * (-4 : ℝ) ^ (n - j)
        * (OMA.S_oeis_a093954.E j : ℝ))
      = ((2 * n).factorial : ℝ) * (-1 : ℝ) ^ n
        * (c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (((Nat.choose (2 * n) (2 * j) : ℤ)) : ℝ)
        = ((2 * n).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * (n - j)).factorial : ℝ)) := by
      have h1 : ((Nat.choose (2 * n) (2 * j) : ℕ) : ℝ)
          = ((2 * n).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * n - 2 * j).factorial : ℝ)) :=
        Nat.cast_choose ℝ (by omega)
      have h2 : 2 * n - 2 * j = 2 * (n - j) := by omega
      rw [h2] at h1
      exact_mod_cast h1
    have hs : (-4 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j * (4 : ℝ) ^ (n - j) := by
      have e1 : (-4 : ℝ) = (-1) * 4 := by norm_num
      rw [e1, mul_pow]
      congr 1
      have e2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjn]
      rw [e2, mul_assoc, ← mul_pow]
      norm_num
    have hf1 : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((2 * (n - j)).factorial : ℝ) ≠ 0 := by positivity
    rw [hch, hs]
    unfold c
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hR
  have hf : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have hpm : (-1 : ℝ) ^ n ≠ 0 := by positivity
  have hfin : ((2 * n).factorial : ℝ) * (∑ j ∈ Finset.range (n + 1),
      c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) = 1 := by
    have h3 : (-1 : ℝ) ^ n * (((2 * n).factorial : ℝ) * (∑ j ∈ Finset.range (n + 1),
        c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ)))) = (-1 : ℝ) ^ n * 1 := by
      rw [mul_one]
      linarith [hR]
    exact mul_left_cancel₀ hpm h3
  rw [eq_div_iff hf]
  linarith [hfin]

/-- The truncated cosh series: `Ct r x = Sum_{i < r} x^(2i) / (2i)!`. -/
noncomputable def Ct (r : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, x ^ (2 * i) / ((2 * i).factorial : ℝ)

/-- The truncated Taylor polynomial of `f t = cosh t / cosh (2 t)` of order `K`. -/
noncomputable def P (K : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range K, c j * t ^ (2 * j)

/-- The low-order part of `cosh (2 t) * P K t` is exactly the truncation of `cosh t`. -/
theorem poly_id (K : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * Ct (K - j) (2 * t) = Ct K t := by
  unfold Ct
  have h1 : ∀ j ∈ Finset.range K,
      c j * t ^ (2 * j) * ∑ i ∈ Finset.range (K - j), (2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)
      = ∑ i ∈ Finset.range (K - j),
          c j * t ^ (2 * j) * ((2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
    intro j _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_range_diag_flip K
    (fun j i => c j * t ^ (2 * j) * ((2 * t) ^ (2 * i) / ((2 * i).factorial : ℝ)))]
  apply Finset.sum_congr rfl
  intro n _
  have h2 : ∀ j ∈ Finset.range (n + 1),
      c j * t ^ (2 * j) * ((2 * t) ^ (2 * (n - j)) / ((2 * (n - j)).factorial : ℝ))
      = t ^ (2 * n) * (c j * ((4 : ℝ) ^ (n - j) / ((2 * (n - j)).factorial : ℝ))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 : t ^ (2 * n) = t ^ (2 * j) * t ^ (2 * (n - j)) := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (2 * t) ^ (2 * (n - j)) = (4 : ℝ) ^ (n - j) * t ^ (2 * (n - j)) := by
      rw [mul_pow, pow_mul]
      norm_num
    rw [e1, e2]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, coef n]
  ring

/-! ### The tail of the cosh series -/

/-- The remainder of the truncated cosh series is dominated by its first missing term. -/
theorem cosh_tail (r : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |cosh x - Ct r x| ≤ x ^ (2 * r) * cosh x := by
  have hs := Real.hasSum_cosh x
  have hsum := hs.summable
  have h1 := hsum.sum_add_tsum_nat_add r
  rw [hs.tsum_eq] at h1
  have h2 : cosh x - Ct r x = ∑' i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ) := by
    unfold Ct
    linarith [h1]
  have hterm : ∀ i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)
      ≤ x ^ (2 * r) * (x ^ (2 * i) / ((2 * i).factorial : ℝ)) := by
    intro i
    have e : x ^ (2 * (i + r)) = x ^ (2 * r) * x ^ (2 * i) := by
      rw [← pow_add]
      congr 1
      ring
    rw [e, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega)
  have hnn : ∀ i : ℕ, 0 ≤ x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ) := by
    intro i
    positivity
  have hsum2 : Summable (fun i : ℕ => x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)) :=
    (summable_nat_add_iff r).mpr hsum
  have hsum3 : Summable (fun i : ℕ => x ^ (2 * r) * (x ^ (2 * i) / ((2 * i).factorial : ℝ))) :=
    hsum.mul_left _
  have h3 : ∑' i : ℕ, x ^ (2 * (i + r)) / ((2 * (i + r)).factorial : ℝ)
      ≤ x ^ (2 * r) * cosh x := by
    have h4 := hsum2.tsum_le_tsum hterm hsum3
    rw [tsum_mul_left, hs.tsum_eq] at h4
    exact h4
  rw [h2, abs_of_nonneg (tsum_nonneg hnn)]
  exact h3

/-- The explicit constant for the remainder bound. -/
noncomputable def CK (K : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j)

theorem CK_nonneg (K : ℕ) : 0 ≤ CK K := by
  unfold CK
  have h : 0 ≤ ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  linarith

/-- The Taylor remainder of `f t = cosh t / cosh (2 t)` is `O(t^(2K))` on the half-line. -/
theorem main_bound (K : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |cosh t / cosh (2 * t) - P K t| ≤ CK K * t ^ (2 * K) := by
  have hc2 : 0 < cosh (2 * t) := cosh_pos _
  have hle : cosh t ≤ cosh (2 * t) := by
    rw [cosh_le_cosh, abs_of_nonneg ht, abs_of_nonneg (by linarith)]
    linarith
  have hsplit : cosh t - cosh (2 * t) * P K t
      = (cosh t - Ct K t)
        - ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t)) := by
    have h1 := poly_id K t
    have h2 : ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t))
        = ∑ j ∈ Finset.range K, cosh (2 * t) * (c j * t ^ (2 * j))
          - ∑ j ∈ Finset.range K, c j * t ^ (2 * j) * Ct (K - j) (2 * t) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h2, h1]
    unfold P
    rw [Finset.mul_sum]
    ring
  have hb1 : |cosh t - Ct K t| ≤ t ^ (2 * K) * cosh (2 * t) := by
    have h := cosh_tail K t ht
    have h' : t ^ (2 * K) * cosh t ≤ t ^ (2 * K) * cosh (2 * t) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hb2 : |∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t))|
      ≤ ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have h := cosh_tail (K - j) (2 * t) (by linarith)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ (2 * j))]
    have e : t ^ (2 * j) * ((2 * t) ^ (2 * (K - j))) = (4 : ℝ) ^ (K - j) * t ^ (2 * K) := by
      have e1 : t ^ (2 * K) = t ^ (2 * j) * t ^ (2 * (K - j)) := by
        rw [← pow_add]
        congr 1
        omega
      have e2 : (2 * t) ^ (2 * (K - j)) = (4 : ℝ) ^ (K - j) * t ^ (2 * (K - j)) := by
        rw [mul_pow, pow_mul]
        norm_num
      rw [e1, e2]
      ring
    calc |c j| * t ^ (2 * j) * |cosh (2 * t) - Ct (K - j) (2 * t)|
        ≤ |c j| * t ^ (2 * j) * ((2 * t) ^ (2 * (K - j)) * cosh (2 * t)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = |c j| * (t ^ (2 * j) * (2 * t) ^ (2 * (K - j))) * cosh (2 * t) := by ring
      _ = |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
          rw [e]
          ring
  have hnum : |cosh t - cosh (2 * t) * P K t| ≤ CK K * t ^ (2 * K) * cosh (2 * t) := by
    rw [hsplit]
    have h4 : CK K * t ^ (2 * K) * cosh (2 * t)
        = t ^ (2 * K) * cosh (2 * t)
          + ∑ j ∈ Finset.range K, |c j| * (4 : ℝ) ^ (K - j) * (t ^ (2 * K) * cosh (2 * t)) := by
      unfold CK
      rw [← Finset.sum_mul]
      ring
    rw [h4]
    linarith [abs_sub (cosh t - Ct K t)
      (∑ j ∈ Finset.range K, c j * t ^ (2 * j) * (cosh (2 * t) - Ct (K - j) (2 * t)))]
  have heq : cosh t / cosh (2 * t) - P K t = (cosh t - cosh (2 * t) * P K t) / cosh (2 * t) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hc2, div_le_iff₀ hc2]
  exact hnum

/-! ### Integrals against `exp (-N t)` on the half-line -/

/-- The integrand `f t = cosh t / cosh (2 t)`, the Laplace transform kernel of the tail. -/
noncomputable def f (t : ℝ) : ℝ := cosh t / cosh (2 * t)

theorem f_nonneg (t : ℝ) : 0 ≤ f t := by
  unfold f
  exact div_nonneg (cosh_pos t).le (cosh_pos _).le

theorem f_cont : Continuous f := by
  unfold f
  exact Real.continuous_cosh.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    (fun t => (cosh_pos _).ne')

/-- The moment of the exponential: `integral_0^oo t^n exp (-N t) = n! / N^(n+1)`. -/
theorem int_pow (n : ℕ) (N : ℝ) (hN : 0 < N) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * exp (-(N * t)) = (n.factorial : ℝ) / N ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := N) (by positivity) hN
  have e1 : ∀ t : ℝ, t ^ ((n : ℝ) + 1 - 1) * exp (-(N * t)) = t ^ n * exp (-(N * t)) := by
    intro t
    rw [add_sub_cancel_right, Real.rpow_natCast]
  simp only [e1] at h
  rw [h, Real.Gamma_nat_eq_factorial]
  have e2 : (1 / N) ^ ((n : ℝ) + 1) = 1 / N ^ (n + 1) := by
    have e3 : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e3, Real.rpow_natCast, one_div_pow]
  rw [e2]
  ring

theorem integrable_pow (n : ℕ) (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ n * exp (-(N * t))) (Set.Ioi 0) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := N) hn one_pos hN
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only []
  rw [Real.rpow_natCast, Real.rpow_one, neg_mul]

theorem integrable_exp (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -N) (by linarith) 0
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  simp only []
  rw [neg_mul]

/-- An antiderivative of `f` on the real line. -/
noncomputable def G (t : ℝ) : ℝ := arctan (sqrt 2 * sinh t) / sqrt 2

theorem G_deriv (x : ℝ) : HasDerivAt G (f x) x := by
  have h1 : HasDerivAt (fun t : ℝ => sqrt 2 * sinh t) (sqrt 2 * cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul _
  have h2 := h1.arctan
  have h3 := h2.div_const (sqrt 2)
  have hs : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : sqrt 2 ≠ 0 := by positivity
  have hc : cosh (2 * x) = 1 + 2 * sinh x ^ 2 := by
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hval : f x = 1 / (1 + (sqrt 2 * sinh x) ^ 2) * (sqrt 2 * cosh x) / sqrt 2 := by
    unfold f
    rw [hc, mul_pow, hs]
    have hpos : (0 : ℝ) < 1 + 2 * sinh x ^ 2 := by positivity
    field_simp
  rw [hval]
  exact h3

theorem G_lim : Filter.Tendsto G Filter.atTop (nhds (π / 2 / sqrt 2)) := by
  have hsinh : Filter.Tendsto (fun t : ℝ => sinh t) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    exact (Filter.eventually_ge_atTop 0).mono (fun t ht => Real.self_le_sinh_iff.mpr ht)
  have h1 : Filter.Tendsto (fun t : ℝ => sqrt 2 * sinh t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) hsinh
  have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
  exact h2.div_const (sqrt 2)

theorem f_integrable : MeasureTheory.IntegrableOn f (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (fun x _ => G_deriv x)
    (fun x _ => f_nonneg x) G_lim

theorem int_f : ∫ t in Set.Ioi (0 : ℝ), f t = π / (2 * sqrt 2) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun x _ => G_deriv x) (fun x _ => f_nonneg x) G_lim
  rw [h]
  unfold G
  rw [Real.sinh_zero, mul_zero, Real.arctan_zero, zero_div, sub_zero, div_div]

theorem integrable_ef (N : ℝ) (hN : 0 ≤ N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t)) * f t) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' f_integrable ?_ ?_
  · have hc : Continuous (fun t : ℝ => exp (-(N * t)) * f t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul f_cont
    exact hc.aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (f_nonneg t)]
    have he : exp (-(N * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ N * t := mul_nonneg hN ht0.le
      linarith
    exact mul_le_of_le_one_left (f_nonneg t) he

theorem integrable_eP (K : ℕ) (N : ℝ) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (fun t : ℝ => exp (-(N * t)) * P K t) (Set.Ioi 0) := by
  have e : (fun t : ℝ => exp (-(N * t)) * P K t)
      = fun t : ℝ => ∑ j ∈ Finset.range K, c j * (t ^ (2 * j) * exp (-(N * t))) := by
    funext t
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  apply MeasureTheory.integrable_finsetSum
  intro j _
  exact (integrable_pow (2 * j) N hN).const_mul _

theorem int_P (K : ℕ) (N : ℝ) (hN : 0 < N) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * P K t
      = ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (OMA.S_oeis_a093954.E j : ℝ) / N ^ (2 * j + 1) := by
  have e : ∀ t : ℝ, exp (-(N * t)) * P K t
      = ∑ j ∈ Finset.range K, c j * (t ^ (2 * j) * exp (-(N * t))) := by
    intro t
    unfold P
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [e]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [MeasureTheory.integral_const_mul, int_pow (2 * j) N hN]
    unfold c
    have hf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · intro j _
    exact (integrable_pow (2 * j) N hN).const_mul _

theorem remainder_bound (K : ℕ) (N : ℝ) (hN : 0 < N) :
    |∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * (f t - P K t)|
      ≤ CK K * ((2 * K).factorial : ℝ) / N ^ (2 * K + 1) := by
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => CK K * (t ^ (2 * K) * exp (-(N * t)))) (Set.Ioi 0) :=
    (integrable_pow (2 * K) N hN).const_mul _
  have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖exp (-(N * t)) * (f t - P K t)‖ ≤ CK K * (t ^ (2 * K) * exp (-(N * t))) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hb := main_bound K t ht0.le
    unfold f
    calc exp (-(N * t)) * |cosh t / cosh (2 * t) - P K t|
        ≤ exp (-(N * t)) * (CK K * t ^ (2 * K)) :=
          mul_le_mul_of_nonneg_left hb (exp_pos _).le
      _ = CK K * (t ^ (2 * K) * exp (-(N * t))) := by ring
  have h := MeasureTheory.norm_integral_le_of_norm_le hint hae
  rw [Real.norm_eq_abs] at h
  refine le_trans h ?_
  rw [MeasureTheory.integral_const_mul, int_pow (2 * K) N hN]
  apply le_of_eq
  ring

/-- The Laplace transform of `f` at `N` admits the claimed asymptotic expansion. -/
theorem T_expand (K : ℕ) (N : ℝ) (hN : 0 < N) :
    |(∫ t in Set.Ioi (0 : ℝ), exp (-(N * t)) * f t)
        - ∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ j * (OMA.S_oeis_a093954.E j : ℝ) / N ^ (2 * j + 1)|
      ≤ CK K * ((2 * K).factorial : ℝ) / N ^ (2 * K + 1) := by
  have h1 := MeasureTheory.integral_sub (integrable_ef N hN.le) (integrable_eP K N hN)
  have e : (fun t : ℝ => exp (-(N * t)) * (f t - P K t))
      = fun t : ℝ => exp (-(N * t)) * f t - exp (-(N * t)) * P K t := by
    funext t
    ring
  have h2 := remainder_bound K N hN
  rw [e, h1, int_P K N hN] at h2
  exact h2

/-! ### The tail of the series as a Laplace transform -/

/-- The generating identity of the sign pattern, in the `exp (-t)` variable. -/
theorem f_id (t : ℝ) :
    (1 - exp (-t) ^ 8) * f t = exp (-t) + exp (-t) ^ 3 - exp (-t) ^ 5 - exp (-t) ^ 7 := by
  unfold f
  rw [Real.cosh_eq, Real.cosh_eq]
  have e2 : exp (2 * t) = exp t * exp t := by
    rw [← Real.exp_add]
    ring_nf
  have e3 : exp (-(2 * t)) = exp (-t) * exp (-t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e2, e3, Real.exp_neg]
  have hb : 0 < exp t := exp_pos t
  obtain ⟨b, hbdef⟩ : ∃ b, b = exp t := ⟨_, rfl⟩
  rw [← hbdef] at hb ⊢
  field_simp
  ring

theorem exp_shift (m : ℝ) (k : ℕ) (t : ℝ) :
    exp (-((8 * m + (k : ℝ)) * t)) = exp (-((8 * m) * t)) * exp (-t) ^ k := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem int_exp_shift (m : ℝ) (hm : 0 ≤ m) (k : ℕ) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), exp (-((8 * m + (k : ℝ)) * t)) = 1 / (8 * m + (k : ℝ)) := by
  have hpos : (0 : ℝ) < 8 * m + (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have h := integral_exp_mul_Ioi (a := -(8 * m + (k : ℝ))) (by linarith) 0
  have e : ∀ t : ℝ, exp (-(8 * m + (k : ℝ)) * t) = exp (-((8 * m + (k : ℝ)) * t)) := by
    intro t
    rw [neg_mul]
  simp only [e] at h
  rw [h, mul_zero, neg_zero, Real.exp_zero]
  field_simp

theorem T_diff (m : ℝ) (hm : 0 ≤ m) :
    (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * m) * t)) * f t)
      - (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * (m + 1)) * t)) * f t)
    = 1 / (8 * m + 1) + 1 / (8 * m + 3) - 1 / (8 * m + 5) - 1 / (8 * m + 7) := by
  have i1 := integrable_ef (8 * m) (by linarith)
  have i2 := integrable_ef (8 * (m + 1)) (by linarith)
  rw [← MeasureTheory.integral_sub i1 i2]
  have e : ∀ t : ℝ, exp (-((8 * m) * t)) * f t - exp (-((8 * (m + 1)) * t)) * f t
      = exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))
        - exp (-((8 * m + ((5 : ℕ) : ℝ)) * t)) - exp (-((8 * m + ((7 : ℕ) : ℝ)) * t)) := by
    intro t
    have h8 : exp (-((8 * (m + 1)) * t)) = exp (-((8 * m) * t)) * exp (-t) ^ 8 := by
      have := exp_shift m 8 t
      rw [← this]
      congr 2
      push_cast
      ring
    rw [exp_shift m 1 t, exp_shift m 3 t, exp_shift m 5 t, exp_shift m 7 t, h8]
    have hid := f_id t
    have hsplit : exp (-((8 * m) * t)) * f t - exp (-((8 * m) * t)) * exp (-t) ^ 8 * f t
        = exp (-((8 * m) * t)) * ((1 - exp (-t) ^ 8) * f t) := by ring
    rw [hsplit, hid]
    ring
  simp only [e]
  have j1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j3 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j5 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((5 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j7 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((7 : ℕ) : ℝ)) * t))) (Set.Ioi 0) :=
    integrable_exp _ (by push_cast; linarith)
  have j13 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t)))
      (Set.Ioi 0) := j1.add j3
  have j135 : MeasureTheory.IntegrableOn
      (fun t : ℝ => exp (-((8 * m + ((1 : ℕ) : ℝ)) * t)) + exp (-((8 * m + ((3 : ℕ) : ℝ)) * t))
        - exp (-((8 * m + ((5 : ℕ) : ℝ)) * t))) (Set.Ioi 0) := j13.sub j5
  rw [MeasureTheory.integral_sub j135 j7,
    MeasureTheory.integral_sub j13 j5, MeasureTheory.integral_add j1 j3,
    int_exp_shift m hm 1 (by norm_num), int_exp_shift m hm 3 (by norm_num),
    int_exp_shift m hm 5 (by norm_num), int_exp_shift m hm 7 (by norm_num)]
  push_cast
  ring

theorem S_step (m : ℕ) :
    OMA.S_oeis_a093954.S (4 * (m + 1)) - OMA.S_oeis_a093954.S (4 * m)
      = 1 / (8 * (m : ℝ) + 1) + 1 / (8 * (m : ℝ) + 3) - 1 / (8 * (m : ℝ) + 5)
        - 1 / (8 * (m : ℝ) + 7) := by
  unfold OMA.S_oeis_a093954.S
  rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have d0 : (4 * m) / 2 = 2 * m := by omega
  have d1 : (4 * m + 1) / 2 = 2 * m := by omega
  have d2 : (4 * m + 1 + 1) / 2 = 2 * m + 1 := by omega
  have d3 : (4 * m + 1 + 1 + 1) / 2 = 2 * m + 1 := by omega
  rw [d0, d1, d2, d3]
  have p0 : (-1 : ℝ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  have p1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    rw [pow_succ, p0]
    norm_num
  rw [p0, p1]
  push_cast
  ring

/-- The remainder of the series is the Laplace transform of `f` at `8 m`. -/
theorem T_eq (m : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), exp (-((8 * (m : ℝ)) * t)) * f t)
      = π / (2 * sqrt 2) - OMA.S_oeis_a093954.S (4 * m) := by
  induction m with
  | zero =>
    have e : ∀ t : ℝ, exp (-((8 * ((0 : ℕ) : ℝ)) * t)) * f t = f t := by
      intro t
      simp
    simp only [e]
    rw [int_f]
    unfold OMA.S_oeis_a093954.S
    simp
  | succ k ih =>
    have h1 := T_diff (k : ℝ) (Nat.cast_nonneg k)
    have h2 := S_step k
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [e]
    linarith

end A095

theorem OMA.solution : type_of% @OMA.S_oeis_a093954.main := by
  intro K
  apply Asymptotics.IsBigO.of_bound
    (A095.CK K * ((2 * K).factorial : ℝ) / (8 : ℝ) ^ (2 * K + 1))
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hN : (0 : ℝ) < 8 * (m : ℝ) := by linarith
  have hT := A095.T_eq m
  have hexp := A095.T_expand K (8 * (m : ℝ)) hN
  have e1 : Real.pi / (2 * Real.sqrt 2) - OMA.S_oeis_a093954.S (4 * m)
      - ∑ j ∈ Finset.range K,
          (-1 : ℝ) ^ j * (OMA.S_oeis_a093954.E j : ℝ) / (2 * (4 * m : ℝ)) ^ (2 * j + 1)
      = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-((8 * (m : ℝ)) * t)) * A095.f t)
        - ∑ j ∈ Finset.range K,
            (-1 : ℝ) ^ j * (OMA.S_oeis_a093954.E j : ℝ) / (8 * (m : ℝ)) ^ (2 * j + 1) := by
    rw [hT]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    ring
  rw [e1, Real.norm_eq_abs, Real.norm_eq_abs]
  refine le_trans hexp ?_
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  rw [abs_of_nonneg (by positivity)]
  apply le_of_eq
  rw [mul_pow]
  field_simp
