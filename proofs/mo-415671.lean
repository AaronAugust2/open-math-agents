import OMAStatements.S_mo_415671
import Mathlib.Tactic

-- Problem: Coprime matching of an integer's d(n) divisors with the set of the first d(n) integers
-- Upstream: formal-conjectures statements/mo-415671.lean:0 (declaration OMA.S_mo_415671.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-- The explicit coprime matching for the divisors of 54 given in the problem:
1->6, 2->3, 3->8, 6->7, 9->4, 18->5, 27->2, 54->1 (the catch-all also sends 54 to 1). -/
def mo415671_f : ℕ → ℕ
  | 1 => 6
  | 2 => 3
  | 3 => 8
  | 6 => 7
  | 9 => 4
  | 18 => 5
  | 27 => 2
  | _ => 1

/-- A left inverse of `mo415671_f` on the image of the divisor set of 54. -/
def mo415671_g : ℕ → ℕ
  | 6 => 1
  | 3 => 2
  | 8 => 3
  | 7 => 6
  | 4 => 9
  | 5 => 18
  | 2 => 27
  | 1 => 54
  | _ => 0

lemma mo415671_div54 : Nat.divisors 54 = {1, 2, 3, 6, 9, 18, 27, 54} := by decide

lemma mo415671_card36 : (Nat.divisors 36).card = 9 := by decide

lemma mo415671_img :
    (Nat.divisors 54).image mo415671_f = Finset.Icc 1 (Nat.divisors 54).card := by decide

lemma mo415671_cop54 : ∀ d ∈ Nat.divisors 54, Nat.Coprime d (mo415671_f d) := by
  intro d hd
  rw [mo415671_div54] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

lemma mo415671_key54 : ∀ d ∈ Nat.divisors 54, mo415671_g (mo415671_f d) = d := by
  intro d hd
  rw [mo415671_div54] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

lemma mo415671_cop6 {d y : ℕ} (h6 : 6 ∣ d) (hc : Nat.Coprime d y) : Nat.Coprime 6 y := by
  have hgd : Nat.gcd d y = 1 := hc.gcd_eq_one
  have h1 : Nat.gcd 6 y ∣ 6 := Nat.gcd_dvd_left 6 y
  have h2 : Nat.gcd 6 y ∣ d := Nat.dvd_trans h1 h6
  have h3 : Nat.gcd 6 y ∣ y := Nat.gcd_dvd_right 6 y
  have h4 : Nat.gcd 6 y ∣ Nat.gcd d y := Nat.dvd_gcd h2 h3
  rw [hgd] at h4
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp h4)

lemma mo415671_small {y : ℕ} (h1 : 1 ≤ y) (h2 : y ≤ 9) (hc : Nat.Coprime 6 y) :
    y = 1 ∨ y = 5 ∨ y = 7 := by
  interval_cases y
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | (exfalso; exact absurd hc (by decide))

lemma mo415671_not36 : ¬ OMA.S_mo_415671.Matchable 36 := by
  intro h
  obtain ⟨f, hbij, hcop⟩ := h
  obtain ⟨hmaps, hinj, hsurj⟩ := hbij
  have hs4 : ({6, 12, 18, 36} : Finset ℕ) ⊆ Nat.divisors 36 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals decide
  have hvals : ∀ d ∈ ({6, 12, 18, 36} : Finset ℕ), f d ∈ ({1, 5, 7} : Finset ℕ) := by
    intro d hd
    have hdv : d ∈ Nat.divisors 36 := hs4 hd
    have hc : Nat.Coprime d (f d) := hcop d hdv
    have hin : f d ∈ Finset.Icc 1 (Nat.divisors 36).card :=
      Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hdv))
    obtain ⟨hle, hge⟩ := Finset.mem_Icc.mp hin
    have h6d : 6 ∣ d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      all_goals decide
    have hcop6 : Nat.Coprime 6 (f d) := mo415671_cop6 h6d hc
    have h9 : f d ≤ 9 := by rw [← mo415671_card36]; exact hge
    have hv := mo415671_small hle h9 hcop6
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hv
  have himgsub : ({6, 12, 18, 36} : Finset ℕ).image f ⊆ ({1, 5, 7} : Finset ℕ) :=
    Finset.image_subset_iff.mpr hvals
  have hinj4 : Set.InjOn f (({6, 12, 18, 36} : Finset ℕ) : Set ℕ) :=
    hinj.mono fun a ha => Finset.mem_coe.mpr (hs4 (Finset.mem_coe.mp ha))
  have hcard : (({6, 12, 18, 36} : Finset ℕ).image f).card = ({6, 12, 18, 36} : Finset ℕ).card :=
    Finset.card_image_of_injOn hinj4
  have hle3 : (({6, 12, 18, 36} : Finset ℕ).image f).card ≤ ({1, 5, 7} : Finset ℕ).card :=
    Finset.card_le_card himgsub
  rw [hcard] at hle3
  have h4 : ({6, 12, 18, 36} : Finset ℕ).card = 4 := by decide
  have h3 : ({1, 5, 7} : Finset ℕ).card = 3 := by decide
  rw [h4, h3] at hle3
  omega

lemma mo415671_54 : OMA.S_mo_415671.Matchable 54 := by
  refine ⟨mo415671_f, ?_, mo415671_cop54⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h1 : mo415671_f d ∈ (Nat.divisors 54).image mo415671_f :=
      Finset.mem_image_of_mem mo415671_f (Finset.mem_coe.mp hd)
    rw [mo415671_img] at h1
    exact Finset.mem_coe.mpr h1
  · intro d₁ hd₁ d₂ hd₂ h
    have e1 := mo415671_key54 d₁ (Finset.mem_coe.mp hd₁)
    have e2 := mo415671_key54 d₂ (Finset.mem_coe.mp hd₂)
    rw [h] at e1
    exact e1.symm.trans e2
  · intro y hy
    have hy' : y ∈ Finset.Icc 1 (Nat.divisors 54).card := Finset.mem_coe.mp hy
    rw [← mo415671_img] at hy'
    obtain ⟨d, hd, hfd⟩ := Finset.mem_image.mp hy'
    exact (Set.mem_image mo415671_f _ y).mpr ⟨d, Finset.mem_coe.mpr hd, hfd⟩

theorem OMA.solution : type_of% @OMA.S_mo_415671.main := by
  exact ⟨mo415671_not36, mo415671_54⟩
