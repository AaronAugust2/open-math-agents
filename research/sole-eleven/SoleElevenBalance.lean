import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import SoleElevenCertificates
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace SoleElevenCertificates

private theorem prime_6874464257 : Nat.Prime 6874464257 := by
  refine lucas_primality 6874464257 (3 : ZMod 6874464257) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 6874464257 - 1 = [2^22, 11^1, 149^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 149 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

private theorem prime_3007013978113 : Nat.Prime 3007013978113 := by
  refine lucas_primality 3007013978113 (7 : ZMod 3007013978113) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 3007013978113 - 1 = [2^29, 3^1, 1867^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 1867 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

private theorem prime_1819992391681 : Nat.Prime 1819992391681 := by
  refine lucas_primality 1819992391681 (41 : ZMod 1819992391681) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 1819992391681 - 1 = [2^30, 3^1, 5^1, 113^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

private theorem prime_192930449 : Nat.Prime 192930449 := by
  refine lucas_primality 192930449 (3 : ZMod 192930449) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 192930449 - 1 = [2^4, 12058153^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 12058153 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

private theorem prime_53438029 : Nat.Prime 53438029 := by
  refine lucas_primality 53438029 (2 : ZMod 53438029) (by reduce_mod_char) (fun q hq hd => ?_)
  have fact : 53438029 - 1 = [2^2, 3^1, 7^3, 12983^1].prod := by norm_num
  rw [fact] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have h : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 7 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide
  · have h : q = 12983 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    reduce_mod_char <;> decide

set_option maxHeartbeats 0 in
theorem exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) :
    let e := n.factorization 11
    e % (2*2^19) ≠ 2^19 ∧ e % (2*2^28) ≠ 2^28 ∧ e % (2*2^29) ≠ 2^29 := by
  classical
  dsimp only
  have hz : Nat.Prime 11 := ((unique 11).mpr rfl).1
  obtain ⟨hd, simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hd, hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  obtain ⟨step, _, _, _, _, square, seed, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have start (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h11 : q ≠ 11)
      (d : q ∣ 11^(n.factorization 11) + 1) : q ∈ P :=
    seed q hq h2 (by simpa using h11) (by simpa only [Nat.add_comm 1] using d)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have p := start _ prime_6874464257 (by decide) (by decide) (shift19 _ he)
    exact square 3 (by decide) (by decide) (by decide) _ p forbiddenSquares.1
  · intro he
    have p := start _ prime_3007013978113 (by decide) (by decide) (shift28 _ he)
    have s := step 192930449 prime_192930449 (by decide) (by decide) _ p chain28.2.1
    exact square 5 (by decide) (by decide) (by decide) _ s forbiddenSquares.2.1
  · intro he
    have p := start _ prime_1819992391681 (by decide) (by decide) (shift29 _ he)
    have s := step 53438029 prime_53438029 (by decide) (by decide) _ p chain29.2.1
    have t := step 5343803 (by norm_num) (by decide) (by decide) _ s chain29.2.2.1
    exact square 3 (by decide) (by decide) (by decide) _ t forbiddenSquares.2.2

end SoleElevenCertificates
