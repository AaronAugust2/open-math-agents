import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import SoleElevenCertificates
import Mathlib.Tactic.NormNum.Prime

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace SoleElevenCertificates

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
    have p := start _ (by norm_num) (by decide) (by decide) (shift19 _ he)
    exact square 3 (by decide) (by decide) (by decide) _ p forbiddenSquares.1
  · intro he
    have p := start _ (by norm_num) (by decide) (by decide) (shift28 _ he)
    have s := step 192930449 (by norm_num) (by decide) (by decide) _ p chain28.2.1
    exact square 5 (by decide) (by decide) (by decide) _ s forbiddenSquares.2.1
  · intro he
    have p := start _ (by norm_num) (by decide) (by decide) (shift29 _ he)
    have s := step 53438029 (by norm_num) (by decide) (by decide) _ p chain29.2.1
    have t := step 5343803 (by norm_num) (by decide) (by decide) _ s chain29.2.2.1
    exact square 3 (by decide) (by decide) (by decide) _ t forbiddenSquares.2.2

end SoleElevenCertificates
