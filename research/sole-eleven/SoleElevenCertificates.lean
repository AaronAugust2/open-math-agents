import Init

namespace SoleElevenCertificates

/-- Residue of the repeated square at index r, starting with base b. -/
def squareResidue (b p : Nat) : Nat → Nat
  | 0 => b % p
  | r + 1 => let x := squareResidue b p r; (x * x) % p

theorem squareResidue_eq (b p r : Nat) :
    squareResidue b p r = b ^ (2 ^ r) % p := by
  induction r with
  | zero => simp [squareResidue]
  | succ r ih =>
    rw [squareResidue, ih, ← Nat.mul_mod, Nat.pow_succ 2 r, Nat.pow_mul, Nat.pow_succ]
    simp

/-- The initial equality certifies a forced divisor of the power shift.
Each subsequent divisibility certifies a step to a prime factor of n. -/
theorem chain19 :
    11 ^ (2 ^ 19) % 6874464257 = 6874464256 ∧
    381914681 ∣ 6874464257 + 1 ∧ 7681 ∣ 381914681 + 1 ∧
    167 ∣ 7681 + 1 ∧ 167 % 12 = 11 := by
  exact ⟨(squareResidue_eq 11 6874464257 19).symm.trans (by decide +kernel), by decide +kernel⟩

theorem chain28 :
    11 ^ (2 ^ 28) % 3007013978113 = 3007013978112 ∧
    192930449 ∣ 3007013978113 + 1 ∧ 75659 ∣ 192930449 + 1 ∧
    75659 % 12 = 11 := by
  exact ⟨(squareResidue_eq 11 3007013978113 28).symm.trans (by decide +kernel), by decide +kernel⟩

theorem chain29 :
    11 ^ (2 ^ 29) % 1819992391681 = 1819992391680 ∧
    53438029 ∣ 1819992391681 + 1 ∧ 5343803 ∣ 53438029 + 1 ∧
    5343803 % 12 = 11 := by
  exact ⟨(squareResidue_eq 11 1819992391681 29).symm.trans (by decide +kernel), by decide +kernel⟩

theorem shift_divisor {b d q e : Nat} (hq : 1 < q)
    (period : b ^ (2*d) % q = 1) (half : b^d % q = q-1)
    (he : e % (2*d) = d) : q ∣ b^e + 1 := by
  have split := Nat.mod_add_div e (2*d)
  rw [he] at split
  conv => rhs; rw [← split, Nat.pow_add, Nat.pow_mul]
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, Nat.mul_mod, half, Nat.pow_mod, period, Nat.one_pow]
  simp [Nat.mod_eq_of_lt (show 1 < q from hq),
    Nat.mod_eq_of_lt (show q - 1 < q by omega),
    show q - 1 + 1 = q by omega]

theorem shift19 (e : Nat) (he : e % (2 * 2^19) = 2^19) :
    6874464257 ∣ 11^e + 1 := by
  refine shift_divisor (d := 2^19) (by decide) ?_ chain19.1 he
  rw [Nat.mul_comm 2 (2^_), ← Nat.pow_succ]
  exact (squareResidue_eq 11 6874464257 (Nat.succ 19)).symm.trans (by decide +kernel)

theorem shift28 (e : Nat) (he : e % (2 * 2^28) = 2^28) :
    3007013978113 ∣ 11^e + 1 := by
  refine shift_divisor (d := 2^28) (by decide) ?_ chain28.1 he
  rw [Nat.mul_comm 2 (2^_), ← Nat.pow_succ]
  exact (squareResidue_eq 11 3007013978113 (Nat.succ 28)).symm.trans (by decide +kernel)

theorem shift29 (e : Nat) (he : e % (2 * 2^29) = 2^29) :
    1819992391681 ∣ 11^e + 1 := by
  refine shift_divisor (d := 2^29) (by decide) ?_ chain29.1 he
  rw [Nat.mul_comm 2 (2^_), ← Nat.pow_succ]
  exact (squareResidue_eq 11 1819992391681 (Nat.succ 29)).symm.trans (by decide +kernel)

/-- A simple prime factor with successor divisible by 9 or 25 is
incompatible with the sole-11 balance. -/
theorem forbiddenSquares :
    3 * 3 ∣ 6874464257 + 1 ∧ 5 * 5 ∣ 192930449 + 1 ∧
    3 * 3 ∣ 5343803 + 1 := by decide +kernel

end SoleElevenCertificates
