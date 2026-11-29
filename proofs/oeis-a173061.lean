import OMAStatements.S_oeis_a173061

-- Problem: A173061: Arises in classification of base sequences.
-- Upstream: formal-conjectures statements/oeis-a173061.lean:0 (declaration OMA.S_oeis_a173061.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a173061.main := by
  intro n hn
  have h : ∀ n ∈ Finset.range 32, OMA.S_oeis_a173061.a n ≤ 63543 := by decide
  exact h n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
