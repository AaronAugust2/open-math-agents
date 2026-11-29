import OMAStatements.S_mse_1804411

-- Problem: Conjecture about Rabin-Miller pseudo prime test
-- Upstream: formal-conjectures statements/mse-1804411.lean:0 (declaration OMA.S_mse_1804411.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mse_1804411.main := by
  decide
