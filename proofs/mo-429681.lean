import OMAStatements.S_mo_429681

-- Problem: mo-429681
-- Upstream: formal-conjectures statements/mo-429681.lean (declaration OMA.S_mo_429681.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The difference is X^3 (X - 4).
-/

theorem OMA.solution : type_of% @OMA.S_mo_429681.main := by
  exact ⟨Polynomial.X - 4, by ring⟩
