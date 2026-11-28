import OMAStatements.S_erdos_689

-- Probe: does the statement module build? (not a proof; the body is expected to fail)
theorem OMA.solution : type_of% @OMA.S_erdos_689.main := by
  exact absurd rfl (by decide : (0 : Nat) ≠ 0)
