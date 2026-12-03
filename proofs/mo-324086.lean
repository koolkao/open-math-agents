import OMAStatements.S_mo_324086

-- Problem mo-324086 (https://lefttosolve.com/p/mo-324086)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_324086.main := by
  intro R _ a b c d e f g h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
