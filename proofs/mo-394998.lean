import OMAStatements.S_mo_394998

-- Problem mo-394998 (https://lefttosolve.com/p/mo-394998)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by
  intro C _
  exact ⟨inferInstance, inferInstance⟩
