import OMAStatements.S_mo_217754

-- Problem mo-217754 (https://lefttosolve.com/p/mo-217754)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_217754.main := by
  intro n F
  have h := F.card_le_card_shatterer.trans F.card_shatterer_le_sum_vcDim
  simpa using h
