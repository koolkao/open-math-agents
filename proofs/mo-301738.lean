import OMAStatements.S_mo_301738

-- Problem mo-301738 (https://lefttosolve.com/p/mo-301738)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  exact intermediate_value_Icc hab hf ⟨ha, hb⟩
