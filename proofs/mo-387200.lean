import OMAStatements.S_mo_387200

-- Problem mo-387200 (https://lefttosolve.com/p/mo-387200)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_387200.main := by
  intro K V _ _ _ _ _ f
  exact Module.End.exists_isNilpotent_isSemisimple
