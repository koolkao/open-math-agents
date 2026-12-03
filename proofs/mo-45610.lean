import OMAStatements.S_mo_45610

-- Problem mo-45610 (https://lefttosolve.com/p/mo-45610)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  intro R M N _ _ _ _ _ _ _ f
  exact LinearMap.bijective_or_eq_zero f
