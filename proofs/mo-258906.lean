import OMAStatements.S_mo_258906

-- Problem mo-258906 (https://lefttosolve.com/p/mo-258906)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  rw [map_mul, map_mul, hid, hid]
