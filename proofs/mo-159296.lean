import OMAStatements.S_mo_159296

-- Problem mo-159296 (https://lefttosolve.com/p/mo-159296)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_159296.main := by
  intro n
  exact Nat.sq_mul_squarefree n
