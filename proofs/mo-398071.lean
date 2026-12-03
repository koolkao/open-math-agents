import OMAStatements.S_mo_398071

-- Problem mo-398071 (https://lefttosolve.com/p/mo-398071)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_398071.main := by
  intro m n
  funext z
  rw [zpow_add, Circle.coe_mul]
