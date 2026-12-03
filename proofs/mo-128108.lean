import OMAStatements.S_mo_128108

-- Problem mo-128108 (https://lefttosolve.com/p/mo-128108)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  module
