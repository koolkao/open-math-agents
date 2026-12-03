import OMAStatements.S_mo_224874

-- Problem mo-224874 (https://lefttosolve.com/p/mo-224874)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_224874.main := by
  intro m n
  exact Nat.gcd_rec m n
