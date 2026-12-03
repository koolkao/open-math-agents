import OMAStatements.S_mo_362373

-- Problem mo-362373 (https://lefttosolve.com/p/mo-362373)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨Matrix.mul_kronecker_mul A A' B B', a * b, mul_ne_zero ha hb, ?_⟩
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
