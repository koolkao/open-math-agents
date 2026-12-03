import OMAStatements.S_mo_298082

-- Problem mo-298082 (https://lefttosolve.com/p/mo-298082)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_298082.main := by
  intro X _ _ _ μ x c exponent
  have h : ∀ y : X, (c + c - 2 * c) / (dist x y) ^ exponent = 0 := by
    intro y
    rw [show c + c - 2 * c = 0 by ring, zero_div]
  simp only [h]
  exact MeasureTheory.integral_zero X ℝ
