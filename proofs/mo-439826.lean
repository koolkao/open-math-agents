import OMAStatements.S_mo_439826

-- Problem mo-439826 (https://lefttosolve.com/p/mo-439826)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h1 h3 h
    rw [h1, h3] at h
    have h' : 2 * (v 0 * v 0 - v 2 * v 2) = -1 := by linarith
    generalize v 0 * v 0 - v 2 * v 2 = q at h'
    omega
  · intro m hm v h1 h3
    exact ⟨mul_left_cancel₀ hm (by rw [h1]; ring), mul_left_cancel₀ hm (by rw [h3]; ring)⟩
