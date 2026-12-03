import OMAStatements.S_mo_412635

-- Problem mo-412635 (https://lefttosolve.com/p/mo-412635)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  constructor
  · intro x y
    refine ⟨fun t => x + t * (y - x), by simp, by simp, ?_⟩
    intro t
    have h := ((hasDerivAt_id t).mul_const (y - x)).const_add x
    simpa using h
  · intro ρ h x
    exact is_const_of_deriv_eq_zero (fun t => (h x t).differentiableAt) (fun t => (h x t).deriv) 1 0
