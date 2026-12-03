import OMAStatements.S_mo_304469

-- Problem mo-304469 (https://lefttosolve.com/p/mo-304469)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ h f
  have h1 : ∫ x, f (φ x) ∂μ = ∫ x, f x ∂ν := h.integral_comp' f
  have h2 : ν Set.univ = μ Set.univ := by
    rw [← h.map_eq, φ.map_apply, Set.preimage_univ]
  rw [h1, h2]
