import OMAStatements.S_mo_128231

-- Problem mo-128231 (https://lefttosolve.com/p/mo-128231)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by
  intro X _ φ I c h1 h2 h3 x y hxy
  apply le_antisymm (h1 x y)
  have h := h3 (φ x) (φ y)
  rw [h2, h2, add_sub_add_right_eq_sub, hxy] at h
  exact h
