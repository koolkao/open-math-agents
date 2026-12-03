import OMAStatements.S_mo_132093

-- Problem mo-132093 (https://lefttosolve.com/p/mo-132093)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, ?_⟩
  intro a b c d h
  have h1 := h 1 0 1 0
  have h2 := h 1 0 0 1
  have h3 := h 0 1 1 0
  have h4 := h 0 1 0 1
  simp at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩
