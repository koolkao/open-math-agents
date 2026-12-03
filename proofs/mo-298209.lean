import OMAStatements.S_mo_298209

-- Problem mo-298209 (https://lefttosolve.com/p/mo-298209)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have h1 : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  have h2 : 0 < (a-b)^2 := by
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    positivity
  have h3 : 0 < 1 - w := by linarith
  positivity
