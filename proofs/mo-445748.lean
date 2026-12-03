import OMAStatements.S_mo_445748

-- Problem mo-445748 (https://lefttosolve.com/p/mo-445748)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdiv]
    exact hne
  · rw [add_assoc, ← hdiv, ht]
  · rintro rfl
    apply hne
    rw [hdiv, add_zero]
