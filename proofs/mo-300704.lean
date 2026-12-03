import OMAStatements.S_mo_300704

-- Problem mo-300704 (https://lefttosolve.com/p/mo-300704)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, _⟩
      exact neg_eq_iff_eq_neg.mp h1
    · rintro rfl
      exact ⟨neg_neg x, rfl⟩
  · rw [neg_neg, neg_neg]
  · intro a b h
    exact (Prod.mk.inj h).1
