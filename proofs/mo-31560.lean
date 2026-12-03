import OMAStatements.S_mo_31560

-- Problem mo-31560 (https://lefttosolve.com/p/mo-31560)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hne
  have key : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      rcases mul_eq_zero.mp haz with h | h
      · exact absurd h (hne a ha)
      · exact h
    · rintro rfl
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨key, ?_⟩
  rw [key]
  ext z
  simp
