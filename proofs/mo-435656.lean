import OMAStatements.S_mo_435656

-- Problem mo-435656 (https://lefttosolve.com/p/mo-435656)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  constructor
  · rintro G _ ⟨c, hc⟩
    have h1 : c = 1 := by
      rw [← hc 1 1]
      simp
    rw [commutator_eq_closure, Subgroup.closure_eq_bot_iff]
    rintro g ⟨a, b, rfl⟩
    rw [hc, h1]
    exact Set.mem_singleton 1
  · simp
