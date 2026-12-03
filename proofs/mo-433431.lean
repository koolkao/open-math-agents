import OMAStatements.S_mo_433431

-- Problem mo-433431 (https://lefttosolve.com/p/mo-433431)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    simp only at h
    omega
  · intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Iff.rfl
  · intro h
    have h01 : (0 : ZMod 2) = 1 := h (by decide)
    revert h01
    decide
