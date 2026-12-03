import OMAStatements.S_mo_434832

-- Problem mo-434832 (https://lefttosolve.com/p/mo-434832)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · haveI : NeZero n := ⟨hn.ne'⟩
    rw [← ZMod.card_units_eq_totient n]
    exact orderOf_dvd_card
