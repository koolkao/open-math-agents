import OMAStatements.S_mo_261343

-- Problem mo-261343 (https://lefttosolve.com/p/mo-261343)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h1
  have hpos : 0 < |a₁| := abs_pos.mpr h1
  constructor
  · rintro ⟨x, hx, hx0⟩
    have : a₀ = -(a₁ * x) := by linarith
    rw [this, abs_neg, abs_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hx hpos
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact h
    · field_simp
      ring
