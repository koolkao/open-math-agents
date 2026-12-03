import OMAStatements.S_mo_417927

-- Problem mo-417927 (https://lefttosolve.com/p/mo-417927)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have h0 := hnonneg x₀
  have key : f x₀ ≤ B := by
    by_contra hcon
    have hlt : B < f x₀ := not_le.mp hcon
    have hpos : 0 < f x₀ := lt_of_le_of_lt hB hlt
    have h1 : g x₀ * f x₀ ≤ B * f x₀ := mul_le_mul_of_nonneg_right hg h0
    have h2 : B * f x₀ < f x₀ * f x₀ := mul_lt_mul_of_pos_right hlt hpos
    nlinarith
  exact le_trans (hmax x) key
