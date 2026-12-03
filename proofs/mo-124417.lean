import OMAStatements.S_mo_124417

-- Problem mo-124417 (https://lefttosolve.com/p/mo-124417)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples (1 : ℚ), AddSubgroup.mem_zmultiples 1, ?_⟩
  rw [AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  have h2 : ((2 * k : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [zsmul_eq_mul, mul_one] at hk
    rw [hk]
    norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega
