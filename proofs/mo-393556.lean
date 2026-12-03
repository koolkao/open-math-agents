import OMAStatements.S_mo_393556

-- Problem mo-393556 (https://lefttosolve.com/p/mo-393556)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_393556.main := by
  constructor
  · intro w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz
    · rintro ⟨h0, h1⟩
      refine ⟨Complex.log w, ?_, Complex.exp_log h0⟩
      rw [Complex.log_re]
      exact Real.log_nonpos (norm_nonneg w) h1
  · intro z n
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
