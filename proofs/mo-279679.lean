import OMAStatements.S_mo_279679

-- Problem mo-279679 (https://lefttosolve.com/p/mo-279679)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hr hs
  apply le_min
  · exact le_trans (real_inner_le_norm x g) (mul_le_mul_of_nonneg_right hr (norm_nonneg g))
  · have h1 : inner ℝ (x) g = inner ℝ (c) g + inner ℝ (x - c) g := by
      rw [← inner_add_left, add_sub_cancel]
    have h2 : inner ℝ (x - c) g ≤ s * ‖g‖ :=
      le_trans (real_inner_le_norm (x - c) g) (mul_le_mul_of_nonneg_right hs (norm_nonneg g))
    linarith
