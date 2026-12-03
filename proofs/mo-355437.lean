import OMAStatements.S_mo_355437

-- Problem mo-355437 (https://lefttosolve.com/p/mo-355437)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  have hnpos : 0 < n := lt_trans hh hn
  refine ⟨?_, MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)⟩
  have hlog : Real.log (h/n) < 0 :=
    Real.log_neg (div_pos hh hnpos) ((div_lt_one hnpos).mpr hn)
  exact mul_neg_of_pos_of_neg hh hlog
