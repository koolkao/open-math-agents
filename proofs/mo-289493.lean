import OMAStatements.S_mo_289493

open Filter MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289493.main) := by
  intro H
  obtain ⟨ω, l, hl⟩ := (H Unit ℝ Unit (fun _ => .id ℝ ℝ) (fun _ => 1) (by simp)
    (fun u v h => congrFun h ()) (Measure.dirac ()) (Filtration.const ℕ _ le_rfl)
    (fun n _ => n) (fun _ _ => 0) (fun _ => 1) (fun _ => 1) ⟨0, LipschitzWith.const 1⟩
    (fun _ => one_pos) (fun _ => stronglyMeasurable_const) (fun _ => stronglyMeasurable_const)
    (fun _ => integrable_zero _ _ _) (fun _ => .of_eq condExp_zero)
    (fun _ => .of_forall fun _ => by simp)).exists
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop l hl
