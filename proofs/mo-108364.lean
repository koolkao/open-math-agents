import OMAStatements.S_mo_108364

-- Problem mo-108364 (https://lefttosolve.com/p/mo-108364)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons v t ih =>
    intro h
    have hv := h v (by simp)
    have ih' := ih (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hv with rfl | rfl | rfl | rfl <;> simp only [] <;> omega
