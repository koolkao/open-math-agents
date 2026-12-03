import OMAStatements.S_mo_218827

-- Problem mo-218827 (https://lefttosolve.com/p/mo-218827)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps
  have key : (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (steps.map (fun v => v.1+v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
    induction steps with
    | nil => intro _; simp
    | cons v t ih =>
      intro h
      have hv := h v (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases hv with rfl | rfl | rfl | rfl <;> simp only [] <;> omega
  intro h hs
  have := key h
  rw [hs] at this
  omega
