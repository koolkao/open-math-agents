import OMAStatements.S_mo_455736

-- Problem mo-455736 (https://lefttosolve.com/p/mo-455736)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h2, h3⟩ := hcon
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h | h
  · have hd : 3 ∣ 2 * p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hplus).mp hd
    omega
  · have hd : 3 ∣ 2 * p - 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hminus).mp hd
    omega
