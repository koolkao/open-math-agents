import OMAStatements.S_mo_317221

-- Problem mo-317221 (https://lefttosolve.com/p/mo-317221)
-- Credit: @koolkao (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => omega
  | succ k =>
    have h1 := hstep k
    have h2 := hprev k (Nat.lt_succ_self k)
    omega
