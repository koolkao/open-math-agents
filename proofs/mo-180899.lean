import OMAStatements.S_mo_180899
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180899.main) := by
  intro h
  obtain ⟨u, hu⟩ := h 0 (fun s _ => s ^ 2) (fun _ => 0) (contDiff_fst.pow 2) contDiff_const
    fun _ => convexOn_const _ (convex_Ioi 0)
  obtain ⟨-, ho, hc, -⟩ := hu 1 one_pos
  obtain ⟨R, hR⟩ : ∃ R, R = |u 0 1| + |deriv (u 0) 1| + 1 := ⟨_, rfl⟩
  have hp : 0 < R := by rw [hR]; positivity
  have h1 := ho R
  have h2 := ho (-R)
  have h3 := hc.2 (Set.mem_univ (-R)) (Set.mem_univ R) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp [abs_of_pos hp] at h1 h2 h3
  linarith [abs_nonneg (deriv (u 0) 1), le_abs_self (u 0 1), mul_nonneg hp.le
    (show 0 ≤ R + deriv (u 0) 1 - 1 by linarith [neg_abs_le (deriv (u 0) 1), abs_nonneg (u 0 1)])]
