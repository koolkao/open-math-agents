import OMAStatements.S_mo_513979
import Mathlib

open OMA.S_mo_513979 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_513979.main := by
  intro n E w S
  have hc T : Cover E T ↔ (missed E T).card = 0 := by
    simp only [Cover, missed, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact forall₂_congr fun _ _ => by tauto
  have hf T (h : Cover E T) : value (code E w T) = (T.sum w : ℕ) := by
    simp [value, code, (hc T).1 h]
  have hi T (h : ¬ Cover E T) : ω ≤ value (code E w T) :=
    (Ordinal.le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero fun z => h ((hc T).2 z))).trans
      le_self_add
  have hl (m : ℕ) : (m : Ordinal.{0}) < ω := natCast_lt_omega0 m
  constructor
  · intro h
    have hs : Cover E S := by
      by_contra hn
      exact ((hi S hn).trans (h Finset.univ)).not_gt (hf _ (fun e _ => .inl (Finset.mem_univ _)) ▸ hl _)
    exact ⟨hs, fun T ht => by simpa [hf, hs, ht] using h T⟩
  · rintro ⟨hs, hm⟩ T
    rw [hf S hs]
    by_cases ht : Cover E T
    · rw [hf T ht]
      exact_mod_cast hm T ht
    · exact (hl _).le.trans (hi T ht)
