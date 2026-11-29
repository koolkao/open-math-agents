import OMAStatements.S_mo_474446
import Mathlib

/-!
MathOverflow 474446. The sentence is the conjunction of the field axioms with
`R 1`, `∀ x y, R x → R y → R (x + y)` and `¬ R 0` (Andreas Blass's comment). If `S` satisfies it,
every `n + 1` lies in `S`, so is nonzero; conversely in characteristic zero take
`S = {n + 1 : n ∈ ℕ}`.
-/

namespace OMA.P474446

open FirstOrder Language Structure Field FirstOrder.Ring OMA.S_mo_474446

abbrev L' : Language := Language.ring.sum unaryLang

/-- The relation symbol `R` in the expanded language. -/
def rr : L'.Relations 1 := Sum.inr UnaryRel.r

/-- The field axioms, as one ring-language sentence. -/
noncomputable def fieldAx : Language.ring.Sentence :=
  FieldAxiom.addAssoc.toSentence ⊓ FieldAxiom.zeroAdd.toSentence ⊓
  FieldAxiom.negAddCancel.toSentence ⊓ FieldAxiom.mulAssoc.toSentence ⊓
  FieldAxiom.mulComm.toSentence ⊓ FieldAxiom.oneMul.toSentence ⊓
  FieldAxiom.existsInv.toSentence ⊓ FieldAxiom.leftDistrib.toSentence ⊓
  FieldAxiom.existsPairNE.toSentence

noncomputable def phi : L'.Sentence :=
  LHom.sumInl.onSentence fieldAx ⊓
  rr.formula₁ (LHom.sumInl.onTerm (1 : Language.ring.Term Empty)) ⊓
  (∀' ∀' ((rr.boundedFormula₁ (&0)) ⟹ ((rr.boundedFormula₁ (&1)) ⟹
      rr.boundedFormula₁ (LHom.sumInl.onTerm
        ((&0 + &1 : Language.ring.Term (Empty ⊕ Fin 2))))))) ⊓
  ∼ (rr.formula₁ (LHom.sumInl.onTerm (0 : Language.ring.Term Empty)))

theorem model_field_iff (M : Type) [Language.ring.Structure M] :
    M ⊨ fieldAx ↔ Theory.field.Model M := by
  rw [Theory.model_iff]
  constructor
  · intro h
    simp only [fieldAx, Sentence.realize_inf] at h
    rintro _ ⟨a, rfl⟩
    cases a <;> tauto
  · intro h
    have k : ∀ a : FieldAxiom, M ⊨ a.toSentence := fun a => h _ ⟨a, rfl⟩
    simp only [fieldAx, Sentence.realize_inf]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨k _, k _⟩, k _⟩, k _⟩, k _⟩, k _⟩, k _⟩, k _⟩, k _⟩


theorem realize_phi (M : Type) [Add M] [Mul M] [Neg M] [Zero M] [One M] [CompatibleRing M]
    (S : Set M) :
    (letI : unaryLang.Structure M := setStructure S; M ⊨ phi) ↔
      (Theory.field.Model M ∧ (1 : M) ∈ S ∧ (∀ x y : M, x ∈ S → y ∈ S → x + y ∈ S) ∧
        (0 : M) ∉ S) := by
  let _ : unaryLang.Structure M := setStructure S
  rw [← model_field_iff]
  simp only [phi, Sentence.realize_inf, Sentence.realize_not, LHom.realize_onSentence]
  have hR : ∀ xs : Fin 1 → M, RelMap rr xs ↔ xs 0 ∈ S := fun _ => Iff.rfl
  simp only [Sentence.Realize, Formula.Realize, Relations.formula₁, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, hR, Matrix.cons_val_zero,
    LHom.realize_onTerm, realize_add]
  have h1 : (rr.formula ![LHom.sumInl.onTerm (1 : Language.ring.Term Empty)]).Realize
      (default : Empty → M) ↔ (1 : M) ∈ S := by
    simp only [Formula.realize_rel, hR, Matrix.cons_val_zero, LHom.realize_onTerm, realize_one]
  have h0 : (rr.formula ![LHom.sumInl.onTerm (0 : Language.ring.Term Empty)]).Realize
      (default : Empty → M) ↔ (0 : M) ∈ S := by
    simp only [Formula.realize_rel, hR, Matrix.cons_val_zero, LHom.realize_onTerm, realize_zero]
  simp only [Formula.Realize] at h1 h0
  simp only [h1, h0, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc]
  simp
  tauto

theorem main_aux : ∃ φ : (Language.ring.sum unaryLang).Sentence,
    ∀ (M : Type) [Language.ring.Structure M],
      (∃ S : Set M, letI : unaryLang.Structure M := setStructure S; M ⊨ φ) ↔
        M ⊨ Theory.fieldOfChar 0 := by
  refine ⟨phi, fun M _ => ?_⟩
  letI := addOfRingStructure M; letI := mulOfRingStructure M; letI := negOfRingStructure M
  letI := zeroOfRingStructure M; letI := oneOfRingStructure M
  letI := compatibleRingOfRingStructure M
  refine (exists_congr (fun S => realize_phi M S)).trans ?_
  constructor
  · rintro ⟨S, hF, h1, hadd, h0⟩
    let _ := fieldOfModelField M
    have hS : ∀ n : ℕ, ((n + 1 : ℕ) : M) ∈ S := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih =>
        rw [Nat.cast_succ]
        exact hadd _ _ ih h1
    have hc : CharP M 0 := by
      refine ⟨fun x => ?_⟩
      rw [zero_dvd_iff]
      refine ⟨fun hx => ?_, fun hx => by rw [hx, Nat.cast_zero]⟩
      by_contra hne
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      exact h0 (hx ▸ hS n)
    exact charP_iff_model_fieldOfChar.2 hc
  · intro h
    have hF : Theory.field.Model M := Theory.Model.mono h Set.subset_union_left
    let _ := fieldOfModelField M
    have hc : CharP M 0 := charP_iff_model_fieldOfChar.1 h
    have : CharZero M := CharP.charP_to_charZero M
    refine ⟨Set.range (fun n : ℕ => ((n + 1 : ℕ) : M)), hF, ⟨0, by simp⟩, ?_, ?_⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b + 1, by push_cast; ring⟩
    · rintro ⟨n, hn⟩
      exact Nat.cast_add_one_ne_zero n (by exact_mod_cast hn)

end OMA.P474446

theorem OMA.solution : type_of% @OMA.S_mo_474446.main := OMA.P474446.main_aux
