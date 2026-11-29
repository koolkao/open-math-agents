import OMAStatements.S_mo_361098
import Mathlib

/-!
MathOverflow 361098. Only the unit law `η₁ ≫ σ = η₂` of the monad morphism and naturality are used.
-/

namespace OMA.P361098

open CategoryTheory

theorem key {C : Type*} [Category C] (T₁ T₂ : Monad C) (σ : T₁ ⟶ T₂) {X Y : C}
    (f : X ⟶ T₁.obj Y) (h : OMA.S_mo_361098.Thunkable T₁ f) :
    OMA.S_mo_361098.Thunkable T₂ (f ≫ σ.app Y) := by
  unfold OMA.S_mo_361098.Thunkable at *
  have h' : f ≫ T₁.map (T₁.η.app Y) = f ≫ T₁.η.app (T₁.obj Y) := by
    rw [h]; exact (T₁.η.naturality f).symm
  have e1 : T₂.η.app Y = T₁.η.app Y ≫ σ.app Y := (σ.app_η Y).symm
  have nσ : σ.app Y ≫ T₂.map (T₁.η.app Y) = T₁.map (T₁.η.app Y) ≫ σ.app (T₁.obj Y) :=
    (σ.naturality (T₁.η.app Y)).symm
  have u : T₁.η.app (T₁.obj Y) ≫ σ.app (T₁.obj Y) = T₂.η.app (T₁.obj Y) := σ.app_η _
  calc (f ≫ σ.app Y) ≫ T₂.map (T₂.η.app Y)
      = f ≫ (σ.app Y ≫ T₂.map (T₁.η.app Y)) ≫ T₂.map (σ.app Y) := by
        rw [e1, Functor.map_comp]; simp only [Category.assoc]
    _ = (f ≫ T₁.map (T₁.η.app Y)) ≫ σ.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by
        rw [nσ]; simp only [Category.assoc]
    _ = f ≫ (T₁.η.app (T₁.obj Y) ≫ σ.app (T₁.obj Y)) ≫ T₂.map (σ.app Y) := by
        rw [h']; simp only [Category.assoc]
    _ = f ≫ T₂.η.app (T₁.obj Y) ≫ T₂.map (σ.app Y) := by rw [u]
    _ = f ≫ σ.app Y ≫ T₂.η.app (T₂.obj Y) := by
        have := T₂.η.naturality (σ.app Y); simp only [Functor.id_map] at this; rw [← this]
    _ = T₂.η.app X ≫ T₂.map (f ≫ σ.app Y) := by
        have := T₂.η.naturality (f ≫ σ.app Y); simp only [Functor.id_map] at this
        rw [← this]; simp only [Category.assoc]

end OMA.P361098

theorem OMA.solution : type_of% @OMA.S_mo_361098.main := by
  intro ⟨C, _, T₁, T₂, σ, X, Y, f, h1, h2⟩
  exact h2 (OMA.P361098.key T₁ T₂ σ f h1)
