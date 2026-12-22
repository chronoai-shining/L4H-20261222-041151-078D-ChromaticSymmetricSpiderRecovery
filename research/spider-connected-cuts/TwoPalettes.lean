import Mathlib
import ProfileCounts
import TreeColorings

open SimpleGraph

namespace SpiderRecovery

def leftSide {V C : Type} {G : SimpleGraph V} (f : Proper G (C ⊕ C)) : Set V :=
  {v | (f.val v).isLeft}

theorem same_palette_count {n m k : ℕ} {T : SimpleGraph (Fin n)} {U : SimpleGraph (Fin m)}
    (h : SameProfiles T U) (hk : 0 < k) (a : ℕ) :
    Nat.card {f : Proper T (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
      Nat.card {f : Proper U (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} := by
  let select (c : Fin (k + k)) : Prop := (finSumFinEquiv.symm c : Fin k ⊕ Fin k).isLeft
  let P (d : Fin (k + k) → ℕ) := (∑ i : Subtype select, d i.val) = a
  have count {b : ℕ} (G : SimpleGraph (Fin b)) :
      Nat.card {f : Proper G (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
        Nat.card {f : Proper G (Fin (k + k)) // P (profile f.val)} := by
    let renumber : Proper G (Fin k ⊕ Fin k) ≃ Proper G (Fin (k + k)) :=
      Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) finSumFinEquiv) (by
        intro f
        change (∀ v w, G.Adj v w → f v ≠ f w) ↔
          (∀ v w, G.Adj v w → finSumFinEquiv (f v) ≠ finSumFinEquiv (f w))
        simp only [ne_eq, Equiv.apply_eq_iff_eq])
    apply Nat.card_congr
    apply Equiv.subtypeEquiv renumber
    intro f
    have he : Nat.card (leftSide f) = ∑ i : Subtype select, profile (renumber f).val i.val := by
      refine (Nat.card_congr ?_).trans (palette_size (renumber f).val select)
      apply Equiv.subtypeEquivRight
      intro v
      change (f.val v).isLeft = true ↔
        (finSumFinEquiv.symm (finSumFinEquiv (f.val v))).isLeft = true
      rw [Equiv.symm_apply_apply]
    change _ = a ↔ (∑ i : Subtype select, profile (renumber f).val i.val) = a
    rw [he]
  rw [count T, count U]
  exact profile_predicate_card h (by omega) P (max n m) (le_max_left _ _) (le_max_right _ _)

noncomputable def paletteSplit {V C : Type} (G : SimpleGraph V) (s : Set V) :
    {f : Proper G (C ⊕ C) // leftSide f = s} ≃
      Proper (G.induce s) C × Proper (G.induce sᶜ) C := by
  classical
  let left (f : {f : Proper G (C ⊕ C) // leftSide f = s}) (v : s) :
      (f.val.val v.val).isLeft := by
    change v.val ∈ leftSide f.val
    rw [f.property]
    exact v.property
  let right (f : {f : Proper G (C ⊕ C) // leftSide f = s}) (v : ↥sᶜ) :
      (f.val.val v.val).isRight := by
    have hv : v.val ∉ leftSide f.val := by
      rw [f.property]
      exact v.property
    change ¬(f.val.val v.val).isLeft = true at hv
    generalize f.val.val v.val = c at *
    cases c <;> simp_all
  have leftEval (f : {f : Proper G (C ⊕ C) // leftSide f = s}) (v : s) :
      Sum.inl ((f.val.val v.val).getLeft (left f v)) = f.val.val v.val := by
    generalize left f v = h
    generalize f.val.val v.val = c at *
    cases c with
    | inl => rfl
    | inr => cases h
  have rightEval (f : {f : Proper G (C ⊕ C) // leftSide f = s}) (v : ↥sᶜ) :
      Sum.inr ((f.val.val v.val).getRight (right f v)) = f.val.val v.val := by
    generalize right f v = h
    generalize f.val.val v.val = c at *
    cases c with
    | inl => cases h
    | inr => rfl
  let split (f : {f : Proper G (C ⊕ C) // leftSide f = s}) :
      Proper (G.induce s) C × Proper (G.induce sᶜ) C :=
    (⟨fun v => (f.val.val v.val).getLeft (left f v), fun x y h eq => by
      apply f.val.property x.val y.val h
      exact (leftEval f x).symm.trans ((congrArg Sum.inl eq).trans (leftEval f y))⟩,
     ⟨fun v => (f.val.val v.val).getRight (right f v), fun x y h eq => by
      apply f.val.property x.val y.val h
      exact (rightEval f x).symm.trans ((congrArg Sum.inr eq).trans (rightEval f y))⟩)
  let joinFun (p : Proper (G.induce s) C × Proper (G.induce sᶜ) C) (v : V) : C ⊕ C :=
    if h : v ∈ s then Sum.inl (p.1.val ⟨v, h⟩) else Sum.inr (p.2.val ⟨v, h⟩)
  have properJoin (p : Proper (G.induce s) C × Proper (G.induce sᶜ) C) :
      ∀ v w, G.Adj v w → joinFun p v ≠ joinFun p w := by
    intro v w hvw
    by_cases hv : v ∈ s <;> by_cases hw : w ∈ s
    · simpa [joinFun, hv, hw] using p.1.property ⟨v, hv⟩ ⟨w, hw⟩ hvw
    · simp [joinFun, hv, hw]
    · simp [joinFun, hv, hw]
    · simpa [joinFun, hv, hw] using p.2.property ⟨v, hv⟩ ⟨w, hw⟩ hvw
  let join (p : Proper (G.induce s) C × Proper (G.induce sᶜ) C) :
      {f : Proper G (C ⊕ C) // leftSide f = s} :=
    ⟨⟨joinFun p, properJoin p⟩, by
      ext v
      by_cases hv : v ∈ s <;> simp [leftSide, joinFun, hv]⟩
  refine ⟨split, join, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change joinFun (split f) v = f.val.val v
    by_cases hv : v ∈ s
    · simp only [joinFun, dite_eq_left hv]
      exact leftEval f ⟨v, hv⟩
    · simp only [joinFun, dite_eq_right hv]
      exact rightEval f ⟨v, hv⟩
  · intro p
    apply Prod.ext <;> apply Subtype.ext <;> funext v
    · have hv : v.val ∈ s := v.property
      apply Sum.inl_injective (β := C)
      exact (leftEval (join p) v).trans (by simp [join, joinFun, hv])
    · have hv : v.val ∉ s := v.property
      apply Sum.inr_injective (α := C)
      exact (rightEval (join p) v).trans (by simp [join, joinFun, hv])

theorem count_two_palettes {V : Type} [Finite V] (G : SimpleGraph V) (k a : ℕ) :
    Nat.card {f : Proper G (Fin k ⊕ Fin k) // Nat.card (leftSide f) = a} =
      ∑ s ∈ @Finset.univ _ (Fintype.ofFinite {s : Set V // Nat.card s = a}),
        Nat.card (Proper (G.induce s.val) (Fin k)) * Nat.card (Proper (G.induce s.valᶜ) (Fin k)) := by
  classical
  let _ := Fintype.ofFinite {s : Set V // Nat.card s = a}
  rw [← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype
      (fun f : Proper G (Fin k ⊕ Fin k) => leftSide f)
      (q := fun s : Set V => Nat.card s = a) (fun _ => Iff.rfl)), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_congr (paletteSplit G s.val), Nat.card_prod]

end SpiderRecovery
