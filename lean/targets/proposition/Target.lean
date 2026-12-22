import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card

def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (U : SimpleGraph (Fin m)),
    T.IsTree → U.IsTree →
    (∃! v, 3 ≤ Nat.card {w // T.Adj v w}) →
    (∀ (k : ℕ), 0 < k → ∀ d : Fin k → ℕ,
      Nat.card {f : Fin n → Fin k //
        (∀ v w, T.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin n // f v = i} = d i} =
      Nat.card {f : Fin m → Fin k //
        (∀ v w, U.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin m // f v = i} = d i}) →
    Nonempty (T ≃g U)
