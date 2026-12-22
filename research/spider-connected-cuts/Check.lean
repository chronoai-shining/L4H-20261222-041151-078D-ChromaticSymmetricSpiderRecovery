import Target
import ConnectedCuts
import DegreeMoments
import LeafCounts
import CutEdges
import FoldedLegs

open SimpleGraph SpiderRecovery

example (n m : ℕ) (T : SimpleGraph (Fin n)) (U : SimpleGraph (Fin m))
    (hT : T.IsTree) (hU : U.IsTree)
    (h : ∀ (k : ℕ), 0 < k → ∀ d : Fin k → ℕ,
      Nat.card {f : Fin n → Fin k //
        (∀ v w, T.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin n // f v = i} = d i} =
      Nat.card {f : Fin m → Fin k //
        (∀ v w, U.Adj v w → f v ≠ f w) ∧
        ∀ i, Nat.card {v : Fin m // f v = i} = d i})
    (a : ℕ) (ha : 0 < a) (hb : a < n) :
    Nat.card {s : CutSide (Fin n) a // ConnectedSides T s.val} =
      Nat.card {s : CutSide (Fin m) a // ConnectedSides U s.val} :=
  same_connected_cut_counts h hT.isAcyclic hU.isAcyclic a ha hb

#print axioms SpiderRecovery.same_connected_cut_counts
#print axioms SpiderRecovery.same_leaf_counts
#print axioms SpiderRecovery.same_edge_side_counts
#print axioms SpiderRecovery.folded_tail_recovers_lengths
