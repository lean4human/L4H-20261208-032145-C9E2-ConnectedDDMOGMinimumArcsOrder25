import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped BigOperators

open Classical in
/-- Definition 1.1 uses the incoming label sum minus the outgoing label sum. -/
noncomputable def ddmog25Weight (D : Digraph (Fin 25)) (f : Fin 25 → ℤ) (v : Fin 25) : ℤ :=
  (∑ u, if D.Adj u v then f u else 0) - (∑ u, if D.Adj v u then f u else 0)

open Classical in
/-- Each ordered pair in the adjacency relation contributes one arc. -/
noncomputable def ddmog25ArcCount (D : Digraph (Fin 25)) : ℕ :=
  Fintype.card {e : Fin 25 × Fin 25 // D.Adj e.1 e.2}

/-- Arc counts with the given condition on the underlying undirected graph.
Asymmetry excludes loops and opposite pairs of arcs. -/
def ddmog25ArcCounts (condition : SimpleGraph (Fin 25) → Prop) : Set ℕ :=
  {m | ∃ (D : Digraph (Fin 25)) (f : Fin 25 → ℤ),
    Std.Asymm D.Adj ∧ condition D.toSimpleGraphInclusive ∧
    Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 25) ∧
    (∃ k : ℤ, ∀ v, ddmog25Weight D f v = k) ∧ ddmog25ArcCount D = m}

/-- Question 1.15 at order 25. The connected minimum equals the value of
the minimum without isolated vertices in Theorem 1.14 and Table 2. -/
def wishpool_target_prop : Prop :=
  IsLeast (ddmog25ArcCounts SimpleGraph.Connected) 38 ∧
  IsLeast (ddmog25ArcCounts (fun G => ∀ v, ∃ u, G.Adj v u)) 38
