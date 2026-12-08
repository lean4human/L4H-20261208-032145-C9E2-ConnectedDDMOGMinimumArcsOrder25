-- trureturing-ref: 16ce4fe3b8422b0542e46736327f4bcae9168545
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest25

open scoped BigOperators
open Finset D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14

/-- The sum of each label times its weight cancels across the arcs. -/
private theorem common_weight_eq_zero (D : Digraph (Fin 25)) (f : Fin 25 → ℤ)
    (hf : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 25)) (k : ℤ)
    (hk : ∀ v, ddmog25Weight D f v = k) : k = 0 := by
  classical
  have hpositive : 0 < ∑ v, f v := by
    refine sum_pos (fun v _ => ?_) univ_nonempty
    exact lt_of_lt_of_le Int.zero_lt_one (hf.mapsTo (Set.mem_univ v)).1
  have hcancel : (∑ v, f v * ddmog25Weight D f v) = 0 := by
    simp only [ddmog25Weight, mul_sub, mul_sum, sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split <;> simp [mul_comm]
  simp only [hk, ← sum_mul] at hcancel
  exact (mul_eq_zero.mp hcancel).resolve_left (ne_of_gt hpositive)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  obtain ⟨D, f, horient, hconnected, hddm, hcount⟩ :=
    DDMOGSparsest25.connectedArcCounts25_isLeast.1
  have hcast : ((25 : ℕ) : ℤ) = 25 := by norm_num
  have hlabels : Set.BijOn f Set.univ (Set.Icc (1 : ℤ) 25) := by
    simpa only [IsConsecutiveLabeling, Fintype.card_fin, hcast] using hddm.1
  have hmagic : ∃ k : ℤ, ∀ v, ddmog25Weight D f v = k :=
    ⟨0, fun v => DDMOGSparsest24.weight_eq_zero hddm v⟩
  have hneighbor (v : Fin 25) : ∃ u, D.toSimpleGraphInclusive.Adj v u :=
    hconnected.preconnected.exists_adj_of_nontrivial v
  have hminimum : IsLeast (ddmog25ArcCounts (fun G => ∀ v, ∃ u, G.Adj v u)) 38 := by
    refine ⟨⟨D, f, horient, hneighbor, hlabels, hmagic, hcount⟩, ?_⟩
    rintro m ⟨G, g, hasymm, hnoIso, hbij, ⟨k, hk⟩, rfl⟩
    have hkzero := common_weight_eq_zero G g hbij k hk
    have hlabel : IsDDMLabeling G g := by
      refine ⟨?_, 0, fun v => (hk v).trans hkzero⟩
      simpa only [IsConsecutiveLabeling, Fintype.card_fin, hcast] using hbij
    have hdegree (v : Fin 25) : 0 < G.toSimpleGraphInclusive.degree v :=
      (SimpleGraph.degree_pos_iff_exists_adj _ _).mpr (hnoIso v)
    have hbound :=
      (DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount G g hasymm hlabel hdegree).1
    change 38 ≤ edgeCount G
    simp only [Fintype.card_fin] at hbound
    omega
  refine ⟨⟨⟨D, f, horient, hconnected, hlabels, hmagic, hcount⟩, ?_⟩, hminimum⟩
  rintro m ⟨G, g, hasymm, hconn, hbij, hmagic, hcount⟩
  exact hminimum.2 ⟨G, g, hasymm, hconn.preconnected.exists_adj_of_nontrivial, hbij, hmagic, hcount⟩
