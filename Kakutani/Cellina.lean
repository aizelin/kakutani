import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Kakutani à partir de Brouwer (approximation de Cellina)
-/

open Set Metric Finset

namespace Kakutani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Graphe de `Φ` au-dessus de `X`. -/
def graph (X : Set E) (Φ : E → Set E) : Set (E × E) := {p | p.1 ∈ X ∧ p.2 ∈ Φ p.1}

theorem graph_compact {X : Set E} (hk : IsCompact X) {Φ : E → Set E}
    (hmap : ∀ x ∈ X, Φ x ⊆ X) (hg : IsClosed (graph X Φ)) : IsCompact (graph X Φ) :=
  (hk.prod hk).of_isClosed_subset hg (fun p hp => ⟨hp.1, hmap _ hp.1 hp.2⟩)

/-- Semi-continuité supérieure : conséquence du graphe fermé et de la compacité. -/
theorem uhc {X : Set E} (hk : IsCompact X) {Φ : E → Set E}
    (hmap : ∀ x ∈ X, Φ x ⊆ X) (hg : IsClosed (graph X Φ)) {x0 : E} (hx0 : x0 ∈ X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ X, dist x x0 < δ → ∀ y ∈ Φ x, ∃ y0 ∈ Φ x0, dist y y0 < ε := by
  have hGc := graph_compact hk hmap hg
  set U : Set E := thickening ε (Φ x0) with hU
  have hH : IsCompact (graph X Φ ∩ {p | p.2 ∉ U}) :=
    hGc.inter_right ((isOpen_thickening.isClosed_compl).preimage continuous_snd)
  have hK : IsCompact (Prod.fst '' (graph X Φ ∩ {p | p.2 ∉ U})) :=
    hH.image continuous_fst
  have hx0K : x0 ∉ Prod.fst '' (graph X Φ ∩ {p | p.2 ∉ U}) := by
    rintro ⟨p, ⟨⟨_, hp2⟩, hpU⟩, hp⟩
    apply hpU
    have : p.2 ∈ Φ x0 := by rw [← hp]; exact hp2
    exact self_subset_thickening hε _ this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x0 hx0K
  refine ⟨δ, hδ, fun x hx hxd y hy => ?_⟩
  have hxK : x ∉ Prod.fst '' (graph X Φ ∩ {p | p.2 ∉ U}) := hball (mem_ball.2 hxd)
  by_contra hcon
  apply hxK
  refine ⟨(x, y), ⟨⟨hx, hy⟩, fun hyU => hcon ?_⟩, rfl⟩
  obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 hyU
  exact ⟨z, hz, hd⟩

/-- Approximation de Cellina : une fonction continue dont le graphe est ε-proche de celui de `Φ`. -/
theorem approx_selection {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) {Φ : E → Set E}
    (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x)) (hg : IsClosed (graph X Φ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E → E, Continuous f ∧ (∀ x ∈ X, f x ∈ X) ∧
      ∀ x ∈ X, ∃ x' ∈ X, ∃ y' ∈ Φ x', dist x x' ≤ ε ∧ dist (f x) y' ≤ ε := by
  have h : ∀ x0 ∈ X, ∃ δ > 0, δ ≤ ε ∧ ∀ x ∈ X, dist x x0 < δ →
      ∀ y ∈ Φ x, ∃ y0 ∈ Φ x0, dist y y0 < ε := by
    intro x0 hx0
    obtain ⟨δ, hδ, h⟩ := uhc hk hmap hg hx0 hε
    exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _,
      fun x hx hxd => h x hx (lt_of_lt_of_le hxd (min_le_left _ _))⟩
  choose! δ hδpos hδle hδ using h
  obtain ⟨t, htX, hcover⟩ := hk.elim_nhds_subcover (fun x => ball x (δ x / 2))
    (fun x hx => ball_mem_nhds x (half_pos (hδpos x hx)))
  have hU : ∀ i : t, IsOpen (ball (i : E) (δ i / 2)) := fun i => isOpen_ball
  obtain ⟨w, hsub, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hk
    (fun i : t => ball (i : E) (δ i / 2)) hU (locallyFinite_of_finite _)
    (by intro x hx; have := hcover hx; simp only [mem_iUnion] at this ⊢
        obtain ⟨i, hi, hxi⟩ := this; exact ⟨⟨i, hi⟩, hxi⟩)
  have hy : ∀ i : t, ∃ y, y ∈ Φ (i : E) := fun i => hnon _ (htX _ i.2)
  choose yy hyy using hy
  have hsum1 : ∀ x ∈ X, ∑ i : t, w i x = 1 := by
    intro x hx
    rw [← finsum_eq_sum_of_fintype]
    exact w.sum_eq_one hx
  refine ⟨fun x => ∑ i : t, w i x • yy i, ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ (fun i _ => (w i).continuous.smul continuous_const)
  · intro x hx
    exact hc.sum_mem (fun i _ => w.nonneg i x) (hsum1 x hx)
      (fun i _ => hmap _ (htX _ i.2) (hyy i))
  · intro x hx
    set J : Finset t := univ.filter (fun i => w i x ≠ 0) with hJ
    have hJsum : ∑ i ∈ J, w i x = 1 := by
      rw [hJ, Finset.sum_filter_ne_zero]; exact hsum1 x hx
    have hJne : J.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hJsum; simp at hJsum
    have hJx : ∀ i ∈ J, dist x (i : E) < δ i / 2 := by
      intro i hi
      have hne : w i x ≠ 0 := (Finset.mem_filter.1 hi).2
      have : x ∈ tsupport (w i) := subset_tsupport _ (Function.mem_support.2 hne)
      exact mem_ball.1 (hsub i this)
    obtain ⟨i0, hi0J, hi0max⟩ := Finset.exists_max_image J (fun i : t => δ i) hJne
    have hx' : (i0 : E) ∈ X := htX _ i0.2
    have hz : ∀ i ∈ J, ∃ z ∈ Φ (i0 : E), dist (yy i) z < ε := by
      intro i hi
      refine hδ (i0 : E) hx' (i : E) (htX _ i.2) ?_ (yy i) (hyy i)
      have h1 := hJx i hi
      have h2 := hJx i0 hi0J
      have h3 := hi0max i hi
      calc dist (i : E) (i0 : E) ≤ dist (i : E) x + dist x (i0 : E) := dist_triangle _ _ _
        _ < δ i / 2 + δ i0 / 2 := by rw [dist_comm]; linarith
        _ ≤ δ i0 := by linarith
    choose! z hzmem hzd using hz
    have hy'mem : ∑ i ∈ J, w i x • z i ∈ Φ (i0 : E) :=
      (hconv _ hx').sum_mem (fun i _ => w.nonneg i x) hJsum hzmem
    refine ⟨(i0 : E), hx', _, hy'mem, ?_, ?_⟩
    · have := hJx i0 hi0J
      have := hδle _ hx'
      linarith
    · have hfx : ∑ i : t, w i x • yy i = ∑ i ∈ J, w i x • yy i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hiJ
        have : w i x = 0 := by
          by_contra hne; exact hiJ (Finset.mem_filter.2 ⟨mem_univ _, hne⟩)
        simp [this]
      show dist (∑ i : t, w i x • yy i) _ ≤ ε
      rw [hfx, dist_eq_norm, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ J, (w i x • yy i - w i x • z i)‖
          ≤ ∑ i ∈ J, ‖w i x • yy i - w i x • z i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ J, w i x * ε := by
            apply Finset.sum_le_sum
            intro i hi
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (w.nonneg i x),
              ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hzd i hi).le (w.nonneg i x)
        _ = ε := by rw [← Finset.sum_mul, hJsum, one_mul]

/-- Brouwer pour un ensemble `X` donné (hypothèse du théorème conditionnel). -/
def BrouwerOn (X : Set E) : Prop :=
  ∀ f : E → E, ContinuousOn f X → (∀ x ∈ X, f x ∈ X) → ∃ x ∈ X, f x = x

/-- Kakutani, conditionnellement à Brouwer sur `X`. -/
theorem kakutani_of_brouwer {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X)
    (hB : BrouwerOn X) {Φ : E → Set E}
    (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x)) (hg : IsClosed (graph X Φ)) :
    ∃ x ∈ X, x ∈ Φ x := by
  have hGc := graph_compact hk hmap hg
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr : ∀ k, 0 < r k := fun k => by positivity
  let P : ℕ → Set (E × (E × E)) := fun k =>
    (X ×ˢ graph X Φ) ∩ {q | dist q.1 q.2.1 ≤ r k} ∩ {q | dist q.1 q.2.2 ≤ r k}
  have hPc : ∀ k, IsCompact (P k) := fun k =>
    (((hk.prod hGc).inter_right (isClosed_le (by fun_prop) continuous_const)).inter_right
      (isClosed_le (by fun_prop) continuous_const))
  let S : ℕ → Set E := fun k => Prod.fst '' P k
  have hSc : ∀ k, IsCompact (S k) := fun k => (hPc k).image continuous_fst
  have hSne : ∀ k, (S k).Nonempty := by
    intro k
    obtain ⟨f, hfc, hfX, hfa⟩ := approx_selection hc hk hmap hnon hconv hg (hr k)
    obtain ⟨x, hxX, hfx⟩ := hB f hfc.continuousOn hfX
    obtain ⟨x', hx'X, y', hy', h1, h2⟩ := hfa x hxX
    rw [hfx] at h2
    exact ⟨x, (x, (x', y')), ⟨⟨⟨hxX, hx'X, hy'⟩, h1⟩, h2⟩, rfl⟩
  have hSanti : ∀ k, S (k + 1) ⊆ S k := by
    rintro k _ ⟨q, ⟨⟨hq, h1⟩, h2⟩, rfl⟩
    have hle : r (k + 1) ≤ r k := by
      simp only [r]
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith
    exact ⟨q, ⟨⟨hq, h1.trans hle⟩, h2.trans hle⟩, rfl⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hSanti
    hSne (hSc 0) (fun k => (hSc k).isClosed)
  have hmem : ((x, x) : E × E) ∈ graph X Φ := by
    rw [← hg.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hε
    obtain ⟨q, ⟨⟨⟨_, hqG⟩, h1⟩, h2⟩, hqx⟩ := mem_iInter.1 hx k
    refine ⟨q.2, hqG, ?_⟩
    have h1' : dist x q.2.1 ≤ r k := hqx ▸ h1
    have h2' : dist x q.2.2 ≤ r k := hqx ▸ h2
    rw [Prod.dist_eq]
    exact lt_of_le_of_lt (max_le h1' h2') hk'
  exact ⟨x, hmem.1, hmem.2⟩

end Kakutani
