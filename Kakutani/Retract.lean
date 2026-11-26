import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Rétraction de plus proche point sur un convexe compact (espace euclidien)
-/

open Set

namespace Kakutani

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_retraction {K : Set F} (hc : Convex ℝ K) (hk : IsCompact K) (hne : K.Nonempty) :
    ∃ ρ : F → F, Continuous ρ ∧ (∀ u, ρ u ∈ K) ∧ ∀ x ∈ K, ρ x = x := by
  have hex := exists_norm_eq_iInf_of_complete_convex hne hk.isComplete hc
  choose ρ hρK hρmin using hex
  have hρ : ∀ u, ∀ w ∈ K, inner ℝ (u - ρ u) (w - ρ u) ≤ 0 := fun u =>
    (norm_eq_iInf_iff_real_inner_le_zero hc (hρK u)).1 (hρmin u)
  have hlip : ∀ u u', ‖ρ u - ρ u'‖ ≤ ‖u - u'‖ := by
    intro u u'
    have h1 := hρ u (ρ u') (hρK u')
    have h2 := hρ u' (ρ u) (hρK u)
    set p := ρ u
    set q := ρ u'
    have h3 : ‖p - q‖ ^ 2 ≤ inner ℝ (u - u') (p - q) := by
      have e1 : inner ℝ (u - p) (q - p) + inner ℝ (u' - q) (p - q) ≤ 0 := by linarith
      have e2 : inner ℝ (u - p) (q - p) + inner ℝ (u' - q) (p - q)
          = - inner ℝ (u - u') (p - q) + ‖p - q‖ ^ 2 := by
        have a1 : q - p = -(p - q) := by abel
        calc inner ℝ (u - p) (q - p) + inner ℝ (u' - q) (p - q)
            = inner ℝ ((u' - q) - (u - p)) (p - q) := by
              simp only [inner_sub_left, inner_neg_right, a1]; ring
          _ = inner ℝ ((p - q) - (u - u')) (p - q) := by congr 1; abel
          _ = - inner ℝ (u - u') (p - q) + ‖p - q‖ ^ 2 := by
              rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      linarith
    have h4 : inner ℝ (u - u') (p - q) ≤ ‖u - u'‖ * ‖p - q‖ := real_inner_le_norm _ _
    by_cases h0 : ‖p - q‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  refine ⟨ρ, LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_), hρK, ?_⟩
  · intro x y; simpa [dist_eq_norm] using hlip x y
  · intro x hx
    have : Nonempty K := hne.to_subtype
    have := hρmin x
    have h0 : ⨅ w : K, ‖x - w‖ = 0 := by
      apply le_antisymm
      · exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨x, hx⟩).trans (by simp)
      · exact le_ciInf fun _ => norm_nonneg _
    rw [h0, norm_eq_zero, sub_eq_zero] at this
    exact this.symm

end Kakutani
