import Kakutani.Cellina
import Kakutani.Retract
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Brouwer sur un convexe compact quelconque, à partir de Brouwer sur les simplexes standard
-/

open Set

namespace Kakutani

/-- Hypothèse : Brouwer sur tous les simplexes standard `stdSimplex ℝ (Fin (d+1))`. -/
def SimplexBrouwer : Prop :=
  ∀ d : ℕ, BrouwerOn (E := Fin (d + 1) → ℝ) (stdSimplex ℝ (Fin (d + 1)))

theorem brouwerOn_euclid (hS : SimplexBrouwer) {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty) : BrouwerOn X := by
  intro g hg hgX
  obtain ⟨ρ, hρc, hρK, hρid⟩ := exists_retraction hc hk hne
  obtain ⟨C, hC⟩ := hk.isBounded.exists_norm_le
  set M : ℝ := max C 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ X, ∀ i, |x i| ≤ M := by
    intro x hx i
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((hC x hx).trans (le_max_left _ _))
  set a : ℝ := 1 / (2 * M * d + 1) with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a * (2 * M * d) ≤ 1 := by
    rw [ha, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  let jf : EuclideanSpace ℝ (Fin d) → (Fin (d + 1) → ℝ) := fun x i =>
    Fin.cases (1 - ∑ k, a * (x k + M)) (fun k => a * (x k + M)) i
  let pf : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin d) := fun z =>
    WithLp.toLp 2 (fun k => z k.succ / a - M)
  have jfc : Continuous jf := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [jf, Fin.cases_zero]; fun_prop
    · simp only [jf, Fin.cases_succ]; fun_prop
  have pfc : Continuous pf := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fun_prop
  have pj : ∀ x, pf (jf x) = x := by
    intro x
    ext k
    simp only [pf, jf, Fin.cases_succ]
    field_simp
    ring
  have jmem : ∀ x ∈ X, jf x ∈ stdSimplex ℝ (Fin (d + 1)) := by
    intro x hx
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) i
      · simp only [jf, Fin.cases_zero]
        have : ∑ k, a * (x k + M) ≤ a * (2 * M * d) := by
          calc ∑ k, a * (x k + M) ≤ ∑ _k : Fin d, a * (2 * M) := by
                apply Finset.sum_le_sum
                intro k _
                have := (abs_le.1 (hM x hx k)).2
                nlinarith
            _ = a * (2 * M * d) := by simp; ring
        linarith
      · simp only [jf, Fin.cases_succ]
        have := (abs_le.1 (hM x hx k)).1
        nlinarith
    · rw [Fin.sum_univ_succ]
      simp only [jf, Fin.cases_zero, Fin.cases_succ]
      ring
  let F : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun z => jf (g (ρ (pf z)))
  have hFc : ContinuousOn F (stdSimplex ℝ (Fin (d + 1))) :=
    jfc.comp_continuousOn (hg.comp (hρc.comp pfc).continuousOn (fun z _ => hρK _))
  have hFm : ∀ z ∈ stdSimplex ℝ (Fin (d + 1)), F z ∈ stdSimplex ℝ (Fin (d + 1)) :=
    fun z _ => jmem _ (hgX _ (hρK _))
  obtain ⟨z, hz, hFz⟩ := hS d F hFc hFm
  have h1 : pf z = g (ρ (pf z)) := by
    have := congrArg pf hFz
    simp only [F, pj] at this
    exact this.symm
  have h2 : pf z ∈ X := by rw [h1]; exact hgX _ (hρK _)
  refine ⟨pf z, h2, ?_⟩
  have := hρid _ h2
  rw [this] at h1
  exact h1.symm

universe u

/-- Brouwer sur un convexe compact non vide d'un espace de dimension finie,
à partir de Brouwer sur les simplexes standard. -/
theorem brouwerOn_of_simplex (hS : SimplexBrouwer) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty) : BrouwerOn X := by
  intro g hg hgX
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (by simp)).toContinuousLinearEquiv
  have hB := brouwerOn_euclid hS (X := e '' X) (hc.linear_image e.toLinearEquiv.toLinearMap)
    (hk.image e.continuous) (hne.image _)
  obtain ⟨x', hx'X, hx'⟩ := hB (fun y => e (g (e.symm y)))
    (e.continuous.comp_continuousOn
      (hg.comp e.symm.continuous.continuousOn (by
        rintro y ⟨x, hx, rfl⟩; simpa using hx)))
    (by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨g (e.symm (e x)), hgX _ (by simpa using hx), by simp⟩)
  obtain ⟨x, hx, rfl⟩ := hx'X
  refine ⟨x, hx, ?_⟩
  have := hx'
  simp only [ContinuousLinearEquiv.symm_apply_apply] at this
  exact e.injective this

/-- **Kakutani**, conditionnellement à Brouwer sur les simplexes standard. -/
theorem kakutani_of_simplex (hS : SimplexBrouwer) {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X)
    (hne : X.Nonempty) {Φ : E → Set E}
    (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x)) (hg : IsClosed (graph X Φ)) :
    ∃ x ∈ X, x ∈ Φ x :=
  kakutani_of_brouwer hc hk (brouwerOn_of_simplex hS hc hk hne) hmap hnon hconv hg

end Kakutani
