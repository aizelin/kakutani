import Mathlib

/-!
# Théorème du point fixe de Kakutani

Étape 0 : énoncés. `brouwer` est le seul `sorry` ; il est l'objet de la voie décrite dans `PLAN.md`.
-/

open Set

namespace Kakutani

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Brouwer, pour un convexe compact non vide d'un espace de dimension finie. -/
theorem brouwer {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    {f : E → E} (hf : ContinuousOn f X) (hmap : MapsTo f X X) : ∃ x ∈ X, f x = x := by
  sorry

/-- Kakutani. Valeurs convexes non vides, graphe fermé (donc valeurs compactes car `X` compact). -/
theorem kakutani {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    (Φ : E → Set E) (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ X ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ X, x ∈ Φ x := by
  sorry

end Kakutani
