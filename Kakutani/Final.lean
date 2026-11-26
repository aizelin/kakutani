import Kakutani.Reduce
import Gametheory.Brouwer

/-!
# Kakutani, sans hypothèse

Brouwer sur le simplexe fini est repris de `math-xmum/Brouwer` (MIT, voir `Ext/`) ;
`Kakutani.Reduce` (rétraction, Cellina) et ce fichier sont originaux.
-/

open Gametheory (finiteSimplex)

universe u

namespace Kakutani

/-- Brouwer sur les simplexes standard, d'après `Gametheory.Brouwer`. -/
theorem simplexBrouwer : SimplexBrouwer := by
  intro d g hg hgX
  let n : ℕ+ := ⟨d + 1, Nat.succ_pos d⟩
  let f : finiteSimplex ℝ (Fin n) → finiteSimplex ℝ (Fin n) := fun z => ⟨g z.1, hgX z.1 z.2⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (hg.comp_continuous continuous_subtype_val (fun z => z.2)) _
  obtain ⟨x, hx⟩ := Brouwer f hf
  exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

/-- Brouwer sur un convexe compact non vide d'un espace de dimension finie. -/
theorem brouwer {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    {f : E → E} (hf : ContinuousOn f X) (hmap : Set.MapsTo f X X) : ∃ x ∈ X, f x = x :=
  brouwerOn_of_simplex simplexBrouwer hc hk hne f hf hmap

/-- **Théorème du point fixe de Kakutani.** `X` convexe compact non vide d'un espace normé réel de
dimension finie ; `Φ x ⊆ X` convexe non vide pour `x ∈ X` ; graphe fermé. Alors `Φ` a un point
fixe. (Les valeurs sont compactes d'office : fermées dans `X` compact.) -/
theorem kakutani {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    (Φ : E → Set E) (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ X ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ X, x ∈ Φ x :=
  kakutani_of_simplex simplexBrouwer hc hk hne hmap hnon hconv hgraph

#print axioms Kakutani.kakutani

end Kakutani
