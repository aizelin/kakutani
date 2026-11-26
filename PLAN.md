# Plan : théorème du point fixe de Kakutani en Lean 4

## Constat (mathlib v4.36.0, 2026-11-26)
- Ni Brouwer, ni Sperner, ni KKM, ni Kakutani dans mathlib (recherche par nom sur tout `Mathlib/`).
- « Kakutani » dans mathlib = Riesz–Markov–Kakutani (mesures), sans rapport.
- Il faut donc démontrer Brouwer. C'est l'essentiel du travail (~80 %).

## Énoncé visé (Statement.lean)
`X` convexe compact non vide d'un ℝ-espace normé de dimension finie ; `Φ x ⊆ X` convexe non vide
pour `x ∈ X` ; graphe `{(x,y) | x ∈ X ∧ y ∈ Φ x}` fermé. Alors `∃ x ∈ X, x ∈ Φ x`.
Valeurs compactes non demandées : elles découlent du graphe fermé et de `X` compact.

## Voie
1. Kakutani depuis Brouwer (Cellina, ~300 lignes, mathlib suffit) :
   - graphe fermé + `X` compact ⇒ semi-continuité supérieure ;
   - pour ε > 0, partition de l'unité (mathlib) subordonnée à des boules `B(x_i, δ_i)` ; on choisit
     `y_i ∈ Φ(x_i)`, `f_ε = Σ φ_i y_i` : continue, `X → X` (convexité), graphe ε-proche de celui de Φ ;
   - Brouwer donne `x_ε = f_ε(x_ε)` ; ε = 1/k, extraction (compacité), graphe fermé ⇒ point fixe.
2. Brouwer sur `X` compact convexe : rétraction `E → X` (Dugundji ou projection si on se limite à
   un espace euclidien : la projection sur un convexe fermé existe dans mathlib) ramène à la boule
   ou au simplexe ; homéomorphisme d'un convexe compact d'intérieur non vide avec la boule (jauge de
   Minkowski) ; cas d'intérieur vide : on passe dans l'enveloppe affine.
   Plus simple : démontrer Brouwer pour le simplexe standard Δⁿ, puis tout compact convexe de
   dimension finie est un rétracte de Δⁿ-image (X ⊂ enveloppe de n+1 points affinement
   indépendants, simplexe contenant X, rétraction par projection euclidienne ; f∘r revient à X).
3. Brouwer sur le simplexe Δⁿ par Sperner :
   - lemme de comptage abstrait (portes, parité) : combinatoire pure, ~150 lignes ;
   - subdivision de Kuhn/Freudenthal du simplexe en grille (sommets `x ∈ ℕ^{n+1}`, `Σ x = N`) :
     voisinage des facettes (chaque (n−1)-face est dans 2 cellules, ou 1 au bord) : c'est la partie
     difficile et incertaine ;
   - Sperner par récurrence sur n ; KKM/Brouwer par étiquetage `ℓ(x)` = un indice i avec
     `f(x)_i ≤ x_i` (et la compacité pour passer à la limite N → ∞).

## Voie de repli (si Kuhn s'enlise après ~1 semaine)
Preuve analytique de Rogers/Lax (pas de rétraction lisse de la boule sur la sphère : volume
polynomial en t, changement de variables de mathlib) + approximation lisse par Stone-Weierstrass.
Moins combinatoire, mais la surjectivité de `x ↦ x + t v(x)` demande un argument de contraction.

## Jalons
- J0 énoncés (fait) ; J1 comptage abstrait des portes ; J2 Sperner sur la grille (petit n puis général) ;
  J3 Brouwer sur Δⁿ ; J4 Brouwer sur X ; J5 Cellina ; J6 Kakutani ; J7 `#print axioms`, doc.
- Estimation : 2–4 semaines ; Brouwer 70–80 % du temps.
