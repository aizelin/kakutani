# Théorème du point fixe de Kakutani en Lean 4

[![Lean Action CI](https://github.com/aizelin/kakutani/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/aizelin/kakutani/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![mathlib](https://img.shields.io/badge/mathlib-v4.36.0-blue)
![sorry-free](https://img.shields.io/badge/sorry-0-brightgreen)
[![Licence : PolyForm Noncommercial 1.0.0](https://img.shields.io/badge/license-PolyForm%20Noncommercial%201.0.0-lightgrey)](LICENSE)

[English](README.en.md) · **Français**

Preuve formelle complète, sans `sorry`, du **théorème du point fixe de Kakutani** (et du théorème
de Brouwer sur les convexes compacts) en Lean 4, au-dessus de mathlib, qui ne contient ni l'un ni
l'autre.

## Ce qui est prouvé

`Kakutani.kakutani` ([`Kakutani/Final.lean`](Kakutani/Final.lean)) :

```lean
theorem kakutani {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    (Φ : E → Set E) (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ X ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ X, x ∈ Φ x
```

`X` est un convexe compact non vide d'un espace normé réel de dimension finie, `Φ` est à valeurs
convexes non vides dans `X` et de graphe fermé. Les valeurs compactes ne sont pas une hypothèse :
elles découlent du graphe fermé et de `X` compact.

Prouvé aussi : `Kakutani.brouwer`, le théorème de Brouwer pour une application continue d'un
convexe compact non vide de dimension finie dans lui-même.

Base de confiance : `#print axioms Kakutani.kakutani` ne cite que les trois axiomes standard de
Lean (`propext`, `Classical.choice`, `Quot.sound`). Aucun `sorry`, aucun axiome ajouté.

## Organisation du dépôt

| Chemin | Contenu |
|--------|---------|
| `Kakutani/Cellina.lean` | Approximation de Cellina par partition de l'unité ; `kakutani_of_brouwer` |
| `Kakutani/Retract.lean` | Rétraction de plus proche point (1-lipschitzienne) sur un convexe compact euclidien |
| `Kakutani/Reduce.lean` | Brouwer sur tout convexe compact à partir de Brouwer sur les simplexes standard ; `kakutani_of_simplex` |
| `Kakutani/Final.lean` | Assemblage final : `kakutani`, `brouwer`, contrôle des axiomes |
| `Kakutani/Doors.lean` | Lemme de comptage de portes (`sperner_parity`), cœur combinatoire de Sperner ; non utilisé par la preuve finale, gardé pour une preuve de Brouwer autonome |
| `Ext/Gametheory/` | Brouwer sur le simplexe, code tiers (voir plus bas) |
| `PLAN.md` | Plan de preuve initial |

Environ 670 lignes sont de nous (`Kakutani/`), 4 000 sont reprises (`Ext/`).

## Installation

Prérequis, tels qu'épinglés dans le dépôt :

- chaîne Lean **`leanprover/lean4:v4.36.0`** ([`lean-toolchain`](lean-toolchain)), installée
  automatiquement par `elan` ;
- mathlib **`v4.36.0`** ([`lakefile.toml`](lakefile.toml), commit exact dans
  [`lake-manifest.json`](lake-manifest.json)) ;
- plusieurs Go de disque pour le cache de mathlib, Git, `curl`.

1. Installer [elan](https://github.com/leanprover/elan), le gestionnaire de versions de Lean
   (Linux, macOS, WSL) :

   ```sh
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   ```

   Sous Windows, suivre plutôt les [instructions officielles](https://lean-lang.org/install/).
2. Cloner le dépôt :

   ```sh
   git clone https://github.com/aizelin/kakutani.git
   cd kakutani
   ```

## Utilisation

Télécharger le cache précompilé de mathlib, puis vérifier toutes les preuves :

```sh
lake exe cache get      # fichiers .olean de mathlib précompilés : évite des heures de compilation
lake build Kakutani
```

Sortie attendue (fin) :

```text
info: Kakutani/Final.lean:44:0: 'Kakutani.kakutani' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18274 jobs).
```

Les avertissements affichés pour les fichiers repris de `Ext/` viennent du linter et ne changent
pas le résultat. Pour utiliser le théorème dans un autre projet Lean, ajouter ce dépôt comme
`[[require]]` dans son `lakefile.toml` et écrire `import Kakutani`.

## Code repris d'un tiers

Brouwer sur le simplexe fini (`Gametheory.Brouwer`, démontré par le théorème de Scarf) vient de
[math-xmum/Brouwer](https://github.com/math-xmum/Brouwer), licence MIT (© 2025 Math_XMUM), commit
`7ad618b835be4eec62dd38b8bb11c8764ae2da1d`. Cinq fichiers sont copiés tels quels dans
`Ext/Gametheory/` : `Simplex`, `Scarf`, `PathComponents`, `ScarfPath`, `Brouwer`. La licence est dans
[`Ext/LICENSE-math-xmum-Brouwer`](Ext/LICENSE-math-xmum-Brouwer). Ce code cible mathlib v4.35 ; il
compile sans changement avec v4.36.

## Limites

- Dimension finie seulement : les généralisations en dimension infinie (Fan–Glicksberg, espaces
  localement convexes) ne sont pas traitées.
- Brouwer sur le simplexe n'est pas notre preuve (voir ci-dessus) ; `Kakutani/Doors.lean` est un
  premier pas vers une preuve autonome.
- Pas encore proposé à mathlib.

## Citer

Pour citer ce travail, utiliser les métadonnées de [`CITATION.cff`](CITATION.cff) (bouton « Cite
this repository » de GitHub).

## Licence

[PolyForm Noncommercial 1.0.0](LICENSE) : usage personnel, recherche, enseignement ; licence de
brevets incluse. Usage commercial : licence séparée, à demander (voir [`LICENSE`](LICENSE)). Le code
de `Ext/` reste sous licence MIT.
