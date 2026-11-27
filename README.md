# Kakutani en Lean 4

Théorème du point fixe de Kakutani, absent de mathlib. *(English version: [README.en.md](README.en.md).)*

## Énoncé

`Kakutani.kakutani` (`Kakutani/Final.lean`) : `X` convexe compact non vide d'un espace normé réel de
dimension finie ; `Φ x ⊆ X` convexe non vide pour `x ∈ X` ; graphe `{(x,y) | x ∈ X ∧ y ∈ Φ x}`
fermé. Alors il existe `x ∈ X` avec `x ∈ Φ x`. Les valeurs compactes ne sont pas une hypothèse :
elles découlent du graphe fermé et de `X` compact.

`#print axioms Kakutani.kakutani` : `propext`, `Classical.choice`, `Quot.sound` seulement. Aucun `sorry`.

## Ce qui est de nous

- `Kakutani/Doors.lean` : lemme de comptage de portes (cœur combinatoire de Sperner), `sperner_parity`.
  Il n'est pas utilisé par la preuve finale (Brouwer est repris ci-dessous) ; conservé comme
  matériau pour une preuve de Brouwer autonome.
- `Kakutani/Cellina.lean` : approximation de Cellina par partition de l'unité, `kakutani_of_brouwer`.
- `Kakutani/Retract.lean` : rétraction de plus proche point (1-lipschitzienne) sur un convexe compact euclidien.
- `Kakutani/Reduce.lean` : Brouwer sur tout convexe compact de dimension finie à partir de Brouwer
  sur les simplexes standard ; `kakutani_of_simplex`.
- `Kakutani/Final.lean` : branchement sur Brouwer du simplexe, `kakutani`, `brouwer`.

## Ce qui est repris d'un tiers

Brouwer sur le simplexe fini (`Gametheory.Brouwer`) vient de
[math-xmum/Brouwer](https://github.com/math-xmum/Brouwer), licence MIT (© 2025 Math_XMUM), commit
`7ad618b835be4eec62dd38b8bb11c8764ae2da1d`. Cinq fichiers sont copiés tels quels dans `Ext/Gametheory/` :
`Simplex`, `Scarf`, `PathComponents`, `ScarfPath`, `Brouwer` (Brouwer par le théorème de Scarf).
La licence est dans `Ext/LICENSE-math-xmum-Brouwer`. Ce code cible mathlib v4.35 ; il compile ici avec v4.36.

## Construire

```
lake exe cache get
lake build Kakutani
```

## Licence

[PolyForm Noncommercial 1.0.0](LICENSE) : usage personnel, recherche, enseignement ; licence de brevets incluse. Usage commercial : licence séparée, à demander (voir `LICENSE`). Le code de `Ext/` reste sous licence MIT.
