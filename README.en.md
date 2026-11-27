# Kakutani in Lean 4

Kakutani's fixed-point theorem, absent from mathlib. *(Version française : [README.md](README.md).)*

## Statement

`Kakutani.kakutani` (`Kakutani/Final.lean`): `X` a nonempty compact convex subset of a
finite-dimensional real normed space; `Φ x ⊆ X` convex and nonempty for `x ∈ X`; the graph
`{(x,y) | x ∈ X ∧ y ∈ Φ x}` closed. Then some `x ∈ X` satisfies `x ∈ Φ x`. Compact values are not
a hypothesis: they follow from the closed graph and compactness of `X`.

`#print axioms Kakutani.kakutani`: only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

## Our work

- `Kakutani/Doors.lean`: door-counting lemma (combinatorial core of Sperner), `sperner_parity`.
  Not used by the final proof (Brouwer is taken from the third party below); kept as material for a
  self-contained Brouwer proof.
- `Kakutani/Cellina.lean`: Cellina approximation via a partition of unity, `kakutani_of_brouwer`.
- `Kakutani/Retract.lean`: nearest-point retraction (1-Lipschitz) onto a compact convex set in a Euclidean space.
- `Kakutani/Reduce.lean`: Brouwer on any compact convex finite-dimensional set from Brouwer on
  standard simplices; `kakutani_of_simplex`.
- `Kakutani/Final.lean`: plugging in simplex Brouwer, `kakutani`, `brouwer`.

## Third-party code

Brouwer on the finite simplex (`Gametheory.Brouwer`) comes from
[math-xmum/Brouwer](https://github.com/math-xmum/Brouwer), MIT license (© 2025 Math_XMUM), commit
`7ad618b835be4eec62dd38b8bb11c8764ae2da1d`. Five files are copied unchanged into `Ext/Gametheory/`:
`Simplex`, `Scarf`, `PathComponents`, `ScarfPath`, `Brouwer` (Brouwer via Scarf's theorem). The
license is in `Ext/LICENSE-math-xmum-Brouwer`. That code targets mathlib v4.35; it builds here with v4.36.

## Build

```
lake exe cache get
lake build Kakutani
```

## Licence

[PolyForm Noncommercial 1.0.0](LICENSE): personal use, research, teaching; patent licence included. Commercial use: separate licence on request (see `LICENSE`). The code in `Ext/` stays under the MIT licence.
