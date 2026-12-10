# Kakutani's fixed-point theorem in Lean 4

[![Lean Action CI](https://github.com/aizelin/kakutani/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/aizelin/kakutani/actions/workflows/lean_action_ci.yml)
![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)
![mathlib](https://img.shields.io/badge/mathlib-v4.36.0-blue)
![sorry-free](https://img.shields.io/badge/sorry-0-brightgreen)
[![License: PolyForm Noncommercial 1.0.0](https://img.shields.io/badge/license-PolyForm%20Noncommercial%201.0.0-lightgrey)](LICENSE)

**English** · [Français](README.md)

A complete, `sorry`-free formal proof of **Kakutani's fixed-point theorem** (and of Brouwer's
theorem on compact convex sets) in Lean 4 on top of mathlib, which contains neither.

## What is proved

`Kakutani.kakutani` ([`Kakutani/Final.lean`](Kakutani/Final.lean)):

```lean
theorem kakutani {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hc : Convex ℝ X) (hk : IsCompact X) (hne : X.Nonempty)
    (Φ : E → Set E) (hmap : ∀ x ∈ X, Φ x ⊆ X) (hnon : ∀ x ∈ X, (Φ x).Nonempty)
    (hconv : ∀ x ∈ X, Convex ℝ (Φ x))
    (hgraph : IsClosed {p : E × E | p.1 ∈ X ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ X, x ∈ Φ x
```

`X` is a nonempty compact convex subset of a finite-dimensional real normed space, `Φ` has
nonempty convex values in `X` and a closed graph. Compact values are not a hypothesis: they follow
from the closed graph and the compactness of `X`.

Also proved: `Kakutani.brouwer`, Brouwer's fixed-point theorem for a continuous self-map of any
nonempty compact convex subset of a finite-dimensional real normed space.

Trusted base: `#print axioms Kakutani.kakutani` reports only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no extra axiom.

## Repository layout

| Path | Content |
|------|---------|
| `Kakutani/Cellina.lean` | Cellina approximation through a partition of unity; `kakutani_of_brouwer` |
| `Kakutani/Retract.lean` | 1-Lipschitz nearest-point retraction onto a compact convex set of a Euclidean space |
| `Kakutani/Reduce.lean` | Brouwer on any compact convex set from Brouwer on standard simplices; `kakutani_of_simplex` |
| `Kakutani/Final.lean` | Final assembly: `kakutani`, `brouwer`, axiom check |
| `Kakutani/Doors.lean` | Door-counting lemma (`sperner_parity`), the combinatorial core of Sperner's lemma; not used by the final proof, kept for a self-contained Brouwer proof |
| `Ext/Gametheory/` | Third-party Brouwer theorem on the simplex (see below) |
| `PLAN.md` | Original proof plan (French) |

About 670 lines are ours (`Kakutani/`), 4,000 lines are vendored (`Ext/`).

## Installation

Requirements, as pinned in the repository:

- Lean toolchain **`leanprover/lean4:v4.36.0`** ([`lean-toolchain`](lean-toolchain)), installed
  automatically by `elan`;
- mathlib **`v4.36.0`** ([`lakefile.toml`](lakefile.toml), exact commit in
  [`lake-manifest.json`](lake-manifest.json));
- several GB of disk space for the mathlib build cache, Git, `curl`.

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager (Linux, macOS, WSL):

   ```sh
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   ```

   On Windows, follow the [official instructions](https://lean-lang.org/install/) instead.
2. Clone the repository:

   ```sh
   git clone https://github.com/aizelin/kakutani.git
   cd kakutani
   ```

## Usage

Download the prebuilt mathlib cache, then check every proof:

```sh
lake exe cache get      # prebuilt mathlib .olean files: avoids hours of compilation
lake build Kakutani
```

Expected output (end):

```text
info: Kakutani/Final.lean:44:0: 'Kakutani.kakutani' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (18274 jobs).
```

The warnings printed by the vendored `Ext/` files are linter warnings and do not affect the result.
To use the theorem in another Lean project, add this repository as a `[[require]]` in its
`lakefile.toml` and `import Kakutani`.

## Third-party code

Brouwer's theorem on the finite simplex (`Gametheory.Brouwer`, proved via Scarf's theorem) comes
from [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer), MIT licence (© 2025 Math_XMUM),
commit `7ad618b835be4eec62dd38b8bb11c8764ae2da1d`. Five files are copied unchanged into
`Ext/Gametheory/`: `Simplex`, `Scarf`, `PathComponents`, `ScarfPath`, `Brouwer`. The licence is in
[`Ext/LICENSE-math-xmum-Brouwer`](Ext/LICENSE-math-xmum-Brouwer). That code targets mathlib v4.35;
it builds unchanged with v4.36.

## Limitations

- Finite dimension only: the infinite-dimensional generalisations (Fan–Glicksberg, locally convex
  spaces) are not covered.
- Brouwer on the simplex is not our own proof (see above); `Kakutani/Doors.lean` is a first step
  towards a self-contained one.
- Not yet submitted to mathlib.

## Citation

If you use this work, please cite it with the metadata in [`CITATION.cff`](CITATION.cff)
(GitHub's "Cite this repository" button).

## Licence

[PolyForm Noncommercial 1.0.0](LICENSE): personal use, research and teaching, patent licence
included. Commercial use requires a separate licence (see [`LICENSE`](LICENSE)). The code in `Ext/`
stays under the MIT licence.
