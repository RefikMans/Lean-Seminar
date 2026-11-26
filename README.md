# Lean for Quantum Information: Seminar

Seminar materials: example files (`01_gsl.lean`, `02_sqrt2.lean`), the `sqrt2/` exercises, and the session outline in `sessions.md`.

## Setup

The project depends on [Physlib](https://github.com/leanprover-community/physlib), pinned to commit `9b583cb6ef6e9cc537c4d4b786b508de1abbcf42` (Lean `v4.35.0`). Physlib is not part of this repository. Clone it into `physlib/`:

```bash
git clone <this repo> Lean_seminar
cd Lean_seminar
git clone https://github.com/leanprover-community/physlib.git
git -C physlib checkout 9b583cb6ef6e9cc537c4d4b786b508de1abbcf42
cd physlib && lake exe get_cache && cd ..   # downloads prebuilt Mathlib/Physlib (several GB)
lake build
```

`lakefile.toml` sets `packagesDir = "physlib/.lake/packages"`, so this project reuses physlib's copy of Mathlib and does not download a second one.
