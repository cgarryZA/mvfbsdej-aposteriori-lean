# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs with jumps, in Lean

A Lean 4 + Mathlib formalisation of the paper *A posteriori error estimates for fully coupled
McKean–Vlasov FBSDEs with jumps under full-tuple law dependence* (Chunrong Feng and Christian
Garry).

The formalisation is organised in three layers, and only the third decides what counts as proved:

1. `Dissertation/PaperSpec/B/` — each claim of the paper (or each clause of one) as a closed
   proposition, written from the manuscript;
2. the rest of `Dissertation/` — the implementation: the time grid, discrete candidates and the
   estimator, reliability and efficiency, the benchmarks (`Aposteriori/`, `CoupledFBSDEJ/`,
   `OneStep/`), and the continuous-time system with its well-posedness (`Law/`, `WellPosedness/`);
3. `Dissertation/Acceptance/B/` — for each proved claim, a theorem whose type is exactly the
   proposition of layer 1.

The paper builds on the well-posedness of the continuous-time system, the subject of a companion
paper ([`mvfbsdej-well-posedness-lean`](https://github.com/cgarryZA/mvfbsdej-well-posedness-lean)).
The few of its results that the proofs here use are carried in `Dissertation/PaperSpec/A/` and
`Dissertation/Acceptance/A/`.

[`ACCEPTANCE.md`](ACCEPTANCE.md) is the generated report: per claim, whether its proposition is
proved, over which axioms, and whether the proposition and every definition it depends on are
reviewed at their current hashes. The policy is [`acceptance/README.md`](acceptance/README.md).
A claim counts as proved only by that report; a proof of a proposition does not by itself show
that the proposition says what the paper says, which is what the reviews record.

The stochastic calculus (Brownian and Poisson integrals, the Itô–Lévy isometry, Lévy drivers and
their filtrations) comes from [`LevyStochCalc`](https://github.com/cgarryZA/LevyStochCalc).

## Build

Requirements: [`elan`](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`), git, and about 10 GB of disk for Mathlib and its build cache.

```sh
git clone https://github.com/cgarryZA/mvfbsdej-aposteriori-lean
cd mvfbsdej-aposteriori-lean
lake exe cache get        # Mathlib's prebuilt cache
lake build
```

Lake fetches the dependencies at the revisions pinned in `lake-manifest.json`: Mathlib and
`LevyStochCalc`.

### Restoring a prebuilt build

Every push to `main` publishes its build (this project, `LevyStochCalc` and the other
dependencies Mathlib's cache does not supply) to the `build-cache` release of this repository,
with [MachineChecked](https://github.com/cgarryZA/MachineChecked)'s `scripts/lean_cache.py`. To
use it instead of building from source (Linux x86-64; if the repository is private, the tool needs
a token that can read it in `PROOFLENS_GH_TOKEN`):

```sh
curl -sSfLO https://raw.githubusercontent.com/cgarryZA/MachineChecked/2d577fda5c42713980c3dafe6c46560c02e3330d/scripts/lean_cache.py
lake exe cache get
python3 lean_cache.py restore . cgarryZA/mvfbsdej-aposteriori-lean --build
```

Restore takes the archive of the nearest ancestor commit built with the same toolchain,
`lake-manifest.json` and platform, checks its SHA-256 against its manifest and GitHub's record,
and `--build` runs `lake build --rehash`, which rebuilds exactly what changed since. A restored
build is trusted as built; the proofs are re-checked by `tools/comparator_check.sh`.

## Acceptance check

```sh
python3 tools/acceptance.py check                  # consistency check; regenerates nothing
python3 tools/acceptance.py check --write          # regenerate the report, status and alignment
python3 tools/acceptance.py release-gate --comparator-result <dir>/comparator_result.json
bash tools/comparator_check.sh <dir>               # independent kernel replay (comparator)
python3 tools/test_acceptance.py                   # regression tests of the checker
```

The check builds a probe against the built library, so run it after `lake build`. With the
manuscript available (see below) it also checks the source hash of every claim.

## The paper

This repository formalises revision `7bff188a` of the manuscript. Its LaTeX sources at that
revision are vendored in [`manuscript/paper/`](manuscript/paper/), with `aposteriori_master.tex` as
the master file, and the acceptance check reads them there. A claim whose propositions are not
yet stated is listed without clauses.

Compiling the manuscript, or an audit that shows it, needs TeX Live with `latexmk` and
`poppler-utils`. On Debian or Ubuntu:

```sh
sudo apt-get update
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
  latexmk texlive-latex-recommended texlive-latex-extra texlive-science \
  texlive-fonts-recommended texlive-bibtex-extra lmodern poppler-utils
cd manuscript/paper && latexmk -pdf aposteriori_master.tex
```

## Layout

| Path | What |
|---|---|
| `Dissertation/PaperSpec/B/` | the statements of the paper, one closed proposition per clause |
| `Dissertation/Acceptance/B/` | their proofs, and witnesses that their hypotheses can be met |
| `Dissertation/PaperSpec/A/`, `Dissertation/Acceptance/A/` | the results of the companion well-posedness paper that the proofs use |
| `Dissertation/Aposteriori/` | candidates, the estimator and the discrete error, the benchmarks and the numerical sections |
| `Dissertation/CoupledFBSDEJ/` | grid tuples, discrete Grönwall inequalities, reliability, efficiency and stability |
| `Dissertation/OneStep/` | one-step `L²` increments of a driver and their decompositions |
| `Dissertation/Law/`, `Dissertation/WellPosedness/` | laws and Wasserstein distances; the continuous-time system and its well-posedness |
| `acceptance/` | the claim inventory (`claims.json`), the reviews (`review/`) and the policy |
| `manuscript/paper/` | the LaTeX sources of the manuscript at the formalised revision |
| `tools/` | the acceptance checker, its Lean probe and the comparator script |
| `.github/workflows/` | CI: the build, the acceptance check and the build cache |

## License

Apache 2.0, see [`LICENSE`](LICENSE).
