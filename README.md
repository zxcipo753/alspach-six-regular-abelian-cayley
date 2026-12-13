# Hamilton decompositions of six-regular abelian Cayley graphs

**Qian Peng and Peiwei Wu** · December 14, 2026

[Manuscript (PDF)](alspach_six_regular_abelian_cayley.pdf) · [LaTeX source](alspach_six_regular_abelian_cayley.tex) · [Lean 4 package](lean/) · [Zenodo (v1.2.0)](https://doi.org/10.5281/zenodo.25157893) · [Zenodo (latest)](https://doi.org/10.5281/zenodo.25071137)

> **4/4 Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`PASS_4K`):** Pure zero-Mathlib Lean 4.35.0 formalization package `AlspachSixReg` under [`lean/`](lean/) (`external_packages: []`): `50` `.lean` files, `40,015` lines, `3,702` public theorems, `32` explicit audit targets (including definitional `rfl` specification gates and `AlspachSixReg.Audit.verified_bundle`), `0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only, independently verified across `lake --wfail build` (`0` errors, `0` warnings), `leanchecker --from-export` (`1,203.12s`), `leanchecker-paranoid --from-export` (`1,482.86s`), and Rust `nanoda_bin` (`15,984` exported declarations / `9,455` theorems, `335.75s`, `0` errors). Unconditionally proves the six- and four-involution cases, twisted $C_4$-bundle theorem and all $112$ finite seeds, small-quartic fibre certificates, involution-count split, and noncyclic quotient reduction; proves the full classification parameterized explicitly over the five cited classical literature baselines (`ClassicalAlspachBaselines` / `BFM89Hypothesis`).

Every connected simple six-regular Cayley graph $\mathrm{Cay}(A,S)$ on a finite abelian group $A$ decomposes into three edge-disjoint Hamilton cycles, resolving the valency-six case of Alspach's 1984 conjecture (Research Problem 59) across all finite abelian groups and all inverse-closed generating sets $S\subseteq A\setminus\{0\}$ of size six.

## Proof overview

The proof handles all four possible involution counts $|S\cap A[2]|\in\{0,2,4,6\}$:

- **Six involutions**: Analytic classification into ten pairwise non-isomorphic graphs in $\mathbb{F}_2^r$ ($3\le r\le 6$) with explicit Hamilton certificates.
- **Four involutions**: Transverse mirror-extension lemma (inserting two mirrored layers at a transverse layer) applied to all connected simple quartic fibres of order at most $16$ ($1{,}300$ transverse seeds), resolving all orders and twists uniformly.
- **Two involutions**: If $\min(|\langle a,E\rangle|,|\langle b,E\rangle|)\le 16$, the small-fibre theorem applies. Otherwise $\mathrm{ord}_{A/E}(\bar a),\mathrm{ord}_{A/E}(\bar b)\ge 5$ and $N=|A/E|\ge 5$, reducing $\mathrm{Cay}(A,S)$ to a general twisted $C_4$-bundle over two Hamilton cycles (using Bermond–Favaron–Mahéo when $\bar a\neq\pm\bar b$ or two disjointly lifted copies of $C_N$ when $\bar a=\pm\bar b$). Capping one cut cycle yields $H_3$ for arbitrary monodromy, and mixed-cut two-layer insertion reduces the residual quartic normal form $F(k,l;p,q)$ to $112$ finite seeds.
- **Zero involutions**: Combining odd-order coverage (Westlund–Liu–Kreher), all connected six-regular circulants, pairwise-generating triples, the unrestricted doubled-triangle three-sheet quotient (Open Problem 1 of Westlund's dissertation), and Sylow restrictions reduces every remaining noncyclic presentation to a cyclic subgroup $K$ with $A/K\in\{C_2,C_4,C_2\times C_2\}$ and double-containment at each direction. Alternating layer-strip switching combined with differently shifted horizontal squares and a coherent recoloured-edge or opposite-cyclic-order finish switch closes every remaining branch—including the rank-$3$ family $\dim_{\mathbb{F}_2}(A/2A)=3$ obstructed against lifted doubled-$Q_3$ decompositions and ordinary edge-disjoint square switches.

## Lean 4 formalization & quadruple-kernel replay

The [`lean/`](lean/) directory contains the self-contained, zero-Mathlib Lean 4.35.0 formalization package `AlspachSixReg` (`50` `.lean` files, `40,015` lines, `external_packages: []`). Its scope separates unconditional machine-checked theorems from top-level assemblies parameterized explicitly over the cited classical literature baselines:

- **Unconditional machine-checked theorems** (zero external baselines): `prop4_six_involutions` (six involutions), `cor4_four_involutions` (four involutions), `theorem2_small_quartic_fibres` (small-quartic fibre certificate theorem), `fgraph_all` and `lemma_twisted_c4_bundle` (all $112$ finite bundle seeds and the twisted $C_4$-bundle theorem), `involution_count_split`, and `ZeroInv.residual_quotients` (noncyclic quotient reduction).
- **Parameterized full-classification theorems** (explicitly parameterized over `ClassicalAlspachBaselines` / `BFM89Hypothesis`, bundling Bermond–Favaron–Mahéo 1989, Westlund–Liu–Kreher 2009, Dean 2006, Westlund 2012, and Westlund 2014): `theorem_two_involutions`, `section4_circulants`, `theorem_zero_involutions`, and `alspach_six_regular_abelian_cayley`.
- **Specification gates (`rfl`) & unified audit bundle**: `AlspachSixReg.Audit.spec_gate_rfl_1`, `spec_gate_rfl_2`, `spec_gate_group`, `spec_gate_cayley`, `spec_gate_baselines`, `spec_gate_main_theorem`, and `AlspachSixReg.Audit.verified_bundle`.

All `3,702` public theorems and `32` explicit audit targets pass four independent kernels with `0 sorry`, `0 custom axioms`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`lake --wfail build`) — `0` errors, `0` warnings ([`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `PASS` (`1,203.12s`; [`lean/leanchecker_report.txt`](lean/leanchecker_report.txt)).
3. **`leanchecker-paranoid --from-export`** — `PASS` (`1,482.86s`; [`lean/leanchecker_paranoid_report.txt`](lean/leanchecker_paranoid_report.txt)).
4. **Rust `nanoda_bin`** — `PASS` (`335.75s`, `4` threads; `Checked 15984 declarations with no errors`; [`lean/nanoda_report.txt`](lean/nanoda_report.txt), [`lean/lean_audit_report.json`](lean/lean_audit_report.json)).

The compressed proof export archive `alspach_six_reg_export.ndjson.gz` (`23,431,659` bytes; gzip SHA-256 `c137d3bf1844af94785c2cb94ca0f8d0bd20fd3f0fc6f1f886edc2b9f9380622`; uncompressed NDJSON `152,181,670` bytes, SHA-256 `b4a428f5976e71ed48da158edbf1329f61944b7559093f77d350b2b19e88de40`) is distributed as a GitHub Release asset for `v1.2.0`.

To run the static hygiene check or replay the full quadruple-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

~~~sh
cd lean
python3 check_lean.py --static-only
OMP_NUM_THREADS=1 python3 check_lean.py --threads 4 --archive alspach_six_reg_export.ndjson.gz
~~~

## Reproducing the Python verification suite

The standalone verification suite requires only Python 3.8 or later and its standard library (exact integer arithmetic, zero floating-point operations, zero bare `assert` statements). Run from the repository root with either command:

~~~sh
OMP_NUM_THREADS=1 python3 -I -B verify_all.py
OMP_NUM_THREADS=1 python3 -O -I -B verify_all.py
~~~

Both commands produce byte-identical standard output ending in `PASS`.

| Program | What it certifies |
| --- | --- |
| [verify_all.py](verify_all.py) | Manifest check and isolated execution of both standalone verifiers |
| [verifiers/verify_baseline.py](verifiers/verify_baseline.py) | All 6,993 census representatives through order 64 (matching all 29,011,234 labelled sets via prime-index inclusion–exclusion), all 1,300 transverse small-fibre seeds plus 2/4/94-layer expansions, all 37 hexadecimal certificates parsed directly from the LaTeX source, circulant and noncyclic three-sheet replays, bounded-jump and valency-eight cut seeds, and obstruction checks |
| [verifiers/verify_full_closure.py](verifiers/verify_full_closure.py) | All 112 twisted $C_4$-bundle seeds $F(k_0,l_0;p,q)$, all 320 mixed-cut two/four-layer insertions, 28 real two-involution Cayley graphs (orders 68–512), 34 targeted zero-involution tests (orders 72–512, explicitly hitting all 8 residual sub-branches), 625 deduplicated sampled presentations across 25 distinct noncyclic groups (orders 68–256), and a deterministic exhaustive audit of all 21,640 residual presentations across 6 distinct noncyclic groups ($C_2\times C_{30}$, $C_2\times C_{34}$, $C_2\times C_{36}$, $C_2^2\times C_{18}$, $C_4\times C_{20}$, $C_2^2\times C_{20}$) |

## Authors and licensing

- Qian Peng, corresponding author · qianpeng@student.unimelb.edu.au · [ORCID](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu · [ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript is licensed under CC BY 4.0 and the verification and Lean 4 software under the MIT License. [License terms](LICENSE)
