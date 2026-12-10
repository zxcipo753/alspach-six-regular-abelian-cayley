# Hamilton decompositions of six-regular abelian Cayley graphs

**Qian Peng and Peiwei Wu** · December 11, 2026

[Manuscript (PDF)](alspach_six_regular_abelian_cayley.pdf) · [LaTeX source](alspach_six_regular_abelian_cayley.tex) · [Zenodo (v1.0.0)](https://doi.org/10.5281/zenodo.25071138) · [Zenodo (latest)](https://doi.org/10.5281/zenodo.25071137)

Every connected simple six-regular Cayley graph $\mathrm{Cay}(A,S)$ on a finite abelian group $A$ decomposes into three edge-disjoint Hamilton cycles, resolving the valency-six case of Alspach's 1984 conjecture (Research Problem 59) across all finite abelian groups and all inverse-closed generating sets $S\subseteq A\setminus\{0\}$ of size six.

## Proof overview

The proof handles all four possible involution counts $|S\cap A[2]|\in\{0,2,4,6\}$:

- **Six involutions**: Analytic classification into ten pairwise non-isomorphic graphs in $\mathbb{F}_2^r$ ($3\le r\le 6$) with explicit Hamilton certificates.
- **Four involutions**: Transverse mirror-extension lemma (inserting two mirrored layers at a transverse layer) applied to all connected simple quartic fibres of order at most $16$ ($1{,}300$ transverse seeds), resolving all orders and twists uniformly.
- **Two involutions**: If $\min(|\langle a,E\rangle|,|\langle b,E\rangle|)\le 16$, the small-fibre theorem applies. Otherwise $\mathrm{ord}_{A/E}(\bar a),\mathrm{ord}_{A/E}(\bar b)\ge 5$ and $N=|A/E|\ge 5$, reducing $\mathrm{Cay}(A,S)$ to a general twisted $C_4$-bundle over two Hamilton cycles (using Bermond–Favaron–Mahéo when $\bar a\neq\pm\bar b$ or two disjointly lifted copies of $C_N$ when $\bar a=\pm\bar b$). Capping one cut cycle yields $H_3$ for arbitrary monodromy, and mixed-cut two-layer insertion reduces the residual quartic normal form $F(k,l;p,q)$ to $112$ finite seeds.
- **Zero involutions**: Combining odd-order coverage (Westlund–Liu–Kreher), all connected six-regular circulants, pairwise-generating triples, the unrestricted doubled-triangle three-sheet quotient (Open Problem 1 of Westlund's dissertation), and Sylow restrictions reduces every remaining noncyclic presentation to a cyclic subgroup $K$ with $A/K\in\{C_2,C_4,C_2\times C_2\}$ and double-containment at each direction. Alternating layer-strip switching combined with differently shifted horizontal squares and a coherent recoloured-edge or opposite-cyclic-order finish switch closes every remaining branch—including the rank-$3$ family $\dim_{\mathbb{F}_2}(A/2A)=3$ obstructed against lifted doubled-$Q_3$ decompositions and ordinary edge-disjoint square switches.

## Reproducing the computations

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

The manuscript is licensed under CC BY 4.0 and the verification software under the MIT License. [License terms](LICENSE)
