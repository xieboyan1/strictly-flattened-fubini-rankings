# Run polynomials of strictly flattened Fubini rankings

A strictly flattened ranking is a word whose maximal strictly increasing runs have strictly increasing first entries. This repository gives the run distribution for prescribed rank multiplicities and studies what happens when all multiplicities of a given length are counted together. The enumeration problem was posed by Barrese, Elder, Harris and Simpson. [Original paper](https://arxiv.org/abs/2504.06466)

[Manuscript (PDF)](paper/strictly-flattened-rankings.pdf) · [LaTeX source](paper/strictly-flattened-rankings.tex) · [Lean proof guide](lean/README.txt) · [Lean verification log](lean/verification.txt)

## Main results

For each admissible content, the manuscript gives the exact interval of attainable run counts and a recurrence for their generating polynomial. The polynomial has only real, nonpositive zeros, so its coefficients are log-concave and unimodal.

For example, multiplicities `(1,2,3,4,1,1,1,1)` give the polynomial $256t^3+113t^4+3t^5$. The exponent counts the runs after the first, so exactly **113** rankings have five runs.

When only the length is fixed, put $d=n-1$ and let $b_{d,k}$ count rankings with $k+1$ runs. The manuscript proves a recurrence for the whole row. For sufficiently large $d$, all local maxima lie within $O(d/(\log d)^2)$ of the positive solution of $\xi\log(\xi+1)=d$. Whether every length row is unimodal or log-concave remains open here.

## What Lean verifies

The Lean development connects the definition of a ranking to the fixed-content recurrence for every positive multiplicity sequence. It also verifies the full length-row support, the auxiliary-variable recurrence, and the double-counting identities in the weighted set-partition model. For the fixed-content real-rootedness theorem it verifies the local upper-half-plane calculation. The full real-rootedness proof and the asymptotic peak estimates are in the manuscript.

The project uses Lean 4.19.0 and Mathlib v4.19.0. From the repository root, with elan and Git installed, run

```sh
cd lean
lake update
lake exe cache get
lake build
```

The proof guide also describes the offline replay that produced the verification log.

## Reproduce the counts

The Python scripts use the standard library. From the repository root, the first command below prints the worked example's five-run count. The second prints the complete row at length seven.

```sh
python scripts/check-rankings.py 1 2 3 4 1 1 1 1 --runs 5
python scripts/check-aggregate.py --row 7
```

Running either script without arguments reproduces its full set of checks. The finite real-root certificates and their bounds are described in Section 5 of the manuscript.

## License

The code is available under the [MIT License](LICENSE). The manuscript in PDF and LaTeX and the project documentation are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
