# Pinned dependencies

| Dependency | Revision |
|---|---|
| Lean | `leanprover/lean4:v4.33.1` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |

The Formal Conjectures checkout pins Mathlib and its transitive dependencies. The proof modules use Mathlib and leave the shared build artifacts untouched. The Python check uses the standard library.

With Elan available, use an existing build of the pinned checkout or prepare a separate one:

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
git -C formal-conjectures checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
OMA_FC="$PWD/formal-conjectures" bash /path/to/greedy-bh-coefficient/verify.sh
```

Install a LaTeX distribution providing `amsmath`, `amssymb`, `amsthm`, and `hyperref` to rebuild the manuscript. Run `pdflatex manuscript.tex` twice in `snapshot/`, or run `tectonic manuscript.tex` there. Use a separate copy when checking the exact released PDF hash.
