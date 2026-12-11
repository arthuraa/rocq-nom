# Rocq Nominal

[![CI](https://github.com/arthuraa/rocq-nom/actions/workflows/nix-github-actions.yml/badge.svg)](https://github.com/arthuraa/rocq-nom/actions/workflows/nix-github-actions.yml)

`nominal`: a theory of [nominal sets][1] with computable support, including
name restriction and [binding operators][2].

  [1]: https://link.springer.com/article/10.1007/s001650200016
  [2]: http://www.sciencedirect.com/science/article/pii/S1571066116300743

## Layout

`From nominal Require Import nominal.` imports everything below.

- `axioms.v`, `name.v`: axioms used by the library and the type of names.
- `structures.v`: the hierarchy of renaming, nominal, decidable nominal and
  trivial nominal types (`supp`, `names`, ...).
- `instances/`: instances for common types, including finitely supported
  functions (`T -[fs]-> S`) and equivariant functions (`T -[eq]-> S`).
- `support/`: lemmas about supports and equivariance, and tactics that infer
  them (`solve_equivariant`, `solve_supp`, `fun[fs]`, `fun[eq]`).
- `bound.v`: values with bound names (`bound l`).
- `restr.v`: name restriction (`restrType`, `restr T`, `elimr`, `mapr`), the
  freshness quantifier `new`, and liftings of predicates and relations to
  restricted values (`allr`, `pliftr2`).
- `deriving.v`: derives nominal instances for inductive types
  (`[derive hasIndDecNominal for T]`).

## Building

Run `make` to build and `make check` to run the tests in `tests/`.  With Nix,
`nix develop` provides the dependencies and the `coq-lsp` language server, and
`nix flake check` builds and tests the library.
