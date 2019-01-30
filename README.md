# Formalization of Incremental Cycle Detection algorithms

This is a work in progress formalization of the incremental cycle detection
algorithms described in the paper [*A New Approach to Incremental Cycle
Detection and Related Problems*](https://dl.acm.org/citation.cfm?id=2756553) by
Bender, M. A., Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2015).


## Building the proofs

Dependencies:
- Coq >= 8.8
- coq-tlc, coq-cfml, coq-template-coq (available in the
  [coq-released](https://github.com/coq/opam-coq-archive) opam repository)
- `opam pin add coq-cfml-bigO.dev https://gitlab.inria.fr/agueneau/coq-bigO`
- `opam pin add coq-poltac.dev https://github.com/thery/PolTac`

then run:

```
make proofs
```

The main entry point at the moment is `proofs/Simple_sparse.v`.
