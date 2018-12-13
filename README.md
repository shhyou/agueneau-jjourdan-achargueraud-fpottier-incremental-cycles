# Formalization of Incremental Cycle Detection algorithms

This is a work in progress formalization of the incremental cycle detection
algorithms described in the paper [*A New Approach to Incremental Cycle
Detection and Related Problems*](https://dl.acm.org/citation.cfm?id=2756553) by
Bender, M. A., Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2015).


## Building the proofs

Dependencies:
- Coq >= 8.7
- [TLC](https://gitlab.inria.fr/charguer/tlc/) (as released in opam)
- [CFML](https://gitlab.inria.fr/charguer/cfml) (as released in opam)

then run:

```
make proofs
```

The main entry point at the moment is `proofs/Simple_sparse_proof.v`.
