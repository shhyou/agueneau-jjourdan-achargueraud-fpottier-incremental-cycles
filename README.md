# Formalization of Incremental Cycle Detection algorithms

This is a formalization of the incremental cycle detection algorithms described
in the paper [*A New Approach to Incremental Cycle Detection and Related
Problems*](https://dl.acm.org/citation.cfm?id=2756553) by Bender, M. A.,
Fineman, J. T., Gilbert, S., & Tarjan, R. E. (2015).


## Building the proofs

### Installing the dependencies

You need to have [opam](https://opam.ocaml.org) >= 2.0 installed.

- If you already have an opam switch with Coq >= 8.8 and the
  [coq-released](https://github.com/coq/opam-coq-archive) opam repository:

  ```
  opam install -y --deps-only .
  ```

- Otherwise, create a fresh *local* opam switch with everything needed:

  ```
  opam switch create -y --deps-only --repositories=default,coq-released=https://coq.inria.fr/opam/released .
  eval $(opam env)
  ```

### Building

```
make proofs
```

Then, the toplevel theorems and specifications are in `proofs/IncrementalCycleDetection.v`.
