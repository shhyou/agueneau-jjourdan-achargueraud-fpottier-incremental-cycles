lib:
	dune build @install

proofs: check-src
	@ $(MAKE) -C proofs all

check-src:
	dune build src/incremental_cycles_internal.cma

clean:
	rm -rf _build
	@ $(MAKE) -C proofs $@

.PHONY: proofs clean lib check-src
