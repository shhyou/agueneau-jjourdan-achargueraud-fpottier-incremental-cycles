lib:
	jbuilder build @install

proofs: lib
	@ $(MAKE) -C proofs all

clean:
	rm -rf _build
	@ $(MAKE) -C proofs $@

.PHONY: lib proofs clean
