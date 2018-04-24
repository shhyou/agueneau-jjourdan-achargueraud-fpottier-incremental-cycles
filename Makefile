lib:
	jbuilder build @install

test:
	jbuilder build test/test.exe

proofs: lib
	@ $(MAKE) -C proofs all

clean:
	rm -rf _build
	@ $(MAKE) -C proofs $@

.PHONY: lib test proofs clean
