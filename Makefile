proofs:
	@ $(MAKE) -C proofs all

clean:
	@ $(MAKE) -C proofs $@

.PHONY: proofs clean
