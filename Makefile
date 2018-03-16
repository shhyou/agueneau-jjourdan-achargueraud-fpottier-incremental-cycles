lib:
	jbuilder build @install

clean:
	rm -rf _build

.PHONY: lib test clean
