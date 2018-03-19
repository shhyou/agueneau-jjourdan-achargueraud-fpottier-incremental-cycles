lib:
	jbuilder build @install

test:
	jbuilder build test/test.exe

clean:
	rm -rf _build

.PHONY: lib test clean
