#!/bin/bash

# The modules are compiled in dependency order (utils, RocqExtraction,
# interpreter): `ocamlc -i` needs the compiled interfaces of the modules
# that the given file uses.

ocamlc -i utils.ml > utils.mli
ocamlc -c utils.mli
ocamlc -c utils.ml

ocamlc -i RocqExtraction.ml > RocqExtraction.mli
ocamlc -c RocqExtraction.mli
ocamlc -c RocqExtraction.ml

ocamlc -i interpreter.ml > interpreter.mli
ocamlc -c interpreter.mli
ocamlc -c interpreter.ml

ocamlc utils.cmo RocqExtraction.cmo interpreter.cmo -o Interpreter
