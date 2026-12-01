# KNOWNTARGETS will not be passed along to CoqMakefile
KNOWNTARGETS := CoqMakefile extra-stuff extra-stuff2 extract extract-hs
# KNOWNFILES will not get implicit targets from the final rule, and so
# depending on them won't invoke the submake
# Warning: These files get declared as PHONY, so any targets depending
# on them always get rebuilt
KNOWNFILES   := Makefile _CoqProject

.DEFAULT_GOAL := invoke-coqmakefile

CoqMakefile: Makefile _CoqProject
	$(COQBIN)rocq makefile -f _CoqProject -o CoqMakefile

invoke-coqmakefile: CoqMakefile
	$(MAKE) --no-print-directory -f CoqMakefile $(filter-out $(KNOWNTARGETS),$(MAKECMDGOALS))

.PHONY: invoke-coqmakefile $(KNOWNFILES)

####################################################################
##                      Your targets here                         ##
####################################################################

# Extracts the interpreter and the example programs to Haskell, preprocesses
# the result, and builds the Haskell project with cabal:
#   src/Interpreter/HaskellSrc/exe/RocqExtraction.hs
#   src/Interpreter/HaskellSrc/exe/ExampleProgs.hs
# The extractions are always run from the project root (the output paths in
# HaskellExtraction.v and ExampleProgExtraction.v are relative to it), and the
# raw extracted RocqExtraction.hs is always preprocessed exactly once, right
# after being generated. `extract-hs` only produces (and preprocesses) the
# Haskell files, without building them; the CI uses it to check that the
# committed extraction is up to date.
EXAMPLE_ASTS := $(wildcard src/Interpreter/ExampleASTs/rocqAST/*.v)
HSSRC        := src/Interpreter/HaskellSrc

.PHONY: extract extract-hs
extract: extract-hs
	cd $(HSSRC) && cabal build

# The example ASTs are not part of _CoqProject, and they cannot have make rules
# either: their prerequisites would be handled by the last rule of this file,
# which forwards them to CoqMakefile. Thus they are compiled by a loop, if their
# .vo file is missing or older than the .v file or src/Syntax.vo (the only file
# they import).
extract-hs: CoqMakefile
	$(MAKE) --no-print-directory -f CoqMakefile src/Syntax.vo src/Interpreter/OptimisedSubst.vo src/Interpreter/StepFunctions.vo src/Interpreter/Scheduler.vo
	for f in $(EXAMPLE_ASTS); do \
	  if [ ! -f "$${f}o" ] || [ "$${f}o" -ot "$$f" ] || [ "$${f}o" -ot src/Syntax.vo ]; then \
	    echo "ROCQ compile $$f"; $(COQBIN)rocq compile -R src CoreErlang "$$f" || exit 1; \
	  fi; \
	done
	tmp=$$(mktemp -d) && \
	  $(COQBIN)rocq compile -R src CoreErlang -o $$tmp/HaskellExtraction.vo src/Interpreter/HaskellExtraction.v && \
	  $(COQBIN)rocq compile -R src CoreErlang -o $$tmp/ExampleProgExtraction.vo src/Interpreter/ExampleProgExtraction.v; \
	  status=$$?; rm -rf $$tmp; exit $$status
	cd $(HSSRC) && ./preprocess.sh exe/RocqExtraction.hs
	grep -q '^import RocqExtraction' $(HSSRC)/exe/ExampleProgs.hs || \
	  sed -i 's/^import qualified Prelude$$/import qualified Prelude\nimport RocqExtraction/' $(HSSRC)/exe/ExampleProgs.hs

# This should be the last rule, to handle any targets not declared above
%: invoke-coqmakefile
	@true
