# Interpreter

This folder contains a formally based interpreter for Core Erlang. The frame stack
semantics of `src/FrameStack` and `src/Concurrent` is reimplemented as functions,
which are proved equivalent to the (relational) semantics, and extracted to Haskell.

## Contents

Rocq files (in compilation order):

- `OptimisedSubst.v`: `optimised_subst`, a more efficient variant of the list
  substitutions of the semantics, used by the extracted interpreter, and its
  correctness proof (for the substitution of closed values).
- `InterpreterAux.v`: wrappers around the map and set operations (replaced by
  Haskell's `HashMap` and `HashSet` during the extraction), and variants of the
  auxiliary functions of the semantics that use them.
- `InterpreterAuxLemmas.v`: the equivalence of these variants and the original
  functions.
- `StepFunctions.v`: the step functions of the sequential, process-local, and
  inter-process (node) semantics.
- `Scheduler.v`: helper functions for scheduling (actions, initial configurations,
  node steps) used by the Haskell and OCaml interpreters.
- `Equivalences.v`: the step functions are equivalent to the semantics, and they
  preserve closedness.
- `Tests.v`: unit tests for the step functions.
- `HaskellExtraction.v`, `ExampleProgExtraction.v`: extraction of the interpreter and
  of the example programs to Haskell (see "Building").
- `HaskellExtractionQuickCheck.v`: extraction without the map and set replacements,
  for testing these replacements (see `HaskellSrc/QuickCheck/README.md`).
- `OCamlExtraction.v`: extraction to OCaml (see "OCaml").

Other folders:

- `HaskellSrc`: the Haskell interpreter (a cabal project).
  - `exe/RocqExtraction.hs`, `exe/ExampleProgs.hs`: the extracted semantics and
    example programs (generated, see "Building").
  - `exe/SequentialInterpreter.hs`, `exe/RunProgram.hs`: interpreter for the
    sequential semantics.
  - `exe/Interpreter.hs`, `exe/Scheduler.hs`: interpreter for the concurrent
    semantics, with a round-robin scheduler.
  - `exe/tree-maker`: TreeMaker, which draws the possible schedulings of a node.
  - `QuickCheck`: tests of the map and set replacements of the extraction.
  - `preprocess.sh`, `preamble`, `extra_derivings`: preprocessing of the extracted
    code.
- `ExampleASTs/rocqAST`: example programs (from the
  [ErLLVM Benchmarking Suite](https://github.com/cstavr/erllvm-bench/tree/master)) in
  the syntax of the formalisation.
- `OCamlSrc`: a preliminary interpreter extracted to OCaml.

## Building

Requirements: everything needed for the Rocq development (see the README in the root
of the repository), and additionally GHC 9.6 and cabal. In the root of the repository:

- `make` compiles (and checks) the whole Rocq development, including the Rocq files
  of this folder.
- `make extract-hs` extracts the interpreter: it compiles the Rocq files and example
  programs the extraction needs, runs the extraction commands in `HaskellExtraction.v` and
  `ExampleProgExtraction.v`, which (re)generate `HaskellSrc/exe/RocqExtraction.hs`
  and `HaskellSrc/exe/ExampleProgs.hs`, preprocesses `RocqExtraction.hs` with
  `HaskellSrc/preprocess.sh`, and inserts `import RocqExtraction` into
  `ExampleProgs.hs`.
- `make extract` does the same, and builds the cabal project (`Interpreter` and
  `TreeMaker`) afterwards.

The extracted files are committed, so extraction is only needed after changing the
semantics. The CI checks that the committed `RocqExtraction.hs` and
`ExampleProgs.hs` are exactly the output of `make extract-hs`, thus both files have
to be committed after an extraction.

## Running Erlang programs

### Translating Erlang programs

Erlang programs can be translated to the Haskell representation of the extracted
syntax with the printer of the validation test suite (`test/pretty_print_fs_ghc.erl`,
see also `test/README.md`). In the `test` folder:

```bash
erlc misc.erl own_calls.erl pretty_print_fs_ghc.erl
erl -noshell -eval '{ok, _, Core} = compile:file("example.erl", [to_core, binary, no_copt, {parse_transform, own_calls}]), ok = file:write_file("TestProgram.hs", pretty_print_fs_ghc:pp_module(Core, "example")), halt().'
```

This writes `TestProgram.hs`: a module `TestProgram`, which defines the program as
`test :: NonVal`. The program calls the entry point of the Erlang module, `main/0`
(or `start/0` if there is no `main/0`), without arguments.

Restrictions of the translation and the semantics:

- The semantics has no module system. The parse transform `own_calls` turns the
  calls of the module itself (`?MODULE:f(...)`) into local calls; other modules can
  only be used through the simulated built-in functions (see `src/Auxiliaries.v`).
- Processes can only be spawned with a 2-parameter `spawn` (which does not exist in
  Erlang), taking a function and the list of its arguments: replace
  `spawn(?MODULE, f, [A1, ..., An])` with `spawn(fun (X1, ..., Xn) -> f(X1, ..., Xn) end, [A1, ..., An])`.
- Language features that are not formalised (e.g. floats) cannot be translated.
  `test/blacklist.txt` lists the tests of the test suite that use such features.

### Sequential interpreter

`RunProgram.hs` evaluates `test` of `TestProgram.hs` with the sequential semantics
(`SequentialInterpreter.hs`, at most 1000000 steps), and prints the result (or the
uncaught exception) as an Erlang term. In `src/Interpreter/HaskellSrc`, with the
directory of `TestProgram.hs` given as `<dir>`:

```bash
ghc -iexe -i<dir> -outputdir <dir>/build -o <dir>/program exe/RunProgram.hs
<dir>/program
```

To compare the result with the result of Erlang/OTP, use
`execute_interp:evaluate("example.erl")` in the `test` folder (see
`test/README.md`).

### Concurrent interpreter

`Interpreter.hs` evaluates the program of `exampleForExec` with the concurrent
semantics, scheduling the processes in a round-robin fashion (`Scheduler.hs`). It
prints the actions of the processes (except for silent steps) and, at the end, the
final state of the node. To run a translated program, change `exampleForExec` in
`exe/Interpreter.hs` to

```haskell
exampleForExec = makeInitialConfig (RExp (EExp test))
```

add `import TestProgram` to its imports, and compile it in
`src/Interpreter/HaskellSrc`:

```bash
ghc -iexe -i<dir> -outputdir <dir>/build -o <dir>/interpreter exe/Interpreter.hs
<dir>/interpreter
```

Without these changes, `cabal run Interpreter` runs one of the example programs of
`ExampleProgs.hs`.

### Example programs

`exe/ExampleProgs.hs` contains the programs of `ExampleASTs/rocqAST`, extracted by
`ExampleProgExtraction.v`. To add a program, put its Rocq representation (a
definition of type `NonVal`) into `ExampleASTs/rocqAST`, add the file to the
`Require Import` line and the definition to `examplePrograms` in
`ExampleProgExtraction.v`, and run `make extract-hs`.

## TreeMaker

TreeMaker explores the possible schedulings of a node, and draws them as a graph.

1. In `HaskellSrc/exe/tree-maker/TreeMaker.hs`, the program under test, the limit of
   silent steps and the depth limit of the graph can be configured (search for
   `-- configurable`). The output can be configured by commenting/uncommenting its
   segments in the `main` function.
2. Build and run TreeMaker in `HaskellSrc`:
   ```bash
   cabal build TreeMaker
   cabal run TreeMaker
   ```
3. TreeMaker writes `input.json` into `HaskellSrc/exe/tree-maker/graph-drawer`. Open
   `index.html` of this folder in a browser, and load `input.json` to see and
   interact with the graph. We do not guarantee an aesthetic layout. Styles can be
   configured in `js/main.js`.

## Changing the semantics

After changing the semantics, the interpreter has to be updated before extraction:

- If an auxiliary function was changed, `InterpreterAux.v` and
  `InterpreterAuxLemmas.v` may need to be changed.
- If reduction rules were changed, `StepFunctions.v` and `Equivalences.v` need to be
  changed.
- If the change involves `gmap` or `gset` operations, use the wrapped definitions of
  `InterpreterAux.v` in the interpreter. The extracted interpreter **will not work**
  otherwise.

Then run `make extract-hs` (or `make extract`), and commit the regenerated
`RocqExtraction.hs` and `ExampleProgs.hs`. Building the Haskell project gives
warnings about shadowed bindings in lambda expressions; these come from the
extraction of `nat` and `Z` (`ExtrHaskellNatInteger` and `ExtrHaskellZInteger`).

## Tests

- `Tests.v`: unit tests of the step functions (checked by `make`).
- `test/` (in the root of the repository): validation of the sequential interpreter
  against Erlang/OTP on the test suite of AtomVM (see `test/README.md`).
- `HaskellSrc/QuickCheck`: tests of the map and set replacements of the extraction
  (see `HaskellSrc/QuickCheck/README.md`).

## OCaml

`OCamlSrc` contains a preliminary version of the interpreter extracted to OCaml,
which only replaces the process pools and ethers with OCaml maps. To re-extract and
build it:

```bash
cd src/Interpreter
rocq compile -R .. CoreErlang OCamlExtraction.v
cd OCamlSrc
./preprocessOCaml.sh
./compile.sh
```
