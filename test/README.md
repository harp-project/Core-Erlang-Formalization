# Validating the semantics against the AtomVM test suite

This directory contains the infrastructure that validates the formal semantics: it runs
Erlang programs both on Erlang/OTP and on the interpreter extracted from the Rocq
formalisation, and checks that the two produce the same result. The test programs are
the Erlang tests of [AtomVM](https://github.com/atomvm/AtomVM) (`tests/erlang_tests`),
included as the `atomvm` git submodule. The approach is based on our
[erlang-semantics-testing](https://github.com/harp-project/erlang-semantics-testing/)
infrastructure.

## How it works

For every test module, `execute_interp.erl` evaluates the entry point (`main/0`, or
`start/0` if there is no `main/0`) twice:

1. **Erlang:** the module is compiled and its entry point is called on Erlang/OTP.
2. **Semantics:**
   1. the module is compiled to Core Erlang (with the `own_calls` parse transform, which
      turns calls of the form `?MODULE:f(...)` into local calls, since the semantics has
      no module system);
   2. `pretty_print_fs_ghc.erl` prints the Core Erlang code as a Haskell value
      (`generated/TestProgram.hs`) of the syntax extracted from Rocq;
   3. this program is compiled with GHC together with the extracted interpreter
      (`../src/Interpreter/HaskellSrc/exe/RocqExtraction.hs`,
      `SequentialInterpreter.hs` and `RunProgram.hs`) and run for at most 60 seconds and
      1 000 000 reduction steps;
   4. the printed result is parsed back into an Erlang term.

A test passes if both results are the same value, or exceptions of the same class with
the same reason (the details, which correspond to the stacktrace in Erlang, are not
compared).

The interpreter is used **in its committed form**, so after changing the semantics,
re-extract it first with `make extract` in the root of the repository.

## Requirements

- Erlang/OTP 26 (the printer depends on the Core Erlang representation of the OTP
  release, and on its `compiler` sources for `core_parse.hrl`);
- GHC 9.6 and cabal, with the libraries of the extraction made visible to plain `ghc`
  (the generated programs are compiled with `ghc`, not with cabal):
  ```bash
  cabal install --lib hashable unordered-containers deepseq --constraint='hashable ^>=1.5' --constraint='unordered-containers ^>=0.2.20'
  ```
  (`deepseq` ships with GHC, but such a GHC environment exposes only the packages
  listed in it);
- the `atomvm` submodule:
  ```bash
  git submodule update --init atomvm
  ```

Rocq is not needed to run the tests.

## Running the tests

All commands are run from this directory (`test/`), since the paths in
`execute_interp.erl` are relative to it. First, compile the test driver:

```bash
erlc execute_interp.erl misc.erl own_calls.erl pretty_print_fs_ghc.erl
```

Then run the whole suite (except the blacklisted tests), saving its output:

```bash
erl -noshell -eval 'io:format("~p~n", [execute_interp:suite()]), halt().' > generated/suite_stdout.txt 2>&1
```

`suite/0` prints a line for every failing test, and returns the list of the failing
tests (so `[]` means that everything passed). A single test can be run from the Erlang
shell with `evaluate/1`, which returns `{Passed, {ErlangResult, SemanticsResult}}`:

```erlang
execute_interp:evaluate("../atomvm/tests/erlang_tests/test_list_eq.erl").
```

### Interpreting the results

Every run creates a new report directory `generated/reports/semantic-tester-<timestamp>/`
with one `<test>.result` file per test, containing both results and the verdict. In the
output of `suite/0`:

- `Failed: <test> with reason: {ErlangResult, SemanticsResult}`: the two results differ
  (both are either `{ok, Value}` or `{exception, Class, Reason}`, compared with `=:=`;
  e.g. a value on one side and an exception on the other);
- `Semantics failed: <test> with reason: ...`: the semantics did not produce a result,
  e.g. `{error, timeout}`, `{error, "ghc failed"}` (the generated program did not
  compile), or the printing/parsing of the result failed;
- `Erlang failed: <test> with reason: ...`: the test could not be compiled or loaded by
  Erlang/OTP.

## The blacklist

`blacklist.txt` lists the tests that are skipped, one test module name per line.
Everything after a `%` is a comment: it gives the reason (one or more short labels) why
the test is excluded, e.g.

```
test_catch % catch
test_list_to_atom % atom length, utf8
```

Tests are blacklisted if they use features the formalisation does not (yet) support, such
as alias patterns, `catch` expressions, UTF and float segments of binaries, dynamic
`apply`, stacktraces, the process dictionary, `module_info`, or limits of the Erlang
runtime (e.g. the length of atoms).

## Files

- `execute_interp.erl`: the test driver (`suite/0`, `evaluate/1`);
- `pretty_print_fs_ghc.erl`: prints Core Erlang as the Haskell representation of the
  extracted syntax;
- `own_calls.erl`: parse transform turning calls to the module itself into local calls;
- `misc.erl`: file and path helpers;
- `blacklist.txt`: the skipped tests (see above);
- `generated/`: everything produced by the runs (generated programs, GHC build files,
  reports); it can be deleted at any time.

## Continuous integration

The `Interpreter CI` workflow (`.github/workflows/interpreter.yml`) runs the whole suite
on every push and pull request, and fails if any non-blacklisted test fails. It also
checks that the committed extraction is up to date, i.e. that `make extract-hs` (the
extraction step of `make extract`) produces exactly the committed `RocqExtraction.hs`
and `ExampleProgs.hs`. The reports of each run are uploaded as an
artifact.
