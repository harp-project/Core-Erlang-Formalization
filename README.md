<!---
This file was generated from `meta.yml`, please do not edit manually.
Follow the instructions on https://github.com/coq-community/templates to regenerate.
--->
# Core Erlang Formalization

[![Docker CI][docker-action-shield]][docker-action-link]

[docker-action-shield]: https://github.com/harp-project/core-erlang-formalization/actions/workflows/docker-action.yml/badge.svg?branch=master
[docker-action-link]: https://github.com/harp-project/core-erlang-formalization/actions/workflows/docker-action.yml




In this repository you can find the formalisation of a subset of Core Erlang in Rocq. The main features of the formalisation include:
- The syntax of Core Erlang
- A big-step, a functional big-step and a frame stack semantics of sequential Core Erlang
- A frame stack semantics for a subset of concurrent Core Erlang
- Proofs of semantic properties
- Program correctness proofs
- Program equivalence concepts, program equivalence proofs
- An interpreter for Core Erlang based on the semantics


## Meta

- Author(s):
  - Péter Bereczky
  - Dániel Horpácsi
  - Simon Thompson
  - M.Sc. students from Eötvös Loránd University
- License: [GNU Lesser General Public License v3 or later](LICENSE.txt)
- Compatible Rocq/Coq versions: 9.2
- Additional dependencies:
  - [Rocq-stdlib](https://rocq-prover.org/p/rocq-stdlib) (the standard library of Rocq)
  - [Rocq-stdpp](https://rocq-prover.org/p/rocq-stdpp/1.13.0) 1.13.0
  - [Rocq-stdpp-bitvector](https://rocq-prover.org/p/rocq-stdpp-bitvector/1.13.0) 1.13.0
- Rocq/Coq namespace: `CoreErlang`
- Related publication(s):
  - [A Proof Assistant Based Formalisation of Core Erlang](https://doi.org/10.1007/978-3-030-57761-2_7) 
  - [Machine-Checked Natural Semantics for Core Erlang: Exceptions and Side Effects](https://doi.org/10.1145/3406085.3409008) 
  - [Validating Formal Semantics by Property-Based Cross-Testing](https://doi.org/10.1145/3462172.3462200) 
  - [A Comparison of Big-step Semantics Definition Styles](http://ac.inf.elte.hu/Vol_057_2024/117_57.pdf) 
  - [Program equivalence in an untyped, call-by-value functional language with uncurried functions](https://doi.org/10.1016/j.jlamp.2023.100857) 
  - [A Formalisation of Core Erlang, a Concurrent Actor Language](https://doi.org/10.14232/actacyb.298977) 
  - [A frame stack semantics for sequential Core Erlang](https://doi.org/10.1145/3652561.3652566) 
  - [Program Equivalence in the Erlang Actor Model](https://doi.org/10.3390/computers13110276) 
  - [Deriving an Erlang Interpreter from a Mechanised Formal Semantics of Core Erlang](https://doi.org/10.1145/3759161.3763046) 
  - [Mechanised Proofs of Atom Exhaustion in Erlang](https://doi.org/10.1145/3759161.3763045) 
  - [A Mechanised Semantics of Erlang’s References](https://doi.org/10.1145/3830434.3830944) 
  - [Proof Assistant-Based Formalisation of Core Erlang (dissertation)](https://doi.org/10.15476/ELTE.2025.413) 

## Compiling the project

Necessary requirements: Rocq v9.2.0, stdpp and stdpp-bitvector, both v1.13.0. The library is compilable by using `make`. Running the extracted interpreter (`make extract`) additionally requires GHC v9.6 and cabal, while the validation test suite in `test/` also requires Erlang/OTP v26 (neither is necessary for the Rocq developments). In the following list, we give a brief description about the contents of the files.

## Structure of the formalisation

The main module `CoreErlang` includes the common features for all semantics:

- `src/Basics.v`: fundamental types, and lemmas about them and the built-in features of Rocq;
- `src/Bitstrings.v`: primitives on bitstrings (equality, ordering, and helpers of the built-in functions on binaries);
- `src/Syntax.v`: the abstract syntax of Core Erlang;
- `src/Induction.v`: induction principles for the syntax;
- `src/Equalities.v`: decidable and boolean equalities and comparison based on the abstract syntax;
- `src/StrictEqualities.v`: strict (syntactic) boolean equality for the syntax, used by the extracted interpreter;
- `src/SideEffects.v`: side effect tracing concepts;
- `src/Scoping.v`: the static semantics (scoping relation) of Core Erlang;
- `src/Manipulation.v`: definition of substitution, and corresponding theorems;
- `src/ScopingLemmas.v`: theorems and lemmas about the connection between the static semantics and substitutions;
- `src/Maps.v`: concepts supporting the syntax of Core Erlang's maps;
- `src/Auxiliaries.v`: functions simulating built-in features of the standard library of Erlang, and corresponding lemmas;
- `src/AuxiliariesTests.v`: tests about the simulated built-in functions;
- `src/Matching.v`: concepts describing pattern matching for Core Erlang.

The submodule `FrameStack` includes a frame stack semantics for Core Erlang:

- `src/FrameStack/Frames.v`: the syntax of frames (which express continuation);
- `src/FrameStack/SubstSemanticsLabeled.v`: a labeled variant of the frame stack semantics, collecting side-effect traces;
- `src/FrameStack/SubstSemantics.v`: the definition of a substitution-based frame stack semantics;
- `src/FrameStack/SubstSemanticsAutoSolver.v`: tactics that automatically prove evaluation goals of the frame stack semantics;
- `src/FrameStack/Tests/Tests.v`: tests about the frame stack semantics;
- `src/FrameStack/Tests/ExceptionTests.v`: tests about the frame stack semantics;
- `src/FrameStack/Termination.v`: the definition of an inductive frame stack termination relation;
- `src/FrameStack/LabeledTermination.v`: the inductive termination relation with side-effect traces;
- `src/FrameStack/SubstSemanticsLabeledLemmas.v`: lemmas and theorems about the properties of the labeled semantics and termination;
- `src/FrameStack/SubstSemanticsLemmas.v`: lemmas and theorems about the properties of the semantics and termination;
- `src/FrameStack/LogRel.v`: the definition of program equivalence based on logical relations;
- `src/FrameStack/Compatibility.v`: the compatibility property (a form of congruence) of the logical relations;
- `src/FrameStack/CIU.v`: the definition of CIU equivalence, and a proof that this definition coincides with the definition based on logical relations;
- `src/FrameStack/Tests/SubstSemanticsAutoSolverTests.v`: tests about the automatic evaluation tactics;
- `src/FrameStack/CTX.v`: the definition of contextual equivalence;
- `src/FrameStack/Examples.v`: example program equivalence proofs (based on CIU equivalence);
- `src/FrameStack/Tests/EvalExamples.v`: step-by-step evaluation examples;
- `src/FrameStack/Vulnerabilities/AtomExhaustion.v`: a formalisation of the atom exhaustion vulnerability, based on the labeled semantics;
- `src/FrameStack/Vulnerabilities/AtomExhaustionExamples.v`: example programs vulnerable to atom exhaustion, and proofs of their vulnerability;
- `src/FrameStack/Optimisations/SeqDeadCode.v`: dead code elimination in `do` expressions (as in the Erlang/OTP compiler), and its correctness proof.

Natural and functional big-step semantics are included in the submodule `BigStep`. We note that in the future the syntax for the big-step semantics (listed below) will be removed, and these semantics will also use the syntax defined in the main module.

- `src/BigStep/Syntax.v`: the abstract syntax of Core Erlang for the big-step approaches;
- `src/BigStep/Induction.v`: the induction principle for this syntax;
- `src/BigStep/Equalities.v`: decidable and boolean equalities and comparison based on the abstract syntax;
- `src/BigStep/Helpers.v`: helper functions for the semantics;
- `src/BigStep/Environment.v`: evaluation environment;
- `src/BigStep/SideEffects.v`: side effect concepts;
- `src/BigStep/Auxiliaries.v`: the semantics of natively implemented functions and primitive operations;
- `src/BigStep/ModuleAuxiliaries.v`: auxiliary definitions for handling modules;
- `src/BigStep/FunctionalBigStep.v`: a functional big-step semantics for testing purposes;
- `src/BigStep/BigStep.v`: the traditional natural semantics itself;
- `src/BigStep/Coverage.v`: the previous functional big-step semantics equipped with an additional configuration cell to enable coverage measuring;
- `src/BigStep/Tactics.v`: evaluation tactic for the traditional big-step semantics.
- `src/BigStep/DeterminismHelpers.v`: helper lemmas for the proof of determinism;
- `src/BigStep/SemanticsProofs.v`: some proofs about the properties of the big-step semantics (e.g. determinism);
- `src/BigStep/SemanticsEquivalence.v`: proof of equivalence of big-step and functional big-step semantics.
- `src/BigStep/FullEquivalence.v`: a strict program equivalence concept;
- `src/BigStep/WeakEquivalence.v`: a weakened program equivalence concept;
- `src/BigStep/WeakEquivalenceExamples.v`: example program equivalences;
- `src/BigStep/EquivalenceProofs.v`: further example program equivalences.

Tests about the natural and functional big-step semantics:

- `src/BigStep/Tests/AutomatedTests.v`;
- `src/BigStep/Tests/AutomatedSideEffectTests.v`;
- `src/BigStep/Tests/AutomatedExceptionTests.v`;
- `src/BigStep/Tests/AutomatedSideEffectExceptionTests.v`.

Concurrent semantics based on the sequential semantics of `FrameStack` is defined in the submodule `Concurrent`.

- `src/Concurrent/Utilities.v`: general definitions and lemmas used by the concurrent semantics (e.g. `flat_union`, labeled reflexive-transitive closure);
- `src/Concurrent/PIDRenaming.v`: the definition of renaming for process identifiers and theorems about its properties (w.r.t. the sequential semantics);
- `src/Concurrent/ProcessSemantics.v`: the semantics for processes (process-local semantics) based on actions propagated from the inter-process semantics;
- `src/Concurrent/NodeSemantics.v`: the semantics of nodes consisting of processes (inter-process semantics);
- `src/Concurrent/NodeSemanticsLemmas.v`: theorems about the properties of the concurrent (both process-local and inter-process) semantics;
- `src/Concurrent/StrongBisim.v`: a definition of program equivalence based on strong bisimulation;
- `src/Concurrent/WeakBisim.v`: a definition of program equivalence based on weak bisimulation;
- `src/Concurrent/BarbedBisim.v`: a definition of program equivalence expressed as a barbed bisimulation (which is less restrictive than weak bisimulations);
- `src/Concurrent/BisimRenaming.v`: a proof that process identifier renaming is a barbed bisimulation;
- `src/Concurrent/BisimUpToRenaming.v`: the proof principle of bisimulation up to fresh renaming;
- `src/Concurrent/NodeCompatibility.v`: results about the compatibility of nodes, currently not used in the development;
- `src/Concurrent/BisimReductions.v`: further properties of barbed bisimulations, proof of silent evaluation being a bisimulation;
- `src/Concurrent/MapPmap.v`: a case study about the equivalence of sequential and concurrent list transformation;
- `src/Concurrent/ClosednessLemmas.v`: closedness of the components of the concurrent semantics, and its preservation by reductions;
- experimental/work-in-progress features are included in `src/Concurrent/Experimental`.

Symbolic execution for the frame stack semantics is included in the submodule `Symbolic`:

- `src/Symbolic/SymbTheorems.v`: definitions and theorems used by the symbolic execution tactics;
- `src/Symbolic/SymbTactics.v`: the symbolic execution tactic `solve_symbolically`, for proving properties of (structurally recursive) programs;
- `src/Symbolic/SymbExamples.v`: examples for the symbolic execution tactic.

## Formally based interpreter for Core Erlang

The interpreter based on the formal semantics is implemented in `src/Interpreter`, which features function-based variants for the frame stack semantics defined in `src/FrameStack` and `src/Concurrent`. The interpreter is based on Rocq's extraction mechanism.

- `src/Interpreter/Equivalences.v`: proves the equivalence of the frame stack semantics and its function-based variants (implemented in `StepFunctions.v`) for both the sequential and concurrent sublanguages, and that the step functions preserve closedness.
- `src/Interpreter/ExampleProgExtraction.v`: includes a Rocq script to extract the (parsed Erlang) programs defined in `src/Interpreter/ExampleASTs/rocqAST`.
- `src/Interpreter/HaskellExtraction.v`: includes a Rocq script to extract the (functional) semantics to Haskell. This script also optimises the semantics in several aspects with extraction commands.
- `src/Interpreter/HaskellExtractionQuickCheck.v`: includes a Rocq script to extract the (functional) semantics to Haskell without optimisations.
- `src/Interpreter/InterpreterAux.v`: defines a number of helper functions for the function-based semantics.
- `src/Interpreter/InterpreterAuxLemmas.v`: proves a number of properties of the helper functions mentioned above.
- `src/Interpreter/OCamlExtraction.v`: includes a Rocq script to extract the (functional) semantics to OCaml without optimisations.
- `src/Interpreter/OptimisedSubst.v`: a more efficient variant of list substitutions used by the extracted interpreter, and its correctness proof.
- `src/Interpreter/Scheduler.v`: defines a number of helper functions used by the scheduler implemented in Haskell.
- `src/Interpreter/StepFunctions.v`: defines the function-based variants of the frame stack semantics.
- `src/Interpreter/Tests.v`: includes a number of unit tests for the function-based semantics.

Furthermore, the folder `HaskellSrc` includes the implementation of the formally-based, extracted interpreter, as well as an execution tree drawer component (to inspect possible schedulings of a node). In `HaskellSrc/QuickCheck` we include a script that tests the optimisations made by the extraction to Haskell. In `OCamlSrc`, we included a preliminary version of the formally based interpreter extracted to OCaml.

## Acknowledgement

This project has been supported by the European Union, co-financed by the European Social fund (EFOP-3.6.2-16-2017-00013, EFOP-3.6.3.-VEKOP-16-2017-00002, Thematic Fundamental Research Collaborations Grounding Innovation in Informatics and Infocommunications), and by the Hungarian scholarship programmes ÚNKP-23-1, ÚNKP-23-2, and ÚNKP-23-3.
