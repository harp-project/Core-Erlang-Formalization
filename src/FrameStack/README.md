# Core Erlang frame stack semantics

This part of the repository contains the frame stack semantics of Core Erlang (and its labeled variant), together with the equivalence definitions built on it (logical relations, CIU and contextual equivalence). The syntax and the static semantics it uses are defined in the main module (`src/`).

# Compilation

To compile this part of the project, simply use `make`.

If the above does not work, compile each of the files with `rocq` in the order they have been defined in `_CoqProject` with the `-R src CoreErlang` parameters.

