# Usage
To use igor as an executable, first run `dune build`, which will produce a file `igor.exe`.
There are two ways to run igor:
Running the exe with no arguments will give you a minimal repl, where you can type out expressions and have their values printed back at you.
Alternatively, you can run `igor.exe <filename>` and it will evaluate file as an igor program.
Some examples are given as *.igor files in the `test` directory.

Either way be warned that igor's error-handling capabilities are somewhere between terrible and non-existent.
