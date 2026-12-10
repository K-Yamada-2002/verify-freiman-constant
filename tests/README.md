# Regression tests

Run from the repository root with SageMath and a C++17 compiler:

```sh
sage -python -B -m unittest discover -s tests -p 'test_*.py' -v
```

The seven test files cover input generation, selected states, C++ replay and
search, 48/56-bit precision, Freiman endpoint rows, interval coverage and
Lagrange gluing. They use the root sources and certificates, and the input
examples in `doc/examples/`.
The normal `verify.py` command does not run these tests.

For just the C++ toy geometries, standard Python is sufficient:

```sh
python3 -B -m unittest discover -s tests -p test_kernel.py -v
```
