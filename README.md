# QPainleve Challenges

Each challenge module `Challenge/<Name>.lean` has a configuration
`comparator/<Name>.json` for [`lake comparator`](https://github.com/leanprover/comparator), which
is part of Lake since Lean v4.35.0.

The trusted specification consists of the challenge module and any shared definitions it imports.
It uses only Tau Ceti and Mathlib and states the challenge theorems with `sorry`. Reference solutions
can import the shared definitions and use the public API of
[QPainleve](https://github.com/q-painleve-lean/QPainleve). The Lake configuration and manifest pin
the library and its dependencies.

To submit a solution, copy the challenge module to `Solution/<Name>.lean` and prove each challenge
theorem. Keep the import of the shared definitions. With `bubblewrap` installed, run comparator
from a clean checkout (no `.lake` directory).

```sh
lake comparator --config comparator/<Name>.json
```

Comparator checks that every theorem in `theorem_names` has the same statement in the solution as
in the challenge, uses only the permitted axioms, and is accepted by the kernel.

GitHub Actions builds both libraries on pull requests. Run the **Comparator** workflow on
`main` to verify the published solution against the published challenge and configuration. The
full replay can require more memory than the standard runner. Select a larger Ubuntu runner
label when one is available.

## Challenges

For every toric presentation with primitive, nef, square-zero total boundary class, prove both
group isomorphisms in [SignedClusterModularGroup](Challenge/SignedClusterModularGroup.lean).

* The signed cluster modular group is isomorphic to the signed boundary isometry group of the
  Picard lattice.
* The unsigned cluster modular group, given by inversion-free loops, is isomorphic to the
  boundary rotation group of the same lattice.

Both proofs use the same toric presentation in the
[reference solution](Solution/SignedClusterModularGroup.lean).
