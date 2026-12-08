# Lean 4 Formalization: Geodesic Convexity of Thurston's Earthquake Metric

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_thurston-earthquake-metric-geodesic-convexity).

This folder contains the Lean 4 formalization of the core hyperbolic-trigonometry, collar-convexity, quadrilateral-inversion, hyperbolic-cosine arch shortening, asymmetric-metric, isometric-slice/quotient, Fenchel-duality, and footpoint-cancellation engines powering all 19 numbered results (plus 5 structure non-vacuity witnesses) of *Thurston's earthquake metric on Teichmüller space is geodesically convex* (`v1.02`). Every theorem in `Earthquake079A/` and `RegistrySolution.lean` is proved from Lean's three standard foundational principles (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero `native_decide`, and zero proof holes (`RegistryChallenge.lean` and `../comparator/Challenge.lean` are statement-side comparator challenges with deliberate open placeholders). Classical Teichmüller-theory and hyperbolic-surface bridges outside Mathlib are documented transparently in [`AUDIT_NOTES.md`](AUDIT_NOTES.md) and [`formalization.yaml`](formalization.yaml).

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a guided map of the definitions, proof modules, comparator interfaces, and scope notes.

## How to verify

Install Lean 4 via `elan` (the pinned toolchain is in [`lean-toolchain`](lean-toolchain)), then run from inside `lean/`:

```bash
bash scripts/check.sh
```

Expected final lines:

```text
Audited 24 distinct declarations across 24 mapped rows (1 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To inspect the seven flagship pure-Mathlib theorems and their foundational dependencies directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
