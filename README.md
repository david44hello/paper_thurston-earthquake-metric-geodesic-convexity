# Lean 4 Formalization: Thurston's Earthquake Metric on Teichmüller Space Is Geodesically Convex

What is in this repository:

- [`lean/`](lean/): Lean 4.35.0 formalization of the core hyperbolic-trigonometry, collar-convexity, quadrilateral-inversion, hyperbolic-cosine arch shortening, asymmetric-metric, isometric-slice/quotient, Fenchel-duality, and footpoint-cancellation engines (`Earthquake079A/`), the standalone Mathlib-only 7-theorem challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`), public axiom check (`PrintAxioms.lean`), claim map (`CLAIM_MAP.tsv`), guide (`WHAT_TO_READ.md`), metadata (`formalization.yaml`), and verification scripts (`scripts/`).
- [`comparator/`](comparator/): Full 24-declaration comparator challenge (`Challenge.lean`), configuration (`comparator.json`), and flat-overlay Lake package manifest (`lakefile.toml`).
- [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml): Automated preflight workflow verifying the standalone comparator package.
- [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE): Apache License, Version 2.0 terms and attribution notice.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
