# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Earthquake079A.archShorteningData_nonempty` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.bersPantsChartData_nonempty` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.cor_3_6_interior_reduction` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.equivariantAugSpace_nonempty` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.hysteresisCurveData_nonempty` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_2_1_simple_arc` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_3_1_modulus` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_3_2_slice` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_3_3_hysteresis` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_3_4_quotient_compact` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_3_5_onesided` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_4_2_collar_geom` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_4_3_gap_comp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_4_4_elem_collar` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_4_6_MS_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.lem_5_1_lift` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.prop_4_1_bers_pants` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.symplecticPolarSystem_nonempty` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_1_1_convexity` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_1_2_conv_sym` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_1_3_existence` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_1_4_repulsion` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_4_5_collar_split` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Earthquake079A.thm_4_7_fenchel` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
