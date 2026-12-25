# Kernel axiom audit

Lean reported dependencies for 36 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `IsingCompleteness.Clus.nex` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.FPair.fibers_int` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.exists_out` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.exists_outgoing` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.mass_ac` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.out_formula` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.outgoing_surjective` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.VelMain.particle_isSlow_aux` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.asymptotic_completeness` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.blk_mul` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.blk_nonneg` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.blk_norm` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.blk_vanish` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.complete_of_slow` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.exists_calculus_proof` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.late_states` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lem_filter_proof` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lem_pins_proof` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lem_ql` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lem_ql_fun` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lem_readingsN` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lim_additive` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lim_centre` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lim_compact` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.lim_loc` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.masses_accumulate` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.prop_collars` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.prop_products` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.quant_change` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.quant_flow` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.slow_isParticle` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.split_evol` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.split_state` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.split_value` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.velocity_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `IsingCompleteness.velocity_limit` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
