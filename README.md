# Structurable — Lean 4 formalization

Formalization in Lean 4 + Mathlib of the paper

> **The algebraic and geometric classification of structurable algebras**

(4-dimensional unital and 3-dimensional structurable algebras over ℂ, their Allison–Kantor
Lie algebras, and the degeneration graphs of types (2,1) and (1,2)).

The statements are proved over an arbitrary field `K` of characteristic 0 (the paper works over ℂ),
unless stated otherwise in the docstring.

## Build

Requirements: [elan](https://github.com/leanprover/elan) (installs Lean `v4.37.0` from
`lean-toolchain`), git, about 8 GB of free disk space and 16 GB of RAM.

```bash
lake exe cache get      # download the prebuilt Mathlib
lake build              # build the whole library (root module: Structurable.lean)
```

A full build from scratch takes several hours on a laptop (the Allison–Kantor certificates in
`Structurable/AKData/*` and `Section4SCL` are the slowest). With 16 GB of RAM, build with a single
job if the machine runs out of memory: `lake build -j1`.

### Axiom audit

```bash
python scripts/axiom_audit.py gen      # writes AxiomsAll.lean: #print axioms for every theorem
lake env lean AxiomsAll.lean > axioms_out.txt
python scripts/axiom_audit.py parse    # summary per file; flags any non-standard axiom
```

`AxiomsCheck.lean` is a shorter hand-maintained list of `#print axioms` for the main results.

## Conventions

* **No** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` anywhere.
* Finite checks use `decide` / `decide +kernel` (kernel only).
* Results the paper only **cites** are explicit hypotheses (arguments of the theorem), never axioms:
  * `Structurable.Deg.BorelLemma K h` — Lemma 27 (the Borel criterion for non-degeneration, [bkpsv]);
  * `Structurable.Deg.OrbitBoundary K h` — Borel I.1.8 together with
    `dim 𝒪 = dim 𝔾 − dim Der̄` (needed for the strict part of Lemma 26; not in Mathlib);
  * `Structurable.Deg.OrbitDimHyp K` — `dim closure 𝒪(c) = dim 𝔾 − dim Der̄(c)` (dimension of an
    orbit; `Lie Stab = Der̄` in characteristic 0), with `dim` = Krull dimension of the coordinate ring;
  * `Structurable.Deg.FamilyDimHyp K` — for a one-parameter polynomial family with pairwise distinct
    orbits and constant `dim Der̄ = d`: `dim closure ⋃ 𝒪 = dim 𝔾 − d + 1` (theorem on the dimension
    of fibres). The two dimension statements are standard algebraic geometry, not in Mathlib; the
    numbers `5, 4, 4, …` of the paper are derived from them in Lean, they are not assumed;
  * `MartinHyp K` — Martin's classification of 4-dimensional unital Jordan algebras [MME].
* `scripts/` contains the Python generators of the large data files and the exact-arithmetic
  cross-checks (tier T2).
* `PROGRESS.md` lists every statement and table row of the paper with a detailed status.

## Statements of the paper

Status: **full** — the statement of the paper is proved in Lean (T3);
**full*** — proved in Lean with a result cited by the paper as an explicit hypothesis (named in the last column);
**partial** — part of the statement is proved in Lean, the rest is listed in the last column;
**cited** — a result of another paper, used as an explicit hypothesis;
**no** — not formalized (some of these are checked by exact Python computation, T2).

| No. in paper | Lean name | File (`Structurable/…`) | Status | Not formalized / remarks |
|---|---|---|---|---|
| Def 1 | `IsInvolution`, `herm`, `skew`, `type`, `V`, `T` | `Section1.lean` | full | |
| Def 2 | `IsStructurable` | `Section1.lean` | full | |
| Def 3 | `InvIso` | `Section1.lean` | full | |
| Def 4 | `UnivAlg`, `universal_unital_algebra` | `Section1.lean` | full | |
| Lem 5 | `InvIso.map_one`, `InvIso.map_herm`, `InvIso.map_skew`, `InvIso.type_eq` | `Section1.lean` | full | |
| Lem 6 | `sq_mem_herm_of_herm`, `sq_mem_herm_of_skew`, `*_mem_*_of_*_*` | `Section1.lean` | full | |
| Thm 7 | `thm7` (`thm7_exists`, `thm7_unique`), rows `Paper.*_row`, `A14_row`, `Paper.thm16` | `Section2Thm7.lean`, `Section2Rows{J,A,B,S}.lean`, `Section3Main.lean` | full* | *type (4,0) uses Martin's classification [MME] as the explicit hypothesis `MartinHyp K`; types (1,3), (2,2), (3,1) proved (Thm 11, 12, 15) |
| Rem 8 | `Rem8.rem8_S05`, `rem8_A10`, `rem8_B09`, `rem8_A24_simple`, `rem8_A24_skew` | `Section2Rem8.lean`, `Section4G2.lean` | full* | K(A₂₄) ≅ G₂: `G2.A24_iso_g2` (*Serre's dim g₂ = 14 as hypothesis) |
| Rem 9 | `Rem9.rem9_full`, `rem9`, `Rem9.rem9_list`, `Rem9.rem9_models` (`J01iso` … `J16iso`, `J14_peirce`, `J15_peirce`) | `Section2Rem9*.lean` | full* | *the list J₀₁–J₁₆ uses `MartinHyp K`; proved: σ = id, Jordan, and every description: J₀₁ ≅ K[x,y,z]/(x,y,z)², J₀₂ ≅ K[x,y]/(x³,y²,xy), J₀₃ ≅ K[x,y]/(x²−y²,xy), J₀₄ ≅ K[x]/(x⁴), J₀₅ ≅ K⁴, J₀₆/J₀₈/J₁₆ ≅ J(B) (rank 3/2/1 on K³), J₀₇/J₁₀ ≅ K ⊕ J(B) (rank 2/1 on K²), J₀₉ ≅ K⊕K⊕K[x]/(x²), J₁₁ ≅ K⊕K[x]/(x³), J₁₂ ≅ K⊕K[x,y]/(x,y)², J₁₃ ≅ K[x]/(x²)⊕K[x]/(x²), Peirce decomposition and non-associativity of J₁₄, J₁₅ |
| Lem 10 | `lem13_A`, `lem13_B` | `Section2Lem13.lean` | full | |
| Thm 11 | `thm11`, `Th13C.thm11_iff` (conditions (A)/(B)), rows `Paper.S0*_row` | `Section2Thm11.lean`, `Section2RowsS.lean` | full | |
| Thm 12 | `thm12`, `Th22.ID22_*`, rows `Paper.B*_row` | `Section2Thm12*.lean`, `Section2Th22.lean`, `Section2RowsB.lean` | full | |
| Lem 13 | `lem31`, `ID31_*` | `Section2Lem31.lean` | full | |
| Lem 14 | `Cubic.CMul.lem14`, `traceless_iff`, `cK_formula`, `cK_injective`, `cK_conj` | `Section2Lem14.lean`, `Section2Cubic.lean` | full | algebraically closed `K` |
| Thm 15 | `thm15`, `Th31.ID31_*`, rows `Paper.A*_row` | `Section2Thm15*.lean`, `Section2Th31.lean`, `Section2RowsA.lean` | full | algebraically closed `K` |
| Thm 16 | `Paper.thm16` (`thm16_table`, `thm16_A14`, `thm16_A14_family`) | `Section3Main.lean` | full | |
| Prop 17 | `AK.prop17_A`, `AK.prop17_B`, `AK.prop17_dims`, `AK.prop17_A14`, `AK.prop17_types` | `Section4Prop17.lean`, `Section4Prop17A14.lean`, `Section4A14AK*.lean`, `Section4LieTypes.lean`, `Section4G2.lean`, `AKData/*` | full* | explicit isomorphisms K(J06), K(A21) ≅ 𝔰𝔩₄, K(S05) ≅ 𝔰𝔭₆ (over ℂ); K(A24) ≅ G₂ (*Serre's dim g₂ = 14 as hypothesis) |
| Rem 18 | `AK.rem18`, `G2.A24_g2_surj`, `G2.A24_iso_g2` | `Section4Prop17.lean`, `Section4G2.lean` | full* | *Serre's dim g₂ = 14 as hypothesis |
| Def 19 | `IsStructurableNU` | `Section5Hull.lean` | full | |
| Rem 20 | `IsStructurableNU.ID_eq_zero`, `isStructurableNU_iff_of_unital`, `Rem20.rem20_A_counterexample`, `Rem20C.rem20_C` | `Section5Hull.lean`, `Section5Rem20.lean`, `Section5Rem20C.lean` | full | (C) for K-algebras over a field of characteristic 0 |
| Lem 21 | `IsInvChar.map_skew`, `IsInvChar.ker`, `exists_invChar_of_ideal`, `invChars_linearIndependent`, `invChars_finite_card` | `Section5Hull.lean` | full | |
| Thm 22 | `thm22_forward`, `thm22_backward`, `thm22_iso`, `thm22_orbit` | `Section5Red.lean` | full | |
| Prop 23 | `Paper.*_chars`, `A14_chars`, `A20_chars`, `Paper.*_orbit*`, `Paper.*_not_orbit` | `Section5Prop23.lean`, `Section5Prop23b.lean`, `Section5Chars.lean`, `Section5AutTab.lean`, `Section5Prop23C.lean`, `Section5Prop23Cb.lean` | full | the count "57 orbits" is arithmetic on the proved lists |
| Thm 24 | `Th24C.thm24` (`thm24_exists`, `thm24_noniso`, `thm24_A19`), rows `Paper3.*_thm24`, `A19_thm24` | `Section5Thm24C.lean`, `Section5Rows.lean`, `Section5A19.lean` | full* | *completeness uses Thm 7, hence `MartinHyp K`; non-isomorphism unconditional |
| Rem 25 | `Rem25.*_unit`, `*_no_unit`, `J*_jordan`, `S0*_anticomm`, `Th24C.rem25_jordan`, `Th24C.rem25_skew` | `Section5Rem25*.lean`, `Section5Thm24C.lean` | full* | *"exactly" uses `MartinHyp K`; the identification with the lists of [AEK26] is a citation (not checked) |
| Lem 26 | `Deg.dimDer_le_of_degen`, `Deg.lem26`, `Deg.*_dimDer` | `Section5Lem26.lean`, `Section5Lem26Rows.lean` | full* | *strict part under the hypothesis `OrbitBoundary` (Borel I.1.8) |
| Lem 27 | hypothesis `Deg.BorelLemma` | `Section5DegB.lean` | cited | cited [bkpsv]; an explicit hypothesis, not proved |
| Lem 28 | `Deg.Ident.holds_of_orbit`, `Deg.not_degenSet_of_ident`, `Deg.lem28_ann`, `Deg.lem28_img`, `Deg.dimAnn_orbit`, `Deg.dimImg_orbit` | `Section5Deg.lean`, `Section5Lem28.lean` | full | |
| Thm 29 | `Deg.thm29` | `Section5TransRows.lean` (+ `Section5Deg*.lean`, `Section5Lem26*.lean`, `Section5Trans.lean`) | full* | *under hypotheses `BorelLemma K 2`, `OrbitBoundary K 2` |
| Prop 30 | `prop30_A_*`, `prop30_B`, `prop30_B_*`, `prop30_C`, `prop30_C_*`, `Deg.prop30_dim`, `Deg.A19_not_mem_orbit` | `Section5Prop30.lean`, `Section5Geom.lean` | full* | *under `BorelLemma`, `OrbitBoundary`; the dimensions 3 (orbit) and 4 (closure of the family) are derived from `OrbitDimHyp`, `FamilyDimHyp` |
| Cor 31 | `Deg.cor31` (Str₍₂,₁₎ = 𝒞₁ ∪ … ∪ 𝒞₉, closed, irreducible, no inclusions, = the irreducible components), `cor31_dim`, `cor31_dimStr`, `cor31_C1..C9`, `cor31_rig` | `Section5Cor31.lean`, `Section5Zariski.lean`, `Section5Str.lean`, `Section5Geom.lean` | full* | *under `MartinHyp`, `BorelLemma`, `OrbitBoundary`; dimensions 5,4,4,4,4,4,3,2,2 and dim Str = 5 from `OrbitDimHyp`, `FamilyDimHyp`; Zariski topology, irreducibility of orbit closures and dimension of a finite union are proved |
| Thm 32 | `Deg.thm32` | `Section5TransRows.lean` | full* | *under hypotheses `BorelLemma K 1`, `OrbitBoundary K 1` |
| Cor 33 | `Deg.cor33`, `cor33_dim`, `cor33_dimStr`, `cor33_components`, `cor33_rig` | `Section5Cor31.lean`, `Section5Geom.lean` | full* | *as for Cor 31: dimensions 4,3,3,1 and dim Str = 4 from `OrbitDimHyp` |

## Result of the Lean check

* `lake build`: **Build completed successfully (18769 jobs)**, 0 errors; all 160 modules of the library
  are imported by `Structurable.lean`.
* `sorry`, `admit`, `axiom`, `native_decide`: **none** in the 160 modules.
* `#print axioms` for **all 4210** theorems and lemmas (`scripts/axiom_audit.py`): only `propext`,
  `Classical.choice`, `Quot.sound` (or no axioms at all); **0** non-standard axioms, 0 errors.

Totals over the 33 numbered statements of the paper: **19 full**; **13 full*** (proved with a
cited result as an explicit hypothesis: Thm 7, Thm 24, Rem 25, Rem 9 — Martin's classification of
4-dimensional Jordan algebras `MartinHyp`; Thm 29, Thm 32, Lem 26 — `BorelLemma` and/or
`OrbitBoundary`; Prop 30, Cor 31, Cor 33 — in addition the two dimension statements `OrbitDimHyp`,
`FamilyDimHyp`; Rem 8, Prop 17, Rem 18 — Serre's dim g₂ = 14); **0 partial**; **0 not formalized**;
**1 cited** (Lem 27, used as the hypothesis `BorelLemma`).
Over ℝ the isomorphisms K(J06) ≅ 𝔰𝔩₄ and K(S05) ≅ 𝔰𝔭₆ are false (Killing form signatures (8,7)
and (8,13) against (9,6) and (12,9)); the Lean statements assume √−1 in the field, as over ℂ.

The full report (in Russian), with the statement-by-statement comparison, the list of
imprecisions in the paper, the cited results and the unfinished parts: `report/report.pdf`.
