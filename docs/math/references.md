# Source register and mathematical mappings

This is the canonical bibliography for existing library sources and the five next
[README directions](../../README.md#scope-and-limitations). Stable keys identify consulted
manifestations, not interchangeable editions of a work. Dates distinguish initial public
submission, version revision, online publication and issue year. Evidence was inspected
on 2026-10-14. Missing evidence is labeled unresolved; neither a citation nor an accessible
PDF establishes permission for every use. Errata and edition comparisons are limited to
the corrections and differences explicitly recorded below; absence of another correction
is not a certified exhaustive errata search. No current institutional affiliations or
Japanese-name spellings are inferred from publication-era romanized attribution.

The mathematical mappings below preserve the existing digests. **Source match** means a
selected source statement/bridge checked directly; **specialization** retains an explicit
restricted domain; **extension** is a library argument beyond the attributed statement;
**background** carries no implemented theorem claim. The bounded #215 reviews are recorded
in its PRs: PH includes direct selected source comparisons; Mapper includes direct DMW/CO
comparison; Reeb includes direct selected DMP comparison, with graph/PL/adaptation portions
reviewed from digests. They are not complete reviews of every paper or future milestone.

## Rights profiles and intended acts

The register contains metadata, links and original mathematical summaries. It does not
redistribute articles, figures, supplements or third-party code, except for the software
adaptations identified below under their respective licenses. Reading, limited
quotation, AI-assisted research input/processing, local copies and repository reproduction are
separate acts. Training and bulk collection are outside the requested use; no permission
for them is inferred. No jurisdictional copyright exception is relied on for clearance.

| Profile | Explicit evidence and conditions | Unresolved use/next step |
|---|---|---|
| **AR** | Exact arXiv version's license link/banner identifies the [nonexclusive distribution grant to arXiv](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html). Public reading is available; [arXiv license guidance](https://info.arxiv.org/help/license/index.html) distinguishes third-party reuse and version-dependent grants. | This grant alone does not authorize third-party text copying, quotation, article uploads/AI processing or redistribution. For those acts establish holder permission, a separately licensed aligned manifestation, or a concrete applicable legal basis. This is not an assertion that all inference is prohibited. |
| **CC4** | Explicit article-specific [CC-BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en): copy/share/adapt the licensed material, with attribution, license link, preserved notices and indication of changes; no additional restrictions. Ordinary reading, licensed quotation and local copies are within those grants. | Copyright permission to copy/adapt is evidence for research processing of licensed text; it is not blanket clearance for every AI service, platform contract, personal data or separately credited material. Verify those concrete conditions before an article upload. Third-party figures/code need their own grants. |
| **CC3** | Explicit article-specific [CC-BY 3.0 Unported](https://creativecommons.org/licenses/by/3.0/legalcode): copy, share and adapt the licensed material with attribution and a license link, under the license's conditions. | The copyright grant is evidence for research processing of licensed text; it is not blanket clearance for every AI service, platform contract, personal data or separately credited material. Verify those concrete conditions before an article upload. |
| **U** | No adequate version-specific third-party reuse grant established. Availability and any notices are recorded per manifestation. | Reading access is not blanket permission for quotation, local copying, article input to AI or repository reproduction. Clarify the exact holder/platform terms or use an aligned licensed alternative before claiming those permissions. |
| **AP2** | Pinned software [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0): use/reproduce/modify/distribute under its conditions, including license, notices, attribution and change notices where applicable. | Applies to that code, not cited papers or unrelated datasets. The register establishes copyright-license evidence, not every possible service/security/legal condition for AI input. |

[Springer Nature Link terms](https://link.springer.com/termsandconditions), §§1.2–1.3,
permit research-oriented access/viewing/download/printing and impose restrictions on
redistribution, adaptation, systematic collection and commercial-site uploading. They do
not expressly settle AI-assisted inference/research processing. For CC4 articles the
article's specific grant and third-party caveats must be considered separately; no claim
that generic site terms revoke CC rights is made. Subscription preview metadata is not
evidence that full-text access or processing was permitted. No access controls were bypassed
or new legal terms accepted in this task. Source-specific unresolved acts below concern
article text/figures, not citation of bibliographic facts or original mathematical summaries.

## Sources already used

<a id="Bjerkevik21"></a>
### Bjerkevik21 — rectangle matching stability

- **Identity/version:** Håvard Bakke Bjerkevik. *On the Stability of Interval Decomposable
  Persistence Modules*. *Discrete & Computational Geometry* **66** (2021), 92–121.
  [Version of record](https://doi.org/10.1007/s00454-021-00298-0), published 11 May 2021.
- **Use/classification:** Bounded rectangles with decorated real endpoints and finite occurrence
  families specialize the source's rectangle matching setting. The declaration mapping is
  [below](#bjerkevik21-declarations).
- **Rights/evidence:** **CC4**. The version of record states
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

<a id="BauerMW15-SoCG"></a>
### BauerMW15-SoCG — interleaving and functional-distortion metrics

- **Identity/version:** Ulrich Bauer; Elizabeth Munch; Yusu Wang. *Strong Equivalence of the
  Interleaving and Functional Distortion Metrics for Reeb Graphs*. In Lars Arge and János Pach,
  editors, *31st International Symposium on Computational Geometry (SoCG 2015)*, Leibniz
  International Proceedings in Informatics **34**, 461–475 (2015), DOI
  [10.4230/LIPIcs.SOCG.2015.461](https://doi.org/10.4230/LIPIcs.SOCG.2015.461). Published
  2015-06-12. This entry is for the proceedings version.
- **Use/classification:** Definitions 1 and 4, Lemma 8, §3.2 Lemmas 9–15, Figure 4 and
  Theorem 16 are the registered pinpoints. `RGraph.dFD` defines the `ℝ≥0∞` infimum of
  finite-radius witnesses. Lemma 15's upper bound `d_FD ≤ 3 d_I` is implemented by
  `RGraph.dFD_le_three_mul_geometricInterleavingDistance`; together with the existing
  `RGraph.geometricInterleavingDistance_le_dFD`, it gives Theorem 16's two-sided comparison.
  `FunctionalDistortionWitness.ofHeightMapPair` abstracts the closed-band path estimate used in
  the upper-bound proof for arbitrary topological spaces and the same maps from the height-map
  pair. The graph-object statement extends the source setting to extended-real infima and all
  `RGraphCat` objects, including empty objects and cases without an attaining interleaving.
- **Rights:** **CC3**. The [DROPS proceedings record][BauerMW15-DROPS] identifies the
  item-specific CC-BY 3.0 license.

[BauerMW15-DROPS]: https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SOCG.2015.461

<a id="BauerBF25-JACT"></a>
### BauerBF25-JACT — quasi-universality of Reeb graph distances

- **Identity/version:** Ulrich Bauer; Håvard Bakke Bjerkevik; Benedikt Fluhr. *Tight
  quasi-universality of Reeb graph distances*. *Journal of Applied and Computational Topology*
  **9**, article 7 (2025), DOI
  [10.1007/s41468-025-00203-1](https://doi.org/10.1007/s41468-025-00203-1). Published
  2025-02-12. This entry is for the journal version of record.
- **Use/classification:** Theorem 3.9 and Lemma 3.7 are registered as background pinpoints for
  continuous-map approximation from interleavings. No library declaration is attributed to
  either numbered result, and no source-text comparison or theorem-proof audit is recorded.
- **Rights/evidence:** **CC4**. The publisher's
  [rights and permissions notice][BauerBF25-rights]
  identifies [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode.en) for this
  article; third-party material may be excluded by its credit line. The notice was checked
  2026-12-17. No source-result match or mathematical comparison is claimed for the registered
  pinpoints.

[BauerBF25-rights]: https://link.springer.com/article/10.1007/s41468-025-00203-1#rightslink

<a id="Puuska17-v1"></a>
### Puuska17-v1 — erosion stability of rank invariants

- **Identity/version:** Ville Puuska. *Erosion distance for generalized persistence modules*. [arXiv:1710.01577v1](https://arxiv.org/html/1710.01577v1), posted 2017-10-04; §2.2, Lemma 16, Corollary 19 and Theorem 22.
- **Use/classification:** `RankErosionInterleaving` proves rank domination by factoring actual widened structure maps through the other module, then proves the extended-distance bound. The library's `RankErosion` compares all weak coordinate pairs, including the diagonal, for pointwise finite-dimensional field-valued modules. The source uses strict pairs. `StrictRankErosion` is the library predicate on the strict pairs of the product order; `RankErosion.strict`, `StrictRankErosion.rankErosion_add` and `strictRankErosionDistance_eq_rankErosionDistance` compare it with the weak predicate: the distances agree for at least one coordinate and finite-dimensional fibers, while the predicates differ at a fixed radius. This comparison and its boundary cases are library derivations (**extension**); no theorem about strict pairs is attributed to a numbered result of the source. `RankErosionAttainment` proves erosion attainment for original finitely presented modules: the distance is at most a radius exactly when the predicate holds at that radius, a failed predicate gives a strict lower bound, and distance zero is equality of the weak-pair ranks. This is also a library derivation (**extension**), not attributed to a numbered result of the source. `RankErosionCertificate` adds, for finitely presented modules, the agreement of the strict and weak predicates at every fixed radius when there is a coordinate and the chain from a radius at which erosion fails, strictly below the erosion distance, to the interleaving distance; its examples include two finitely presented two-parameter modules over the two-element field with equal rank invariants and nonzero interleaving distance. These are library derivations as well (**extension**): none is attributed to a numbered result, and the example is attributed to no source. `StructureMapERank`, the `ℕ∞`-valued image rank of structure maps, is a library extension (**extension**) attributed to no numbered result of the source; the source's image ranks in a preordered abelian category are not compared with it. `ERankErosion`, weak-pair erosion and its distance on that rank, is a library extension (**extension**) attributed to no numbered result; its interleaving bound reuses the image factorization of `RankErosionInterleaving`. `ERankQTame`, the one-parameter q-tame characterization, local finite-image bound and real-interleaving erosion on that rank, is a library extension (**extension**) attributed to no numbered result. `CoordinateQTame`, coordinatewise q-tameness on `Fin n → ℝ` with its diagonal-shift form, one-coordinate agreement and coordinate-interleaving finite-image bounds, is a library extension (**extension**) attributed to no numbered result; its pair set (strict in every coordinate) has the shape of the source's Dgm′ recorded in the next line, but it is used for a finiteness condition, not for d_T, and no comparison with the source is claimed. `FiniteSimplicialErosion`, the erosion bounds and failed-test certificates for finite graded simplicial homology, is a library consumer (**extension**) attributed to no numbered result. `FiniteSimplicialErosionTranslation`, the exact erosion distance of the uniformly translated tetrahedron-boundary family with lower witnesses from actual structure maps, is a library derivation (**extension**) attributed to no numbered result. `FiniteSimplicialErosionCoordinateTranslation`, the exact erosion distance of the coordinate-translated family, is a library derivation (**extension**) attributed to no numbered result. `FiniteSimplicialErosionScaledTranslation`, the exact erosion distance of the scaled-translated family, is a library derivation (**extension**) attributed to no numbered result. `FiniteSimplicialErosionScaling`, the exact erosion distance of the scaled module against zero, is a library derivation (**extension**) attributed to no numbered result. `FiniteSimplicialErosionTwoScales`, the exact erosion distance of two uniformly scaled tetrahedron-boundary modules, is a library derivation (**extension**) attributed to no numbered result. `F2GridHomologyInput`, rationally graded simplicial input with a generated F₂ grid representation proved valid, is library infrastructure (**extension**) attributed to no numbered result. `F2GridHomologyIso`, the canonical isomorphism from the Kan extension of that representation to the actual homology and its rank and erosion consequences, is a library derivation (**extension**) attributed to no numbered result. `F2GridHomologyErosion`, the end-to-end erosion test of two rationally graded complexes with its pass and failure theorems for the actual homology modules, is a library derivation (**extension**) attributed to no numbered result. See [weak-pair rank erosion](rank-erosion.md), its [strict pairs](rank-erosion.md#strict-pairs) and [attainment](rank-erosion.md#attainment-for-finitely-presented-modules).
- **Strict-pair convention:** §1 of the source defines the pair set Dgm_P as the pairs (a, b) of P × P with a < b, and its footnote 2 fixes a < b to mean a ≤ b and a ≠ b. The introduction defines Dgm_{Rⁿ} in the same way and states the erosion conditions as f(a − ε, b + ε) ≤ g(a, b) and g(a − ε, b + ε) ≤ f(a, b) for all (a, b) in Dgm_{Rⁿ}. Definition 5 defines d_E as the infimum of the ε with ∇Ω_ε f ≤ g and ∇Ω_ε g ≤ f, or ∞; Definition 17 takes the rank invariant to be the image of F(a < b); Definition 23 uses Ω_ε(a) = a + ε·1. The set Dgm′_{Rⁿ} of the pairs with aᵢ < bᵢ for each i is separate and is used only for d_T (Definition 29). The strict-pair relation `a ≤ b ∧ a ≠ b` and the diagonal shift of `StrictRankErosion` therefore match the source's convention. Not verified: the source does not state explicitly that ≤ on Rⁿ is the product order (it is implied by the sublevel sets and by a coordinatewise step after Theorem 30); and the source works with images in a preordered abelian category, not with `finrank`, so agreement of the predicates beyond the pair convention is not established.
- **Rights/evidence:** **AR**, exact-version page license link inspected 2026-11-11. The strict-pair convention was compared on 2026-11-20 from the extracted text of the exact version, by an independent reviewer during the admission of the strict-pair contract (#1017); that comparison is limited to the items of the preceding line. The repository supplies original proofs and mathematical summaries; no source prose or figures are reproduced.

<a id="BGS26-v1"></a>
### BGS26-v1 — coordinatewise q-tameness convention (cited by an owner ruling; not compared)

- **Identity/version:** authors with the surnames Bauer, Gusel and Scoccola, as cited by the owner ruling. [arXiv:2603.12049v1](https://arxiv.org/html/2603.12049v1#S2), §2. Title, authors' full names and submission/revision dates are not recorded here (unresolved); no metadata or text of this manifestation was fetched for this entry.
- **Use/classification:** The owner ruling on #865 Package B item 4 ([comment 7057836908](https://github.com/uda-lab/tda-lib/issues/865#issuecomment-7057836908)) chooses strictness in every coordinate for multiparameter q-tameness and states that this agrees with §2 of this source. `CoordinateQTame` implements that convention. The agreement is asserted by the ruling and **not verified** by the library: the source was not read in the unit that added `CoordinateQTame` (#1046), and no other registered source covers the comparison. No Lean result is attributed to it (**background**).
- **Rights/evidence:** unresolved; the exact version's license link was not inspected. The entry records bibliographic identification only; no source prose or figures are reproduced or summarized.

<a id="Landi14-v1"></a>
### Landi14-v1 — matching distance bounded by interleaving distance

- **Identity/version:** Claudia Landi. *The Rank Invariant Stability via Interleavings*. [arXiv:1412.3374v1](https://arxiv.org/pdf/1412.3374v1), posted 2014-12-10; Lemma 1 and Theorem 1.
- **Use/classification:** `AffineSliceInterleaving` constructs the positive-line interleaving of radius `epsilon/minSlope`, as in Lemma 1, and proves the extended-distance bound over arbitrary rings. `AffineSliceMatching` specializes Theorem 1 to original finitely presented modules over arbitrary fields, deriving the ordinary slice barcodes internally and using the same normalization `max slope = 1`, `sum offset = 0`. It proves extended pseudometric laws without separation, completeness or finite attainment claims. See [affine slice matching distance](affine-slice-matching.md).
- **Rights/evidence:** **U** for third-party reuse; the exact primary version was read for mathematical comparison. The repository supplies original proofs and summaries, without source prose or figures.

<a id="BOO24-v3"></a>
### BOO24-v3 — signed rank decompositions and restriction to lines

- **Identity/version:** Magnus Bakke Botnan; Steffen Oppermann; Steve Oudot. *Signed Barcodes for Multi-Parameter Persistence via Rank Decompositions and Rank-Exact Resolutions*. [arXiv:2107.06800v3](https://arxiv.org/html/2107.06800v3), revised 2024-08-22; §4.3, Lemma 4.15; §5.3, Corollaries 5.8–5.9.
- **Use/classification:** The source describes restriction and cancellation of signed rank decompositions; Corollary 5.8 is stated for rectangles. `PositiveAffineSlice`, `FinitePresentationReindex`, `AffineSlicePresentation` and `AffineSliceHooks` give direct library derivations of the entrance-time adjunction, original finite presentations of positive affine restrictions, and the actual finite/principal hook comparisons. Finite hook birth and death both use the maximum normalized coordinate difference. `AffineSliceSignedBarcode` proves the corresponding ordinary-barcode cancellation by telescoping actual rank-exact rows and comparing positive endpoint rank counts. See [positive affine slices](positive-affine-slices.md) and [affine slice cancellation](affine-slice-cancellation.md).
- **Finite-grid Kan mapping:** In §4.3 the source takes an upper semilattice `P` and a finite join-closed subposet `Q`. It describes each left Kan fiber by the value at the greatest `Q`-point below it, or zero if none exists; transition maps are the corresponding module map when both floors exist, and zero otherwise. It then states that the extension preserves rank-exact sequences. `CoordinateGrid.lan_isRankExact` gives the finite-product-grid case over a field: from an `IsRankExact` sequence (whose middle fibers are pointwise finite-dimensional), it derives pointwise exactness, rank additivity and pointwise finite-dimensional middle fibers for the actual Lan maps. See [rank exactness and hook lifting](multiparameter-foundations.md#rank-exactness-and-hook-lifting). Arbitrary upper-semilattice cases are not formalized.
- **Rights/evidence:** **AR**, exact-version page license link inspected 2026-10-29. The §4.3 setup and Lemma 4.15 statement were inspected in exact-version HTML on 2026-11-11; the proof was not audited. The repository provides original proofs and summaries; no source prose or figures are reproduced. The comparison is limited to the identified setup and theorem statements.

<a id="BOOS24-v3"></a>
### BOOS24-v3 — generated-upset projective resolutions

- **Identity/version:** Magnus Bakke Botnan; Steffen Oppermann; Steve Oudot; Luis Scoccola. *On the bottleneck stability of rank decompositions of multi-parameter persistence modules*. Consulted [arXiv:2208.00300v3](https://arxiv.org/html/2208.00300v3), posted 2024-08-30; Proposition 5.1 and Lemmas 5.6–5.7, with §2.4, Definitions 5.4 and Notation 5.9. The page links the arXiv perpetual non-exclusive distribution license; no separate journal-version comparison is needed for these results.
- **Use:** Proposition 5.1 gives the join-indexed projective resolution of the module on a finitely generated upset. The library constructs its actual signed deletion maps, proves pointwise exactness through the active-occurrence simplex, and packages them as the canonical Mathlib `GeneratedUpsetResolution.projectiveResolution`. The theorem `generatedSupport_hasProjectiveDimensionLE` gives the actual ordinary `m−1` bound for arbitrary lattices, with truncated subtraction for the zero-family case; `generatedSupport_projectiveDimension_le` states its numerical form. Repeated labels retain distinct occurrence indices. The source's strict-join hypothesis concerns shortestness and is unnecessary for this upper bound. See [join-indexed upset resolutions](generated-upset-resolution.md). Lemma 5.6 supplies the projective-resolution mechanism specialized in [the derived incidence-algebra vertex tensor](incidence-vertex-tor.md): the library proves the actual ideal row and projectivity, applies the actual character coinvariants, and identifies all positive left-derived values on the diagonal quotient as zero. The classification step in Lemma 5.7 is specialized in [simple right modules over the diagonal quotient](incidence-quotient-simple-modules.md): actual right quotient simples are identified with their unique surviving strict-vertex characters. The quotient base-change prerequisite is realized by the actual right-module functor and adjunction in [right-module base change along the diagonal quotient](incidence-quotient-base-change.md), including projective preservation and the canonical degree-zero vertex comparison. The finite-length reduction step is recorded in [finite-length quotient dimensions](incidence-quotient-finite-length-dimension.md). The right-module and vertex convention of §2.4, Lemma 2.1 and Remark 2.2 is formalized for the actual interval-pair incidence ring by the explicit all-vertex fiber construction in [actual vertex representations of right incidence modules](incidence-vertex-representation.md), including full faithfulness, the short-exactness criterion and the finite-dimensionality criterion. The vertex-representation construction itself does not establish essential surjectivity or projective-dimension transport. A separate finite-free comparison in `TDA.Persistence.IncidenceVertexProjectiveDimension` proves the actual finite-dimensional right-incidence and right-quotient module bounds by combining that representation with `TDA.Persistence.OrdinaryFiniteLatticeDimension`; it also gives the actual `2n` grid bounds. This route does not claim the whole source equivalence. A further result proves the ordinary projective-dimension bound `D(P)` for the actual two-injective Hom cokernel of every pointwise-finite module on a finite bounded lattice, and on finite coordinate grids it proves the actual Hom-cokernel bound `2n`, the actual Hom-module bound `2n−2`, and the corresponding minimal-resolution `termAt` vanishing; see [finite-grid Hom-module and Hom-cokernel dimensions](finite-rank-projective-hom-quotient-dimension.md). The real-coordinate degree result reuses Theorem 2.7(2)'s presentation-grid Kan reconstruction and transfers the upper-bound part of Proposition 5.17 and Theorem 5.18: every certified minimal resolution of an originally finitely presented module in `n ≥ 1` real coordinates vanishes above degree `2n−2`. It makes no lower-witness or equality claim and does not itself include the signed matching argument; the finite signed result is in [the signed hook bottleneck overview](../api.md#signed-hook-bottleneck-stability). These results are bounded conclusions, not the global-dimension conclusion of Lemma 5.7 or a global-dimension bound for arbitrary incidence modules. See also [ordinary projective dimensions of actual incidence modules](incidence-projective-dimension.md).
- **Rights/evidence:** **AR**, Proposition 5.1 inspected 2026-10-24; Lemma 5.6, Definition 5.4 and Notation 5.9 inspected 2026-10-26; §2.4 and the simple-module step of Lemma 5.7 inspected 2026-10-27; Theorem 2.7(2), Proposition 5.17 and the upper-bound part of Theorem 5.18 inspected 2026-10-27. The arXiv page links its nonexclusive distribution grant. The library documentation gives bibliographic attribution and an original mathematical summary; no article text, figures or code are reproduced.

<a id="Kruskal56"></a>
### Kruskal56 — minimum spanning-tree algorithm

- **Identity/version:** Joseph B. Kruskal. *On the shortest spanning subtree of a graph and
  the traveling salesman problem*. *Proceedings of the American Mathematical Society*
  **7**(1), 48–50 (February 1956).
  [Version of record](https://doi.org/10.1090/S0002-9939-1956-0078686-7).
- **Use/classification:** Construction A, p. 49, is the historical attribution for the
  [greedy spanning-tree construction](#kruskal56-declarations). The pinpoint follows
  Helena Durnová's bibliographic discussion in §5.4.1 of
  [*A history of discrete optimalization*](https://dml.cz/handle/10338.dmlcz/401175).
- **Rights/evidence:** **U**. Publication metadata comes from
  [Crossref](https://api.crossref.org/works/10.1090/S0002-9939-1956-0078686-7).
  The comparison is bibliographic only, with source-to-Lean correspondence unverified.

<a id="HS17-v1"></a>
### HS17-v1 — finite persistence lifetime and spanning-tree weight

- **Identity/version:** Yasuaki Hiraoka; Tomoyuki Shirai. *Minimum spanning acycle and lifetime of
  persistent homology in the Linial-Meshulam process*.
  [arXiv:1503.05669v1](https://arxiv.org/abs/1503.05669v1), submitted 2015-03-19.
- **Use/classification:** Issue #1415 cites Theorem 1.1 as background for finite H₀ lifetime
  and minimum-spanning-tree weight. This entry records that attribution; the article text is
  not compared here. The library statements and their scope are in [finite H₀ lifetimes and
  spanning-tree weight](finite-h0-mst.md).
- **Rights/evidence:** **AR**, the exact-version record and its arXiv license link were inspected
  2026-12-05. Bibliographic identity, author order, title and submission date were checked
  against the arXiv record; no article text or figures are reproduced.

The following manifestations each have at least one Lean consumer named in their own use line.

<a id="TauCeti-finite-length"></a>
### TauCeti — finite-length projective-dimension induction

- **Source/revision:** The [TauCeti `Dimension.lean` file](https://github.com/TauCetiProject/TauCeti/blob/7b0d106bf79dbea38ba8819985bd029989181287/TauCeti/Algebra/Category/ModuleCat/Projective/Dimension.lean) at immutable commit [`7b0d106bf79dbea38ba8819985bd029989181287`](https://github.com/TauCetiProject/TauCeti/tree/7b0d106bf79dbea38ba8819985bd029989181287).
- **Declaration reused:** `ModuleCat.hasProjectiveDimensionLT_of_isFiniteLength` uses `IsFiniteLength` induction, the subtype/quotient short-exact row, and `ShortExact.hasProjectiveDimensionLT_X₂`.
- **Boundary and license:** The #701 helper adapts that proof structure to the actual diagonal quotient and its #699 simple-module classification; TauCeti is not imported or added as a dependency, and no generic finite-length API is duplicated. The source header credits The Tau Ceti contributors (© 2026) and states Apache-2.0; see the revision's [LICENSE](https://github.com/TauCetiProject/TauCeti/blob/7b0d106bf79dbea38ba8819985bd029989181287/LICENSE). The adaptation and its boundary are also documented in [finite-length quotient dimensions](incidence-quotient-finite-length-dimension.md).

<a id="CCDS14-v1"></a>
### CCDS14-v1 — finite intervals and observable modules

- **Identity/version:** Frédéric Chazal; William Crawley-Boevey; Vin de Silva. *The observable structure of persistence modules*. [arXiv:1405.5644v1](https://arxiv.org/abs/1405.5644v1), initial/only submission 2014-05-22. Related publication: Homology, Homotopy and Applications 18(2), 247–265 (2016), DOI [10.4310/HHA.2016.v18.n2.a14](https://doi.org/10.4310/HHA.2016.v18.n2.a14), publication date 2016-11-29 per the [Leeds institutional record](https://eprints.whiterose.ac.uk/id/eprint/94496/). Publisher PDF retrieval failed; its license and full version comparison are unverified.
- **Printed affiliations:** INRIA Saclay, GEOMETRICA; Pure Mathematics, University of Leeds; Mathematics, Pomona College, respectively (v1 closing author block).
- **Use:** §1.1 finite inclusive intervals translated to half-open finite index bars; [finite-interval-rank.md](finite-interval-rank.md), [finite-sublevel-diagram.md](finite-sublevel-diagram.md). Decomposition-free nonnegativity, finite telescoping reconstruction and terminal-tail semantics are library extensions, not the paper's observable-category theorem. Existing unversioned duplicate is resolved to the only posted v1.
- **Rights:** **AR**, exact-version abstract license link; a separate holder notice is not established. Text quotation/copying/AI input/redistribution needs holder clarification or an aligned licensed manifestation; none verified here.

<a id="CSEH07"></a>
### CSEH07 — persistence-diagram stability

- **Identity/version:** David Cohen-Steiner; Herbert Edelsbrunner; John Harer. *Stability of Persistence Diagrams*. [publisher article](https://link.springer.com/article/10.1007/s00454-006-1276-5), DOI 10.1007/s00454-006-1276-5, Discrete & Computational Geometry 37, 103–120 (2007); online 2006-12-12, issue 2007-01. Earliest public manuscript date is unresolved. Consulted [publisher PDF](https://link.springer.com/content/pdf/10.1007/s00454-006-1276-5.pdf), §2 pp. 106–108; no separate numbered preprint is asserted.
- **Affiliations:** Cohen-Steiner: INRIA, Sophia-Antipolis; Edelsbrunner: Computer Science, Duke University, and Geomagic, Research Triangle Park; Harer: Mathematics, Duke University (publisher PDF p. 1). No current affiliations inferred.
- **Use:** source-matched persistent-rank multiplicities/triangle counts at distinct noncritical thresholds; finite-face filters, critical/self thresholds, essential tails and pairing-changing finite-filter stability are checked library specializations/extensions; see [finite-sublevel-diagram.md](finite-sublevel-diagram.md) and [finite-sublevel-diagram.md §Finite-filter stability](finite-sublevel-diagram.md#finite-filter-stability-and-its-source-scope). No full general tame-function stability formalization is claimed.
- **Rights:** **U**, publisher records ©2006 Springer and subscription preview; no CC grant established. Generic Springer research-download terms are described above; AI input/quotation/redistribution needs exact clarification or an aligned licensed alternative. No such alternative verified.

<a id="ZC04"></a>
### ZC04 — column operations

- **Identity/version:** Afra Zomorodian; Gunnar Carlsson. *Computing Persistent Homology*. Consulted [author-hosted SCG'04 ACM conference PDF](https://geometry.stanford.edu/paper/zc-cph-04/zc-cph-04.pdf), §4. Related [journal article](https://link.springer.com/article/10.1007/s00454-004-1146-y), DOI 10.1007/s00454-004-1146-y, Discrete & Computational Geometry 33, 249–274 (2005), online 2004-11-19. Conference DOI [10.1145/997817.997870](https://doi.org/10.1145/997817.997870), publication 2004-06-08 per [ACM-deposited Crossref metadata](https://api.crossref.org/works/10.1145/997817.997870); earliest public/upload date remains unverified; the conference PDF is not labeled the 2005 VoR.
- **Affiliations:** Zomorodian: Computer Science, Stanford University; Carlsson: Mathematics, Stanford University (conference PDF p. 1). SCG’04 took place 2004-06-08–11, Brooklyn; event dates do not establish the upload date. No current affiliation inferred.
- **Use:** source-matched field-based column operations; [persistence-reduction.md](persistence-reduction.md). The rectangular reducer interface and reducer-to-sublevel-diagram bridges are library constructions with their own hypotheses.
- **Rights:** conference PDF p. 1 ACM notice permits personal/classroom copies without profit/commercial advantage, retaining notice and full citation; republication/server redistribution requires prior permission/fee. This is narrower than a CC grant. **U** for AI text input and repository reproduction: clarify those specific acts with the rights holder or establish an aligned licensed alternative. Author hosting alone does not resolve them; the journal preview supplies no broad license.

<a id="Bauer21-v2"></a>
### Bauer21-v2 — Ripser reduction conventions

- **Identity/version:** Ulrich Bauer. *Ripser: efficient computation of Vietoris–Rips persistence barcodes*. Consulted [arXiv:1908.02518v2](https://arxiv.org/abs/1908.02518v2), 2021-02-26; initial submission 2019-08-07. Related [VoR](https://link.springer.com/article/10.1007/s41468-021-00071-5), DOI 10.1007/s41468-021-00071-5, Journal of Applied and Computational Topology 5(3), 391–423 (2021), online 2021-06-17, print 2021-09, also recorded in [publisher-deposited Crossref metadata](https://api.crossref.org/works/10.1007/s41468-021-00071-5). Section/proposition references in [persistence-reduction.md](persistence-reduction.md) and `ColumnReduction.lean` use v2; the DOI-only older entry does not establish a switch of consulted edition.
- **Printed affiliation:** Technische Universität München (v2 author footnote).
- **Use:** §3.1 maximum-nonzero-row pivot/column-reduction convention, source match. Certified finite F₂ computation and homology/diagram semantics are the bounded library implementation, not a Lean implementation of all Ripser optimizations.
- **Rights:** v2 **AR**. VoR **CC4**, article “Rights and permissions” with third-party-material exception and author-retained copyright; it is a prospective licensed alternative, requiring the relevant statement/numbering alignment before substitution. Ripser program's MIT license is separate and does not license the preprint.

<a id="LOT21-v4"></a>
### LOT21-v4 — differential calculus

- **Identity/version:** Jacob Leygonie; Steve Oudot; Ulrike Tillmann. *A Framework for Differential Calculus on Persistence Barcodes*. Consulted accepted manuscript [arXiv:1910.00960v4](https://arxiv.org/abs/1910.00960v4), 2021-05-04; initial submission 2019-10-02. Related [VoR](https://link.springer.com/article/10.1007/s10208-021-09522-y), DOI 10.1007/s10208-021-09522-y, online 2021-07-13; Foundations of Computational Mathematics 22, 1069–1131 (2022).
- **Printed affiliations:** Leygonie/Tillmann: Mathematical Institute, University of Oxford; Oudot: INRIA Saclay Île-de-France (accepted manuscript; same institutional blocks in VoR).
- **Use:** selected source comparisons for ordered-barcode quotient/lift semantics, regularity and derivatives/Hessians; [diagram-calculus.md](diagram-calculus.md), [finite-diagram-ordered-q.md](finite-diagram-ordered-q.md). Lemma 4.10/definition (9) specialize to finite order chambers; Lemma 4.6/Proposition 4.5 motivate reindexing. Explicit lift hypotheses, finite cut/rank transport and attained-grade diagram transport are library specializations/extensions. No arbitrary global differentiability or ambient-threshold naturality is claimed.
- **Rights:** v4 **AR**; VoR **CC4** (publisher “Rights and permissions”, ©The Author(s), third-party exception). The licensed VoR is an alternative for licensed text reuse, but replacing preprint theorem references requires explicit alignment; this register does not certify complete edition equality or publisher/service AI terms. No errata/full revision comparison is certified.

<a id="DMP15-v1"></a>
### DMP15-v1 — Reeb/cosheaf constructions

- **Identity/version:** Vin de Silva; Elizabeth Munch; Amit Patel. *Categorified Reeb Graphs*. Consulted [arXiv:1501.04147v1](https://arxiv.org/abs/1501.04147v1), submitted 2015-01-17, internally dated 2015-01-20. Related [VoR](https://link.springer.com/article/10.1007/s00454-016-9763-9), DOI 10.1007/s00454-016-9763-9, online 2016-04-13. Full version/hypothesis comparison is not certified.
- **Affiliation evidence:** no formal author-affiliation block established in v1; acknowledgments identify de Silva's home Pomona College and Munch/Patel as IMA postdoctoral fellows during the project. These are acknowledgments, not inferred printed author affiliations.
- **Use:** selected source matches and corrected/specialized predicates in §2–4, detailed in the mapping below and linked Reeb digests; graph/PL adaptations retain their narrower review scope. In particular literal Definition 3.9's empty-source issue requires the corrected nonempty-source predicate for Proposition 4.19. No unproved semigroup/coherent geometric interleaving result is silently attributed. Translation of interval precosheaves and of graph objects ([reeb-rgraph-translation.md](reeb-rgraph-translation.md)) consists of library statements with §4.1–4.4 as context. #227 direction 4 is future work.
- **Rights:** v1 **AR**; separate holder notice not established. Publisher preview identifies no CC grant; not a verified licensed alternative. Text quotation/copying/AI input/reproduction needs exact holder/platform clarification or an aligned licensed version.

<a id="DMW16-v2"></a>
### DMW16-v2 — cover towers

- **Identity/version:** Tamal K. Dey; Facundo Mémoli; Yusu Wang. *Multiscale Mapper: Topological Summarization via Codomain Covers* ([consulted v2 full text](https://arxiv.org/html/1504.03763v2)). [arXiv:1504.03763v2](https://arxiv.org/abs/1504.03763v2), 2016-01-12; initial submission 2015-04-15. Abstract metadata instead prints “Mutiscale Mapper: A Framework for Topological Summarization of Data and Maps”; it is not the v2 manuscript title. Related SODA proceedings DOI [10.1137/1.9781611974331.ch71](https://doi.org/10.1137/1.9781611974331.ch71): [SIAM-deposited Crossref metadata](https://api.crossref.org/works/10.1137/1.9781611974331.ch71) records online 2015-12-21 and print 2016-01. The [SIAM publisher record](https://epubs.siam.org/doi/10.1137/1.9781611974331.ch71) independently confirms online 2015-12-21, pp. 997–1013 and ©2016 SIAM, with subscription access and no explicit CC grant. Full edition alignment and specific reuse/AI terms remain unverified.
- **Printed affiliations:** Dey/Wang: Computer Science and Engineering, The Ohio State University; Mémoli: Mathematics and Computer Science and Engineering, The Ohio State University (v2 p. 1).
- **Use:** §2–3 indexed cover maps, pullbacks and refinement towers; source-based Mapper review. Arbitrary sets and support-aware range coverage are explicit library extensions; no metric approximation is claimed from the bare interface. §4.1 Definition 5, Proposition 4.1 and Proposition 4.2 with Corollary 4.3: interleaved cover towers give interleaved Mapper homology persistence modules, stated as a real interleaving of modules rather than of nerve towers up to contiguity. Persistence diagrams and bottleneck bounds are obtained only for step towers on finite grids with an empty initial family (zero left tail), through the BL15-v4-specialised finite-constructible isometry; this diagram statement is a library specialisation and is not attributed to a numbered DMW16-v2 result. The centred-tower perturbation bound is a library specialisation, not Proposition 4.5 or Corollary 4.6; for capped centred step towers it also has a bottleneck form, still a library specialisation and not attributed to Proposition 4.5, Corollary 4.6 or Theorems 4.7–4.8.
- **Rights:** **AR**, v2 abstract license link/banner; separate holder notice not established. Text copying/quotation/AI input/redistribution needs holder clarification or an aligned licensed version; none verified here.

<a id="CO16-v3"></a>
### CO16-v3 — ordinary Mapper and MultiNerve

- **Identity/version:** Mathieu Carrière; Steve Oudot. *Structure and Stability of the 1-Dimensional Mapper*. Consulted [arXiv:1511.05823v3](https://arxiv.org/abs/1511.05823v3), 2016-03-29; initial submission 2015-11-18. Later [arXiv v4](https://arxiv.org/abs/1511.05823v4), 2017-11-09, is labeled “Minor corrections”; the consulted §2.5/§3 statements have not been compared against v4. Related [VoR](https://link.springer.com/article/10.1007/s10208-017-9370-z) title uses “One-Dimensional”; DOI 10.1007/s10208-017-9370-z, Foundations of Computational Mathematics 18(6), 1333–1396 (2018), online 2017-10-30, print 2018-12 ([Crossref metadata](https://api.crossref.org/works/10.1007/s10208-017-9370-z)). The arXiv journal-reference field names a different journal incorrectly; publisher metadata controls that field here.
- **Affiliations:** no author-affiliation block located in v3; the later publisher record lists both at Inria Saclay, which is separate VoR evidence.
- **Use:** Cover granularity and Lemma 2.10 (“no three members of a minimal cover meet”) from §2.4 are cited as background for [mapper.md](mapper.md#uniform-interval-covers-and-edge-cells); the library's uniform-family multiplicity bound is proved directly and is not attributed to that lemma. §2.5 and §3 ordinary Mapper as the nerve of the path-component pullback cover, distinct MultiNerve retaining intersection-component data. Definition 2.12 (Mapper), Definition 3.1 (simplicial poset), Definition 3.2 (multinerve), Definition 3.3 (MultiNerve Mapper) and Lemma 3.4 (projection onto the nerve) are formalized for indexed families, in v3 numbering. The paper's “connected” follows its stated path-connected convention. Source-based selected Mapper comparison; no new stability/approximation theorem claimed by the present register.
- **Rights:** v3 **AR**; holder notice not established separately. The related VoR’s Crossref entry links Springer TDM terms; its publisher preview has no CC grant; text quotation/copying/AI input/redistribution requires specific clarification or an aligned licensed alternative. No full v3/VoR revision or errata comparison is certified.

<a id="DL20-v4"></a>
### DL20-v4 — persistence measures and partial transport

- **Identity:** Vincent Divol; Théo Lacombe. *Understanding the Topology and the Geometry of the Space of Persistence Diagrams via Optimal Partial Transport*. [arXiv:1901.03048v4](https://arxiv.org/abs/1901.03048v4), related publication DOI [10.1007/s41468-020-00061-z](https://doi.org/10.1007/s41468-020-00061-z), Journal of Applied and Computational Topology 5(1), 1–53 (2021), online 2020-10-24, print 2021-03 ([publisher record](https://link.springer.com/article/10.1007/s41468-020-00061-z), [Crossref metadata](https://api.crossref.org/works/10.1007/s41468-020-00061-z)). The arXiv journal reference says 2020; online publication was in 2020, while the journal issue year is 2021.
- **Manifestation/dates:** corrected v4, 2024-05-28; initial arXiv submission 2019-01-10. [Full text](https://arxiv.org/html/1901.03048v4) opening correction replaces the vague topology on transport-plan space by the stronger VM topology, affecting Propositions 3.1 and 3.8. Do not silently substitute the 2020 VoR for v4.
- **Printed affiliations:** both Datashape, Inria Saclay (v4 opening author block).
- **Use/classification:** The [finite first-order matching cost](finite-first-order-matching.md) uses formula (1)'s p=1, q=∞ partial-matching convention in a finite occurrence model. Attainment, label invariance, self cost, symmetry, triangle inequality, positive-lifetime separation by value-preserving occurrence bijections, and a PI corollary are proved independently. Appendix B's measure-gluing metric argument is distinct from the finite charge-allocation proof. The [finite boundary-reservoir optimization](finite-boundary-transport.md) is proved equal to the matching minimum through cost-preserving augmentation and mathlib Birkhoff decomposition. The [real-exponent finite extension](finite-p-boundary-transport.md) uses powered coefficients for real p≥1 at fixed q=∞ and roots after minimization; its rooted distance laws are proved by finite charge allocation and pinned mathlib Minkowski, corresponding to Proposition 3.1 / Appendix B’s metric-law mechanism. The native atomic/indexed bridge identifies these finite matching values with the infimum over all Borel boundary plans for their canonical atomic measures, including repeated unit occurrences; see [the atomic comparison](finite-weighted-boundary-transport.md#atomic-measures-and-all-boundary-plans). The source's finite-case proof of Proposition 3.2 invokes LCO18-v2 Proposition 1. §5.1 is background for representations, not a formalized measure-level stability theorem. No Radon-measure completeness, barycenter or infinite-diagram result is claimed. Cardinality-controlled finite-part bounds and their sublevel consequences are checked library reasoning from formulas (1)/(2), full bottleneck attainment and the existing filtration stability theorem; explicit finite radii and occurrence-count budgets are retained, with essential parts excluded from the transport quantity. See [finite-part perturbation bounds](finite-p-boundary-transport.md#finite-part-perturbation-bounds). The real-exponent limit to full bottleneck on fixed essential-free finite diagrams is a checked specialization of §1.1 formulas (1)/(2), proved by a finite charge-vector squeeze with the empty case separate; see [the exponent limit](finite-p-boundary-transport.md#limit-as-the-matching-exponent-tends-to-infinity).
- **Finite real weights:** [Finite real-weight boundary transport](finite-weighted-boundary-transport.md) adapts Definition 2.1 and §3.2 Lemma 3.2 to arbitrary finite nonnegative real marginals, with both boundary residuals. Compact feasible matrices give attained powered/rooted optima; positive finite weighted diagrams and exact unit-mass recovery are included. The native atomic/indexed bridge proves equality with the all-Borel boundary-plan infimum for these finite weighted inputs. A weighted exponent limit remains unproved.
- **Finite Borel measures:** The [ordinary-OT dependency map](boundary-transport-ot-dependency.md), the [finite-measure metric laws](boundary-transport-metric.md) and the [same-mass atomic approximation](boundary-transport-approximation.md) describe the following library results for finite Borel measures on the strict half-plane and real p≥1. At every finite full sum-capacity the boundary-plan and reservoir infima agree and have literal mathlib `eLpNorm` coupling-infimum forms; the probability-normalized form uses positive capacity and retains the factor R^(1/p). Boundary optima, possibly infinite, are attained, and the distance satisfies the sharp triangle inequality and separation. Same-original-mass finite atomic approximation requires a finite p-persistence moment. The repository contract names Definition 2.1 and §3.2's finite-measure collapsed-boundary comparison (Proposition 3.7) as the targets for comparison with corrected v4. The account here follows the repository contract and Lean proofs; no comparison of the exact conventions and statements with the v4 article text has been made. The reason is the rights state below: the profile is **AR**, and no holder permission, separately licensed aligned corrected manifestation or concrete applicable legal basis for article-text input is recorded; the 2020 VoR does not substitute for the corrected v4. A comparison needs such a basis recorded in this entry, followed by a check of exact v4 conventions and statement alignment; this entry records it when made. No identification of the boundary-transport distance with an independently maintained ordinary Wasserstein API is claimed: the pinned mathlib has no such API, the inspected candidates in the dependency map pin a different Lean and mathlib, and the separate `TDA.Probability.measureWasserstein` on probability measures is not identified with the boundary-transport value. Identification requires a compatible independently maintained ordinary Wasserstein API and a proof that its value agrees with the boundary-transport value under the stated hypotheses. For the inspected TauCeti APIs, the dependency map describes a reviewed backport to the current pin or a separate toolchain and mathlib decision.
- **Rights/evidence:** profile **AR**, exact v4 abstract “view license” and full-text license banner: [arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html). Authors are identified; a separate copyright-holder notice was not established. Further text copying/AI processing/reproduction needs the clarification described in AR. The related VoR’s Crossref entries link Springer `tdm`/`vor` terms, and its publisher page identifies no CC grant; no licensed corrected alternative is verified.

<a id="LCO18-v2"></a>
### LCO18-v2 — finite boundary augmentation and assignment

- **Identity:** Théo Lacombe; Marco Cuturi; Steve Oudot. *Large Scale computation of Means and Clusters for Persistence Diagrams using Optimal Transport*. [arXiv:1805.08331v2](https://arxiv.org/abs/1805.08331v2), [consulted full text](https://arxiv.org/pdf/1805.08331v2), 17 pages, with Supplement §7.1. The PDF identifies the 32nd Conference on Neural Information Processing Systems (NIPS 2018), Montréal.
- **Manifestation/dates:** initial arXiv submission 2018-05-22; consulted v2 revision 2018-11-13. No equivalence with an independently retrieved proceedings manifestation is asserted.
- **Printed affiliations:** Lacombe and Oudot: Datashape, Inria Saclay; Cuturi: Google Brain, and CREST, ENSAE (v2 opening author block).
- **Use/classification:** Proposition 1 and Supplement §7.1 give the finite boundary-augmentation and assignment proof pattern for [finite boundary transport](finite-boundary-transport.md). The displayed source convention ties the ground norm to p. The library's p=1, q=∞ real reservoir matrices and explicit Birkhoff reduction are a checked library adaptation of that cost-matrix argument, not the displayed theorem verbatim. No entropic regularization, solver, arbitrary-mass measure identification or barycenter theorem is claimed.
- **Rights/evidence:** profile **AR**, exact v2 abstract's [nonexclusive arXiv distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html). No separate third-party reuse grant or holder notice was established. The AR clarification for further text copying, AI processing or redistribution remains; no separately licensed aligned manifestation is verified. This entry supplies metadata, links and an original mathematical summary.

<a id="BL15-v4"></a>
### BL15-v4 — induced matchings and isometry

- **Identity:** Ulrich Bauer; Michael Lesnick. *Induced Matchings and the Algebraic Stability of Persistence Barcodes*. [arXiv:1311.3681v4](https://arxiv.org/abs/1311.3681v4); related DOI [10.20382/jocg.v6i2a9](https://doi.org/10.20382/jocg.v6i2a9), Journal of Computational Geometry 6(2), 162–191 (2015, arXiv journal reference; publisher retrieval failed).
- **Manifestation/dates:** v4 submitted 2016-04-30, manuscript internally dated 2015-01-26; initial submission 2013-11-14. [Full text](https://arxiv.org/html/1311.3681v4). Its expanded-version notice mentions Proposition 5.10 and Remark 6.7; no full v1/VoR comparison or errata search is certified.
- **Printed affiliations:** Bauer: Technische Universität München; Lesnick: Institute for Mathematics and its Applications, Minneapolis (v4 author footnotes).
- **Use/classification:** [Finite-constructible isometry](constructible-isometry.md) is a checked specialization of §3 Theorem 3.5, §6 induced-matching/algebraic stability and §8.1 converse stability to finite, zero-left, right-continuous half-open modules with essential tails and finite-dimensional critical fibers over a field. It does not cover all decorated intervals or general infinite/q-tame modules. Existing finite-filter stability is a library proof and is not presented as this real-index theorem. `RankSignedBarcodeOneDimensional` uses the same `[b,d)` finite interval and `[b,∞)` essential-tail convention to realize the original degree-zero hook multiset as the ordinary barcode.
- **Rights/evidence:** profile **AR**, v4 abstract license link/full-text banner. Separate holder notice not established. Exact next step: verify publisher license and manifestation alignment before treating it as an alternative for text copying/AI input; a DOI alone supplies neither.

<a id="AE17"></a>
### AE17 — persistence images

- **Identity:** Henry Adams; Tegan Emerson; Michael Kirby; Rachel Neville; Chris Peterson; Patrick Shipman; Sofya Chepushtanova; Eric Hanson; Francis Motta; Lori Ziegelmeier. *Persistence Images: A Stable Vector Representation of Persistent Homology*. [JMLR 18(8), 1–35 (2017)](https://www.jmlr.org/papers/v18/16-337.html), [VoR PDF](https://www.jmlr.org/papers/volume18/16-337/16-337.pdf).
- **Manifestation/dates:** consulted JMLR article, published 2017-02 (p. 1); first arXiv submission [1507.06217](https://arxiv.org/abs/1507.06217) 2015-07-22. The arXiv author order differs: do not transplant it into the JMLR record. No journal DOI is established here.
- **Printed affiliations:** Adams, Emerson, Kirby, Neville, Peterson, Shipman: Mathematics, Colorado State University; Chepushtanova: Mathematics and Computer Science, Wilkes University; Hanson: Mathematics, Texas Christian University; Motta: Mathematics, Duke University; Ziegelmeier: Mathematics, Statistics, and Computer Science, Macalester College (article p. 1).
- **Use/classification:** `GaussianKernel` and `PersistenceImage` construct the §4 Definitions 1–2 finite weighted Gaussian surface/pixel representation and prove an every-partial-matching pixel ℓ¹ estimate, with a corollary at the attained finite matching minimum. The maximum-norm Lipschitz weight hypothesis and explicit nonsharp constant are a proved library variant of the §5 route, not the paper’s exact gradient/Euclidean constant or a measure-transport identification. See [persistence images](persistence-images.md). AE17 uses no arctan weight: the arctan persistence image with constant 2C + 3·√(π/2)/σ, and the composition of finite-part images with the same-label Čech bottleneck bound, are library compositions, not attributed to AE17; see [arctan persistence images and Čech consumers](cech-weighted-kernel-images.md). Landscape and scale-space-kernel precedents below concern different representations.
- **Correction:** [three-page erratum](https://jmlr.org/papers/volume18/16-337/pi_erratum.pdf) corrects §6.4.1 linked-twist-map equations to sequential composition; it says experiments used the correct map. It does not change the §4–5 PI stability statements. No erratum date/license is printed in the retrieved text. The linked PDF’s CreationDate and ModDate are both `D:20210223183847Z` (2021-02-23 18:38:47 UTC), inspected on 2026-10-14; these file-metadata timestamps do not establish a publication date. No separate reproduction permission is inferred. Its printed order is Adams, Emerson, Kirby, Peterson, Shipman, Chepushtanova, Hanson, Motta, Neville, Ziegelmeier. Changed affiliation blocks: Emerson, Data Science and Analytics Group, Pacific Northwest National Laboratory; Motta, Mathematical Sciences, Florida Atlantic University; Neville, Mathematics and Statistics, Northern Arizona University. Other institutional blocks match the article; these are erratum-era labels, not article attribution or current-affiliation claims.
- **Rights/evidence:** profile **CC4**; article p. 1 explicitly prints CC-BY 4.0 and ©2017 Adams et al., with attribution requirements at the JMLR landing page. That notice applies to this article, not automatically its linked code/data or the separate erratum. No figures, code or supplementary files are reproduced here.

<a id="KFH18"></a>
### KFH18 — weighted kernel embedding

- **Identity:** Genki Kusano; Kenji Fukumizu; Yasuaki Hiraoka. *Kernel Method for Persistence Diagrams via Kernel Embedding and Weight Factor*. [JMLR 18(189), 1–41 (2018)](https://jmlr.org/papers/v18/17-317.html), [VoR PDF](https://jmlr.org/papers/volume18/17-317/17-317.pdf). This author list is distinct from OH17-v2.
- **Manifestation/dates:** JMLR article, revised 2018-01 and published 2018-04 (p. 1); initial [arXiv:1706.03472](https://arxiv.org/abs/1706.03472) submission 2017-06-12. Volume 18 does not make its publication year 2017. No journal DOI is established here; no full preprint/VoR difference or errata search is certified.
- **Printed affiliations:** Kusano: Graduate School of Science, Tohoku University; Fukumizu: The Institute of Statistical Mathematics; Hiraoka: Advanced Institute for Materials Research, Tohoku University (p. 1).
- **Use/classification:** `GaussianGram` and `WeightedKernel` construct the weighted Gaussian kernel embedding of §3.1 eq. (3) for finite occurrence families and diagram finite parts in mathlib's `RKHS.OfKernel`. They prove the eq. (12) inner product, the §3.3 distance formula and positive semidefiniteness of the linear and eq. (13) Gaussian diagram Gram matrices. The kernel is in birth–death coordinates with the Euclidean norm, and the weight is the persistence-image `Weight` in birth–persistence coordinates. `GaussianFeature` and `WeightedKernelStability` formalize Lemma 16 (eqs. (25)–(26)), with Lemma 17 supplied by the existing birth–persistence bound. They prove the Proposition 10 shape under (K) and (W2) for finite partial matchings, the finite first-order cost and a count-times-bottleneck bound, using the constant L_k B₂ + B_k L₂ = √2·B/|σ| + 2A. They also prove matching-cost stability of the eq. (13) Gaussian kernel through a second-level Gaussian RKHS, which the source does not state. `ArctanWeight` formalizes the §3.2 w_arc weight for p = 1 as a `Weight C (π/2)`, truncated at zero persistence below the diagonal to meet the nonnegative interface and equal to w_arc on the closed upper half-plane, and the Corollary 11 w_arc line with constant 2C + √2·π/(2|σ|) against the finite matching cost and count-times-bottleneck. `RipsWeightedKernel` composes these bounds with the Rips bottleneck bound, and `CechWeightedKernel` with the same-label Čech bottleneck bound; both compositions are library results. `ArctanPersistenceImage` places the w_arc weight in the AE17 persistence image with the library constant 2C + 3·√(π/2)/σ; that arctan persistence image and its Rips and Čech consumers are library compositions, not attributed to KFH18. See [arctan persistence images and Čech consumers](cech-weighted-kernel-images.md). `WeightedKernelInjectivity` formalizes Proposition 6 for finitely supported signed measures (the case of eq. (3)) via linear independence of Gaussian kernel functions. `WeightedKernelIsometry` proves the Proposition 7 multiplication isometry on the open upper half-plane, using a generic scalar PSD kernel and nowhere-zero weight; source positivity implies nonvanishing and C₀-universality is not required by the direct completed-space proof. Its Gaussian and arctan specializations allow all real bandwidths, and its finite-diagram norm comparison with the existing full-plane embedding is a library derivation. No full-plane restriction isomorphism is claimed. The generic C₀-kernel/measure-embedding equivalence underlying Proposition 6 remains unformalized. The full-plane Gaussian finite-signed-measure and C₀ case is proved separately under [SFL11](#SFL11); its [weighted positive-measure consumer](gaussian-measure-universality.md) allows infinite original mass with finite weighted mass. It does not assert C₀ universality for the Gaussian restricted to the open half-plane or for a second-level Gaussian kernel. Assumption (W1), Proposition 8, Theorem 9, Corollary 12 remain not formalized. See [the arctan weight and Rips consumers](arctan-weight-rips-kernel.md). The §4.1.3 pixel/RKHS norm distinction is retained: no identification with `PersistenceImage` is claimed. The log-scale Rips-versus-Čech consumers are library compositions, not source theorems. See [weighted kernel embedding](weighted-kernel-embedding.md).
- **Additional formalized scope:** Natural-exponent total persistence and size-dependent finite-bar bounds for finite Rips and Čech diagrams are formalized. KFH18 Lemma 4's card-independent total-persistence estimate and assumption (W1) remain unformalized.
- **Native finite-measure extension:** `WeightedBoundaryTransportStability` proves the actual full-plane RKHS bound with constant `2*A + √2*B/|σ|` under native first-order boundary transport for arbitrary finite original Borel measures. The extended-valued estimate needs no moment; the real corollary and native same-mass quantization convergence use finite first diagonal moment. This is a library extension of the weighted-feature argument, not a literal KFH18 finite-diagram theorem. See [Gaussian stability for finite persistence measures](weighted-boundary-transport.md).
- **Rights/evidence:** profile **CC4**; p. 1 explicitly prints ©2018 Genki Kusano, Kenji Fukumizu and Yasuaki Hiraoka, CC-BY 4.0, and JMLR attribution URL. Code, data and any third-party figures need their own evidence if later reused; none are reproduced here.

<a id="CDSO13-v3"></a>
### CDSO13-v3 — metric-data persistence

- **Identity:** Frédéric Chazal; Vin de Silva; Steve Oudot. *Persistence stability for geometric complexes*. [arXiv:1207.3885v3](https://arxiv.org/abs/1207.3885v3), [full text](https://arxiv.org/html/1207.3885v3).
- **Manifestation/dates:** v3 submitted 2013-11-15, manuscript dated 2013-11-11; initial submission 2012-07-17. Related [publisher article](https://link.springer.com/article/10.1007/s10711-013-9937-z), DOI 10.1007/s10711-013-9937-z: Geometriae Dedicata 173, 193–214 (2014), online 2013-12-06, issue 2014-12. Full v3/VoR comparison remains unverified; the publisher preview establishes no CC grant.
- **Attribution evidence:** first-page author footnotes give email addresses only, not institutional affiliations; abstract metadata assigns Chazal/Oudot to INRIA Saclay and de Silva to Pomona College. These metadata affiliations are kept distinct from printed manuscript affiliations. No current affiliations checked.
- **Use/classification:** The [finite metric-input construction](rips-metric-stability.md) matches the Rips diameter threshold at nonnegative scales (§4.2.1). The maximum discrepancy has the identity-correspondence distortion formula from §4.2 for a nonempty finite labelled set. The same-label sublevel-diagram estimate is an independently proved consumer of finite-face stability, not an export of Lemma 4.3 or Theorem 5.2. Singleton value zero and empty negative-time stages follow the library's support-aware convention; the source's nonpositive-scale vertex remark is not used, and no full real-indexed convention equivalence is claimed. The [closed ambient Čech complex](cech-rips-sandwich.md) matches §4.2.3 with all of X as witnesses, and §4.2.2 for the intrinsic case; the Rips/Čech sandwich, value bounds and proper-space attainment are library extensions, since the source states no inclusion. The [same-label Čech displacement bounds](cech-displacement-stability.md) on values and diagrams are a library extension consistent with Theorem 5.6, since the Hausdorff distance of finite labelled images is at most the displacement; they are proved through finite-face stability and are not a Hausdorff export of Corollary 4.10 or Theorem 5.6. The [witness-space comparisons](cech-supnorm-witness.md) between §4.2.2 and §4.2.3 complexes for nested witness sets, and the ℓ∞ equality of Čech and doubled Rips complexes, are library extensions. The [log-scale Čech–Rips interleaving](cech-rips-interleaving.md) of homology modules with parameter log 2, and the radius-level factorizations Rips_r ⊆ Čech_r ⊆ Rips_{2r}, are library extensions built on the same Rips and §4.2.3 definitions; no source theorem is exported. The [different-label ambient Čech results](cech-hausdorff-stability.md) realize the fixed-witness relation mechanism of Lemma 4.9 and Corollary 4.10; transfer to infimum-radius filters without center attainment, arbitrary-ring interleavings, duplicate labels and full finite-diagram Hausdorff stability are library extensions. Finite ranges supply nearest points at the exact Hausdorff threshold. The ambient space stays fixed, and infinite targets appear only in finite-sample error bounds. The finite GH extension is described below. The [signed face vertex-map bridge](simplicial-vertex-maps.md) independently proves the arbitrary-map chain and homology functor used in §3 and a signed prism homotopy over arbitrary rings. The shifted natural transformation and canonical selector independence realize Proposition 3.3's global-selector/naturality/contiguity mechanism on the ordered chain model, for all real shifts. The arbitrary-ring coefficient theorem is a library generalization specializing to the source's fixed field; the explicit nonempty-face/add-only-empty convention preserves support. Native relation composition and canonical shifted homology composition realize Proposition 3.5's finite-witness and composed-selector mechanism, with explicit addition transport and the existing nonnegative-shift specialization. Numbered metric stability theorems remain separate. The Munkres proofs cited there were not directly audited for this bridge. Total-subrelation invariance realizes Proposition 3.4's shared-selector proof. The canonical interleaving from a native relation and its converse realizes §4.1 Proposition 4.2's deduction through diagonal containments; the two-relation constructor and arbitrary-Ring coefficients are supporting library extensions. These abstract statements use the existing transition maps. The [different-label Rips relation consumer](rips-metric-stability.md) supplies the Lemma 4.3 face-image mechanism from an explicit absolute pairwise distortion bound, deriving dY≤dX+ε directly rather than relying on the first printed distance comparison without its additive allowance. It constructs the canonical interleaving over arbitrary rings and a full finite-diagram bound through the existing different-grid constructible theorem; these are supplied-data/library extensions, not a Gromov–Hausdorff selection theorem or whole real H₀ convention identification. `RipsGromovHausdorff` connects finite metric spaces to mathlib’s optimal GH coupling through a closed ambient Hausdorff correspondence of distortion at most twice the Hausdorff error. It realizes the finite specialization of §4.2/Lemma 4.3’s mechanism and proves full sublevel-diagram bounds `dB ≤ 2 dGH`, ambient finite sampling and convergence to a fixed finite target. The enumeration/order/universe bridges and finite-sample comparison through a common possibly infinite target are library consequences. `RipsQTame` formalizes the Rips part of Proposition 5.1: finite nets and the canonical interleaving law factor each strict structure map through finite-dimensional homology for every totally bounded metric space. The infinite compact unit interval has q-tame homology and infinite-dimensional H₀ at zero. Isometric relabelling gives natural module isomorphisms independently of vertex orders. `RipsQTameDiagram` consumes the separately proved integer-content extraction to obtain locally finite decorated multiplicities, including essential deaths and exact Rips rectangle/tail counts. This construction does not claim a whole-real H₀ convention equivalence; finite-diagram compatibility and Rips-specific q-tame metric bounds are recorded below. The general arbitrary-module setting retains the finite-birth scope described in the persistence-measure entry.
- **Additional module scope:** `RipsHausdorffInterleaving` uses the §4.2/Lemma 4.3 correspondence mechanism for arbitrary isometric ambient images at finite Hausdorff distance, choosing near points with positive slack. It proves actual Rips homology interleavings above twice that distance and the resulting extended module-distance bound, over every ring and in every degree. Nonempty totally bounded images supply finiteness without closedness or completeness. The infinite open/closed interval fixture has zero module distance. The library retains its empty negative tail; the module interleaving alone does not assert the separately constructed decorated diagram or an infinite-space diagram bound. See [Hausdorff module stability](rips-hausdorff-interleaving.md).
- **Rights/evidence:** profile **AR**, v3 abstract license link/full-text banner; separate holder notice not established. Exact next step for text copying/AI input/reproduction: establish a licensed aligned manifestation or holder permission. This record supplies no universal reuse clearance.

<a id="CB14-v3"></a>
### CB14-v3 — real pfd interval decomposition (metadata inspected; primary comparison not made)

- **Identity/version:** William Crawley-Boevey. *Decomposition of pointwise finite-dimensional persistence modules*. [arXiv:1210.0819v3 metadata](https://arxiv.org/abs/1210.0819v3), revised 2014-07-29 (initial submission 2012-10-02; v2 2014-04-30). Related publication: *Journal of Algebra and Its Applications* 14(05), article 1550066 (2015), DOI [10.1142/S0219498815500668](https://doi.org/10.1142/S0219498815500668); [Crossref metadata](https://api.crossref.org/works/10.1142/S0219498815500668) records online publication 2015-03-17 and print publication 2015-06. The key identifies the 2014 arXiv version, not the journal publication year; exact version-to-publication alignment is not established here.
- **Use/classification:** The [real interval decomposition note](real-interval-decomposition.md) gives an original explanation from the Lean declarations and proofs of the real pfd interval-sum and finite-observation APIs. The attribution to Theorem 1.1 and the selected proof route, including compatible-lift Lemma 4.1, is retained from [#506](https://github.com/uda-lab/tda-lib/issues/506), not newly checked against the article text. The mathematical account is code/contract-based (digest-based); it does not claim a direct source match or full-proof comparison.
- **Evidence and rights:** Bibliographic and rights metadata were inspected 2026-10-30; the article body was not consulted. The exact arXiv v3 page links the [nonexclusive-distribution license](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html) (**AR**), which records a nonexclusive grant to arXiv and establishes no affirmative third-party article-text AI-input or reuse grant. The inspected Crossref response contains no license field; that absence supplies neither permission nor prohibition. No article text or figures are reproduced here.
- **Comparison state:** No comparison of `RealIntervalDecomposition.exists_interval_decomposition` (for `PModule.{u,0,u} k ℝ`), its finite-observation consumers or the selected proof route with the article text has been made, and none is claimed. The reason is the rights state above: no aligned licensed manifestation or specific permission is recorded for article-text input or primary full-proof review. The primary full-proof comparison requires one of those two bases to be recorded in this entry, together with exact version and hypothesis alignment; this entry records the comparison when made.

<a id="MN13"></a>
### MN13 — acyclic matchings and filtered Morse complexes

- **Identity/version:** Konstantin Mischaikow; Vidit Nanda. *Morse Theory for Filtrations and Efficient Computation of Persistent Homology*. Discrete & Computational Geometry 50, 330–353 (2013), DOI 10.1007/s00454-013-9529-6; received 2011-12-21, revised 2013-03-11, accepted 2013-06-27, published online 2013-07-27. Consulted manifestation: the [author-hosted PDF](https://people.maths.ox.ac.uk/nanda/source/DMPers-Final.pdf), which carries the journal running heads and DOI; Def. 2.1 (p. 332), the generating relation ≺ of the face order (p. 333), Def. 2.2 (p. 334), Def. 4.1 (p. 339), Thm. 4.3 with the grade function b (p. 340), §5.1 and §5.2 through the proof of Thm. 5.1 (pp. 341–345), the reduction step in the outline of the proof of Thm. 2.4 with eqs. (8)–(10) and Lemma 2.5 with its proof (pp. 335–336), and Prop. 4.4 with its proof (pp. 340–341).
- **Printed affiliations:** Mischaikow: Department of Mathematics and BioMaPS, Rutgers, The State University of New Jersey; Nanda: Department of Mathematics, The University of Pennsylvania (PDF p. 1). No current affiliations inferred.
- **Use/classification:** `TDA.Persistence.Morse.AcyclicMatching` specializes Def. 2.2 and Def. 4.1 to simplicial complexes with the standard incidence and to the sublevel frames of one filter function; the mappings are recorded under [existing declaration and proof mappings](#existing-declaration-and-proof-mappings). Thm. 4.3 is background for #1041 only. See [acyclic matchings for discrete Morse reduction](discrete-morse-matchings.md).
- **Rights/evidence:** **U**. The PDF is marked © Springer Science+Business Media New York 2013, and no CC grant was established. The generic Springer terms paragraph above applies; author hosting alone does not resolve AI input, quotation or redistribution. The consulted PDF was re-inspected on 2026-11-22 for the identity, dates, affiliations and the definitions and theorems listed above. The repository supplies original proofs and mathematical summaries; no source prose or figures are reproduced.
- **Recorded review actions:** On 2026-11-22, reviewer sessions generated by Claude Code posted review comments that report reading the author-hosted PDF; [#1153](https://github.com/uda-lab/tda-lib/issues/1153) summarizes them as re-reading and rendering pages 330–345. On #1068 ([comment 7079853085](https://github.com/uda-lab/tda-lib/pull/1068#issuecomment-7079853085)) the reviewer re-read the PDF and checked the bibliographic data, the printed affiliations on p. 1 and the page locations of Def. 2.1 (p. 332) to Thm. 4.3 and the grade function b (p. 340). On #1072 ([comment 7081025109](https://github.com/uda-lab/tda-lib/pull/1072#issuecomment-7081025109), [comment 7081156808](https://github.com/uda-lab/tda-lib/pull/1072#issuecomment-7081156808)) the reviewer checked §5 against the PDF (pp. 341–345; the first comment also states that §5.2 runs into p. 346). On #1073 ([comment 7081728964](https://github.com/uda-lab/tda-lib/pull/1073#issuecomment-7081728964), [comment 7081876809](https://github.com/uda-lab/tda-lib/pull/1073#issuecomment-7081876809)) a read-only Claude Code subagent rendered pp. 335–336 and 339–341 of the PDF and read the displays there.
- **Basis of that processing:** The basis for this automated processing of the PDF, AI-assisted reading and rendering under profile **U**, is unverified: no holder permission, aligned licensed manifestation or applicable legal basis is recorded for it. This is recorded as a separate fact from the review actions above.
- **Manifestations:** The consulted manifestation is the author-hosted PDF linked above. The Oxford accepted manuscript named in the owner ruling on #1153 ([comment 7155396562](https://github.com/uda-lab/tda-lib/issues/1153#issuecomment-7155396562)) is a distinct manifestation; its identifier, version and license are not recorded here, and it is not equated with the author-hosted PDF. An alternative manifestation is used prospectively only once both its passage equivalence with the consulted passages and the intended use are verified (same ruling).

## Sources for the next directions and historical comparisons

The following manifestations were inspected for bibliography, attribution and selected
scope only. They are preparation/background sources; this register does not certify a
new Lean theorem or a complete mathematical review of these papers.

<a id="BBK20-VoR"></a>
### BBK20-VoR — complexity of the interleaving distance

- **Identity/version:** Håvard Bakke Bjerkevik; Magnus Bakke Botnan; Michael Kerber.
  *Computing the Interleaving Distance is NP-Hard*. *Foundations of Computational Mathematics*
  **20**(5), 1237–1271 (October 2020), published online 2019-11-11.
  [Journal version of record](https://doi.org/10.1007/s10208-019-09442-y).
- **Use/classification:** Source-based comparison for
  [#1647](https://github.com/uda-lab/tda-lib/issues/1647)
  against the journal version of record. Its §3.3 and Theorems 1–2 and 5 (pp. 1240–1254),
  with Lemmas 5–8 (pp. 1252–1253), describe the finite-presentation input, the CI reduction,
  the 1/3 distance gap and the direct-sum staircase argument. The library specializes this
  route to F₂, rational grades in ℝ², and staircase families with equal positive slot counts
  through the literal declarations `TDA.Persistence.InterleavingComplexity.compress`,
  `TDA.Persistence.InterleavingComplexity.expand`,
  `TDA.Persistence.InterleavingComplexity.family_iff`,
  `TDA.Persistence.InterleavingComplexity.atRadius_iff` and
  `TDA.Persistence.InterleavingComplexity.gap`, followed by the wire promise reduction
  in `frontier/TDAFrontier/Persistence/InterleavingComplexity/Hardness.lean`.
  Theorem 3 (p. 1251) is the 1-interleaving NP-completeness result; its literal targets are
  `TDA.Persistence.InterleavingComplexity.one_mem_NP` and
  `TDA.Persistence.InterleavingComplexity.one_npComplete`, with rational-coordinate wire input
  and a finite certificate. Theorem 4 (p. 1251) uses the one-sided bound
  `dI ≤ r ≤ c·dI` for `1 ≤ c < 3`; its encoded promise specialization is recorded by
  `TDA.Persistence.InterleavingComplexity.distancePromise_npHard`,
  `TDA.Persistence.InterleavingComplexity.estimateCutoff_poly`,
  `TDA.Persistence.InterleavingComplexity.estimator_separates` and
  `TDA.Persistence.InterleavingComplexity.estimator_implies_P_eq_NP`. These comparisons are
  bound to `develop` commit
  `8b49e22454deed1975b925c5442d891cf5702a4f`; the per-claim table and limitations are on
  Issue #1647. The journal labels the decision and approximation results Theorems 3 and 4,
  but does not establish that they are the parent’s unverified arXiv Theorems 7 and 8.
  No cross-edition theorem-number mapping is claimed. The direct-sum matrix equivalence is
  proved by `compress` and `expand`; journal §4.2 and Lemmas 5–8 give that construction. The
  finite-upset cost result in #1412 covers the directed support costs and is not its proof.
- **Rights/evidence:** **CC4**. The article's
  [Crossref record](https://api.crossref.org/works/10.1007/s10208-019-09442-y), checked on
  2026-12-27 UTC, lists [CC BY 4.0](https://creativecommons.org/licenses/by/4.0) for
  `content-version: vor`, with `start` at `2019-11-11T00:00:00Z` and `delay-in-days: 0`.
  It also lists a separate `tdm` entry with the same license URL, start and delay.
  The CC4 conditions above apply to reading, local copies and research processing of the
  licensed version of record. Retain attribution, the license link and applicable notices,
  and indicate changes when adapting licensed material. Third-party rights and service terms
  remain to be established for any use that depends on them. The publisher's
  [journal article page](https://link.springer.com/article/10.1007/s10208-019-09442-y) and
  [version-of-record PDF](https://link.springer.com/content/pdf/10.1007/s10208-019-09442-y.pdf)
  display the article-specific CC BY 4.0 notice. The comparison used both publisher routes for
  this DOI.

<a id="FG10"></a>
### FG10 — boundary transport

- **Identity:** Alessio Figalli; Nicola Gigli. *A new transportation distance between non-negative measures, with applications to gradients flows with Dirichlet boundary conditions* (the consulted manuscript prints “gradients”). [CVGMT record and manuscript](https://cvgmt.sns.it/paper/488/); [institutional publication record](https://www.math.sissa.it/publication/new-transportation-distance-between-non-negative-measures-applications-gradients-flows/index.html), DOI [10.1016/j.matpur.2009.11.005](https://doi.org/10.1016/j.matpur.2009.11.005), J. Math. Pures Appl. 94, 107–130 (2010).
- **Manifestation/dates:** CVGMT-hosted 28-page manuscript, unnumbered; its accepted/VoR status and upload date are not established. CVGMT record created 2009-11-10; this is evidence of a record date, not a verified earliest dissemination date. Publication year 2010 is independently recorded; precise first-public/publication dates remain unresolved.
- **Printed affiliations:** Figalli: previous École Polytechnique, CMLS; manuscript-current University of Texas at Austin. Gigli: Université de Bordeaux (p. 1 footnotes). These are manuscript-era labels.
- **Use/classification:** Prior boundary transport: Problem 1.1 uses a bounded open Euclidean domain with quadratic Euclidean cost; Lemma 2.1 and Theorem 2.2 give measure gluing and distance laws there. The library's [finite occurrence matching laws](finite-first-order-matching.md#distance-laws-and-zero-cost) are proved independently. This manuscript does not itself establish the later upper-half-plane, general-p or L∞ theory; no Lean measure-coupling result is attributed to it.
- **Rights/evidence:** profile **U**. No explicit third-party reuse license or rights-holder notice was established in the inspected manuscript/record. Author hosting does not settle local copying, quotation, AI input or redistribution. Exact next step: clarify the manuscript's reuse terms with its rights holder, or identify an explicitly licensed equivalent manifestation; no equivalent licensed version is verified here.

<a id="OH17-v2"></a>
### OH17-v2 — linear learning and inverse analysis

- **Identity:** Ippei Obayashi; Yasuaki Hiraoka. *Persistence Diagrams with Linear Machine Learning Models*. [arXiv:1706.10082v2](https://arxiv.org/abs/1706.10082v2).
- **Manifestation/dates:** v2, 2017-07-06; initial submission 2017-06-30. [Full text](https://arxiv.org/html/1706.10082v2) contains placeholder journal/acceptance fields; those are not publication evidence. The related [journal VoR](https://link.springer.com/article/10.1007/s41468-018-0013-5), *Persistence diagrams with linear machine learning models*, has **Ippei Obayashi; Yasuaki Hiraoka; Masao Kimura**, in that order: Journal of Applied and Computational Topology 1(3–4), 421–449 (2018), DOI 10.1007/s41468-018-0013-5, online 2018-05-05, print 2018-06 ([Crossref metadata](https://api.crossref.org/works/10.1007/s41468-018-0013-5)). This three-author VoR is a separate manifestation; the consulted v2 remains the two-author preprint. “Obayashi–Hiraoka” attribution is not transferred to the VoR, and v2/VoR statement alignment remains unverified.
- **Printed affiliations:** both Advanced Institute for Materials Research (WPI-AIMR), Tohoku University; Hiraoka also Center for Materials research by Information Integration (CMI2), MaDIS, National Institute for Materials Science (NIMS) (v2 author block). No Japanese name spelling or current affiliation is inferred.
- **Use/classification:** #227 direction 2, attribution/background for combining PI with linear models and inverse analysis (§2.4–2.6, §3); cycle reconstruction and linear-learning applications remain separate future scope. No current Lean consumer.
- **Rights/evidence:** profile **AR**, v2 abstract license link and full-text banner. Separate copyright-holder notice not established. The related VoR’s Crossref `tdm`/`vor` entries link Springer terms, not a CC license; the publisher preview identifies no CC grant. Exact next step for text copying/AI input: establish an explicitly licensed aligned manifestation or clarify holder permission; the identified VoR is not a verified licensed alternative.

<a id="MW16-v2"></a>
### MW16-v2 — categorical Mapper approximation

- **Identity:** Elizabeth Munch; Bei Wang. *Convergence between Categorical Representations of Reeb Space and Mapper*. [arXiv:1512.04108v2](https://arxiv.org/abs/1512.04108v2), [full text](https://arxiv.org/html/1512.04108v2).
- **Manifestation/dates:** v2, 2016-04-12; initial submission 2015-12-13. Related [SoCG 2016 article](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2016.53), DOI 10.4230/LIPIcs.SoCG.2016.53, published 2016-06-10, 53:1–53:16.
- **Printed affiliations:** Munch: Mathematics and Statistics, University at Albany–SUNY; Wang: Scientific Computing and Imaging Institute, University of Utah (v2 p. 1).
- **Use/classification:** Theorem 4.1, Lemma 7.1 and Corollary 8.1 supply the categorical Mapper colimit, resolution estimate and convergence contracts specialized to the real interval basis and finite graph-PL input. `categoricalMapperData` retains all cover-intersection components; its assembly colimit, interval-cosheaf and finite-constructibility proofs feed the existing finite reconstruction equivalence. The geometric comparison uses the graph-PL Reeb quotient and the maximum full width of retained bounded open intervals, with coverage only of the attained range. The same interval-basis argument is extended to constructible ℝ-spaces in universe zero, without Hausdorffness, with the actual Reeb quotient as endpoint through [DMP15-v1](#DMP15-v1) Theorem 3.17 and finiteness from the constructible path-component cosheaf; this is a library extension, not the full higher-dimensional source theorem. Ordinary Mapper identification and higher-dimensional Reeb-space approximation are outside this result. See [categorical Mapper approximation](mapper-reeb-approximation.md).
- **Rights/evidence:** v2 **AR** (full-text license banner). The separate SoCG manifestation is explicitly [CC-BY 3.0](https://creativecommons.org/licenses/by/3.0/) on its publisher landing page, with ©Elizabeth Munch and Bei Wang on p. 1. It is an available alternative requiring attribution, license identification and indication of changes; theorem/hypothesis/numbering alignment with v2 remains to be checked before substitution. Do not transfer its license to v2.

<a id="B15"></a>
### B15 — landscapes (background)

- **Identity:** Peter Bubenik. *Statistical Topological Data Analysis using Persistence Landscapes*. [JMLR 16(3), 77–102 (2015)](https://jmlr.org/papers/v16/bubenik15a.html), [article PDF](https://jmlr.org/papers/volume16/bubenik15a/bubenik15a.pdf).
- **Manifestation/dates:** JMLR article, published 2015-01 (p. 1); initial [arXiv:1207.6437](https://arxiv.org/abs/1207.6437) submission 2012-07-27. ArXiv v4 includes two examples absent from the journal article, per its version notice. No journal DOI established here.
- **Printed affiliation:** Mathematics, Cleveland State University (article p. 1).
- **Use/classification:** #227 direction 2 historical comparison: nonlinear order-statistic landscapes in a Banach space, not the PI additive surface/pixel theorem. No current Lean consumer or landscape implementation commitment.
- **Rights/evidence:** ©2015 Peter Bubenik (p. 1). [JMLR author policy, Publication](https://jmlr.org/author-info.html) states a public CC-by grant and author-retained copyright, but the inspected article does not specify a CC version. Profile **U** for version-specific reuse: clarify the applicable license version with JMLR/holder before claiming CC4 permissions or sending article text as AI input. No figures/code are reproduced.

<a id="RHBK15-v1"></a>
### RHBK15-v1 — scale-space kernel (background)

- **Identity:** Jan Reininghaus; Stefan Huber; Ulrich Bauer; Roland Kwitt. *A Stable Multi-Scale Kernel for Topological Machine Learning*. [arXiv:1412.6821v1](https://arxiv.org/abs/1412.6821v1), [full text](https://arxiv.org/html/1412.6821v1).
- **Manifestation/dates:** v1/initial submission 2014-12-21. Related CVPR publication DOI [10.1109/CVPR.2015.7299106](https://doi.org/10.1109/CVPR.2015.7299106), pp. 4741–4748: [IEEE-deposited Crossref metadata](https://api.crossref.org/works/10.1109/CVPR.2015.7299106) gives print 2015-06, while the [ISTA institutional record](https://research-explorer.ista.ac.at/record/1483) gives Date Published 2015-10-14. These are distinct metadata fields, not a verified first-online date. Publisher retrieval, license and edition differences remain unresolved.
- **Printed affiliations:** Reininghaus/Huber: IST Austria; Bauer: IST Austria, TU München; Kwitt: University of Salzburg, Austria (v1 p. 1; the PDF, unlike extracted HTML, clearly groups Reininghaus and Huber).
- **Use/classification:** #227 direction 2 historical comparison, §4 signed reflected-Gaussian scale-space kernel and its stability. It is distinct from a nonnegative weighted PI surface and pixel vector. No current Lean consumer. No single overall invention claim is made: the PI article also acknowledges size-function surface predecessors; those papers are not independently used by this library and are not silently treated as inspected sources.
- **Rights/evidence:** profile **AR**, v1 abstract license link/full-text banner; separate holder notice not established. Exact next step for text copying/AI input: inspect the published license and alignment, or clarify holder permission. No source code/data license is inferred from the paper.

<a id="Crainic-0403266v1"></a>
### Crainic-0403266v1 — perturbation lemma (background; after-the-fact record)

- **Identity:** M. Crainic. *On the perturbation lemma, and deformations*. [arXiv:math/0403266v1](https://arxiv.org/abs/math/0403266v1). The author, title and identifier are recorded from the drafting session's own record of what was fetched; the handling below follows the owner decision of 2026-11-23 stated in #1094. No metadata or text of the source was fetched for this entry. At develop `8820644` this repository names none of them; the References of `TauCeti/Algebra/Homology/Contraction/Linear/Basic.lean` at TauCeti `25bd01c` cite the same author and title, without an identifier or version.
- **Use/classification:** **background**; no theorem, definition or proof is attributed to it. On 2026-11-22, while the contract of #1074 (unit 1 of #1041) was being drafted, an agent fetched the PDF of this exact version and converted it to text locally. At develop `8820644`, no declaration, proof, docstring or document of the library depends on, quotes or paraphrases that text. `TDA.Persistence.Morse.FilteredContraction` (#1074, PR #1075) and its part of [unit cancellation of a filtered chain complex](discrete-morse-cancellation.md#filtered-contractions-and-their-composition) were written from the library's own derivation, and the reviewer of #1074's contract reported to the drafting session, in a report not recorded on GitHub, that the contract does not depend on the article. At develop `8820644`, `TDA/` and `docs/` contained no mention of the author, the identifier or the phrase “perturbation lemma” (case-insensitive search). Like [BE-1312.1231](#BE-1312.1231) and unlike the entries of this section that were inspected, this manifestation was not inspected for this register.
- **Rights/evidence:** profile **U**; this is an after-the-fact record of a process deviation. The arXiv license recorded for this version at the time of the fetch was `assumed-1991-2003`, not a license link identifying the nonexclusive distribution grant that profile **AR** requires; that grant alone would not have authorized these acts either. The fetch and text conversion made local copies and processed the article text with AI assistance. No holder permission, aligned licensed manifestation or concrete applicable legal basis for those acts was established beforehand, and the source was not in this register, so the acts were outside what this register's policy establishes. No clearance is claimed. On 2026-11-23 the local PDF, the extracted text and the fetch tool's cached copy of the PDF were deleted from the working environment. Nothing from the article had been committed to the repository at develop `8820644`, and nothing from it was posted to GitHub. Any further use follows the existing rule of [rights profiles and intended acts](#rights-profiles-and-intended-acts): establish the basis and the register entry before fetching or processing the article.

<a id="BE-1312.1231"></a>
### BE-1312.1231 — collapsing theorem and closed α cells (background; not consulted for the collapse work; reported v3 comparison for #1077)

- **Identity/version:** authors with the surnames Bauer and Edelsbrunner, as cited in the body of #1044 ("Bauer–Edelsbrunner collapsing theorem"), [arXiv:1312.1231](https://arxiv.org/abs/1312.1231); the citation names no version. The review of #1077 names version v3 and links [arXiv:1312.1231v3 §3](https://arxiv.org/html/1312.1231v3#S3), and the module docstring that #1077 added to `TDA.Filtration.Alpha` gave the title *The Morse Theory of Čech and Delaunay Complexes*; neither was verified for this entry. Authors' full names and dates are not recorded here (unresolved); no metadata or text of this manifestation was fetched for this entry, and, like [Crainic-0403266v1](#Crainic-0403266v1) and unlike the entries of this section that were inspected, it was not inspected for this register.
- **Use/classification:** **background**. #1044 names the Čech → Delaunay–Čech → α part of this collapsing theorem, with the source's general-position hypotheses, as a later general target, and #1060 cites its §5 for a general-position producer. `TDA.Simplicial.Collapse` and `TDA.Filtration.AlphaCollapseExamples` verify one Čech-to-α collapse on the exact obtuse triangle by library arguments; no theorem, definition, hypothesis or proof is attributed to the source, and no comparison with it is recorded for this collapse work.
- **Reported comparison for the α filtration (#1077):** This use is separate from the collapse work above. On 2026-11-22 the independent review of PR #1077 at head `11fdb1a`, signed “Reviewed-by: codex-gpt-6.2-sol-high / 01a20478-3789-70b0-9c45-f17cfdd558ea” ([comment 7083708112](https://github.com/uda-lab/tda-lib/pull/1077#issuecomment-7083708112)), reported a source-based comparison: it reported reading v3 §3, equations (3)–(5), (8), and Lemma 3.1. It reported that the Lean code uses `r = √t` and the all-sites specialization of the radius lemma, and that the abstract nerve of the governing issue retains degenerate faces, consistent with this source. The section “Source correspondence” of the body of #1077 describes the same correspondence for `TDA.Filtration.Alpha`. The comparison is recorded as reported; this register has not verified it. No numbered result is attributed to the source in the library's docstrings: `TDA.Filtration.Alpha` describes its definitions and theorems in their own terms and cites the source as **background**.
- **Rights/evidence:** unresolved; the license of no version was inspected. The basis for the automated processing reported by the #1077 review, an AI reviewer session (Codex GPT-6.2-Sol high, read-only, as the body of #1077 lists it) reading v3, is unverified: no license of v3, holder permission or other basis for it is recorded. The entry records bibliographic identification and the reported comparison only; no source prose or figures are reproduced or summarized.

<a id="EO-2018-J-06"></a>
### EO-2018-J-06 — restricted closed cells (background; reported inspection for #1077)

- **Identity/version:** authors with the surnames Edelsbrunner and Ölsböck, as cited in the review and the body of #1077, linked there as [Edelsbrunner–Ölsböck](https://pub.ista.ac.at/~edels/Papers/2018-J-06-HolesDependences.pdf); the key is the file name of that link. Title, authors' full names, version, venue and dates are not recorded here (unresolved); no metadata or text of this manifestation was fetched for this entry, and it was not inspected for this register.
- **Use/classification:** **background**. On 2026-11-22 the review of PR #1077 ([comment 7083708112](https://github.com/uda-lab/tda-lib/pull/1077#issuecomment-7083708112), the same review as in [BE-1312.1231](#BE-1312.1231)) reported that it inspected §5 of this PDF, including the rendered page 11 closed intersection, and that the geometric realization there assumes general position. The section “Source correspondence” of the body of #1077 cites its §5, equation (11), beside the restricted closed cells of `TDA.Filtration.Alpha`. The inspection is recorded as reported; this register has not verified it. No theorem, definition, hypothesis or proof is attributed to the source.
- **Rights/evidence:** unresolved; no license or rights notice of this PDF was inspected. The basis for the automated processing reported by the #1077 review, an AI reviewer session reading and rendering the PDF, is unverified: no holder permission or other basis for it is recorded. The entry records bibliographic identification and the reported inspection only; no source prose or figures are reproduced or summarized.

<a id="BKRR-2203.03571"></a>
### BKRR-2203.03571 — α–Čech comparison (prior work cited by #1118; version and comparison mode unknown)

- **Identity/version:** cited by the initials “BKRR” in the body of PR #1118 (“BKRR, Theorem 3.9”), linked there as [arXiv:2203.03571](https://arxiv.org/pdf/2203.03571#page=23); the citation names no version. The governing issues expand the initials as Bauer–Kerber–Roll–Rolle: [#1043](https://github.com/uda-lab/tda-lib/issues/1043) with the title *A Unified View on the Functorial Nerve Theorem and its Variations* and [#1064](https://github.com/uda-lab/tda-lib/issues/1064) without a title; neither was verified for this entry. Authors' full names, version and dates are not recorded here (unresolved); no metadata or text of this manifestation was fetched for this entry, and it was not inspected for this register.
- **Use/classification:** **background**, as prior work. The section “Source ↔ Lean correspondence” of the body of #1118 cites its Theorem 3.9 before describing the route implemented there. #1043 names it as the primary reference for the comparison mechanism, and #1064 cites its §3 for the larger comparison and calls the thickening statement an independent proof route. Which arXiv version was read for these citations, and whether and in what mode any comparison was made, is not recorded (unknown). No theorem, definition, hypothesis or proof of the library is attributed to it. The implemented proof is a library derivation, recorded in the [mapping bullet](#existing-declaration-and-proof-mappings) for `TDA.Persistence.alphaCechIso`.
- **Rights/evidence:** unresolved; the license of no version was inspected. The entry records bibliographic identification only; no source prose or figures are reproduced or summarized.

<a id="sheaf-roadmap-1170"></a>
### Sheaf-distance roadmap sources (#1166, #1170) — four exact manifestations; background only

Registered under #1170, parent #1166. The catalogue records below come from #1170 (verified 2026-11-25 JST there); this entry fetched, opened and read no article, abstract page or PDF, and no article text was passed to any service. Titles and full author names are not recorded here (unresolved). The "Topic" is the roadmap topic stated in #1170, not a statement attributed to the source.

| Key | Exact manifestation | Topic for the roadmap | Rights profile | Actual use |
|---|---|---|---|---|
| <a id="KS-1705.00955v6"></a>KS-1705.00955v6 | Kashiwara–Schapira, [arXiv:1705.00955v6](https://arxiv.org/abs/1705.00955v6) | Convolution distance and direct-image stability | **AR** | Roadmap background for #1166 |
| <a id="BP-1902.09933v3"></a>BP-1902.09933v3 | Berkouk–Petit, [arXiv:1902.09933v3](https://arxiv.org/abs/1902.09933v3) | Ephemeral modules and distance comparison | **AR** | Roadmap background for #1166 |
| <a id="BG-1805.09694v4"></a>BG-1805.09694v4 | Berkouk–Ginot, [arXiv:1805.09694v4](https://arxiv.org/abs/1805.09694v4) | Derived barcode isometry | **AR** | Roadmap background for #1166 |
| <a id="BGO-1907.09759v1"></a>BGO-1907.09759v1 | Berkouk–Ginot–Oudot, [arXiv:1907.09759v1](https://arxiv.org/abs/1907.09759v1) | Level-set persistence and Mayer–Vietoris systems | **AR** | Roadmap background for #1166 |

- **Rights/evidence:** each of the four versions displays the [nonexclusive distribution grant to arXiv](https://arxiv.org/licenses/nonexclusive-distrib/1.0/license.html), profile **AR**, as recorded in #1170. A separate holder notice and a separately licensed aligned manifestation are not established. The AR conditions apply: the grant alone does not authorize third-party text copying, quotation, article uploads or AI processing, or redistribution.
- **Actual use:** roadmap background for #1166 only. No mathematical comparison with any of the four has been verified, no theorem, definition, hypothesis or proof of the library is attributed to them, and no source text was processed for this entry. The register contains metadata, links and this summary; no source prose or figures are reproduced.
- **Normed-band convolution and KS-1705.00955v6:** `TDA.Sheaf.NormedBandConvolution` and its `Product`, `Witness` and `Specialization` modules identify the band functor `NormedBand.T` with convolution by the constant sheaf on a closed ball in the library's own convention (`NormedBand.bandIsoConvolutionPlus`, `NormedBand.convolutionCompPlus`, `NormedBand.convolutionWitnessEquiv`) and give convolution witnesses between direct images (`NormedBand.convolutionDirectImageWitness`, `NormedBand.convolutionProperSupportDirectImageWitness`). These are library results. No alignment of this convention or of these direct-image stability statements with the convention and statements of KS-1705.00955v6 has been made, and none is claimed. The reason is the AR profile and the policy below: no basis for the intended use of the article text is recorded. An alignment requires, as that policy states, support for the intended act recorded in this entry, verification that the source actually contains the needed statement or argument with its exact version and hypotheses, and the repository owner's authorization of the step; this entry records the alignment when made.
- **Version-unidentified excerpts:** the initial roadmap pass met indexed article-body excerpts in search results before this registration. They are not assigned to any of the four versions, because no evidence identifies their version, and they are not used: nothing in the library, the roadmap or #1170 depends on them.
- **Policy for further use (owner decision of 2026-11-26 on #1170, applied by #1183–#1187 and #1192):** before passing article text to an AI service or basing a proof on a particular version, record support for the intended act and verify that the source actually contains the needed statement or argument, with its exact version and hypotheses. Access, an arXiv distribution grant or a differently scoped CC BY paper is not sufficient evidence. Where no basis is established, the dependent comparison waits for one, and independent mathematical or Mathlib work continues. Any paper-based proof records the exact source and the supported use here first.
- **Candidate, not verified:** #1170 names Berkouk's CC BY 4.0 Cambridge paper on the sheaf-function correspondence ([doi:10.1017/fms.2023.115](https://doi.org/10.1017/fms.2023.115)) as a candidate for foundational background. It is not a verified replacement for any of the four papers, and its license and alignment with any of them have not been checked for this register.

<a id="Obayashi18-VoR"></a>
### Obayashi18-VoR — volume-optimal cycles, journal version of record (background; metadata only)

- **Identity/version:** Ippei Obayashi (sole author in the record). *Volume-Optimal Cycle:
  Tightest Representative Cycle of a Generator in Persistent Homology*. *SIAM Journal on
  Applied Algebra and Geometry* **2**(4), 508–534 (2018), DOI
  [10.1137/17m1159439](https://doi.org/10.1137/17m1159439)
  ([Crossref record](https://api.crossref.org/works/10.1137/17m1159439)). This entry is for
  the journal version of record. The title is kept as the record gives it; it differs from the
  title of [Obayashi17-1712.05103](#Obayashi17-1712.05103), and the two are not harmonized.
- **Manifestation/dates:** The Crossref record gives the print date (`published-print`,
  `issued`) 2018-01 and the online date (`published-online`) 2018-10-23; both are recorded as
  given, the year is 2018, and which date is the first public availability is unresolved.
  Errata: the record has no `update-to` or `updated-by` field; no update is linked from the
  record; not an exhaustive errata search.
- **Use/classification:** **background**; no theorem, definition or proof of the library is
  attributed to it. No agent opens its text (profile **U**); a comparison that needs this
  manifestation stays digest-based with the primary-source comparison outstanding
  (`lean-review-routing` § Source beats digest).
- **Rights/evidence:** **U**. The Crossref record has no `license` field; its only `link`
  entry, for the version of record, is marked for similarity checking. The
  [OpenAlex record](https://api.openalex.org/works/doi:10.1137/17m1159439) lists `cc-by` for
  the published version. That value is OpenAlex's own; the publisher's Crossref deposit
  carries no license field. This conflict is unresolved and is not resolved by opening the
  article. Metadata records inspected 2026-12-25 JST; no article text was opened, and no
  source prose or figures are reproduced.

<a id="Obayashi17-1712.05103"></a>
### Obayashi17-1712.05103 — volume optimal cycles, arXiv preprint (background; metadata only)

- **Identity/version:** creator Obayashi, Ippei. *Volume Optimal Cycle: Tightest
  representative cycle of a generator on persistent homology*. arXiv 1712.05103, DOI
  [10.48550/arxiv.1712.05103](https://doi.org/10.48550/arxiv.1712.05103)
  ([DataCite record](https://api.datacite.org/dois/10.48550/arxiv.1712.05103)), publication
  year 2017, record `version` 1. The title is kept as the record gives it; it differs from the
  title of [Obayashi18-VoR](#Obayashi18-VoR) in hyphenation, capitalization and its final
  words, and the two are not harmonized.
- **Manifestation/dates:** DataCite gives Submitted 2017-12-14T06:24:19Z (v1) and Updated
  2017-12-15T01:04:01Z (v1). Later versions and their dates are unresolved. Neither the
  Crossref record of [Obayashi18-VoR](#Obayashi18-VoR) (empty `relation`) nor the DataCite
  record (empty `relatedIdentifiers`) relates the two manifestations. The relation is
  recorded in the Crossref record of [Obayashi23-VoR](#Obayashi23-VoR): its reference
  `119_CR26` contains "Preprint version of Obayashi (2018), arXiv:1712.05103" and carries
  DOI 10.1137/17M1159439 with `doi-asserted-by` `crossref` (a Crossref match, not a publisher
  assertion). The OpenAlex record of Obayashi18-VoR also lists arXiv 1712.05103
  as a `submittedVersion` location. Statement alignment of the two manifestations is
  unverified. Errata: the DataCite record lists no related identifier; later versions are
  unresolved; not an exhaustive errata search.
- **Use/classification:** **background**; no theorem, definition or proof of the library is
  attributed to it. No agent opens its text (profile **AR**).
- **Rights/evidence:** **AR** on DataCite metadata only, not on the exact version's license
  link or banner that the profile table names. Recorded as: DataCite version 1 (submitted
  2017-12-14), rights "arXiv.org perpetual, non-exclusive license" with URI
  `http://arxiv.org/licenses/nonexclusive-distrib/1.0/`, on the DOI without a version suffix;
  later versions and per-version grants unresolved; the arXiv license banner of an exact
  version was not inspected. The AR conditions of the profile table apply. Metadata record
  inspected 2026-12-25 JST; no article text was opened, and no source prose or figures are
  reproduced.

<a id="Obayashi23-VoR"></a>
### Obayashi23-VoR — stable and optimal volumes (background; CC4; #1984/#1985)

- **Identity/version:** Ippei Obayashi (sole author in the record; ORCID
  [0000-0002-7207-7280](https://orcid.org/0000-0002-7207-7280), recorded as not
  authenticated). *Stable volumes for persistent homology*. *Journal of Applied and
  Computational Topology* **7**(4), 671–706 (2023), DOI
  [10.1007/s41468-023-00119-8](https://doi.org/10.1007/s41468-023-00119-8)
  ([Crossref record](https://api.crossref.org/works/10.1007/s41468-023-00119-8)). This entry
  is for the journal version of record.
- **Manifestation/dates:** Crossref gives issued and published-online dates of 2023-05-04
  and published-print 2023-12. The article history gives received 29 January 2022, revised
  16 March 2023, accepted 28 March 2023 and first online 4 May 2023. Crossref has no
  update-to or updated-by field and links no update; this is not an exhaustive errata
  search.
- **Use/classification:** **background and source comparison for Issues #1984 and #1985**; the
  library's definition and proofs are its own. The library attributes no theorem, definition
  or proof to this source. The following is an original summary in the library's own wording.
  Pages are the journal's printed pages. In Condition 1, n ≥ 2 and X is a simplicial complex in R^n,
  every simplex of dimension below n is a face of an n-simplex, and |X| is contractible
  (§2.4, p. 679).

  <table>
  <thead>
  <tr><th>Notion</th><th>Definition, setting and claims in the version of record</th></tr>
  </thead>
  <tbody>
  <tr>
  <td>Persistent volume</td>
  <td>No separate notion with this name or definition was located in the article text
  (pp. 671–703, §§1–9) or reference list (pp. 704–706). Section 2.3 instead defines an
  optimal volume and names its boundary a volume-optimal cycle (p. 679, Eq. 10).</td>
  </tr>
  <tr>
  <td>Optimal volume</td>
  <td>
  A finite simplicial complex is filtered by an order with levels: the total order respects
  faces and the real-valued level function is nondecreasing along that order. Its ordered
  prefixes form a filtration, and the interval decomposition supplies the birth/death
  simplex pair (Definition 2, §2.2, p. 678). For a finite-death pair of homology degree p over a
  coefficient field, §2.3 minimizes the number of nonzero
  coefficients in a chain whose death-simplex coefficient is one and whose other possible
  support lies among intervening (p+1)-simplices. Its
  boundary vanishes on the intervening p-simplices and has nonzero coefficient at the birth
  simplex (p. 679, Eq. 10). The article attributes its definition and Theorem B's relations
  to Obayashi (2018). The bibliography identifies
  the cited work as <i>Volume-optimal cycle: Tightest representative cycle of a generator
  in persistent homology</i>, SIAM J. Appl. Algebra Geom. 2(4), 508–534 (2018)
  (pp. 679, 705).
  <br><br>
  Under Condition 1, n ≥ 2 and coefficients Z/2Z, Theorems C–D state that (n−1)-dimensional
  pairs have finite death and a unique optimal volume, and that distinct optimal volumes
  are disjoint or nested (p. 680). The article attributes those results to Schweinhart
  (2015) and Obayashi (2018). Its bibliography identifies Schweinhart's cited work as
  <i>Statistical topology of embedded graphs</i>, PhD thesis, Princeton University (2015)
  (pp. 680, 706). Theorem E identifies the volumes with descendant sets in persistence
  trees (p. 681). A proof note there points to Alexander duality and additional cited
  material. The p. 681 proof note says Alexander duality is used and refers to Appendix A
  in the article's citation “(Obayashi 2017)” for discussion; note 8 says that appendix is
  omitted from Obayashi (2018).
  </td>
  </tr>
  <tr>
  <td>Volume-optimal cycle</td>
  <td>Section 2.3 names the boundary of an optimal volume as its associated cycle. Theorem B
  says it is not yet a cycle strictly before the birth simplex but is a cycle by that simplex;
  it is not yet a boundary strictly before the death simplex but is a boundary by that
  simplex (p. 679, Theorem B, Eqs. 11–14). The article attributes these relations to
  Obayashi (2018), and gives no proof alongside the statement.</td>
  </tr>
  <tr>
  <td>Stable volume</td>
  <td>
  Under Condition 1, with coefficients Z/2Z and for (n−1)-dimensional persistence, §3
  defines a stable volume from the
  persistence trees and a positive bandwidth parameter. It includes the death simplex and
  descendant subtrees whose joining face enters at least that parameter after the birth
  simplex (p. 682, Definition 3, Eqs. 15–16). Theorem 3.1 identifies it with the intersection
  of optimal volumes on the same complex over nearby orders with levels less than half a
  bandwidth away in sup norm and meeting the stated order condition at the death simplex
  (p. 683, Eqs. 17–20); the proof is in §3.1–3.3 (pp. 683–689).
  <br><br>
  For homology degree p over a coefficient field, Definition 6 minimizes support size over
  degree-(p+1) chains equal to the death simplex plus a linear combination of
  degree-(p+1) simplices whose
  levels are at least the birth level plus the bandwidth and which precede the death simplex
  in the order with levels. Thus the death-simplex coefficient is 1, and the boundary
  coefficient at each p-simplex in that range is zero (p. 691, Eqs. 49–50). Theorem 4.1
  equates this formulation with
  the tree definition for (n−1)-dimensional persistence under Condition 1 and coefficients
  Z/2Z; its proof is in §4.1 (pp. 691–693). Section 4.2 applies the optimization definition
  in other degrees but says Theorem 4.1 need not hold there; no general uniqueness claim is
  stated (p. 693). Definition 7 restricts the allowed support to an optimal volume, giving a
  stable sub-volume (p. 694). Proposition 4.4 equates it with the tree stable volume in the
  stated embedded (n−1)-dimensional case, citing the stable-volume inclusion (p. 694).
  </td>
  </tr>
  </tbody>
  </table>

  **Library correspondence.** A single request through the registered DOI on 2026-12-31
  served this journal version of record. The source-based comparison for Issue #1984 checked
  Definition 2 (p. 678), Eq. 10 and Theorem B Eqs. 11–14 (p. 679). Eq. 10 sets the
  death-simplex coefficient to one. `TDA.Persistence.Reduction.persistentVolumes` formalizes
  that constraint set using the library's zero-based `degreewiseFaceIndex` and prefix API.
  The source's real-level setting is the `α = ℝ` specialization of the library's general
  `CompatibleOrder` statement.

  `persistentVolume_boundary_not_cycle_before_birth`,
  `persistentVolume_boundary_cycle_at_birth`,
  `persistentVolume_boundary_not_boundary_before_death`, and
  `persistentVolume_boundary_boundary_at_death` formalize the four relations in Theorem B.
  The library states the first, second and fourth for every member of the constraint set and
  the third for every member of an actual `IsPersistencePair`; these statements include the
  source's optimal-volume case. In Eqs. 13–14 the printed symbol `σ₀` is not bound in
  Theorem B. The comparison reads those two cutoffs as the death simplex `ω₀` identified in
  Eq. 10; under that reading the library's two cutoffs agree with the source's. This
  source-notation ambiguity is recorded here.

  `exists_persistentVolume_of_isPersistencePair` derives nonemptiness of the constraint set
  from the existing pair reduction; Eq. 10 locates the set and is not a source locator for a
  separate existence theorem. Comparison with the cited Obayashi (2018) text remains
  outstanding.

  `IsOptimalVolume` minimizes the cardinality of `Chain.support` on the Eq. 10 constraint
  set, and `exists_optimalVolume_of_isPersistencePair` derives attainment for every existing
  pair from finite support-cardinality values. `stableVolumeCandidates` records the
  Definition 6 constraints for a real bandwidth: coefficient one at the death face, support
  among the death face and preceding faces whose grades are at least the birth grade plus the
  bandwidth, and zero boundary coefficients on preceding degree-`p` faces meeting that
  grade cutoff. `IsStableVolume` minimizes support cardinality on that set. `stableSubVolumes`
  imposes Definition 7's support restriction to the supplied chain, and
  `IsStableSubVolume` minimizes support cardinality on that set. The two stable minimizer
  theorems take nonemptiness of their corresponding candidate sets as a premise. The
  source-based comparison for #1985 used the registered DOI once to access this version of
  record. Eq. 10's objective counts the support of the whole chain, including the death face
  whose coefficient is fixed at one; counting only the additional supported faces differs by
  one and has the same minimizers. The source's real-level, finite-death pair setting is the
  `α = ℝ` specialization of the library definitions. The existence theorem is derived from
  `exists_persistentVolume_of_isPersistencePair` and well-founded minimization of the attained
  natural support cardinalities; Eq. 10 locates the objective, not this attainment theorem.

  Definition 6 fixes coefficient one at the death face, permits that face independently of
  the bandwidth cutoff, and restricts every other supported face to a face strictly before
  death with grade at least birth grade plus the positive bandwidth. Its boundary condition
  has the same strict order cutoff and inclusive grade cutoff. The Lean candidate definition
  uses these conditions and is total in `δ`; source comparison concerns positive `δ`.
  Definition 7 keeps the same cutoffs and restricts support to the supplied optimal volume;
  the Lean data-only definition accepts a chain as input and includes the source case when
  that chain is optimal. The conditional attainment theorems are library-derived from the
  explicit nonempty-set premises. The comparison covers Definitions 6 and 7 (Eqs. 49–50 and
  Eqs. 58–59), not Theorem 4.1 or Proposition 4.4.

  The article attributes its Theorem B discussion to Obayashi (2018), and Theorems C–D to
  Schweinhart (2015) and Obayashi (2018); these are recorded as the article's attributions,
  not claims about the cited works. In §3.1, the article says Facts 1–2 used in the proof of
  Theorem 3.1 are shown as Facts 17 and 18 in its citation “(Obayashi 2017)” (p. 684). The
  p. 705 reference list identifies that citation as Obayashi, I.: *Volume optimal cycle:
  Tightest representative cycle of a generator on persistent homology* (2017). Preprint
  version of Obayashi (2018), arXiv:1712.05103. The article does not identify an exact
  version of that preprint. These are the article's attributions, not claims about the cited
  work's contents; comparisons for both cited passages remain outstanding. The VoR attributes
  Theorem B's relations to Obayashi (2018); that proof comparison also remains outstanding.
- **Rights/evidence:** **CC4**. The publisher article page's “Rights and permissions” section
  identifies CC BY 4.0, links
  [the licence](https://creativecommons.org/licenses/by/4.0/), and says third-party material
  is included unless a credit line indicates otherwise. The version-of-record PDF identifies
  DOI 10.1007/s41468-023-00119-8 and the journal, volume and pages on p. 671; it prints
  “© The Author(s) 2023” on p. 671 and repeats the CC BY 4.0 and credit-line notice on p. 703.
  The notices were inspected 2026-12-30. Attribution identifies Ippei Obayashi and the
  article above, links the licence and identifies this entry as an original summary in new
  wording. Separately credited material is excluded. No article prose, figures or code are
  reproduced.

<a id="BjerkevikBotnan17-arXivv2"></a>
### BjerkevikBotnan17-arXivv2 — interleaving complexity (metadata only)

- **Identity/version:** Håvard Bakke Bjerkevik; Magnus Bakke Botnan. *Computational Complexity
  of the Interleaving Distance*. arXiv:1712.04281, DOI `10.48550/arXiv.1712.04281`
  ([DataCite record](https://api.datacite.org/dois/10.48550/arXiv.1712.04281)). The record
  has version 2 and records v1 submitted 2017-12-12 and v2 submitted 2018-04-30.
- **Use/classification:** Issue [#1646](https://github.com/uda-lab/tda-lib/issues/1646)
  identifies this manifestation; parent [#1625](https://github.com/uda-lab/tda-lib/issues/1625)
  relays Table 1 as an unverified locator for three claims: specified-radius interleavings of
  merge trees and finite Reeb graphs, and height-preserving Reeb isomorphism. Current statements
  include `TDA.Reeb.Complexity.checkReeb_iff` and `TDA.Reeb.Complexity.fits_of_treeAt`; the
  Frontier package also defines `TDA.Reeb.Complexity.reeb_mem_NP`,
  `TDA.Reeb.Complexity.merge_mem_NP`, `TDA.Reeb.Complexity.reeb_npComplete`,
  `TDA.Reeb.Complexity.merge_npComplete`,
  `TDA.Reeb.Complexity.reeb_fourHeightUnitRadius_npHard`,
  `TDA.Reeb.Complexity.merge_fourHeightUnitRadius_npHard`,
  `TDA.Reeb.Complexity.gi_to_reeb` and `TDA.Reeb.Complexity.reeb_to_gi`. This records citation
  scope only; no source-result match is claimed. The comparison of these Lean statements with
  the article text has not been made. The Table 1 locator and each source-result assignment
  remain unverified. Outstanding comparisons include the independent levels 0, 3, 4, 5
  construction and two-level incidence encoding, existence of a witness at ε versus an
  infimum, geometric versus functor interleavings, open versus closed sublevel cuts, an
  infinite root ray versus a common cap, disconnected graphs, valence restrictions, exact
  input encoding and both GI reductions. Any missing merge-tree extension is a library
  argument, not a source claim. No agent opens its text (profile **AR**).
- **Rights/evidence:** **AR** on the unsuffixed DataCite DOI record, which gives `version: 2`.
  Its `rightsList` names the arXiv.org perpetual, non-exclusive distribution license at
  `http://arxiv.org/licenses/nonexclusive-distrib/1.0/`; it gives no content-version or start date.
  The exact-version license link or banner is not established by this metadata, so the
  per-version grant remains unresolved. The AR conditions of the profile table apply; no
  article-specific CC BY 3.0/4.0 license is recorded. Metadata checked 2026-12-30 UTC; no
  source prose or figures are reproduced.

<a id="AgarwalEtAl15-arXivv2"></a>
### AgarwalEtAl15-arXivv2 — metric-tree distance (metadata only)

- **Identity/version:** Pankaj K. Agarwal; Kyle Fox; Abhinandan Nath; Anastasios Sidiropoulos;
  Yusu Wang. *Computing the Gromov-Hausdorff Distance for Metric Trees*. arXiv:1509.05751,
  DOI `10.48550/arXiv.1509.05751`
  ([DataCite record](https://api.datacite.org/dois/10.48550/arXiv.1509.05751)). The record
  has version 2 and records v1 submitted 2015-09-18 and v2 submitted 2017-06-13.
- **Use/classification:** Issue [#1646](https://github.com/uda-lab/tda-lib/issues/1646)
  identifies this arXiv manifestation. Parent
  [#1625](https://github.com/uda-lab/tda-lib/issues/1625)
  relays an unverified footnote as background for a possible merge-tree extension; it gives
  no exact theorem or footnote locator. Relevant independent statements include
  `TDA.Reeb.Complexity.fits_of_treeAt` and the Frontier declarations
  `TDA.Reeb.Complexity.merge_npComplete`,
  `TDA.Reeb.Complexity.merge_fourHeightUnitRadius_npHard`,
  `TDA.Reeb.Complexity.toTrees_merge` and `TDA.Reeb.Complexity.toTrees_poly`. This records
  citation scope only; no source-result match is claimed. The
  comparison of these Lean statements with the article text has not been made. The footnote,
  its exact statement and hypotheses, and whether it proves any merge-tree extension remain
  unverified; a missing extension remains a library argument. No agent opens its text
  (profile **AR**).
- **Rights/evidence:** **AR** on the unsuffixed DataCite DOI record, which gives `version: 2`.
  Its `rightsList` names the arXiv.org perpetual, non-exclusive distribution license at
  `http://arxiv.org/licenses/nonexclusive-distrib/1.0/`; it gives no content-version or start date.
  The exact-version license link or banner is not established by this metadata, so the
  per-version grant remains unresolved. The AR conditions of the profile table apply; no
  article-specific CC BY 3.0/4.0 license is recorded. Metadata checked 2026-12-30 UTC; no
  source prose or figures are reproduced.

<a id="AgarwalEtAl18-ACMVoR"></a>
### AgarwalEtAl18-ACMVoR — metric-tree distance (metadata only)

- **Identity/version:** Pankaj K. Agarwal; Kyle Fox; Abhinandan Nath; Anastasios Sidiropoulos;
  Yusu Wang. *Computing the Gromov-Hausdorff Distance for Metric Trees*. DOI `10.1145/3185466`,
  *ACM Transactions on Algorithms* **14**(2), 1–20 (2018), published 2018-04-16. This is the
  journal manifestation identified in Issue [#1646](https://github.com/uda-lab/tda-lib/issues/1646)
  ([Crossref record](https://api.crossref.org/works/10.1145/3185466)).
- **Use/classification:** Issue [#1646](https://github.com/uda-lab/tda-lib/issues/1646)
  identifies this journal DOI. Parent [#1625](https://github.com/uda-lab/tda-lib/issues/1625)
  relays a footnote for the preprint as background for a possible merge-tree extension; its
  pointer and exact locator are unverified, and its presence in this journal version has not
  been established. Relevant independent statements include
  `TDA.Reeb.Complexity.fits_of_treeAt` and the Frontier declarations
  `TDA.Reeb.Complexity.merge_npComplete`,
  `TDA.Reeb.Complexity.merge_fourHeightUnitRadius_npHard`,
  `TDA.Reeb.Complexity.toTrees_merge` and `TDA.Reeb.Complexity.toTrees_poly`. This records
  citation scope only; no source-result match is claimed. The
  comparison of these Lean statements with the article text has not been made. Under profile U,
  agents do not open this manifestation; the source comparison remains digest-based and
  outstanding. The footnote, its exact statement and hypotheses, and whether it proves any
  merge-tree extension remain unverified; a missing extension remains a library argument.
- **Rights/evidence:** **U**. Crossref has one `license` entry for `content-version: vor`,
  starting 2018-04-16 with `delay-in-days: 0` and URL
  `https://www.acm.org/publications/policies/copyright_policy#Background`; it does not
  identify an article-specific CC BY 3.0/4.0 license. Its text-mining and syndication links
  are not reuse licenses.
  Metadata checked 2026-12-30 UTC; no source prose or figures are reproduced.

<a id="EdelsbrunnerParsa14-SODA"></a>
### EdelsbrunnerParsa14-SODA — sparse rank and Betti numbers (metadata only)

- **Identity/version:** H. Edelsbrunner; S. Parsa. *On the Computational Complexity of Betti
  Numbers: Reductions from Matrix Rank*. The Issue identifies SODA 2014; Crossref names the
  Proceedings of the Twenty-Fifth Annual ACM-SIAM Symposium on Discrete Algorithms as the
  event and container title, gives no event year, and records publication/issue on 2013-12-18.
  The proceedings article is pp. 152–160, DOI `10.1137/1.9781611973402.11`
  ([Crossref record](https://api.crossref.org/works/10.1137/1.9781611973402.11)).
- **Use/classification:** Issue [#1648](https://github.com/uda-lab/tda-lib/issues/1648)
  identifies this manifestation. Parent [#1627](https://github.com/uda-lab/tda-lib/issues/1627)
  relays the unverified label Theorem 3.1 for a sparse F₂ matrix-rank reduction to a Betti
  number; its output component is unverified. The current
  TDA declarations include
  `TDA.Simplicial.Patch.run_correctness`, `TDA.Simplicial.Patch.linear_work` and
  `TDA.Simplicial.Patch.oracle_decode`. This records citation scope only; no source-result
  match is claimed. Under profile U, agents do not open this manifestation; the source
  comparison remains digest-based and outstanding. The comparison of these Lean statements
  with the article text has not been made. The relayed Theorem 3.1 locator, output Betti
  component, matrix shape, field,
  complex type and dimension, simplicial condition, isolated rows and columns, sparse input
  format and computation model remain unverified. The independent contract is
  `rank A + β₂(K(A), F₂) = c` for an r-row, c-column matrix from one ordinary β₂ query, with
  O(1+r+c+N) word work on column lists, where N counts incidences. A linear output size alone
  is not a time bound, and an input-size convention based only on nonzeros still needs the
  separate empty-dimension normalization. `TDA.Simplicial.Patch.linear_work` and
  `TDA.Simplicial.Patch.run_work_exact` bound a count obtained by evaluating counted primitives
  under the unit table in `TDA/Simplicial/Patch/WordCost/Run.lean`. It counts word operations
  under that table, not machine-model running time; the oracle's computation is outside the count.
- **Rights/evidence:** **U**. Crossref has no `license` entry (`license: null`); its listed
  link is for similarity checking, not reuse. Metadata checked 2026-12-30 UTC; no source prose
  or figures are reproduced.

<a id="ChenFreedman10-SODA"></a>
### ChenFreedman10-SODA — homology localization (metadata only)

- **Identity/version:** Chao Chen; Daniel Freedman. *Hardness Results for Homology Localization*.
  SODA publication, pp. 1594–1604, DOI `10.1137/1.9781611973075.129`
  ([Crossref record](https://api.crossref.org/works/10.1137/1.9781611973075.129)); the record
  identifies a proceedings article published 2010-01-17.
- **Use/classification:** Issue [#1649](https://github.com/uda-lab/tda-lib/issues/1649)
  identifies this manifestation; parent [#1628](https://github.com/uda-lab/tda-lib/issues/1628)
  treats it as a candidate source for homology-localization hardness but
  supplies no theorem number, precise variant or factor. Independent library statements
  include `TDA.Simplicial.Localization.weighted_iff` and the Frontier declarations
  `TDA.Simplicial.Localization.unit_hard`,
  `TDA.Simplicial.Localization.cycle_gap_hard` and
  `TDA.Simplicial.Localization.approx_implies_P_eq_NP`. This records citation scope only; no
  source-result match is claimed. Under profile U, agents do not open this manifestation; the
  source comparison remains digest-based and outstanding. The comparison of these Lean
  statements with the article text has not been made.
  Still unverified for any admissible pinpoint are its coefficient ring, dimension, ambient
  constraints, input cycle versus class, support/weight/diameter or other objective,
  approximation target and ratio as a function of size, whether the reduction is deterministic
  or randomized, and any complexity assumption. The independent contract concerns support size
  for a representative homologous to a supplied binary 1-cycle on a finite 2-complex. The library
  separately gives a fixed-rational-factor route for every a/d ≥ 1; its
  `approx_implies_P_eq_NP` premise is a deterministic polynomial-time estimator. This is not
  attributed to the source, and a size-dependent factor remains separate.
- **Rights/evidence:** **U**. Crossref has no `license` entry (`license: null`); its listed
  link is for similarity checking, not reuse. Metadata checked 2026-12-30 UTC; no source prose
  or figures are reproduced.

<a id="ChenFreedman11-VoR"></a>
### ChenFreedman11-VoR — homology localization (metadata only)

- **Identity/version:** Chao Chen; Daniel Freedman. *Hardness Results for Homology Localization*.
  *Discrete & Computational Geometry* **45**(3), 425–448, DOI `10.1007/s00454-010-9322-8`
  ([Crossref record](https://api.crossref.org/works/10.1007/s00454-010-9322-8)); the record
  gives `container-title: Discrete &amp; Computational Geometry` and published/issued
  2011-01-14.
- **Use/classification:** Issue [#1649](https://github.com/uda-lab/tda-lib/issues/1649)
  identifies this journal version; parent [#1628](https://github.com/uda-lab/tda-lib/issues/1628)
  treats it as a candidate source for homology-localization hardness
  but supplies no theorem number, precise variant or factor. Independent library statements
  include `TDA.Simplicial.Localization.weighted_iff` and the Frontier declarations
  `TDA.Simplicial.Localization.unit_hard`,
  `TDA.Simplicial.Localization.cycle_gap_hard` and
  `TDA.Simplicial.Localization.approx_implies_P_eq_NP`. This records citation scope only; no
  source-result match is claimed. Under profile U, agents do not open this manifestation; the
  source comparison remains digest-based and outstanding. The comparison of these Lean
  statements with the article text has not been made.
  Still unverified for any admissible pinpoint are its coefficient ring, dimension, ambient
  constraints, input cycle versus class, support/weight/diameter or other objective,
  approximation target and ratio as a function of size, whether the reduction is deterministic
  or randomized, and any complexity assumption. The independent contract concerns support size
  for a representative homologous to a supplied binary 1-cycle on a finite 2-complex. The library
  separately gives a fixed-rational-factor route for every a/d ≥ 1; its
  `approx_implies_P_eq_NP` premise is a deterministic polynomial-time estimator. This is not
  attributed to the source, and a size-dependent factor remains separate.
- **Rights/evidence:** **U**. Crossref has one `license` entry for `content-version: tdm`,
  starting 2011-01-14 with `delay-in-days: 0` and URL `http://www.springer.com/tdm`; this is
  not an article-specific CC BY reuse license. Its version-of-record links are marked for text
  mining and similarity checking; neither link is a reuse license. Metadata checked
  2026-12-30 UTC; no source prose or figures are reproduced.

<a id="JoswigPfetsch04-arXivv1"></a>
### JoswigPfetsch04-arXivv1 — optimal Morse matchings (metadata only)

- **Identity/version:** Michael Joswig; Marc E. Pfetsch. *Computing Optimal Morse Matchings*.
  arXiv:math/0408331, DOI `10.48550/arXiv.math/0408331`
  ([DataCite record](https://api.datacite.org/dois/10.48550%2FarXiv.math%2F0408331)). The
  record has version 1; it gives submission 2004-08-24 and an update dated 2009-12-01.
- **Use/classification:** Issue [#1650](https://github.com/uda-lab/tda-lib/issues/1650)
  identifies this arXiv manifestation; parent
  [#1629](https://github.com/uda-lab/tda-lib/issues/1629)
  relays it for NP-hardness of optimal Morse matchings, without a theorem number.
  Current TDA declarations include `TDA.Persistence.Morse.Optimal.optimal_pair_count` and
  `TDA.Persistence.Morse.Optimal.exists_optimal_matching`; the Frontier package includes
  `TDA.Persistence.Morse.Optimal.reduceVC_iff`,
  `TDA.Persistence.Morse.Optimal.reduceVC_optimal_threshold`,
  `TDA.Persistence.Morse.Optimal.reduceVC_optimal_critical_threshold` and
  `TDA.Persistence.Morse.Optimal.morse_hard`. This records citation scope only;
  no source-result match is claimed. The comparison of these Lean statements with the article
  text has not been made. Under profile U, agents do not open this manifestation; the source
  comparison remains digest-based and outstanding. The admissible source pinpoint, decision
  threshold and optimization corollary remain unverified, including empty-face convention,
  ordinary versus filtered
  matching, purity, dimension, connectedness, triangulation class, maximizing pairs versus
  minimizing critical cells by degree or total, and `2·pairs + critical` under the same face
  convention. The independent reduction covers ordinary acyclic matchings on finite connected,
  possibly non-pure, two-dimensional complexes with root spokes; a pure-complex restriction
  needs a proved transformation.
- **Rights/evidence:** **U**. The DataCite v1 record gives a `Submitted` date of 2004-08-24,
  but its `rightsList` describes an assumed arXiv.org perpetual, non-exclusive distribution
  license only for submissions made before January 2004, with URI
  `http://arxiv.org/licenses/assumed-1991-2003/`. It has no content-version or start date.
  This metadata does not establish that the assumed grant covers this item; no article-specific
  CC BY 3.0/4.0 license is recorded. Metadata checked 2026-12-30 UTC; no source prose or
  figures are reproduced.

<a id="JoswigPfetsch06-VoR"></a>
### JoswigPfetsch06-VoR — optimal Morse matchings (metadata only)

- **Identity/version:** Michael Joswig; Marc E. Pfetsch. *Computing Optimal Morse Matchings*.
  *SIAM Journal on Discrete Mathematics* **20**(1), 11–25 (2006), DOI
  `10.1137/S0895480104445885`
  ([Crossref record](https://api.crossref.org/works/10.1137/S0895480104445885)).
- **Use/classification:** Issue [#1650](https://github.com/uda-lab/tda-lib/issues/1650)
  identifies this journal DOI; parent
  [#1629](https://github.com/uda-lab/tda-lib/issues/1629)
  relays the arXiv source for NP-hardness of optimal Morse matchings, without a theorem number.
  Current TDA declarations include `TDA.Persistence.Morse.Optimal.optimal_pair_count` and
  `TDA.Persistence.Morse.Optimal.exists_optimal_matching`; the Frontier package includes
  `TDA.Persistence.Morse.Optimal.reduceVC_iff`,
  `TDA.Persistence.Morse.Optimal.reduceVC_optimal_threshold`,
  `TDA.Persistence.Morse.Optimal.reduceVC_optimal_critical_threshold` and
  `TDA.Persistence.Morse.Optimal.morse_hard`. This records citation scope only;
  no source-result match is claimed. The comparison of these Lean statements with the article
  text has not been made. Under profile U, agents do not open this manifestation; the source
  comparison remains digest-based and outstanding. The admissible source pinpoint, decision
  threshold and optimization corollary remain unverified, including empty-face convention,
  ordinary versus filtered
  matching, purity, dimension, connectedness, triangulation class, maximizing pairs versus
  minimizing critical cells by degree or total, and `2·pairs + critical` under the same face
  convention. The independent reduction covers ordinary acyclic matchings on finite connected,
  possibly non-pure, two-dimensional complexes with root spokes; a pure-complex restriction
  needs a proved transformation.
- **Rights/evidence:** **U**. Crossref has no `license` entry (`license: null`); its listed
  link is for similarity checking, not reuse. Metadata checked 2026-12-30 UTC; no source prose
  or figures are reproduced.

## Pinned software sources

Software projects have contributor/file notices rather than inferred academic affiliations;
no project-wide author ordering or first-public date is claimed without citation metadata.
Revision dates are not publication dates. Preserve the notices of any adapted file.

<a id="Lean4-4.33.1"></a>
### Lean4-4.33.1

[Lean 4, v4.33.1](https://github.com/leanprover/lean4/tree/v4.33.1), the revision
consulted by the digests that cite this entry; it is no longer the installed pin
(see [Lean4-4.37.0](#Lean4-4.37.0)). Lean project contributors, no academic affiliation
inferred. [LICENSE](https://github.com/leanprover/lean4/blob/v4.33.1/LICENSE): Apache-2.0;
individual notices and separately licensed bundled components require their own checks if
redistributed. Release date/earliest public date not established here. Foundation and
proof checker, not a paper-derived TDA theorem. **AP2** for the licensed Lean code.

<a id="mathlib-0df444a"></a>
### mathlib-0df444a

[mathlib4](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474),
commit `0df444a360eaa60ab8c11dca51a86af692955474`, the revision consulted by the digests
that cite this entry; it is no longer the installed pin (see
[mathlib-b19a33d](#mathlib-b19a33d)). mathlib community contributors, file-level
copyright attribution. [Exact LICENSE](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE),
Apache-2.0, independently checked against the pinned checkout at the time. **AP2**;
source-level consumers and declarations are mapped below. The signed contiguity prism
adapts the finite-partition cancellation proof from `SimplicialObject/ChainHomotopy.lean`;
its module preserves Fabian Odermatt's 2025 copyright and Apache-2.0 notice and
identifies the changes. The topologist's sine-curve fixture adapts
`Counterexamples/TopologistsSineCurve.lean` from the same revision; its module preserves
Daniele Bolla's 2025 copyright, the authors (Bolla and Loeffler) and the Apache-2.0 notice,
and identifies the changes. No academic affiliation/current institution or project
initial-public/release date is inferred from the commit.

<a id="Lean4-4.35.0"></a>
### Lean4-4.35.0

[Lean 4, v4.35.0](https://github.com/leanprover/lean4/tree/v4.35.0), the revision
consulted by the digests that cite this entry; it is no longer the installed pin
(see [Lean4-4.37.0](#Lean4-4.37.0)). Lean project contributors, no academic affiliation
inferred. [LICENSE](https://github.com/leanprover/lean4/blob/v4.35.0/LICENSE): Apache-2.0;
individual notices and separately licensed bundled components require their own checks if
redistributed. Release date/earliest public date not established here. Foundation and
proof checker, not a paper-derived TDA theorem. **AP2** for the licensed Lean code.

<a id="mathlib-56a0058"></a>
### mathlib-56a0058

[mathlib4](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679),
commit `56a005855ea17e0b0958f73ec801ae140b0a1679`, the revision consulted by the digests
that cite this entry; it is no longer the installed pin (see
[mathlib-b19a33d](#mathlib-b19a33d)). mathlib community contributors, file-level copyright
attribution. [Exact LICENSE](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/LICENSE),
Apache-2.0, independently checked against the pinned checkout at the time. **AP2**. No
academic affiliation/current institution or project initial-public/release date is inferred
from the commit.

<a id="Lean4-4.37.0"></a>
### Lean4-4.37.0

[Lean 4, v4.37.0](https://github.com/leanprover/lean4/tree/v4.37.0), as pinned in
`lean-toolchain`; Lean project contributors, no academic affiliation inferred.
[LICENSE](https://github.com/leanprover/lean4/blob/v4.37.0/LICENSE): Apache-2.0;
individual notices and separately licensed bundled components require their own checks if
redistributed. Release date/earliest public date not established here. Foundation and
proof checker, not a paper-derived TDA theorem. **AP2** for the licensed Lean code.

<a id="mathlib-b19a33d"></a>
### mathlib-b19a33d

[mathlib4](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a),
tag `v4.37.0`, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, pinned installed
dependency; mathlib community contributors, file-level copyright attribution. [Exact LICENSE](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/LICENSE),
Apache-2.0, independently checked against the local pinned checkout. **AP2**. No academic
affiliation/current institution or project initial-public/release date is inferred from
the commit. Digests written against this pin cite this entry directly; digests written
against an earlier pin keep citing the revision they consulted
([mathlib-56a0058](#mathlib-56a0058), [mathlib-0df444a](#mathlib-0df444a)).

<a id="TauCeti-5283b03"></a>
### TauCeti-5283b03

[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/5283b03c90ba08f975b65098ee412a890b567a6e),
inspected commit `5283b03c90ba08f975b65098ee412a890b567a6e`, [LICENSE](https://github.com/TauCetiProject/TauCeti/blob/5283b03c90ba08f975b65098ee412a890b567a6e/LICENSE)
Apache-2.0 (**AP2**). Project contributors/file notices; no author ordering, academic
affiliation or initial-public/release date inferred. Simplicial-map source comparison only;
not an installed dependency. Its [toolchain](https://github.com/TauCetiProject/TauCeti/blob/5283b03c90ba08f975b65098ee412a890b567a6e/lean-toolchain)
is Lean 4.35.0-rc3, a release candidate distinct from the stable 4.35.0.
No TauCeti code is imported by this citation.

<a id="TauCeti-7b0d106"></a>
### TauCeti-7b0d106

[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/7b0d106bf79dbea38ba8819985bd029989181287),
inspected commit `7b0d106bf79dbea38ba8819985bd029989181287`. The directly read
`SimplicialComplex/ChainComplex.lean`, `Maps.lean` and
`Realization/CWComplex/OrderedMap.lean` carry Apache-2.0 (**AP2**) contributor
notices. The first gives ordered Ring-valued chains and boundary square-zero;
the inspected map modules do not give arbitrary signed chain action, and the
cell-image and enumeration results require local injectivity or order conditions.
This scoped inventory motivates the independently proved
[signed face vertex-map bridge](simplicial-vertex-maps.md); no code or
dependency is imported. Its toolchain is Lean 4.36.0-rc1, distinct from the
library's pin. No academic affiliations, author ordering or release dates inferred.

The separately inspected `Representation/Basic.lean` defines `QuiverRep` as
`Paths Q ⥤ ModuleCat k`. Its general path-algebra module equivalence and
finite-dimensional Krull–Schmidt infrastructure are not dependencies of the
[finite-line and based-matrix adapters](finite-representations.md), which use
mathlib's path category directly. This is an interface comparison, with no
TauCeti proof copied or imported.

<a id="TauCeti-25bd01c"></a>
### TauCeti-25bd01c — comparisons for the discrete-Morse and collapse units

- **Identity/version:** The Tau Ceti contributors, [TauCeti at 25bd01cd802f7402db749ad5e4a32939df747dfc](https://github.com/TauCetiProject/TauCeti/tree/25bd01cd802f7402db749ad5e4a32939df747dfc), the clone revision recorded in full in the review of #1101 ([comment 7094504823](https://github.com/uda-lab/tda-lib/pull/1101#issuecomment-7094504823)) and the body of #1109. Project contributors/file notices; no author ordering, academic affiliation or initial-public/release date inferred.
- **Rights/evidence:** **AP2**, Apache-2.0. The pinned [LICENSE](https://github.com/TauCetiProject/TauCeti/blob/25bd01cd802f7402db749ad5e4a32939df747dfc/LICENSE), the [`lean-toolchain`](https://github.com/TauCetiProject/TauCeti/blob/25bd01cd802f7402db749ad5e4a32939df747dfc/lean-toolchain) (Lean v4.37.0-rc1) and the headers of the six comparison files identified in #1152 (`SquareZero/Filtered.lean`, `Contraction/Perturbation/Filtered.lean`, `SquareZero/Contraction.lean`, `Collapse/Certificate.lean`, `Collapse/Deformation.lean` and `Collapse/Sequence.lean`) were checked on 2026-11-25, as recorded in the [verification section of #1153](https://github.com/uda-lab/tda-lib/issues/1153#tauceti-pinned-revision-verification); all six headers identify the Tau Ceti contributors and Apache-2.0. That check is licence evidence only: the declaration-level comparisons are the earlier reviews listed below, not a new Lean check. The profile and the rule of one entry per immutable revision are as ruled by the owner on #1153 ([comment 7155396562](https://github.com/uda-lab/tda-lib/issues/1153#issuecomment-7155396562)). Comparison source only: TauCeti is not a dependency, and no TauCeti code is imported, copied or adapted by the uses below.
- **Use in #1075:** As recorded on #1074, `TauCeti.LinearSpecialContraction` (`Contraction/Linear/Basic.lean`) compared with `FilteredContraction`: the closest notion, with linear-map data rather than matrices. See [unit cancellation](discrete-morse-cancellation.md).
- **Use in #1079:** As recorded on #1076, `TauCeti.LinearContraction.homologyEquiv`, `LinearMap.homology` and `boundariesInKer`, and `filtrationFunctorHomotopy` and `isIso_spectralObjectMap_filtrationFunctorMap` compared with `sublevelHomologyEquiv` and the sublevel homology quotient.
- **Use in #1080:** As recorded on #1078, `LinearMap.gaussianEliminationContraction`, `ThreeTermCancellationData`, `FourTermCancellationData`, `LinearMap.ker_le_range_of_matching` and `LinearMap.FilteredHomotopyEquiv.trans` compared with the pivot schedules and iterated cancellation, in the PR body.
- **Use in #1083:** As recorded on #1081, `LinearMap.ker_le_range_of_matching`, `TauCeti.IsStrictlyTriangular` with the triangular perturbation lemmas, and `TauCeti.Quiver.IsAcyclic.exists_pairwise_isEmpty_hom` compared with the pivot schedule of a certified matching, in the PR body.
- **Use in #1085:** As recorded on #1084, `orderedSimplicialChainComplex`, `orderedSimplicialChainComplexMap`, `orderedSimplicialHomologyIsoSingularHomology`, `gradedMatrixComplex`, `gradedMatrixComplexHomotopyEquiv`, `Singular/Sublevel.lean`, `morseComplexOn`, `morseFiltration` and `LinearMap.ker_le_range_of_matching` compared with the simplicial bridge and the Morse persistence theorem, in the PR body.
- **Use in #1088:** As recorded on #1087, `TauCeti.rowReduce` and `Finset.flatten_map_sort_filter_eq_sort` compared with the reducer order, in the PR body.
- **Use in #1092:** As recorded on #1090, a search of the files for persistence pairings, diagrams, barcodes and interval decompositions, compared with the graded reducer output, in the PR body.
- **Use in #1095:** `LinearMap.gaussianEliminationContraction` (`Contraction/Linear/GaussianElimination.lean`) and `TauCeti.LinearContraction.homologyEquiv` compared with `TDA.Persistence.Morse.UnitCancellation`; see [unit cancellation](discrete-morse-cancellation.md). Its review also records the References of `Contraction/Linear/Basic.lean` (see [Crainic-0403266v1](#Crainic-0403266v1)).
- **Use in #1101:** `IsFreePair`, `ElementaryCollapsesTo`, `deletion` and `CollapsesTo` (`AlgebraicTopology/SimplicialComplex/`) compared with `TDA.Simplicial.Collapse`; see [acyclic matchings](discrete-morse-matchings.md).
- **Use in #1108:** As recorded on #1106, the collapse files and the ordered simplicial chain complex (`ChainComplex.lean`, `InducedChainMap.lean`, `Subdivision/Chain.lean`) searched for homology statements about collapses, compared with `TDA.Simplicial.CollapseHomology`; see [acyclic matchings](discrete-morse-matchings.md).
- **Use in #1112:** As recorded on #1109, `Collapse/Certificate.lean` (`isFreeMaskStep`, `deleteMaskStep`, `checkMaskSteps`, `collapsesTo_ofMasks_of_checkMaskSteps`, `checkMaskCollapse`) compared with `TDA.Simplicial.CollapseCertificate`.

<a id="ReebOrdering-aa7d10f"></a>
### ReebOrdering-aa7d10f

[uda-lab/reeb-ordering](https://github.com/uda-lab/reeb-ordering/tree/aa7d10f4f7dc0474b76f17ea81afcab5a230d521),
commit `aa7d10f4f7dc0474b76f17ea81afcab5a230d521`; source file blob
`6b79160f368a9d6fd63f2d52f1db4d9c5697cfa8`. [LICENSE](https://github.com/uda-lab/reeb-ordering/blob/aa7d10f4f7dc0474b76f17ea81afcab5a230d521/LICENSE):
Copyright 2026 Tomoki Uda, Apache-2.0 (**AP2**), independently checked at that revision.
No academic affiliation/current institution or first-public/release date inferred.
`GraphRealisation.lean` is an adapted construction source, not an imported dependency;
[reeb-graph-realization.md](reeb-graph-realization.md),
[reeb-graph-cycle-obstruction.md](reeb-graph-cycle-obstruction.md) and
[reeb-graph-tree-contraction.md](reeb-graph-tree-contraction.md) record adapted
declarations and changes, with attribution retained. The license grants code reuse under its notice,
license and change requirements, not rights in other papers.

<a id="ProofAtlas-Cayley"></a>
### ProofAtlas — Cayley’s formula for labelled trees

The [ProofAtlas formalization](https://www.proofatlas.ai/sources/cayley-tree-formula) at commit
`f31d011b2b8860bfc9990007697b773f9bc96831`, file
`AtlasKnownTheorems/CayleyTreeFormula/Basic.lean`, constructs the Prüfer equivalence by
deleting the least leaf. `TDA.Simplicial.CayleyPrufer` adapts the encoding and decoding
and their inverse laws to the pinned Mathlib. The source header credits Advameg, Inc.
(© 2026). The pinned LICENSE grants Apache-2.0 (**AP2**). The port retains the header and
identifies the modifications. The root [NOTICE](../../NOTICE) reproduces the upstream notice,
and [LICENSE](../../LICENSE) supplies the license text.

## Existing declaration and proof mappings

These mappings retain theorem numbers, conventions and explicit library extensions from
the mathematical digests. Paper citation keys resolve to the manifestation cards above;
software links resolve to immutable versions. A source reference is not a claim that its
entire article or all its algorithms have been formalized.

- [BauerMW15-SoCG](#BauerMW15-SoCG), §3.2, Figure 4 and Lemmas 9–14, and
  [BauerBF25-JACT](#BauerBF25-JACT), Theorem 3.9 and Lemma 3.7, are background references for
  `TDA.Reeb.RGraph.exists_heightMapPair_of_geometricInterleaving` and
  `TDA.Reeb.followsWithin_comp_homeomorph_symm`. The first applies the existing open-interval
  component interleaving and finite-realization follower theorem in both directions, then
  assembles one `HeightMapPair`; the second transports a follower along a height-preserving
  homeomorphism with its interval witnesses and slack unchanged. These are library derivations;
  no result from the cited pinpoints is claimed as a source match.

- [BauerMW15-SoCG](#BauerMW15-SoCG), §3.2 Lemma 15 and Theorem 16. Lemma 15's upper bound
  is `TDA.Reeb.RGraph.dFD_le_three_mul_geometricInterleavingDistance`; with the existing lower
  bound `TDA.Reeb.RGraph.geometricInterleavingDistance_le_dFD`, it gives Theorem 16's two-sided
  comparison. `TDA.Reeb.FunctionalDistortionWitness.ofHeightMapPair` formalizes the closed-band
  path estimate used by the upper-bound proof, abstracted to arbitrary continuous heights and
  the same maps from a `HeightMapPair`. The `ℝ≥0∞` statement includes empty objects and
  nonattainment.

<a id="bjerkevik21-declarations"></a>

- [Bjerkevik21](#Bjerkevik21), Lemmas 4.4–4.6. In the bounded case,
  `Rectangle.hom_coefficient_eq` and `Rectangle.hom_ext` use constancy of the scalar on
  the overlap (Lemma 4.4). `RectangleStabilityGeometry.shifted_hom_endpoint_bounds`
  gives the directed endpoint inequalities from a nonzero map (Lemma 4.5), and
  `exists_nonzero_shifted_component` gives the overlap in shifted coordinates.
  `RectangleStabilityGeometry.comparison` constructs the comparison from the decorated
  endpoint inequalities. Its components are identity on the shifted overlap and zero elsewhere.
  Lemma 4.6 handles different types of unbounded endpoints in the source's setup.
  All endpoints of `Rectangle` are finite, so this type mismatch is excluded by the input type.
- Lemmas 4.7–4.9. `RectangleStabilityGeometry.reverse_endpoint_bounds_of_alphaLE`
  implements the decorated endpoint-sum bound in Lemma 4.7, and
  `nonzero_path_interleaving` gives its close-neighbor conclusion.
  `RectangleHall.composite_ne_zero_of_significant` follows Lemma 4.8 for bounded
  rectangles, using endpoint significance at `2(2n−1)ε` in the Hall application.
  This is the Hall threshold, which is at least the source assumption `2nε` for `n ≥ 1`.
  `RectangleHall.card_le_neighbors` implements the finite bounded Hall inequality of Lemma 4.9.
- Theorem 4.3 and Example 5.2. `RectangleMatching.exists_matching` gives the finite
  bounded matching at radius `(2n−1)ε` from an actual `ε`-interleaving.
  `RectangleSharpExample` constructs the two families of open rectangles and
  their integral coefficient matrices from Example 5.2 over any field.
  `interleavingDistance_eq_one` and `bottleneckDistance_eq_three` give the two exact
  distances. See the
  [rectangle API guide](../api.md#interval-supports-presentations-and-rank-exact-lifting).

- Heinz Prüfer, “Neuer Beweis eines Satzes über Permutationen”, *Archiv der Mathematik und
  Physik*, 3rd series **27** (1918), 142–144 (JFM 46.0106.04).
  [St Andrews bibliography](https://mathshistory.st-andrews.ac.uk/Extras/Prufer_publications/).
  The **digest-based** comparison uses the reproduction of p. 142 on MathOverflow. Its connected
  networks on `m + 2` specified vertices with `m + 1` edges correspond to words of length `m`
  in those labels. `TDA.Simplicial.CayleyPrufer` adapts [ProofAtlas](#ProofAtlas-Cayley).

<a id="kruskal56-declarations"></a>

- [Kruskal56](#Kruskal56) is the attribution for `kruskalAccepted` in
  `TDA.Simplicial.GraphKruskal`, which scans the edges of a finite simple graph in
  nondecreasing weight order and accepts edges that join different components. In
  `TDA.Simplicial.GraphKruskalMST`, `kruskalGraph_isMinimumSpanningTree` proves optimality
  on a connected graph with real edge weights, allowing ties. The construction is used
  by `GraphKruskalBarcode`, `GraphKruskalIntegral`, `GraphUniformExpectation` and
  `CompleteGraphZetaThreeLimit`, with fixtures in `GraphKruskalExamples` and
  `GraphUniformExpectationExamples`.

- Cooper, Frieze, Ince, Janson and Spencer, “On the length of a random minimum spanning tree”,
  [arXiv:1208.5170v2](https://arxiv.org/pdf/1208.5170v2). The **source-based** comparison uses
  §2. (2.1) is `E(L_n) = ∫₀¹ E(κ(G_{n,p})) dp − 1` for the complete graph with independent
  uniform `[0,1]` edge weights; `TDA.Simplicial.GraphUniformExpectation` proves it for every
  connected finite simple graph, and the complete graph is a specialisation. (2.2) is
  `E κ(k,j,p) = binom(n,k) C(k,k+j) p^(k+j) (1−p)^(k(n−k)+binom(k,2)−k−j)` for the number of
  components of `G_{n,p}` with `k` vertices and `k+j` edges, where `C(k,ℓ)` is the number of
  connected graphs on `[k]` with `ℓ` edges. For the count `C(k,k−1) = k^(k−2)` stated
  immediately after (2.2) on p. 4, the connected graphs on `[k]` with `k − 1` edges are exactly
  the labelled trees in `TDA.Simplicial.CayleyTree` for `k ≥ 1`; the singleton has one tree,
  with exponent zero in Lean. `TDA.Simplicial.CompleteGraphTreeComponents` proves (2.2) at
  `j = −1` for the threshold graph (edges of weight `≤ p`) of the complete graph on any finite
  vertex type with independent uniform `[0,1]` edge weights, for every `k ≥ 1` and
  `p ∈ [0,1]`; a connected component with `k` vertices has `k − 1` edges exactly when its
  induced graph is a tree, which is the Lean formulation. (2.6) is the integral of (2.2) over
  `p ∈ [0,1]`, `binom(n,k) C(k,k+j) (k+j)! (k(n−k)+binom(k,2)−k−j)! / (k(n−k)+binom(k,2)+1)!`;
  `TDA.Simplicial.TreeComponentIntegral` proves it at `j = −1` for `k ≥ 1`, with
  `b = k(n−k)+binom(k,2)−(k−1)` and `b + k = k(n−k)+binom(k,2)+1`, and proves directly that
  this integral tends to `1/k³` as `n → ∞` for fixed `k`: the limit `1/k³` is
  `k^(k−2) (k−1)!/k!` times the leading factor `1/k^k` of the product form (2.7) at `j = −1`.
  Lemma 2.1 of the source is a stronger expansion and is not used.
  `TDA.Simplicial.GraphComponentSize` and `TDA.Simplicial.UniformThresholdCylinder` supply the
  component counts by size and the cylinder probabilities used in the proof. (1.1) of the
  source records the limit `lim E(L_n) = ζ(3) = ∑_{k≥1} 1/k³` for independent uniform `[0,1]`
  edge weights, attributed there to Frieze; `TDA.Simplicial.CompleteGraphZetaThreeLimit` proves
  it starting from (2.1), with the elementary union bounds and estimates of
  `TDA.Simplicial.CompleteGraphComponentBounds`, `TDA.Simplicial.TreeComponentEstimates` and
  `TDA.Simplicial.CompleteGraphThresholdEstimates` in place of the expansions of Lemma 2.1.

- A. M. Frieze, “On the value of a random minimum spanning tree problem”, *Discrete Applied
  Mathematics* **10** (1985), 47–56,
  [DOI 10.1016/0166-218X(85)90058-7](https://doi.org/10.1016/0166-218X(85)90058-7)
  (bibliographic record checked against Crossref);
  [author copy](https://www.math.cmu.edu/~af1p/Texfiles/MST.pdf), a scan with an OCR text
  layer. The **source-based** comparison, read through that OCR layer, uses the Theorem on
  p. 47. Its setting is a complete graph on `n` vertices whose edge lengths are independent
  identically distributed non-negative random variables with a distribution function `F`
  differentiable at zero and `D = F′(0) > 0`, `X` a random variable with this distribution and
  `L_n` the length of the minimum spanning tree. (1a): if `X` has finite mean, then
  `lim E(L_n) = ζ(3)/D` with `ζ(3) = ∑_{k≥1} 1/k³`. (1b): if `X` has finite variance, then
  `Pr(|L_n − ζ(3)/D| > ε) → 0` for every `ε > 0`.
  `TDA.Simplicial.CompleteGraphZetaThreeLimit` proves (1a) for the uniform distribution on
  `[0,1]`, where `F(x) = x` on `[0,1]` and `D = F′(0) = 1` is the one-sided derivative at
  zero: in `tendsto_integral_mst_weight_completeGraph`, `L_n` is the weight of Kruskal's minimum
  spanning tree under `uniformWeightMeasure` on the edge subtype of the complete graph
  `⊤ : SimpleGraph (Fin n)`, the sequence is indexed by the number `n` of vertices, and the
  limit is the real number `∑' k : ℕ, 1 / (k + 1) ^ 3`, the series `∑_{k≥1} 1/k³` with its
  index shifted to start at `0`, identified with `riemannZeta 3`. The same limit for the
  expected sum of the finite H₀ lifetimes of the edge-weight filtration, with all vertices
  born at zero, on the weights clamped to `[0,1]`, over a field `k : Type`
  (`tendsto_integral_totalPersistence_one_completeGraph`) is a library extension through the
  identity of `TDA.Simplicial.GraphUniformExpectation`. Statement (1b) and distributions other
  than the uniform one are not formalised, and the proof is not the one of the source.

- James Allen Fill and J. Michael Steele, “Exact expectations of minimal spanning trees for
  graphs with random edge weights” (manuscript dated April 13, 2004,
  [author copy](https://www.ams.jhu.edu/~fill/papers/mst.pdf)). The **source-based** comparison
  uses §2 (2), §4 (6) with the first paragraph of §5, and the table on p. 6.
  `TDA.Simplicial.GraphKruskalIntegral` proves the sample identity (2) for every connected
  finite simple graph with weights in `[0,1]`, ties allowed.
  `TDA.Simplicial.UniformThresholdPattern` proves the threshold-pattern probability
  `p^|A| (1−p)^(m−|A|)` described after (6). The expected weights `1/2` and `3/4` for the
  complete graphs on two and three vertices agree with the table. The Tutte-polynomial
  formula (1) is not formalised.

- [CB14-v3](#CB14-v3) — The [real interval decomposition note](real-interval-decomposition.md) explains the implemented `PModule.{u,0,u} k ℝ` scalar-sum and finite-observation results from their Lean declarations and proofs, with the attribution retained in #506 stated separately from that code/contract evidence. No primary-text comparison has been made; the [entry](#CB14-v3) records why and what it needs. This is a digest-based account, not a new source match or full-proof certification.

- [BOOS24-v3](#BOOS24-v3) — [Botnan–Oppermann–Oudot–Scoccola, *On the bottleneck stability of rank decompositions of multi-parameter persistence modules*, Proposition 5.1](https://arxiv.org/html/2208.00300v3#S5.SS1): `TDA.Persistence.GeneratedUpsetResolution` constructs the actual join-indexed resolution and proves ordinary projectivity, chain laws, and exactness at every lattice index via the simplex on active generator occurrences. `GeneratedUpsetProjectiveDimension` packages its canonical categorical projective resolution and proves the actual ordinary projective-dimension upper bound `m−1`. Repeated values retain their occurrence indices. Minimality and global-dimension results are not claimed; see [the proof exposition](generated-upset-resolution.md).

- [BOOS24-v3](#BOOS24-v3) — [Theorem 6.1, §6.1 and its proof](https://arxiv.org/html/2208.00300v3#S6.SS1), together with §§2.7–2.9 and [Proposition 4.3](https://arxiv.org/html/2208.00300v3#S4.SS3): `TDA.Persistence.RankSchanuelUnshifted` formalizes the actual unshifted parity-sum interleaving step, using the existing shifted Schanuel comparison and the proved `2n−2` bound on zero-padded terms of every supplied minimal resolution. `TDA.Persistence.RankSignedStability` constructs actual finite hook presentations of those sums, identifies their occurrence multisets with the signed cross-sign sums, and proves actual finite matching and the squared `(2n−1)^2` extended-distance bound under the original finite-presentation hypotheses. `TDA.Persistence.RankSignedBarcodeOneDimensional` consumes the actual degree-zero hook presentation and the existing finite-constructible isometry to prove the ordinary one-dimensional barcode realization and bottleneck/interleaving isometry under the original small finite-presentation hypothesis. `TDA.Persistence.RankSignedNontriangle` formalizes the concrete two-coordinate signed cross-sign triangle failure of [BOOS v3 Remark 6.3](https://arxiv.org/html/2208.00300v3#S6.SS2), using the staircase in [Oudot--Scoccola v4, Example 4.1](https://arxiv.org/html/2112.11901v4) rescaled by three, and proves its realization by actual originally finitely presented modules. This does not identify the signed hook dissimilarity with ordinary bottleneck, prove the countable extension, establish optimality of `(2n−1)²`, or attach a metric instance. See [unshifted Schanuel interleavings](unshifted-schanuel-stability.md), [signed hook bottleneck stability](../api.md#signed-hook-bottleneck-stability), and [the one-dimensional barcode bridge](../api.md#one-dimensional-signed-hooks-and-ordinary-barcodes), and [the signed nontriangle example](../api.md#two-coordinate-signed-hook-triangle-failure).

- [BOOS24-v3](#BOOS24-v3) — §2.4, Definition 5.4, Notation 5.9, and [Lemmas 5.6–5.7](https://arxiv.org/html/2208.00300v3#S5.SS1): `TDA.Persistence.IncidenceQuotientBaseChange` realizes the right-module quotient base-change construction for the actual interval-pair incidence algebra by factoring the action through its quotient. The library proves its quotient universal property, projective and finite-colimit preservation, and the canonical degree-zero vertex comparison. `TDA.Persistence.IncidenceQuotientDerivedOne` proves exactness in degree one after applying extension to any projective resolution of a restricted quotient module, and the resulting first left-derived vanishing. `TDA.Persistence.IncidenceQuotientColumnAction` realizes the higher-degree projective-ideal/column mechanism of Lemma 5.6 by an additive functor and a natural assembly with image the actual quotient relations and injective on projectives. `TDA.Persistence.IncidenceQuotientDerived` proves exactness at every degree `n ≥ 2` after extension of any projective resolution of any incidence module, with actual categorical left-derived vanishing there; for restricted quotient modules it proves exactness and vanishing in every positive degree. These statements leave the unaugmented degree-zero comparison unchanged and make no numerical dimension or `2n−2` persistence claim. See [right-module base change along the diagonal quotient](incidence-quotient-base-change.md). The minimal-complement count used in Theorem 5.16 is formalized separately: `TDA.Persistence.FiniteLatticeComplementCardinality` proves the product, adjoined-top, and actual interval-pair counts, while `TDA.Persistence.FiniteGridInjectiveRankDimension` derives the arbitrary-field ordinary-injective Hom bound from them. These generator-count results and the ordinary-injective Hom projective-dimension corollary do not alone establish the finite-dimensional actual incidence-module bound. `TDA.Persistence.IncidenceVertexProjectiveDimension` separately proves that bound and the actual `2n` grid bound using a finite-free comparison through the established all-vertex representation and representation-category theorem; it does not establish a global-dimension bound for arbitrary incidence modules or the universal relative `2n−2` persistence conclusion. See [minimal-complement cardinalities in finite grids](finite-grid-complement-cardinality.md) and [ordinary projective dimensions of actual incidence modules](incidence-projective-dimension.md).

- [BOOS24-v3](#BOOS24-v3) — The ordinary representation-category dimension component around Corollary 5.3, Proposition 5.15 and Theorem 5.16 is realized by `TDA.Persistence.OrdinaryFiniteLatticeDimension`: for an arbitrary field and finite bounded lattice, it proves that every actual pointwise finite-dimensional persistence functor has ordinary projective dimension at most the maximum minimal-complement count. The library derives this through actual hook rows, ordinary injective bounds and a discharged finite uniform bound. It also consumes the proved grid counts to give the ordinary `n` and `2n` representation bounds. This is not a theorem for arbitrary incidence-algebra modules and does not by itself supply Hom-module bounds or the source's broader conclusion. The actual finite-grid Hom-module/Hom-cokernel result is a separate specialization; see [ordinary projective dimension on finite lattices](ordinary-finite-lattice-dimension.md) and [finite-grid Hom-module and Hom-cokernel dimensions](finite-rank-projective-hom-quotient-dimension.md).

- [DMW16-v2](#DMW16-v2) — [Dey–Mémoli–Wang, *Multiscale Mapper: Topological Summarization via Codomain Covers*, §2–3](https://arxiv.org/html/1504.03763v2): indexed cover maps, pullbacks and refinement towers underlying the set-theoretic cover interface; the library interface permits arbitrary sets and support-aware range coverage. §4.1: interleaved cover towers give interleaved Mapper homology modules, in [Mapper foundations](mapper.md#interleaved-cover-towers-and-mapper-homology-stability), with bottleneck bounds for step towers on finite grids as a library specialisation in [Mapper foundations](mapper.md#diagrams-of-mapper-homology-along-step-towers).

- [CO16-v3](#CO16-v3) — [Carrière–Oudot, *Structure and Stability of the 1-Dimensional Mapper*, §2.5 and §3](https://arxiv.org/html/1511.05823v3): ordinary Mapper as the nerve of the path-component pullback cover and the distinct MultiNerve construction that retains path-component data for intersections (the paper writes "connected" under its stated path-connected convention).

- [LOT21-v4](#LOT21-v4) — [Leygonie–Oudot–Tillmann, *A Framework for Differential Calculus on Persistence Barcodes*, Lemma 4.10 and preceding definition (9)](https://arxiv.org/pdf/1910.00960v4): finite equality-frontier argument for a dense local-order-stability locus. [Order chambers](order-chambers.md) extract this topological argument for continuous finite-coordinate families; barcode differentiability is outside this result.

- [CSEH07](#CSEH07) — [Cohen-Steiner, Edelsbrunner and Harer, *Stability of persistence diagrams*, §2, pp.106–108](https://link.springer.com/content/pdf/10.1007/s00454-006-1276-5.pdf): persistent-rank multiplicities and triangle counts at distinct noncritical thresholds. The finite simplicial sublevel construction, including critical and self thresholds under closed-birth/strict-death conventions, is described in [finite-sublevel-diagram.md](finite-sublevel-diagram.md).
- [CCDS14-v1](#CCDS14-v1) — [Chazal–Crawley-Boevey–de Silva, *The observable structure of persistence modules*, v1 §1.1, p.1](https://arxiv.org/pdf/1405.5644v1): the inclusive finite interval `[p,q]` corresponds to the library's half-open index bar `[p,q+1)`. Relabelling terminal deaths by `⊤` and proving the tail inclusion identity are finite-sublevel library results, described in [finite-sublevel-diagram.md](finite-sublevel-diagram.md).

- [CCDS14-v1](#CCDS14-v1) — [Chazal–Crawley-Boevey–de Silva, *The observable structure of persistence modules*, §1.1, p.1](https://arxiv.org/pdf/1405.5644v1): closed discrete intervals, their interval modules, and the four-rank multiplicity formula. The finite half-open translation and supplied-barcode scope are summarized in [finite-interval-rank.md](finite-interval-rank.md). The decomposition-free nonnegativity argument for arbitrary finite-dimensional modules is summarized in [finite-rank-nonnegativity.md](finite-rank-nonnegativity.md); that proof is a library construction, not a theorem attributed to the paper. The finite telescoping recovery of map ranks is summarized in [finite-rank-reconstruction.md](finite-rank-reconstruction.md); it is likewise a library construction.

- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib preabstract simplicial complexes](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/SimplicialComplex/Basic.lean): support-aware face predicate, lower-set property, empty bottom and the ambient-singleton distinction.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib free Finsupp basis](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Finsupp/VectorSpace.lean#L119-L126): `Finsupp.basisSingleOne`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib chain constructors](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/HomologicalComplex.lean#L640-L681): `ChainComplex.of` and `ofHom`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib ModuleCat short-complex homology](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/ModuleCat.lean): `moduleCatMk`, `moduleCatToCycles`, `moduleCatHomologyIso`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib matrix coordinates](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L575-L631): `LinearMap.toMatrix` and its coordinate formula; [composition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/ToLin.lean#L757-L767).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib submodule map and comap](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Submodule/Map.lean), [range](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Submodule/Range.lean), [restricted equivalences](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Submodule/Equiv.lean), and [matrix function linear maps](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/ToLin.lean): the finite-cycle and boundary transport described in [simplicial-finite-cycles.md](simplicial-finite-cycles.md).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib rank-nullity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/FiniteDimensional/Lemmas.lean#L167-L176), [submodule map and comap](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Module/Submodule/Map.lean#L458-L460), and [finrank monotonicity](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Dimension/Constructions.lean#L402-L417): pinned linear-algebra ingredients for the restricted-image proof in [finite-rank-nonnegativity.md](finite-rank-nonnegativity.md).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib canonical submodule quotient maps and equivalences](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Quotient/Basic.lean): `Submodule.mapQ` and `Submodule.Quotient.equiv` descend the cycle-coordinate equivalence and matrix-induced inclusion through boundaries, as described in [simplicial-finite-homology.md](simplicial-finite-homology.md).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib ring-homomorphism factorization through a surjection](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/Ideal/Maps.lean), [ModuleCat change of rings](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Category/ModuleCat/ChangeOfRings.lean), [projective objects under adjunction](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Preadditive/Projective/Preserves.lean) and [left-derived functors](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Abelian/LeftDerived.lean): `RingHom.liftOfSurjective`, `Submodule.mapQ`/`liftQ`, scalar restriction, the epimorphism criterion for projective preservation and `leftDerivedZeroIsoSelf` support the actual quotient construction and degree-zero comparison in [right-module base change along the diagonal quotient](incidence-quotient-base-change.md). The general commutative-only `ModuleCat.extendScalars` API is not used for the incidence rings.
- [Finite coordinate bridge for simplicial chains](simplicial-finite-coordinates.md): degreewise signed boundary and same-ambient inclusion matrices, their coordinate squares, finite theory assumptions, and face fixtures.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib simplicial homotopy cancellation](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/SimplicialObject/ChainHomotopy.lean): finite-index partition proof adapted in `TDA.Simplicial.ContiguityHomotopy`, with the upstream notice preserved; [homotopy](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/Homotopy.lean) and [short-complex homology](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Homology/ShortComplex/Preadditive.lean): homotopy-to-homology equality used by the signed contiguity bridge.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib SSet chain complex](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Basic.lean): `chainComplexFunctor`, `chainComplex`, homology maps and functor.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib ModuleCat colimits](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Category/ModuleCat/Colimits.lean): coproduct support needed for the SSet route.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib normalized Moore complex](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/MooreComplex.lean), [alternating-face complex and natural inclusion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean), and [Dold–Kan homotopy equivalence](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicTopology/DoldKan/HomotopyEquivalence.lean): abstract normalization, not a finite face-basis identification.
- [TauCeti-5283b03](#TauCeti-5283b03) — [TauCeti simplicial maps at inspected revision](https://github.com/TauCetiProject/TauCeti/blob/5283b03c90ba08f975b65098ee412a890b567a6e/TauCeti/AlgebraicTopology/SimplicialComplex/Maps.lean) and [toolchain](https://github.com/TauCetiProject/TauCeti/blob/5283b03c90ba08f975b65098ee412a890b567a6e/lean-toolchain): source reference only; the recorded TauCeti toolchain is Lean 4.35.0-rc3.
- [Bauer21-v2](#Bauer21-v2) — [Bauer, *Ripser: efficient computation of Vietoris–Rips persistence barcodes*, v2 §3.1](https://arxiv.org/pdf/1908.02518v2): maximum-nonzero-row pivot convention and column reduction.
- [ZC04](#ZC04) — [Zomorodian and Carlsson, *Computing Persistent Homology*, §4](https://geometry.stanford.edu/paper/zc-cph-04/zc-cph-04.pdf): field-based column operations in the persistence computation.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib matrix transvections](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/LinearAlgebra/Matrix/Transvection.lean): pinned right-multiplication identities for the target column and unchanged non-target columns.
- [DMP15-v1](#DMP15-v1) — [de Silva, Munch and Patel, *Categorified Reeb Graphs*](https://arxiv.org/pdf/1501.04147v1) ([arXiv:1501.04147v1](https://arxiv.org/abs/1501.04147v1), [HTML v1](https://arxiv.org/html/1501.04147v1)): §2.2, constructible ℝ-spaces as quotients of vertex pieces and cylinders `𝔼ᵢ × [aᵢ, aᵢ₊₁]` by the two endpoint identifications, used here with arbitrary topological pieces, compactness and local path-connectedness as hypotheses, and Hausdorffness proved from Hausdorff pieces, summarized in [reeb-constructible-space.md](reeb-constructible-space.md), Remark 2.3, refinement of the critical set by splitting cylinders, proved for finite data with every vertex set, edge set and incidence of the refined data identified, summarized in [reeb-rgraph.md](reeb-rgraph.md), and Lemma 2.4, the cylinder principle, proved for arbitrary pieces by a clamp homotopy as ordinary homotopy equivalences whose forward maps are the fiber inclusions, with the incidence diagrams on path components and without the zero-based edge indexing of its parenthesis, summarized in [reeb-constructible-cylinder.md](reeb-constructible-cylinder.md); §2.3, ℝ-graphs as constructible ℝ-spaces with finite discrete pieces given by finite vertex and edge sets with attaching maps, refined by splitting edges at new vertices (Notation 2.7), the full subcategory **Reeb** of ℝ-**Top**, and Proposition 2.8, morphisms over a common critical set correspond bijectively to consistent vertex and edge maps, with the union of critical sets as a common refinement and the resulting description independent of the presentations, summarized in [reeb-rgraph.md](reeb-rgraph.md); the quotient of vertex points and edge intervals of Notation 2.7 is also the finite, height-oriented context of the realization of arbitrary simple graphs by dart cells, whose construction is adapted from reeb-ordering and whose path-component equivalence and naturality are new here; none is attributed to the paper, summarized in [reeb-graph-realization.md](reeb-graph-realization.md); §2.4, ℝ-spaces, the Reeb quotient by path components of levelsets, the quotient principle (Lemma 2.9), the Reeb functor (Proposition 2.10) and its point, a natural transformation from the identity making it a pointed endofunctor (Observation 2.11), Proposition 2.12, the Reeb functor carries constructible ℝ-spaces to ℝ-graphs, proved with the path components of the pieces as finite data, the levelset-preserving bijection from the Reeb quotient to their graph and the compact-to-Hausdorff theorem, from compact locally path-connected pieces without Hausdorff pieces or conditions on the endpoint maps, together with the full subcategory ℝ-**Top**ᶜ of §2.2 with all morphisms of ℝ-**Top** and the Reeb functor read after Proposition 2.13 as a functor ℝ-**Top**ᶜ → **Reeb**, summarized in [reeb-constructible-quotient.md](reeb-constructible-quotient.md), and Proposition 2.13, every ℝ-graph is naturally isomorphic to its Reeb graph, summarized in [reeb-rgraph.md](reeb-rgraph.md); §3 opening, the category **Int** of open intervals with inclusions; §3.1 Example 3.3 and §3.4, path components of inverse images over open intervals, maps induced by inclusions, and natural transformations induced by height-preserving maps; Notation 2.7 and Example 3.3 are also the context of the identification, for the piecewise-linear height of the realization of an arbitrary simple graph and every open interval, of path components of the preimage with components of the incidence graph of surviving vertices and active edges, natural in the interval, with a vertex-only form under endpoint coverage; it is a library construction and is attributed to none of Proposition 3.12, Theorem 3.17 and Proposition 3.18 of the paper, summarized in [reeb-graph-pl.md](reeb-graph-pl.md); §3.2, the cosheaf gluing condition, diagram (3.4), and its universal-property reading (3.5)–(3.6); §3.3 Definition 3.9, constructible cosheaves, used with the nonempty-source correction, Notation 3.11, the vertex and edge values on stars and gaps with their endpoint maps, Proposition 3.12, natural transformations between constructible cosheaves correspond bijectively to commuting short-interval maps, Remark 3.13, the common critical set, and Corollary 3.14, the short-interval isomorphism test, summarized in [reeb-constructible-cosheaf.md](reeb-constructible-cosheaf.md); §3.4 Proposition 3.15, gluing of the path-component pre-cosheaf, proved by local constancy along paths; the library proves the path step of that proof by finite subdivision and the gluing itself in factored form; Proposition 3.16, the path-component cosheaf of a constructible ℝ-space is constructible with the same critical set, proved from finitely many path components of every piece, summarized in [reeb-constructible-cylinder.md](reeb-constructible-cylinder.md); Theorem 3.17, the functors `𝒞'` and `𝒞''ℛ` from ℝ-**Top**ᶜ to **Csh**ᶜ are naturally isomorphic, with the comparison `η = 𝒞ρ` of its proof obtained by applying the path-component functor to the canonical projection, proved for `η` restricted to open intervals as a natural isomorphism into **Csh**ᶜ on all morphisms of ℝ-**Top**ᶜ, and for presentations whose pieces are locally path-connected with finitely many path components, without compactness, by the short-interval test applied to the map to the component graph, summarized in [reeb-constructible-comparison.md](reeb-constructible-comparison.md); Proposition 3.18, a constructible cosheaf realizing finite incidence data, with labelled uniqueness for arbitrary data obtained together with the map classification of Proposition 3.12, and the reconstruction of every constructible cosheaf from its extracted data, summarized in [reeb-constructible-representation.md](reeb-constructible-representation.md); Example 3.20, where gluing fails for connected components; Example 3.21, the topologist's sine curve, where `𝒞(𝕊, x)` and `𝒞ℛ(𝕊, x)` are not isomorphic; §3.5 Theorem 3.22, the restriction `𝒞''` of the path-component cosheaf functor to **Reeb** is an equivalence onto **Csh**ᶜ, with full faithfulness over a common critical set through Propositions 2.8 and 3.12 and the cylinder diagrams, and essential surjectivity through the data of a constructible cosheaf and Corollary 3.14, stated at value universe `0`, and the display locale functor `𝒟` of the paragraph after its proof, defined from the same data at a critical set with `𝒞𝒟 ≅ 1` and unique up to canonical natural isomorphism, summarized in [reeb-rgraph-cosheaf-equivalence.md](reeb-rgraph-cosheaf-equivalence.md); §4.1–4.2, the expansion `I^ε = (a - ε, b + ε)` for `ε ≥ 0` and the expansion functor `Ω_ε` with its unit; Definition 4.1 and Observations 4.10 and 4.12 (with the unit of Observation 4.11), `ε`-interleavings of pre-cosheaves and their form as natural transformations; Definition 4.4, the interleaving distance as the infimum of the interleaving parameters, with the empty infimum `∞`; Proposition 4.5, the interleaving distance is an extended pseudometric, by composition of interleavings, whose displayed reverse map `ψ³_I = ϕ¹_(I^ε₂) ∘ ψ²_I` should read `ψ¹_(I^ε₂)`; Theorem 4.6(i), stability of the component cosheaves under `‖f − g‖_∞ ≤ ε`, proved by the inclusions `f⁻¹(I) ⊆ g⁻¹(I^ε)` and the maps they induce on path components, which bound the interleaving distance of the component cosheaves by `‖f − g‖_∞`; Definition 4.14, Observation 4.15 and Propositions 4.16–4.17, the smoothing functor, its unit, its composition law and its nonexpansiveness; Theorem 4.18, smoothing restricts to endofunctors of **Csh** and **Csh**ᶜ, split into Proposition 4.20 below and Proposition 4.19, smoothing carries constructible pre-cosheaves to constructible pre-cosheaves, with the critical set `(S − ε) ∪ (S + ε)` of its proof; Proposition 4.19 is false under the literal Definition 3.9, which allows an empty source interval, since the point cosheaf satisfies that definition at `{0}` while its 1-smoothing satisfies it at no finite critical set; Proposition 4.19 and the **Csh**ᶜ half of Theorem 4.18 are proved for the corrected nonempty-source predicate, at the sorted shifted levels and for every value universe, with the enlargement maps and composition and commutation isomorphisms lifted to **Csh**ᶜ as library statements, summarized in [reeb-constructible-smoothing.md](reeb-constructible-smoothing.md); Proposition 4.20, smoothing carries cosheaves to cosheaves, proved, for two disjoint cover intervals whose thickenings meet, by a finite chain of cover intervals across the gap whose thickenings contain the common overlap, and Remark 4.21, the argument is not specific to sets; §4.3 Definition 4.22, the thickening functor `T_ε` with `X_ε = X × [-ε, ε]` and `f_ε(x, t) = f(x) + t`, whose displayed `T_ε[α] : (X_ε, f_ε) → (Y_ε, f_ε)` should read `(Y_ε, g_ε)`, Observation 4.23, the zero section `τ^ε`, Theorem 4.24, `𝒞T_ε ≅ S_ε𝒞` with the comparison `(ρ_f)_I = π₀[p_I]` of its proof, and Lemma 4.25, the first projection restricts to homotopy equivalences `f_ε⁻¹(I) → f⁻¹(I^ε)`, proved with a clamp for `λ` for every open interval, including `∅`, rays and `ℝ`, and every `ε ≥ 0`, with the comparison bijective, natural in intervals and in height-preserving maps, and, preceded by `π₀` of the zero section, equal to the smoothing unit, which is the projection form of the square in the proof of Proposition 4.35, together with the reparametrization `{(x, u) | u − ε ≤ f(x) ≤ u + ε}` of the proof of Theorem 4.27 (Figure 8), summarized in [reeb-geometric-thickening.md](reeb-geometric-thickening.md); Definition 4.22 is also the context of the library's addition map `T_ε T_δ → T_(ε+δ)`, with its lax associativity, unit and zero-section laws, its `π₀` compatibility with the composition isomorphism of Proposition 4.16, and the one-point non-isomorphism `T_1 T_1 P ≇ T_(1+1) P`; no source statement is claimed by it, and the semigroup isomorphisms of Observation 4.33 are proved independently only after the Reeb quotient, in [reeb-quotient-thickening-absorption.md](reeb-quotient-thickening-absorption.md), summarized in [reeb-geometric-thickening-addition.md](reeb-geometric-thickening-addition.md); Proposition 4.26, the thickening of an ℝ-graph is a constructible ℝ-space, proved for every graph object and every `ε ≥ 0`, at `ε = 0` through `T_0 ≅ 1` and for `ε > 0` by the sliding-window construction of the proof of Theorem 4.27 applied to graph input, instead of the source's piecewise linear argument, with the closed windows `f⁻¹[u − ε, u + ε]` presented exactly as quotients of finite sums of points and closed intervals, the shifted levels `(S − ε) ∪ (S + ε)` as critical set, affine stretches of edge fragments as cylinder maps, and the compact-to-Hausdorff step of Step 6 with Hausdorffness from the graph input; Step 4 of that proof writes `F_k = f⁻¹(b)` for some `b ∈ (b_k, b_{k+1})`, where its displayed decomposition and the maps of Step 5 require the closed window `f⁻¹[b − ε, b + ε]`, and the endpoint attaching maps of Step 5 need not be injective; Theorem 4.27 beyond graph input is not part of that graph route, summarized in [reeb-rgraph-thickening.md](reeb-rgraph-thickening.md); Theorem 4.27, the thickening of a constructible ℝ-space is constructible, proved in general form for every constructible ℝ-space and every `ε ≥ 0`, with pieces that need not be Hausdorff, by a thickening presentation whose pieces are closed windows carrying the quotient topology of their raw pieces and a homeomorphism whose inverse is continuous by descent along the quotient map of the thickened raw pieces, in place of the compact-to-Hausdorff step of Step 6, with Proposition 4.26 recovered as a specialization; Corollary 4.28, that `f_ε` has critical set `(S − ε) ∪ (S + ε)`, proved in the sense that the thickening is presented over these values in increasing order as an admissible critical set, without minimality or essentiality of every value; the point-set tools, presentation morphisms on a common grid, one-cylinder and general thickening presentations used for it are library statements, with no further source statement claimed by them, summarized in [reeb-thickening-constructible.md](reeb-thickening-constructible.md); Theorem 4.24 restricted to constructible ℝ-spaces, `𝒞'T_ε ≅ S_ε𝒞'` as functors ℝ-**Top**ᶜ → **Csh**ᶜ, natural in all height-preserving maps and lifted from the comparison `ρ` without a new geometric argument, with the zero section, `ε = 0` and graph specializations, and, distinct from it, the composite of the inverse of the comparison of Theorem 3.17 at the thickening with that restriction, `𝒞''ℛT_ε ≅ S_ε𝒞'`, a library statement extending the proof of Proposition 4.32 to constructible input that restricts on graph objects to the already-proved Proposition 4.32, with the unit of Observation 4.34 in the form of Proposition 4.35, summarized in [reeb-thickening-cosheaf-comparison.md](reeb-thickening-cosheaf-comparison.md); §4.4 Definition 4.30, the Reeb smoothing functor `U_ε = ℛT_ε`, defined on graph objects as the thickening, constructible by Proposition 4.26, followed by the Reeb functor; Example 4.31, items (1) and (3), the line stretched by `ε` in both directions and the loop of height at most `2ε` whose thickening has one component in every levelset, proved for every interval value and for the height fibers; Proposition 4.32, `𝒞''U_ε ≅ S_ε𝒞''`, with the comparison of its proof, the inverse of the comparison of Theorem 3.17 at the thickening followed by the comparison of Theorem 4.24, natural in every graph map, with its hom-component equation and the representative formula `[q(x, t)] ↦ [x]`; Observation 4.33, the contraction `d_R(U_εf, U_εg) ≤ d_R(f, g)` for the interleaving distance of the component cosheaves, and `U_0 ≃ 1`, constructed from `T_0 ≅ 1` and the Reeb projection of graph objects, without its semigroup isomorphisms; Observation 4.34, the unit `ζ^ε` as the zero section followed by the Reeb quotient; and Proposition 4.35, whose bottom arrow is drawn as the inverse of the comparison of Proposition 4.32, stated in the equivalent form `𝒞(ζ)` followed by the comparison equals `σ` and proved by exact cancellation of the comparison of Theorem 3.17 instead of the source's homotopy; the identification of the fibers and vertices of `U_εf` after Definition 4.30, which the source derives from Theorem 4.27 and Corollary 4.28, is not claimed in general, summarized in [reeb-rgraph-smoothing.md](reeb-rgraph-smoothing.md); Definition 4.36, of which only the statement shape is attributed, proved here independently on graph objects together with the distance as an infimum in the shape of Definition 4.4 and the library inequality from the cosheaf interleaving distance to the geometric one, summarized in [reeb-geometric-interleaving.md](reeb-geometric-interleaving.md), and with the library equality of the geometric and cosheaf interleaving distances, composition of geometric interleavings and the triangle inequality, as library statements; the enlargement `U_ε ⟶ U_δ`, monotonicity, self-smoothing `d_geo(A, U_ε A) ≤ ε` and nonexpansiveness of `U_ε` for `d_geo` are library statements without a numbered source, summarized in [reeb-geometric-interleaving-equivalence.md](reeb-geometric-interleaving-equivalence.md); Definition 4.30 and Observation 4.33 are also the context of the library's quotient comparison of the addition map, the homeomorphism `ℛT_εT_δ ≅ ℛT_(ε+δ)` with forward map `ℛ` of the addition map, its coherence, and the natural isomorphism from `ℛT_εT_δ` to `U_(ε+δ)` on graph objects; no source statement is claimed by it, summarized in [reeb-quotient-thickening-addition.md](reeb-quotient-thickening-addition.md); Observation 4.33, first bullet, the semigroup isomorphisms, of which only the statement shape `U_εU_δ ≅ U_(ε+δ)` on graph objects is attributed and which is proved here independently through the library's absorption isomorphism `ℛT_εℛ ≅ ℛT_ε` at thickenings of graph objects and the isomorphism from `ℛT_εT_δ` to `U_(ε+δ)`, with associativity, unit laws and compatibility with the composition isomorphism of Proposition 4.16 as library statements, summarized in [reeb-quotient-thickening-absorption.md](reeb-quotient-thickening-absorption.md); for Example 3.21, non-injectivity of the comparison at `ℝ` is proved, non-isomorphism of the two cosheaves is not claimed, summarized in [reeb-quotient-comparison.md](reeb-quotient-comparison.md#the-topologists-sine-curve).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib path components](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Connected/PathConnected.lean): `ZerothHomotopy`, `ZerothHomotopy.lift`, `ZerothHomotopy.sound` and `pathConnectedSpace_iff_zerothHomotopy`; [paths](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Path.lean): `Path.map`; [open sets](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Sets/Opens.lean): `TopologicalSpace.Opens`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib path-connectedness](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Connected/PathConnected.lean): `JoinedIn`, `joinedIn_iff_joined`, `pathSetoid` and `ZerothHomotopy`; [quotient homeomorphisms](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Homeomorph/Quotient.lean): `Homeomorph.Quotient.congrRight` and `Homeomorph.quotientBot`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib topologist's sine curve](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Counterexamples/TopologistsSineCurve.lean) (outside the `Mathlib` library target): the definitions `S`, `Z`, `T`, `w` and the non-path-connectedness proof, adapted in `TDA.Reeb.QuotientComparisonSineCurveExamples` with the graph restricted to `0 < x ≤ 1`, as described in [reeb-quotient-comparison.md](reeb-quotient-comparison.md#the-topologists-sine-curve).
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib simple-graph components](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean#L390-L493): `SimpleGraph.ConnectedComponent`, `connectedComponentMk` and `ConnectedComponent.map`, with nonemptiness part of `SimpleGraph.Connected`; [graph homomorphisms on darts](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Maps.lean#L372-L378): `SimpleGraph.Hom.mapDart`. Used by the realization of simple graphs in [reeb-graph-realization.md](reeb-graph-realization.md). [Unoriented edges of darts](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/SimpleGraph/Dart.lean#L61-L103): `SimpleGraph.Dart.edge`, `Dart.edge_mem`, `Dart.edge_symm` and `dart_edge_eq_iff`; with `SimpleGraph.induce`, `ConnectedComponent.lift`, `SimpleGraph.IsBipartiteWith` and [restricted quotient maps](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Constructions.lean#L645-L650), `Topology.IsQuotientMap.restrictPreimage_isOpen`, used by the incidence-graph comparison in [reeb-graph-pl.md](reeb-graph-pl.md).
- [ReebOrdering-aa7d10f](#ReebOrdering-aa7d10f) — [uda-lab/reeb-ordering, `ReebOrdering/GraphRealisation.lean`](https://github.com/uda-lab/reeb-ordering/blob/aa7d10f4f7dc0474b76f17ea81afcab5a230d521/ReebOrdering/GraphRealisation.lean#L26-L219) at commit `aa7d10f4f7dc0474b76f17ea81afcab5a230d521` (blob `6b79160f368a9d6fd63f2d52f1db4d9c5697cfa8`), Copyright 2026 Tomoki Uda, [Apache License, Version 2.0](https://github.com/uda-lab/reeb-ordering/blob/aa7d10f4f7dc0474b76f17ea81afcab5a230d521/LICENSE): construction source of the dart-cell realization of simple graphs, its lift and its edge and walk paths, adapted and not imported; the adapted declarations and changes are listed in [reeb-graph-realization.md](reeb-graph-realization.md).
- [ReebOrdering-aa7d10f](#ReebOrdering-aa7d10f) — [uda-lab/reeb-ordering, `ReebOrdering/GraphRealisation.lean`](https://github.com/uda-lab/reeb-ordering/blob/aa7d10f4f7dc0474b76f17ea81afcab5a230d521/ReebOrdering/GraphRealisation.lean#L222-L364) at the same commit and blob: source of the one-edge winding map, its vanishing on deleted-edge walks and the covering-lift proof that a simply connected realization forces acyclicity, adapted and not imported; the adapted declarations and changes are listed in [reeb-graph-cycle-obstruction.md](reeb-graph-cycle-obstruction.md).
- [ReebOrdering-aa7d10f](#ReebOrdering-aa7d10f) — [uda-lab/reeb-ordering, `ReebOrdering/GraphRealisation.lean`](https://github.com/uda-lab/reeb-ordering/blob/aa7d10f4f7dc0474b76f17ea81afcab5a230d521/ReebOrdering/GraphRealisation.lean#L372-L815) at the same commit and blob: source of the leaf collapse, the leaf slide, the leaf homotopy equivalence and the induction showing that the realization of a finite tree is contractible, with the finite tree criterion, adapted and not imported; the adapted declarations and changes are listed in [reeb-graph-tree-contraction.md](reeb-graph-tree-contraction.md). The source's Hasse-order result is not ported.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib order-connected sets](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Order/Interval/Set/OrdConnected.lean): `Set.OrdConnected`; [convexity on ℝ](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Convex/Basic.lean): `Convex.add`, `convex_iff_ordConnected`; [interval sums](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Order/Group/Pointwise/Interval.lean): `Set.Icc_add_Icc`; [thickenings](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/Thickening.lean): `Metric.thickening`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib unit-interval subdivision](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/UnitInterval.lean): `exists_monotone_Icc_subset_open_cover_unitInterval`, the positive-mesh lemma via `lebesgue_number_lemma_of_metric`; [subpaths](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Subpath.lean): `Path.subpath`, `Path.range_subpath_of_le`, `Path.subpath_self` and `Path.concat`; [relations](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Relation.lean): `Relation.ReflTransGen`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib over categories](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Comma/Over/Basic.lean): `Over`, `Over.mk`, `Over.homMk` and `Over.w`; [topological spaces as a category](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Category/TopCat/Basic.lean): `TopCat.of` and `TopCat.ofHom`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib pairwise diagrams](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Category/Pairwise.lean): `Pairwise`, `Pairwise.diagram` and `Pairwise.cocone`; [colimits in `Type`](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Limits/Types/Colimits.lean): `Types.isColimit_iff_coconeTypesIsColimit`; [colimit types](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Limits/Types/ColimitType.lean): `Functor.ColimitType` and `ιColimitType_eq_iff`; [pairwise sheaf condition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/Sheaves/SheafCondition/PairwiseIntersections.lean): `TopCat.Presheaf.IsSheafPairwiseIntersections`.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib uniform extended distance](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/MetricSpace/UniformConvergence.lean): the extended supremum distance on `α →ᵤ β` for an arbitrary domain, `UniformFun.edist_def`, `UniformFun.edist_le` and the `PseudoEMetricSpace (α →ᵤ β)` instance; [finite-indexed Pi distances](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Topology/EMetricSpace/Pi.lean), which do not apply to an arbitrary domain.
- [mathlib-0df444a](#mathlib-0df444a) — [Mathlib reproducing kernel Hilbert spaces](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/InnerProductSpace/Reproducing.lean): `RKHS`, `RKHS.kerFun`, `RKHS.posSemidef_tfae`, `RKHS.OfKernel` and Moore's theorem `RKHS.OfKernel.kernel_ofKernel` (mathlib cites Paulsen–Raghupathi); [Schur product theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Matrix/Order.lean): `Matrix.PosSemidef.hadamard` over arbitrary index types. Used by [weighted-kernel-embedding.md](weighted-kernel-embedding.md).

- [LOT21-v4](#LOT21-v4) — [Leygonie–Oudot–Tillmann, *A Framework for Differential Calculus on Persistence Barcodes*, Lemma 4.6 and Proposition 4.5](https://arxiv.org/pdf/1910.00960v4): inverse-image restriction of a supplied interval decomposition under a continuous increasing real map and its use for ordering-equivalent barcode templates. The finite cut and decomposition-free rank transport construction is summarized in [finite-rank-reindex.md](finite-rank-reindex.md); it is a library construction, not a real-index decomposition or template theorem attributed to the paper.

- [diagram transport at attained grades](sublevel-diagram-transport.md): the two occurrence-multiset laws for ordering-equivalent genuine finite-face filters and strictness only on attained values are direct constructions from the existing library definitions. They reuse [mathlib increasing enumeration uniqueness](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Finset/Sort.lean#L260) and the existing canonical rank-barcode uniqueness theorem; no arbitrary ambient-threshold naturality or decomposition theorem is attributed to a paper.

- [MN13](#MN13) — [Mischaikow–Nanda, *Morse Theory for Filtrations and Efficient Computation of Persistent Homology*](https://people.maths.ox.ac.uk/nanda/source/DMPers-Final.pdf), `TDA.Persistence.Morse.AcyclicMatching`:
  - Def. 2.2 ↦ `IsMatching` + `IsMNAcyclic`, comparison mode **specialization** (simplicial complexes with the standard ±1 incidence, where MN's ≺ and unit-incidence condition both become `⋖`; the Lean predicates do not assume finiteness), with the whole-diagram form `IsAcyclic` proved equivalent to `IsMNAcyclic` (`isAcyclic_iff_isMNAcyclic`, `isMNAcyclic_iff_irrefl`);
  - Def. 4.1 for sublevel frames ↦ `IsFilteredAcyclicMatching`, comparison mode **specialization** (sublevel frames of one filter function, simplicial complexes), with the nested-family reduction argued in [the note](discrete-morse-matchings.md#filtered-acyclic-matchings) and the equal-grade equivalence proved (`isFilteredAcyclicMatching_iff`);
  - Thm. 4.3 ↦ no declaration; comparison mode **background** for #1041 only;
  - `IsTopologicalRank` / `isAcyclic_iff_exists_rank` are a library derivation (**extension**) attributed to no numbered result.
  - `TDA.Persistence.Morse.FiniteInputMatching` (the executable checker `MatchingInput.check` on finite inputs, `CertifiedMatching` and its critical report) is a library derivation (**extension**) attributed to no numbered result.
  - `TDA.Persistence.Morse.FiniteInputMatchingGeneration` (the greedy generator `MatchingInput.generate` of certified same-grade matchings on finite inputs) is a library derivation (**extension**) attributed to no numbered result; MN13 §5.1 `MorseReduce` (a different, coreduction-based algorithm) and its verification Thm. 5.1 are **background**.
  - Def. 2.1 (p. 332) ↦ no declaration; comparison mode **background**: it is the source of the incidence κ(η, ξ), the coefficient of ξ in ∂η, which the mapping below reads as `D ξ η`; see the [comparison with MN13](discrete-morse-cancellation.md#comparison-with-mn13).
  - The remark of §5.1 that constructing an optimal acyclic matching is NP-hard in general ↦ no declaration; comparison mode **background**: [the matchings note](discrete-morse-matchings.md) cites it only to scope its list of what is not provided, and claims no optimality, maximality or minimality of the generated matching.
  - For the unit cancellation in namespace `TDA.Persistence.Morse.Cancellation` (module `TDA.Persistence.Morse.UnitCancellation`), the reduction step of the proof of Thm. 2.4, eqs. (8)–(10), and Lemma 2.5 with its homotopy Θ ↦ `reducedDifferential`, `projection`, `inclusion`, `homotopy` and the contraction identities (`reducedDifferential_sq_zero`, `projection_mul`, `mul_inclusion`, `projection_mul_inclusion`, `one_sub_inclusion_mul_projection`, which states Lemma 2.5's homotopy identity with the original boundary in the term `∂ ∘ Θ`, where MN print the boundary generated by κ_Q); comparison mode **specialization**. MN's κ(η, ξ) is the coefficient of ξ in ∂η, so κ(η, ξ) = `D ξ η`, with Q = `a` and w(Q) = `b`. The unit κ(w(Q), Q) is specialised to `D a b = 1`; no rescaling by a general unit is provided. MN state the step inside an acyclic matching over a PID, and leave the chain-map property to the reader. The Lean statements need neither acyclicity nor a PID: any commutative ring works, which is an **extension** of the coefficient setting.
  - For the same module, the filtration argument of the proof of Prop. 4.4 for one pair, which treats only ψ_Q and φ_Q ↦ `projection_gradeNonincreasing` and `inclusion_gradeNonincreasing`; comparison mode **specialization** (one pair, an integer grade in place of MN's frame index b).
  - Also for the same module, the grade theorems for κ_Q and Θ (`reducedDifferential_gradeNonincreasing`, `homotopy_gradeNonincreasing`), `isFilteredDifferential_reduced`, the unequal-grade fixture in `TDA.Persistence.Morse.UnitCancellationExamples`, `isFilteredDifferential_boundary`, `GradeNonincreasing.mul` and the annihilation identities (`homotopy_mul_homotopy`, `projection_mul_homotopy`, `homotopy_mul_inclusion`) are a library derivation (**extension**) attributed to no numbered result; MN Def. 4.1, which keeps each pair within one frame, is **background**. These are source mappings for the single reduction step only; Thm. 4.3 stays **background** for #1041.
  - For the filtered contraction structure `TDA.Persistence.Morse.Cancellation.FilteredContraction` (module `TDA.Persistence.Morse.FilteredContraction`): the structure, `refl`, `copy`, `trans`, `reindex`, `differential_eq`, the three `*_target` theorems (`sq_zero_target`, `isBasedDifferential_target`, `isFilteredDifferential_target`), the vector identities (`proj_mulVec_incl_mulVec`, `sub_incl_mulVec_proj_mulVec`), `GradeNonincreasing.add` and the G1/G2 fixtures in `TDA.Persistence.Morse.FilteredContractionExamples` are a library derivation (**extension**) attributed to no numbered result. `ofUnitPair` repackages the already-mapped reduction step and adds no source claim. Thm. 4.3 remains **background** for #1041; no mapping to the statement of Thm. 2.4 is added.
  - For the grade-sublevel homology of module `TDA.Persistence.Morse.FilteredHomology`: the definitions (`DegreeSupported`, `sublevelChains`, `sublevelCycles`, `sublevelBoundaries`, `sublevelHomology`, `sublevelHomologyMap`), the persistence module `sublevelHomologyPModule`, `sublevelBoundaries_le_sublevelCycles`, the `FilteredContraction` support, cycle and boundary lemmas, `sublevelHomologyEquiv`, `sublevelHomologyIso`, `finrank_sublevelHomology_eq` and the H1–H3 fixtures in `TDA.Persistence.Morse.FilteredHomologyExamples` are a library derivation (**extension**) attributed to no numbered result. Thm. 4.3 remains **background** for #1041; this module adds no mapping to it, and a comparison, if one is made, belongs to the main theorem of #1041 under the source-fidelity process.
  - For iterated cancellation in module `TDA.Persistence.Morse.IteratedCancellation`: `IsPivotSchedule`, `isPivotSchedule_iff_get`, `cancelStep`, `scheduleMatrix`, the one-step lemmas (`cancelStep_apply_of_eq_zero`, `IsPivotSchedule.cancelStep_apply_snd`, `IsPivotSchedule.cancelStep`, `IsPivotSchedule.head_not_mem`, `IsPivotSchedule.isUnitPair_reducedDifferential`), `scheduleSurvivors`, `criticalSet`, `Critical`, `criticalDifferential`, `card_critical`, `survivorEquiv`, `cancelOn`, `ofScheduleOn`, `toUniv`, `ofSchedule`, `ofSchedule_congr`, `criticalDifferential_eq`, `isFilteredDifferential_criticalDifferential` and the H1/H2/N fixtures in `TDA.Persistence.Morse.IteratedCancellationExamples` are a library derivation (**extension**) attributed to no numbered result. Each step repeats the reduction step already mapped for `TDA.Persistence.Morse.Cancellation`, through `ofUnitPair`, and adds no source claim. The register records only the reduction step in the outline of the proof of Thm. 2.4 as consulted, so no mapping to the statement of Thm. 2.4 or to an iteration in MN13 is added. Thm. 4.3 remains **background** for #1041.
  - For the pivot schedule of a certified matching in module `TDA.Persistence.Morse.MatchingSchedule`: `coverIncidence` and the cover lemmas (`boundary_eq_coverIncidence`, `isCover_of_boundary_ne_zero`, `boundary_eq_one_of_isCover`, `boundary_ne_zero_iff`), `schedule` and its lemmas (`schedule_perm`, `schedule_pairwise_rank_le`, `scheduleEndpoints_perm`), `rank_lt_of_boundary_ne_zero`, `isPivotSchedule_schedule`, `mem_criticalSet_schedule`, `card_critical_schedule`, `morseDifferential`, `morseContraction`, `isFilteredDifferential_morseDifferential`, `morseHomologyIso` and the S1–S3 fixtures in `TDA.Persistence.Morse.MatchingScheduleExamples` are a library derivation (**extension**) attributed to no numbered result. The contraction repeats the reduction step already mapped for `TDA.Persistence.Morse.Cancellation`, through `ofSchedule` and `ofUnitPair`, and adds no source claim. No mapping to Def. 2.2 beyond the existing one, to the statement of Thm. 2.4 or to an iteration in MN13 is added. Thm. 4.3 remains **background** for #1041.
  - For the simplicial bridge and the Morse persistence theorem in module `TDA.Persistence.Morse.SimplicialBridge`: the support and cycle equivalences (`sublevelSupported_iff_prefixSupported`, `cycleInput_iff_mem_sublevelCycles`), `boundaryCycleCoordinates` and its kernel and surjectivity lemmas, `boundaryHomologyEquiv`, `boundaryHomologyEquiv_mk`, `boundaryHomologyEquiv_naturality`, `boundaryHomologyIso` and its component lemmas, `finrank_sublevelHomology_boundary`, `CertifiedMatching.morseSublevelModuleIso` and its component and class lemmas, `finrank_simplicialHomology_eq`, `rankOfStructureMap_sublevelModule_eq` and the M1–M7 fixtures in `TDA.Persistence.Morse.SimplicialBridgeExamples` are a library derivation (**extension**) attributed to no numbered result. Thm. 4.3 remains **background**: no source text was consulted for this module, and no comparison of `morseSublevelModuleIso` with Thm. 4.3 is recorded.
  - For the reducer order in module `TDA.Persistence.Morse.ReducerOrder`: `key`, `key_injective`, `key_lt`, `key_lt_of_ne_zero`, `sortList` and its lemmas (`sortList_perm`, `pairwise_sortList_le`, `pairwise_sortList`, `sortList_eq_of_perm`), `sortedGenerators` and its lemmas (`sortedGenerators_eq`, `mem_sortedGenerators`, `pairwise_sortedGenerators`, `nodup_sortedGenerators`, `length_sortedGenerators`), `reducerEquiv`, `reducerEquiv_apply`, `key_strictMono`, `lt_iff_key_lt`, `monotone_grade`, `reducerMatrix` and its lemmas (`reducerMatrix_sq_zero`, `isFilteredDifferential_reducerMatrix`, `strictBoundary_submatrix`, `strictBoundary_reducerMatrix`, `lowersDegree_reducerMatrix`, `reducerMatrix_normalForm_input`), `reducerContraction` and its `_proj`, `_incl` and `_htpy` lemmas, `reducerHomologyIso` and the R1–R3 fixtures in `TDA.Persistence.Morse.ReducerOrderExamples` are a library derivation (**extension**) attributed to no numbered result. No source text was consulted for this module.
  - For the graded reducer output in module `TDA.Persistence.Morse.ReducerDiagram`: the builders `reduced`, `pivotPairs`, `essentialIndices`, `pairOccurrence`, `occurrences` and `diagram` with `mem_pivotPairs`, `mem_essentialIndices`, `occurrences_boundary` and `diagram_boundary`, the instances `decidableStrictBoundary` and `decidableLowersDegree`, `stage` and its lemmas (`grade_le_iff_lt_stage`, `stage_le`, `stage_mono`), `countP_diagram`, `sublevelSupported_iff_prefixSupported`, `sublevelCycles_eq_originalCycleSpace`, `mem_sublevelBoundaries_iff_originalBoundary`, `prefixHomologyEquiv` and its lemmas (`prefixHomologyEquiv_mk`, `prefixHomologyEquiv_naturality`, `finrank_range_sublevelHomologyMap_eq`), `rankOfStructureMap_eq_countP`, `diagram_isPositive`, `eq_diagram_of_rankCounts`, `reducerOccurrences`, `reducerDiagram`, `rankOfStructureMap_eq_countP_reducerDiagram`, `reducerDiagram_isPositive`, `eq_reducerDiagram_of_rankCounts` and the P1–P3 fixtures in `TDA.Persistence.Morse.ReducerDiagramExamples` are a library derivation (**extension**) attributed to no numbered result. No source text was consulted for this module.
  - For the reducer run in module `TDA.Persistence.Morse.MorseDiagram`: the builders `morseOccurrences` and `morseDiagram`, `perm_of_degreePoints_eq`, the tie-order theorems `reducerDiagram_eq_of_linearOrder` and `reducerOccurrences_perm_of_linearOrder`, `rankOfStructureMap_sublevelModule_eq_countP`, `morseDiagram_isPositive`, `morseDiagram_eq_dgm`, `morseDiagram_eq_outputDiagram`, `morseDiagram_eq_morseDiagram`, `morseOccurrences_perm`, `morseOccurrences_perm_of_run_eq_some` and the Q1–Q6 fixtures in `TDA.Persistence.Morse.MorseDiagramExamples` are a library derivation (**extension**) attributed to no numbered result. No source text was consulted for this module.

- [BE-1312.1231](#BE-1312.1231) — background only: `TDA.Simplicial.Collapse` (`IsFreePair`, `deletion`, `ElementaryCollapsesTo`, `CollapsesTo` and their lemmas) and the fixtures of `TDA.Filtration.AlphaCollapseExamples`, `TDA.Simplicial.CollapseHomology` (the retraction, the homotopy equivalence and the homology isomorphisms of collapses), `TDA.Persistence.CollapsePersistence` (`isIso_inclusionHom_of_collapsesTo`, `collapseInclusionIso`) and the fixtures of `TDA.Persistence.CollapsePersistenceExamples` are a library derivation (**extension**) attributed to no numbered result. No source text was consulted for these modules. `TDA.Simplicial.CollapseCertificate` (`IsFreePairTable`, `collapseTable`, `runSteps`, `checkSteps` and their soundness and completeness theorems) and the fixtures of `TDA.Simplicial.CollapseCertificateExamples` and `TDA.Filtration.AlphaCollapseCertificateExamples` are likewise a library derivation (**extension**) attributed to no numbered result; no source text was consulted for them. `TDA.Filtration.CollapseCertificateFamily` (`HasGradeTable`, `stageTable`, `criticalGrades`, `checkCertificates` and their regime, soundness and completeness theorems), `TDA.Persistence.CollapseCertificatePersistence` and the fixtures of `TDA.Filtration.AlphaCollapseFamilyExamples` and `TDA.Persistence.CollapseCertificatePersistenceExamples` are likewise a library derivation (**extension**) attributed to no numbered result; no source text was consulted for them.
- [BE-1312.1231](#BE-1312.1231) — `TDA.Filtration.Alpha` (#1077): comparison mode **background**. The review of #1077 reported a comparison with v3 §3, equations (3)–(5), (8), and Lemma 3.1; the entry records it as reported, with its unverified basis, and this register has not verified it, so no numbered result is attributed. `voronoiFamily`, `complex`, `carrier`, `filter`, `isLeast_grade`, `isLeast_sq_dist` and `sublevel_eq_complex` are described in their own terms in the module and in [closed cells and squared entrance grades](alpha-filtration-and-signed-coverage.md#closed-cells-and-squared-entrance-grades).
- [EO-2018-J-06](#EO-2018-J-06) — background only: the review of #1077 reported inspecting its §5; no declaration is attributed to it.
- [BKRR-2203.03571](#BKRR-2203.03571) — background only, as prior work cited by #1118 with version and comparison mode unknown. `TDA.Persistence.AlphaCech` (`isIso_alphaIncl_cech`, `isIso_alpha_filtration_le_cech`, `isIso_alphaCechComparison_app`, `alphaCechIso` and its lemmas) and `ConvexNerve.isIso_simplicialHomologyIncl_of_compact` are a library derivation (**extension**) attributed to no numbered result. At each nonnegative squared grade the restricted balls of α and the closed balls of Čech are compact convex families on the same labels with equal unions; `exists_pos_common_convex_thickening` gives one small open thickening that preserves both labelled nerves, and the library's nerve-inclusion theorem for open convex families with equal unions, `ConvexNerve.isIso_simplicialHomologyIncl`, applies to the thickenings. Below zero both stages are empty. `TDA.Persistence.AlphaRadiusStability` (`alphaRadiusCechIso`, `alphaRadiusDiagram_eq_cech`, `bottleneck_alphaRadiusDiagram_le_displacement` and the related declarations) is a library derivation (**extension**) attributed to no numbered result: it reindexes `alphaCechIso` by the squared radius and transports the existing Čech displacement bound `Cech.bottleneck_dgm_le_displacement` along it.
- Topology modules of #1098, #1099, #1105, #1111 and #1143 — `TDA.Topology.NerveThickening`, `Realization`, `SubdivisionRealization`, `SubdivisionMesh`, `SubdivisionLastVertex`, `NerveStarLabeling`, `ConeCarrierComparison`, `ConvexNerveInclusion` and their fixtures are library derivations (**extension**) attributed to no source. The bodies of these pull requests cite no third-party source; #1064, the contract of #1098, cites [BKRR-2203.03571](#BKRR-2203.03571) §3 only for the larger comparison and calls the thickening statement an independent proof route. See [realizations, subdivision mesh and nerves of nested convex families](../api.md#realizations-subdivision-mesh-and-nerves-of-nested-convex-families) and the [note on nerves of nested convex families](convex-nerve-inclusion.md).
- [Puuska17-v1](#Puuska17-v1) — [Puuska, *Erosion distance for generalized persistence modules*](https://arxiv.org/html/1710.01577v1), Definitions 5, 17, 23 and 29 and Theorems 22 and 30, cited by [weak-pair rank erosion](rank-erosion.md): comparison mode **background** for each. Definition 5 (the erosion distance d_E), Definition 17 (the rank invariant as the image of F(a < b)) and Definition 23 (the shift Ω_ε(a) = a + ε·1) ↦ no declaration; the comparison of 2026-11-20 recorded in the entry covers the pair convention and the diagonal shift of `StrictRankErosion` and `strictRankErosionDistance`, and no agreement of the library predicates with the source beyond it. Definition 29 (the pair set Dgm′ and d_T) ↦ no declaration; the pair set of `CoordinateQTame` has the same shape, and no comparison with the source is claimed. Theorem 22 and Theorem 30 ↦ no declaration; they are not covered by the comparison of 2026-11-20, and no statement of either is recorded here.


<a id="SFL11"></a>
### SFL11 — C₀ universality and measure separation

- **Identity/version:** Bharath K. Sriperumbudur; Kenji Fukumizu; Gert R. G. Lanckriet. *Universality, Characteristic Kernels and RKHS Embedding of Measures*. [JMLR 12(70), 2389–2410 (2011)](https://www.jmlr.org/papers/v12/sriperumbudur11a.html), [journal PDF](https://www.jmlr.org/papers/volume12/sriperumbudur11a/sriperumbudur11a.pdf). Submitted 2010-03, revised 2010-10, published 2011-07 (p. 1).
- **Printed affiliations:** Sriperumbudur: Gatsby Computational Neuroscience Unit, University College London; Fukumizu: The Institute of Statistical Mathematics; Lanckriet: Department of Electrical and Computer Engineering, University of California, San Diego.
- **Use/classification:** Proposition 2 relates C₀ density and finite signed-measure injectivity. `GaussianMeasureEmbedding` and `GaussianUniversality` specialize the endpoint to the full-plane Gaussian and the existing RKHS. The spectral proof uses mathlib's Gaussian characteristic function; `norm_signedEmbedding_sq` gives the Gaussian energy identity relevant to Proposition 4. The general kernel equivalences and the full radial-kernel equivalences of Proposition 5 are not formalized. [Exact statements and weighted persistence-measure consumers](gaussian-measure-universality.md).
- **Rights/evidence:** **U**, inspected 2026-10-20. The PDF prints ©2011 the three authors; the inspected article page and PDF establish no article-specific third-party reuse grant. This entry supplies metadata, links and an original mathematical summary. No article text or figures are reproduced; broader copying, article input or redistribution requires the clarification described in U.

<a id="TauCeti-b971ef7"></a>
### TauCeti-b971ef7 — signed C_c functional decomposition

- **Identity/version:** The Tau Ceti contributors, [TauCeti at b971ef7017efd17b28899a41289f2f11cdced2a2](https://github.com/TauCetiProject/TauCeti/tree/b971ef7017efd17b28899a41289f2f11cdced2a2), specifically [signed Riesz representation](https://github.com/TauCetiProject/TauCeti/blob/b971ef7017efd17b28899a41289f2f11cdced2a2/TauCeti/MeasureTheory/Integral/RieszMarkovKakutani/Signed.lean) and the three `toReal` helpers in [compactly supported continuous maps](https://github.com/TauCetiProject/TauCeti/blob/b971ef7017efd17b28899a41289f2f11cdced2a2/TauCeti/Topology/ContinuousMap/CompactlySupported.lean).
- **Use/classification:** `TDA.Topology.C0MeasureRepresentation` adapts the necessary C_c positive/negative decomposition privately to the pinned mathlib, retaining the copyright, authors, license and change notice. Its public bounded C₀ representation adds finite-mass bounds and uniform cutoff density. The source snapshot pins mathlib `e3e75e86143b43849829fdcd44a39a6b0fe35234`; the adaptation
was made against mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, tda-lib's pin at the
time (now `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`). The adapted source is not a package dependency. Compact-domain kernel universality in that snapshot does not supply the noncompact C₀ theorem.
- **Rights/evidence:** **AP2**, inspected 2026-10-20, the pinned repository [LICENSE](https://github.com/TauCetiProject/TauCeti/blob/b971ef7017efd17b28899a41289f2f11cdced2a2/LICENSE) and source headers. The inspected tree has no NOTICE file. The adapted file preserves the source notice and identifies its immutable source and modifications; tda-lib also distributes Apache-2.0 in its root LICENSE.

<a id="CDGO13-v3"></a>
### CDGO13-v3 — persistence rectangle measures

- **Identity/version:** Frédéric Chazal; Vin de Silva; Marc Glisse; Steve Oudot. *The structure and stability of persistence modules*. [arXiv:1207.3674v3](https://arxiv.org/abs/1207.3674v3), 20 March 2013; [PDF](https://arxiv.org/pdf/1207.3674v3).
- **Use/classification:** `PersistenceMeasure` constructs the image-and-kernel quotient of Proposition 2.5 (§2.2), proves finite-dimensionality from q-tameness, the Proposition 2.3 four-rank identity, and coordinate-splitting additivity. `PersistenceMeasureEssential` constructs the essential birth-strip measure by eventual finite-target image quotient dimensions, following the boundary considered in §2.6. `PersistenceMeasureBox` proves the finite-rectangle inequality of Lemma 4.22 (§4.6) from actual interleaving maps, requiring only a finite expanded crossing image in its local form. This is an ingredient of Theorems 4.20–4.21; the finite-birth matching conclusion is formalized below through finite saturation and global compactness. See [persistence rectangle measures](persistence-rectangle-measure.md) and [interleavings and rectangle measures](persistence-measure-box.md).

The library's `TDA.Persistence.CenteredImageSmoothing` API defines the module whose
fiber at `t` is the image of `M_(t−η → t+η)`. It proves the projection and inclusion
maps, both naturality squares, and vanishing exactly when that structure map is zero,
with no finite-dimensionality, q-tameness or left-bound assumption.
`CenteredImageSmoothingDimensions` derives
finite-dimensional fibers and q-tameness from q-tameness at positive radius;
`CenteredImageSmoothingLeftBounded` shifts a zero left tail from `a` to `a+η`.
`CenteredImageSmoothingInterleaving` constructs the actual radius-`η` interleaving
and bounds the real interleaving distance. `CenteredImageSmoothingRank` states that,
for every `s ≤ t`, the `ℕ∞` rank of the structure map of
`CenteredImageSmoothing.module η M` from `s` to `t` equals the rank of
`M_(s−η → t+η)`, including the diagonal. It derives the `Module.finrank` equality
for q-tame input at positive radius. The interval, ray and infinite singleton-sum
fixtures check the construction at narrow, wide and equality widths, at the ray
endpoint, and on a q-tame module with an infinite-dimensional fiber.
Issue #1568 identifies §4.5, Definition 4.12 and Proposition 4.14 as source context
for the construction and approximation. This entry records the Issue's library
contract and makes no primary-source comparison. The shifted left bound and the exact
rank identity are explicit library requirements of that Issue.

The Issue associates
`realInterleavingDistance_eq_bottleneck_of_leftBounded_qTame` with the
left-bounded finite-birth specialization of CDGO13-v3, Theorem 4.11, and its
approximation step in §4.5. This records the Issue's source mapping and Lean
contract; it makes no primary-source comparison. The reverse inequality applies
the existing pfd result to centered-image smoothings and uses forward stability
for the same extracted diagrams. See
[the q-tame isometry API](../api.md#q-tame-persistence-rectangle-measures).

`PersistenceMeasureEssentialBox` proves the positive-death boundary case of
CDGO13-v3, Proposition 4.23 (§4.6), for q-tame source and target, directly from
interleaving maps on image quotients. The essential value is then the attained
minimum of §2.6. Its raw inequality of defined natural-valued `Module.finrank` minima needs only
target q-tameness; that weaker assumption does not identify the source minimum
with its genuine essential boundary count. No essential matching or diagram
decomposition is assumed. See
[interleavings and essential birth strips](persistence-measure-essential-box.md).

`IntegerContentAtoms` formalizes the finite local atomic representation behind
CDGO13-v3, Theorem 2.8, using compact open decorated cells. `DecoratedMeasureCuts`,
`DecoratedRectangleCells` and `DecoratedRectangleTopology` retain boundary
decorations. `PersistenceMeasureBoxContent` and `PersistenceMeasureContent`
construct the actual module content from quotient split identities.
`PersistenceMeasureDiagram` extracts finite-death multiplicities with exact
rectangle counts; `PersistenceMeasureEssentialContent`,
`PersistenceMeasureEssentialDiagram` and `PersistenceMeasureExtendedDiagram`
add the essential boundary, exact tail counts and local finiteness.
`PersistenceMeasureDiagramCountability` proves countable support, and
`PersistenceMeasureLowerBound` transfers a module zero tail to a birth lower
bound. `LocallyFiniteMatchingCompactness` proves algebraic bottleneck
stability for the extracted finite-birth diagrams, and `RipsQTameBottleneck`
identifies the finite-space Rips bottleneck with the bottleneck of the existing
full finite diagrams. `RipsQTameInfiniteMetricStability` proves the exact
factor-two ambient Hausdorff bound for complete q-tame diagrams of nonempty
totally bounded Rips spaces, its compact Gromov–Hausdorff consequence, and
convergence from finite samples of variable cardinality to a totally bounded
target diagram. Isometric relabelling preserves the actual decorated diagram
through its rectangle and essential-strip contents, without an order-preserving
isometry assumption. These are Rips consumers of finite-net q-tameness and the
algebraic stability theorem, consistent with the general metric stability
results in §5.2; they retain the library's closed-diameter parameter and
empty-negative-tail conventions. Birth-at-minus-infinity strata for unrestricted
q-tame modules and finite-diagram compatibility for arbitrary q-tame modules
remain open. See
[integer contents on decorated cells](persistence-measure-atoms.md).

- **Rights/evidence:** **U**, inspected 2026-10-23. The source is used for mathematical statements and an original formal proof; no source prose, figures or source code are redistributed.

`PersistenceMeasureMatching` formalizes the finite local matching step of
CDGO13-v3, Theorem 4.25, Part 2(ii), §4.7, using occurrence counts and Hall's
theorem. The strict source separation and lifetime hypotheses remain explicit;
Example 4.26 prevents promoting a single pair of box bounds to general
stability. See [local matching from finite box counts](persistence-measure-matching.md).

<a id="BL24"></a>
### BL24 — normalized subdivision and measure bifiltrations

- **Identity/version:** Andrew J. Blumberg and Michael Lesnick, *Stability of 2-Parameter Persistent Homology*, Foundations of Computational Mathematics 24 (2024), [arXiv:2010.09628](https://arxiv.org/pdf/2010.09628).
- **Use/classification:** Definitions 2.10–2.13 define normalized subdivision flags; Definitions 2.32–2.33 give the restricted interleaving category. `MeasureBifiltration` proves the finite-measure inclusion argument of Theorem 3.1 using mathlib's Lévy–Prokhorov inequalities. `SubdivisionRips` proves the finite sup-norm comparison step in Theorem 1.6(iii) and connects the concrete flag filtration to simplicial homology. `FiniteGromovProkhorov` proves the common-ambient finite-uniform GP witness reduction and arbitrary-outlier mass estimate. `MulticoverCover` proves the exact cover, its naturality and contractible finite intersections; `MulticoverNerve` proves that the natural homology comparison morphism is an isomorphism (`cechHomologyToLargeFaceNerve_isIso`), and `GromovProkhorovMulticover` proves the finite-uniform GP-to-SR homology interleaving bound (`subdivisionRipsHomologyInterleavingDistance_le_gromovProkhorovEDist`). Theorem 3.3's space-level equivalence remains unproved. [Exact scope](subdivision-rips.md).
- **Rights/evidence:** **U**, primary PDF inspected 2026-10-23. Original definitions, proofs, and summary are supplied; no source prose or figures are reproduced.

<a id="Sheehy13-v2"></a>
### Sheehy13-v2 — sparse Rips weights, persistence and packing

- **Identity/version:** Donald R. Sheehy. *Linear-Size Approximations to the Vietoris–Rips Filtration*. [arXiv:1203.6786v2](https://arxiv.org/abs/1203.6786v2), revised 2013-03-06, [versioned PDF](https://arxiv.org/pdf/1203.6786v2).
- **Use/classification:** `TDA.Filtration.SparseRips` uses the weight convention of §4, the deletion and contiguity arguments of §7, the finite tail-union mechanism of Lemma 8.1, the persistence comparison of Theorem 8.2, and the approximation and packing arguments of §9. The finite farthest-first permutation realizes the net geometry, with insertion radius `ρ` giving deletion time `ρ/[η(1−2η)]`. The natural sparse-to-relaxed homology equivalence and the logarithmic `log((1−2η)⁻¹)` interleaving give a persistence approximation in every degree. Continuity of the piecewise weights gives attained relaxed pair entries. A nonempty candidate face belongs to the sparse carrier exactly when its maximum pair entry is at most every finite vertex-deletion time, including ties. The resulting finite filter recovers the sparse filtration exactly. In positive degrees, finite-constructible algebraic stability bounds the log-diagram bottleneck by the same logarithmic shift. Separated-set packing bounds the full all-scales fixed-skeleton size. The coefficient-ring homology comparison uses the library's chain-homotopy bridge; the source states it over fields. A concrete rational `H₁` cycle survives in the sparse complex after a pendant vertex has passed its deletion time, and its sparse-to-relaxed image is nonzero.
- **Rights/evidence:** **U** for third-party reuse; the linked manifestation is used for mathematical reading and an original summary. No article text, figure or source code is reproduced here, and no broader article-reuse permission is claimed.

<a id="TauCeti-575dbdf"></a>
### TauCeti-575dbdf — fixed-marginal plan compactness

- **Identity/version:** The Tau Ceti contributors, [`OptimalTransport/Compactness.lean` at 575dbdfaf4ae0df6e5bb35bb39e16458f028c91f](https://github.com/TauCetiProject/TauCeti/blob/575dbdfaf4ae0df6e5bb35bb39e16458f028c91f/TauCeti/MeasureTheory/OptimalTransport/Compactness.lean).
- **Rights/evidence:** **AP2**, pinned [LICENSE](https://github.com/TauCetiProject/TauCeti/blob/575dbdfaf4ae0df6e5bb35bb39e16458f028c91f/LICENSE) and source header. The adaptation retains the source notice and identifies its revision and modifications; tda-lib distributes Apache-2.0 in its root LICENSE.
- **Use/classification:** `BoundaryTransportAttainment` specializes the closed/tight probability-plan argument to the already-proved collapsed space and the pinned mathlib map interface. Native continuous-cost truncations, normalization and reverse comparison then prove finite-input attainment. No general coupling, cost or Wasserstein package is imported. The [dependency map](boundary-transport-ot-dependency.md) separates this source adaptation from incompatible ordinary-OT APIs and unresolved article-body use.

<a id="Fasy14"></a>
### Fasy14 — confidence from finite-cover miss probabilities

- **Identity/version:** Brittany Terese Fasy, Fabrizio Lecci, Alessandro Rinaldo, Larry Wasserman, Sivaraman Balakrishnan and Aarti Singh, *Confidence sets for persistence diagrams*, Annals of Statistics 42(6) (2014), 2301–2339, [arXiv:1303.7117v3](https://arxiv.org/html/1303.7117v3), [DOI](https://doi.org/10.1214/14-AOS1252).
- **Use/classification:** Lemma 4 and its proof motivate the finite-cover iid union bound in `SamplingCoverage` and its actual q-tame Rips consumer in `RipsSamplingConfidence`. The library retains the cover cardinality and minimum ball mass explicitly; it does not formalize the source's manifold covering-number or density estimates. Diameter-scale Rips stability gives factor two, whereas the source's distance-function/offset diagrams use factor one. See [finite-sample Rips confidence](rips-sampling-confidence.md).
- **Rights/evidence:** **U** for third-party reuse. The primary statement and proof were read for an original formal proof and summary; no article text, figures or source code are redistributed.

<a id="HopcroftKarp73"></a>
### Hopcroft–Karp — bipartite decision subroutine

- **Identity/version:** Hopcroft–Karp, SIAM J. Comput. 2(4), 1973.
- **Use/classification:** cited by the Issue for a bipartite decision subroutine; the
  repository's matching search is a different algorithm, no result of the source is claimed.
- **Rights/evidence:** **U**. The Issue text supplies the registered contract.

<a id="Matching-affine-arrangements"></a>
### Matching-distance affine arrangements

- **Sources:** Bapat et al., *Computing the Matching Distance of 2-Parameter Persistence
  Modules from Critical Values*, [arXiv:2210.12868v3](https://arxiv.org/html/2210.12868v3),
  Lemma 4.2 and Theorems 3.1/4.4; Kerber–Lesnick–Oudot, *Exact Computation of the
  Matching Distance on 2-Parameter Persistence Modules*,
  [arXiv:1812.09085v2](https://arxiv.org/html/1812.09085v2), §§2–4, Theorem 9 and Appendix A
  Lemmas 12–13; Issue #1577's Lemma 8, §5 Theorem 11 and Appendix B pointers.
- **Use/classification:** Context for the independently derived
  [finite affine endpoint-cost arrangement](affine-switch-arrangement.md). The finite
  matrix-presentation model and line parametrization are mapped to KLO §§2–3, and the
  arrangement context to §4. The sign-cell templates and essential count from the full
  coefficient-matrix cokernel support the finite active-cost result for actual ordinary
  slice diagrams; the public order-isomorphism theorem transports their actual ordinary
  barcodes. The finite cell-cost API is classified against the registered KLO §§2–4,
  Theorem 9 and Appendix A Lemmas 12–13 pointers as source context, without source-text
  comparison or theorem attribution.

  The finite candidate theorem follows the Issue's KLO §5 (Lemma 10, Theorem 11) pointer as
  a compactified reformulation; its proof walks arrangement lines through sign cells. Under
  this record's **U** rights class, these section and result pointers are contract-based.
  The Issue's threshold-matching pointers to Lemma 8, §5 Theorem 11 and Appendix B are also
  contract-based under **U**. The counted slice evaluator proves its operation bounds on
  the streamed form pairs, stored barcode reduction, and rational tree-growth matcher.
  Its exact value agreement is with the library's reference evaluator.
  The repository proves matrix regrading continuity from actual real interleavings and the
  one-dimensional barcode isometry. It also proves both signed factors, finite cuts and
  sign-cell cost-order invariance. The compactified finite-candidate slice-matching theorem
  is checked against the full supremum by its fixture theorems; neither source's main
  matching-distance theorem is claimed formalized or refuted.
- **Rights/evidence:** **U**. The Issue text supplies the contract used for this mapping. No
  source prose, figures or code are reproduced.

<a id="GUK25-v1"></a>
### GUK25-v1 — uniqueness of interval decompositions over a poset

- **Identity/version:** W. L. Gan; N. Upegui Keagy. *On interval decomposition of persistence
  modules*. [arXiv:2507.01303v1](https://arxiv.org/abs/2507.01303v1).
- **Use/classification:** Lemma 2.1 (an endomorphism of an interval module is a scalar), Lemma 3.1
  (a composite `M(I) → M(J) → M(I)` with `I ≠ J` vanishes), Lemma 3.3 and Theorem 3.4 (the number of
  summands isomorphic to `M(I)` agrees in two interval decompositions, for arbitrary index sets).
  `IntervalEndomorphisms` and `IntervalDecompositionUniqueness` formalize these for modules over `ℝ`
  as `SupportInterval.exists_smul_id`, `SupportInterval.comp_eq_zero_of_ne` and
  `AlgebraicFamily.mk_support_fiber_eq_of_iso`, with external algebraic sums in place of internal
  decompositions. **Specialization** to the index set `ℝ`.
- **Rights/evidence:** profile **CC4**, CC BY 4.0 on the arXiv abstract page of v1. No figures or
  code are reproduced.

<a id="BL23-v2"></a>
### BL23-v2 — structure theorem over a totally ordered set

- **Identity/version:** Magnus Bakke Botnan; Michael Lesnick. *An introduction to multiparameter
  persistence*. [arXiv:2203.14289v2](https://arxiv.org/abs/2203.14289v2), 2023-03-13.
- **Use/classification:** Theorem 3.4 (a pointwise finite-dimensional module over a totally
  ordered set has a unique multiset of intervals with `M ≅ ⨁ k_I`).
  `AlgebraicFamily.exists_equiv_support_of_iso_of_iso` states the uniqueness for two interval
  decompositions of a module over `ℝ`, with arbitrary index types and without pointwise
  finite-dimensionality; existence for pointwise finite-dimensional modules is
  `RealIntervalDecomposition.exists_interval_decomposition`. **Specialization** to `ℝ`.
- **Rights/evidence:** profile **CC4**, CC BY 4.0 on the arXiv abstract page of v2.
