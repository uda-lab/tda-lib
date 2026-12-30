import TDA.Sheaf.RationalPLPipeline
import TDA.Sheaf.RationalPLPipelineCertificates

/-!
# Barcodes of rational PL projections from restriction data

The dimensions and matrices of the path `stars X v d` are read from the encoded nerves of the
consecutive windows. The rank table of that path determines the bars of degree `d`, and the
tables of all degrees below the facet count determine `bars X v`. This holds for every rational
PL input. When a path has the dimensions and matrices of a `standard` path, a checked table of
span minima is its rank table, so certificates in every degree give the barcode.
-/

set_option autoImplicit false

namespace TDA.Sheaf.RationalPLPipeline

open TDA.Persistence.Reduction.FiniteInput AlternatingDiagram RealStratification
open RationalPLStars RationalPointProjection RationalGraded RationalPLBarcode
open RationalPLNerve (facets encode res F)

variable {n : ℕ}

/-- Grade-zero nerve inputs in order of stars, including the two exterior windows
when there is at least one cut. -/
def nerves (X : PL n) (v : Pt) : List Input :=
  List.ofFn fun i => encode X v (win (cuts X v) i)

/-- The number of homology representatives of degree `d` in a grade-zero nerve input. -/
def nerveDim (xs : Input) (d : ℕ) : ℕ := (activeRepresentatives xs d 0).length

/-- Rows of the degree-`d` restriction matrix from the nerve `large` to the nerve `small`,
padded with zeros if the homology map of the inclusion is undefined. -/
def nerveRows (small large : Input) (d : ℕ) : List (List F) :=
  List.ofFn fun i : Fin (nerveDim small d) => List.ofFn fun j : Fin (nerveDim large d) =>
    (res small large d).getD 0 i j

/-- The rows read through the computed homology map of the inclusion. -/
theorem nerveRows_eq (small large : Input) (d : ℕ) :
    nerveRows small large d =
      List.ofFn fun i : Fin (nerveDim small d) => List.ofFn fun j : Fin (nerveDim large d) =>
        match runHomologyMap small large d 0 0 id with
        | none => (0 : F)
        | some rs => ((rs[j.val]?).bind fun r => r[i.val]?).getD 0 := by
  unfold nerveRows res
  cases runHomologyMap small large d 0 0 id <;> rfl

/-- For any list of inputs, read only the first `2 * m + 1` entries and ignore extras; missing
entries are read as empty inputs. Compute degree-`d` dimensions and restriction matrices at grade
zero, reading an undefined restriction as the zero matrix. For the resulting table to have its
intended semantic meaning, the used entries must be valid grade-zero nerves in star order, and each
inclusion must be admitted by `res`. -/
def nerveRestrictions (m : ℕ) (ns : List Input) (d : ℕ) : List ℕ × List (List (List F)) :=
  let U := fun i : Fin (2 * m + 1) => ns[i.val]?.getD []
  (List.ofFn fun i => nerveDim (U i) d,
    List.ofFn fun a => nerveRows (U (tgt (orient m) a)) (U (src (orient m) a)) d)

/-- The restriction data of a star path is read from the nerves of its windows. -/
theorem restrictions_stars (X : PL n) (v : Pt) (d : ℕ) :
    restrictions (stars X v d) = nerveRestrictions (cuts X v).length (nerves X v) d := by
  simp only [nerveRestrictions, nerves, List.getElem?_ofFn, Fin.isLt, dite_true, Option.getD_some]
  rfl

private def fromRows (N : ℕ) (ts : List (List ℕ)) : ImageRankTable N :=
  Vector.ofFn fun i => Vector.ofFn fun j => ((ts[i.val]?.getD [])[j.val]?).getD 0

private theorem fromRows_ranks {m : ℕ} {o : Fin m → Bool} (A : PathData o) :
    fromRows (m + 1) (ranks A) = Recovery.rankTable A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [fromRows, Vector.getElem_ofFn, ranks, List.getElem?_ofFn, hi, hj,
    dite_true, Option.getD_some, imageRank]

/-- Build degree-`d` bars from any nested-list table over the cuts `p`. This checks only that `p`
is strictly increasing; it does not validate the table. Missing entries are read as zero, and
negative multiplicities are cut to zero, so their occurrences are dropped. -/
def barsOfRanks (p : List ℚ) (d : ℕ) (ts : List (List ℕ)) : List Bar :=
  if h : p.Pairwise (· < ·) then
    let hp : StrictMono p.get := fun _ _ hij => List.pairwise_iff_get.1 h _ _ hij
    (imageBarcodeOfTable (fromRows (2 * p.length + 1) ts)).map fun J =>
      (decorate p.get hp J, (d : ℤ))
  else []

/-- For every rational PL input, the bars are assembled from the rank tables of the star paths
in the degrees below the facet count. -/
theorem bars_eq_barsOfRanks (X : PL n) (v : Pt) :
    bars X v = (List.range (facets X).length).flatMap fun d =>
      barsOfRanks (cuts X v) d (ranks (stars X v d)) := by
  simp only [barsOfRanks, dite_eq_left (cuts_pairwise X v), fromRows_ranks]
  rfl

/-- If in every degree below the facet count the restriction data is that of the standard path
with dimensions `ds d`, and `ts d` is a checked table of span minima for `ds d`, then the bars
are assembled from the tables `ts d`. -/
theorem bars_eq_of_restrictions (X : PL n) (v : Pt) (ds : ℕ → List ℕ) (ts : ℕ → List (List ℕ))
    (h : ∀ d < (facets X).length,
      restrictions (stars X v d) =
          restrictions (standard (orient (cuts X v).length) (ds d)) ∧
        checks (2 * (cuts X v).length) (ds d) (ts d)) :
    bars X v = (List.range (facets X).length).flatMap fun d =>
      barsOfRanks (cuts X v) d (ts d) := by
  rw [bars_eq_barsOfRanks]
  refine List.flatMap_congr fun d hd => ?_
  obtain ⟨hr, hc⟩ := h d (List.mem_range.1 hd)
  rw [ranks_of_restrictions _ (ds d) (ts d) hr hc]

end TDA.Sheaf.RationalPLPipeline
