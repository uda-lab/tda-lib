import TDA.Reeb.Complexity.CutChange
import TDA.Reeb.Complexity.MergeParts

open TDA.Reeb OpenInterval CategoryTheory
open scoped NNReal

namespace TDA.Reeb.Complexity

variable {n : ℕ}

/-- Thickening a live interval with finite upper endpoint moves that endpoint by the radius. -/
theorem ray_upper_shift {n : ℕ} {g : Grid n} {I : OpenInterval} {u : ℝ} {ε : ℝ≥0}
    (h : Live g I) (hu : I.upper = (u : EReal)) :
    (thicken ε I).upper = ((u + (ε : ℝ) : ℝ) : EReal) := by
  have hx : ∃ x ∈ I, I.lower < (x : EReal) ∧ (x : EReal) < I.upper := by
    obtain ⟨x, hx, _, _⟩ := h
    have hx' : x ∈ ofEReal I.lower I.upper := by
      rw [ofEReal_lower_upper]
      exact hx
    exact ⟨x, hx, (mem_ofEReal.mp hx').1, (mem_ofEReal.mp hx').2⟩
  cases hl : I.lower using EReal.rec with
  | bot =>
      have hI : I = iio u := by
        apply OpenInterval.ext
        intro x
        rw [← ofEReal_lower_upper I, hl, hu]
        simp only [mem_ofEReal, EReal.bot_lt_coe, EReal.coe_lt_coe_iff, mem_iio]
        tauto
      rw [hI, thicken_iio]
      exact upper_iio _
  | coe a =>
      have hau : a < u := by
        obtain ⟨x, -, hax, hxu⟩ := hx
        exact lt_trans (EReal.coe_lt_coe_iff.mp (by simpa [hl] using hax))
          (EReal.coe_lt_coe_iff.mp (by simpa [hu] using hxu))
      have hI : I = ioo a u := by
        apply OpenInterval.ext
        intro x
        rw [← ofEReal_lower_upper I, hl, hu]
        simp only [mem_ofEReal, EReal.coe_lt_coe_iff, mem_ioo]
      rw [hI, thicken_ioo hau]
      exact upper_ioo (by nlinarith [ε.coe_nonneg])
  | top =>
      obtain ⟨x, -, hxtop, -⟩ := hx
      simp [hl] at hxtop

private theorem upper_mono {I J : OpenInterval} (h : I ≤ J) : I.upper ≤ J.upper := by
  apply sSup_le
  rintro _ ⟨x, hx, rfl⟩
  exact le_sSup ⟨x, h hx, rfl⟩

private theorem upper_top_thicken (I : OpenInterval) (ε : ℝ≥0) (h : I.upper = ⊤) :
    (thicken ε I).upper = ⊤ := by
  apply top_unique
  rw [← h]
  exact upper_mono (le_thicken ε I)

private theorem live_thicken (g : Grid n) (I : OpenInterval) (ε : ℝ≥0)
    (h : Live g I) : Live g (thicken ε I) := by
  obtain ⟨x, hx, hlow, hup⟩ := h
  exact ⟨x, (le_thicken ε I) hx, hlow, hup⟩

private theorem live_mono (g : Grid n) {I J : OpenInterval} (hIJ : I ≤ J)
    (hI : Live g I) : Live g J := by
  obtain ⟨x, hx, hlow, hup⟩ := hI
  exact ⟨x, hIJ hx, hlow, hup⟩

private theorem live_upper_ne_bot (g : Grid n) {I : OpenInterval} (hI : Live g I)
    (hu : I.upper = ⊥) : False := by
  obtain ⟨x, hx, -, -⟩ := hI
  have hx' : x ∈ ofEReal I.lower I.upper := by
    rw [ofEReal_lower_upper]
    exact hx
  have hxu : (x : EReal) < I.upper := (mem_ofEReal.mp hx').2
  rw [hu] at hxu
  exact (not_lt_of_ge bot_le) hxu

private noncomputable def rayEquiv (g : Grid n) (X : Merge n) (I : OpenInterval)
    (u : ℝ) (hI : Live g I) (hu : I.upper = (u : EReal)) :
    (X.layers.data.toCosheaf g.real).obj I ≃ (tree g X .strict).obj u :=
  (Equiv.ofBijective _ (live_ray_bijective g X hI hu (le_iio_of_upper_eq hu))).trans
    (ray g X u)

private theorem rayEquiv_natural (g : Grid n) (X : Merge n) {I J : OpenInterval}
    (hIJ : I ≤ J) {u v : ℝ} (hI : Live g I) (hu : I.upper = (u : EReal))
    (hJ : Live g J) (hv : J.upper = (v : EReal)) (huv : u ≤ v)
    (x : (X.layers.data.toCosheaf g.real).obj I) :
    rayEquiv g X J v hJ hv ((X.layers.data.toCosheaf g.real).map (homOfLE hIJ) x) =
      (tree g X .strict).map (homOfLE huv) (rayEquiv g X I u hI hu x) := by
  let hI' := le_iio_of_upper_eq hu
  let hJ' := le_iio_of_upper_eq hv
  let hUV : iio u ≤ iio v := fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le huv)
  have hcomp : homOfLE hIJ ≫ homOfLE hJ' = homOfLE hI' ≫ homOfLE hUV :=
    Subsingleton.elim _ _
  let F := X.layers.data.toCosheaf g.real
  have hmap : F.map (homOfLE hJ') (F.map (homOfLE hIJ) x) =
      F.map (homOfLE hUV) (F.map (homOfLE hI') x) := by
    calc
      F.map (homOfLE hJ') (F.map (homOfLE hIJ) x) =
          (F.map (homOfLE hIJ) ≫ F.map (homOfLE hJ')) x := by simp
      _ = (F.map (homOfLE hI') ≫ F.map (homOfLE hUV)) x := by
        rw [← F.map_comp, ← F.map_comp, hcomp]
      _ = F.map (homOfLE hUV) (F.map (homOfLE hI') x) := by simp
  change ray g X v
      ((X.layers.data.toCosheaf g.real).map (homOfLE hJ')
        ((X.layers.data.toCosheaf g.real).map (homOfLE hIJ) x)) = _
  rw [hmap]
  exact ray_natural g X huv ((X.layers.data.toCosheaf g.real).map (homOfLE hI') x)

private theorem upper_le_of_inclusion {I J : OpenInterval} {u v : ℝ}
    (hIJ : I ≤ J) (hu : I.upper = (u : EReal)) (hv : J.upper = (v : EReal)) : u ≤ v := by
  have h := upper_mono hIJ
  rw [hu, hv] at h
  exact EReal.coe_le_coe_iff.mp h

private theorem inclusion_thick {I J : OpenInterval} (ε : ℝ≥0) (h : I ≤ J) :
    thicken ε I ≤ thicken ε J := thicken_monotone ε h

private noncomputable def extendForward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) (I : OpenInterval) :
    (X.layers.data.toCosheaf g.real).obj I →
      (Y.layers.data.toCosheaf g.real).obj (thicken ε I) := by
  classical
  by_cases hI : Live g I
  · by_cases huTop : I.upper = ⊤
    · let hTI := live_thicken g I ε hI
      let huTI := upper_top_thicken I ε huTop
      have huniq := Classical.choice (live_top_unique g Y hTI huTI)
      exact fun _ => huniq.default
    · let u : ℝ := I.upper.toReal
      have hu : I.upper = (u : EReal) :=
        (EReal.coe_toReal huTop (live_upper_ne_bot g hI)).symm
      let hTI := live_thicken g I ε hI
      let huTI := ray_upper_shift (ε := ε) hI hu
      let κX := rayEquiv g X I u hI hu
      let κY := rayEquiv g Y (thicken ε I) (u + (ε : ℝ)) hTI huTI
      exact fun x => κY.symm (i.toFun u (κX x))
  · exact fun x => False.elim ((dead_empty g X hI).false x)

private noncomputable def extendBackward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) (I : OpenInterval) :
    (Y.layers.data.toCosheaf g.real).obj I →
      (X.layers.data.toCosheaf g.real).obj (thicken ε I) := by
  classical
  by_cases hI : Live g I
  · by_cases huTop : I.upper = ⊤
    · let hTI := live_thicken g I ε hI
      let huTI := upper_top_thicken I ε huTop
      have huniq := Classical.choice (live_top_unique g X hTI huTI)
      exact fun _ => huniq.default
    · let u : ℝ := I.upper.toReal
      have hu : I.upper = (u : EReal) :=
        (EReal.coe_toReal huTop (live_upper_ne_bot g hI)).symm
      let hTI := live_thicken g I ε hI
      let huTI := ray_upper_shift (ε := ε) hI hu
      let κY := rayEquiv g Y I u hI hu
      let κX := rayEquiv g X (thicken ε I) (u + (ε : ℝ)) hTI huTI
      exact fun x => κX.symm (i.invFun u (κY x))
  · exact fun x => False.elim ((dead_empty g Y hI).false x)

private theorem extendForward_finite (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict))
    {I : OpenInterval} {u : ℝ} (hI : Live g I) (hu : I.upper = (u : EReal))
    (x : (X.layers.data.toCosheaf g.real).obj I) :
    extendForward g X Y ε i I x =
      (rayEquiv g Y (thicken ε I) (u + (ε : ℝ)) (live_thicken g I ε hI)
        (ray_upper_shift (ε := ε) hI hu)).symm
        (i.toFun u (rayEquiv g X I u hI hu x)) := by
  classical
  have huTop : I.upper ≠ ⊤ := by
    intro htop
    have hcoe : (u : EReal) = ⊤ := hu.symm.trans htop
    simp at hcoe
  have hreal : I.upper.toReal = u := by rw [hu, EReal.toReal_coe]
  subst u
  simp [extendForward, hI, huTop]

private theorem extendBackward_finite (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict))
    {I : OpenInterval} {u : ℝ} (hI : Live g I) (hu : I.upper = (u : EReal))
    (x : (Y.layers.data.toCosheaf g.real).obj I) :
    extendBackward g X Y ε i I x =
      (rayEquiv g X (thicken ε I) (u + (ε : ℝ)) (live_thicken g I ε hI)
        (ray_upper_shift (ε := ε) hI hu)).symm
        (i.invFun u (rayEquiv g Y I u hI hu x)) := by
  classical
  have huTop : I.upper ≠ ⊤ := by
    intro htop
    have hcoe : (u : EReal) = ⊤ := hu.symm.trans htop
    simp at hcoe
  have hreal : I.upper.toReal = u := by rw [hu, EReal.toReal_coe]
  subst u
  simp [extendBackward, hI, huTop]

private theorem extendForward_natural (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict))
    {I J : OpenInterval} (hIJ : I ≤ J)
    (x : (X.layers.data.toCosheaf g.real).obj I) :
    extendForward g X Y ε i J ((X.layers.data.toCosheaf g.real).map (homOfLE hIJ) x) =
      (Y.layers.data.toCosheaf g.real).map (homOfLE (inclusion_thick ε hIJ))
        (extendForward g X Y ε i I x) := by
  classical
  by_cases hI : Live g I
  · have hJ : Live g J := live_mono g hIJ hI
    cases hu : I.upper using EReal.rec with
    | bot => exact False.elim (live_upper_ne_bot g hI hu)
    | coe u =>
        cases hv : J.upper using EReal.rec with
        | bot =>
            have hle := upper_mono hIJ
            rw [hu, hv] at hle
            exact False.elim (not_le_of_gt (EReal.bot_lt_coe u) hle)
        | coe v =>
            let hTI := live_thicken g I ε hI
            let hTJ := live_thicken g J ε hJ
            let huTI := ray_upper_shift (ε := ε) hI hu
            let huTJ := ray_upper_shift (ε := ε) hJ hv
            let huv := upper_le_of_inclusion hIJ hu hv
            let κXI := rayEquiv g X I u hI hu
            let κXJ := rayEquiv g X J v hJ hv
            let κYI := rayEquiv g Y (thicken ε I) (u + (ε : ℝ)) hTI huTI
            let κYJ := rayEquiv g Y (thicken ε J) (v + (ε : ℝ)) hTJ huTJ
            have hnatX := rayEquiv_natural g X hIJ hI hu hJ hv huv x
            have hnatY := rayEquiv_natural g Y (inclusion_thick ε hIJ) hTI huTI hTJ huTJ
              (by nlinarith [huv]) (κYI.symm (i.toFun u (κXI x)))
            apply κYJ.injective
            calc
              κYJ (extendForward g X Y ε i J
                ((X.layers.data.toCosheaf g.real).map (homOfLE hIJ) x)) =
                  i.toFun v ((tree g X .strict).map (homOfLE huv) (κXI x)) := by
                rw [extendForward_finite g X Y ε i hJ hv
                  ((X.layers.data.toCosheaf g.real).map (homOfLE hIJ) x)]
                rw [hnatX]
                simp only [κYJ, κXI, Equiv.apply_symm_apply]
              _ = (tree g Y .strict).map
                    (homOfLE (by nlinarith [huv] : u + (ε : ℝ) ≤ v + (ε : ℝ)))
                    (i.toFun u (κXI x)) := i.toFun_naturality huv (κXI x)
              _ = κYJ ((Y.layers.data.toCosheaf g.real).map
                    (homOfLE (inclusion_thick ε hIJ))
                    (extendForward g X Y ε i I x)) := by
                symm
                calc
                  κYJ ((Y.layers.data.toCosheaf g.real).map
                      (homOfLE (inclusion_thick ε hIJ))
                      (extendForward g X Y ε i I x)) =
                      (tree g Y .strict).map
                        (homOfLE (by nlinarith [huv] : u + (ε : ℝ) ≤ v + (ε : ℝ)))
                        (i.toFun u (κXI x)) := by
                    rw [extendForward_finite g X Y ε i hI hu x]
                    simpa only [κYI, κYJ, Equiv.apply_symm_apply] using hnatY
                  _ = _ := rfl
        | top =>
            have huJ : J.upper = ⊤ := hv
            let hTJ := live_thicken g J ε hJ
            let huTJ := upper_top_thicken J ε huJ
            have huniq := Classical.choice (live_top_unique g Y hTJ huTJ)
            calc
              _ = huniq.default := huniq.uniq _
              _ = _ := (huniq.uniq _).symm
    | top =>
        have hv : J.upper = ⊤ := by
          apply top_unique
          rw [← hu]
          exact upper_mono hIJ
        let hTJ := live_thicken g J ε hJ
        let huTJ := upper_top_thicken J ε hv
        have huniq := Classical.choice (live_top_unique g Y hTJ huTJ)
        calc
          _ = huniq.default := huniq.uniq _
          _ = _ := (huniq.uniq _).symm
  · exact False.elim ((dead_empty g X hI).false x)

private noncomputable def extendNat (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) :
    X.layers.data.toCosheaf g.real ⟶ (smoothing ε).obj (Y.layers.data.toCosheaf g.real) where
  app I := TypeCat.ofHom (extendForward g X Y ε i I)
  naturality I J f := by
    ext x
    exact extendForward_natural g X Y ε i f.le x

private theorem extendBackward_natural (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict))
    {I J : OpenInterval} (hIJ : I ≤ J)
    (x : (Y.layers.data.toCosheaf g.real).obj I) :
    extendBackward g X Y ε i J ((Y.layers.data.toCosheaf g.real).map (homOfLE hIJ) x) =
      (X.layers.data.toCosheaf g.real).map (homOfLE (inclusion_thick ε hIJ))
        (extendBackward g X Y ε i I x) := by
  change extendForward g Y X ε i.symm J
      ((Y.layers.data.toCosheaf g.real).map (homOfLE hIJ) x) = _
  exact extendForward_natural g Y X ε i.symm hIJ x

private noncomputable def extendBackwardNat (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) :
    Y.layers.data.toCosheaf g.real ⟶ (smoothing ε).obj (X.layers.data.toCosheaf g.real) where
  app I := TypeCat.ofHom (extendBackward g X Y ε i I)
  naturality I J f := by
    ext x
    exact extendBackward_natural g X Y ε i f.le x

private theorem extendForward_backward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) (I : OpenInterval)
    (x : (X.layers.data.toCosheaf g.real).obj I) :
    (X.layers.data.toCosheaf g.real).map
        (homOfLE ((le_thicken ε I).trans (le_thicken ε (thicken ε I)))) x =
      extendBackward g X Y ε i (thicken ε I) (extendForward g X Y ε i I x) := by
  classical
  by_cases hI : Live g I
  · cases hu : I.upper using EReal.rec with
    | bot => exact False.elim (live_upper_ne_bot g hI hu)
    | coe u =>
        let IT := thicken ε I
        let I2 := thicken ε IT
        let hIT := live_thicken g I ε hI
        let hI2 := live_thicken g IT ε hIT
        let huT := ray_upper_shift (ε := ε) hI hu
        let hu2 := ray_upper_shift (ε := ε) hIT huT
        let κX := rayEquiv g X I u hI hu
        let κY := rayEquiv g Y IT (u + (ε : ℝ)) hIT huT
        let κX2 := rayEquiv g X (thicken ε (thicken ε I))
          (u + (ε : ℝ) + ε) hI2 hu2
        let h02 : I ≤ I2 := (le_thicken ε I).trans (le_thicken ε IT)
        let huv : u ≤ u + (ε : ℝ) + ε := by nlinarith [ε.coe_nonneg]
        have hmap : κX2 ((X.layers.data.toCosheaf g.real).map (homOfLE h02) x) =
            (tree g X .strict).map (homOfLE huv) (κX x) := by
          exact rayEquiv_natural g X h02 hI hu hI2 hu2 huv x
        have hcancel : κX2 (extendBackward g X Y ε i IT
            (extendForward g X Y ε i I x)) = i.invFun (u + (ε : ℝ)) (i.toFun u (κX x)) := by
          rw [extendBackward_finite g X Y ε i hIT huT
            (extendForward g X Y ε i I x)]
          rw [extendForward_finite g X Y ε i hI hu x]
          simp only [κX2, κX, Equiv.apply_symm_apply]
        apply κX2.injective
        calc
          κX2 ((X.layers.data.toCosheaf g.real).map (homOfLE h02) x) =
              (tree g X .strict).map (homOfLE huv) (κX x) := hmap
          _ = i.invFun (u + (ε : ℝ)) (i.toFun u (κX x)) :=
            (i.invFun_toFun u (κX x)).symm
          _ = κX2 (extendBackward g X Y ε i IT
                (extendForward g X Y ε i I x)) := hcancel.symm
    | top =>
        let IT := thicken ε I
        let I2 := thicken ε IT
        let hIT := live_thicken g I ε hI
        let hI2 := live_thicken g IT ε hIT
        have huT := upper_top_thicken I ε hu
        have hu2 := upper_top_thicken IT ε huT
        let huniq := Classical.choice (live_top_unique g X hI2 hu2)
        calc
          _ = huniq.default := huniq.uniq _
          _ = _ := (huniq.uniq _).symm
  · exact False.elim ((dead_empty g X hI).false x)

private theorem extendBackward_forward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) (I : OpenInterval)
    (x : (Y.layers.data.toCosheaf g.real).obj I) :
    (Y.layers.data.toCosheaf g.real).map
        (homOfLE ((le_thicken ε I).trans (le_thicken ε (thicken ε I)))) x =
      extendForward g X Y ε i (thicken ε I) (extendBackward g X Y ε i I x) := by
  exact extendForward_backward g Y X ε i.symm I x

/-- The interleaving of component cosheaves given by an interleaving of strict merge trees over
the same grid. Its values are determined by `SetInterleaving.ray_cosheaf_φ` and
`SetInterleaving.ray_cosheaf_ψ`. -/
noncomputable def SetInterleaving.cosheaf {g : Grid n} {X Y : Merge n} {ε : ℝ≥0}
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) :
    Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real) :=
  Interleaving.ofApp (extendNat g X Y ε i) (extendBackwardNat g X Y ε i)
    (fun I => by
      ext x
      exact (extendForward_backward g X Y ε i I x).symm)
    (fun I => by
      ext x
      exact (extendBackward_forward g X Y ε i I x).symm)

/-- Exchanging the two trees exchanges the two cosheaves. -/
theorem SetInterleaving.cosheaf_symm {g : Grid n} {X Y : Merge n} {ε : ℝ≥0}
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) :
    SetInterleaving.cosheaf (TDA.Stability.Flow.Interleaving.symm i) = i.cosheaf.symm :=
  rfl

/-- On an interval with upper endpoint `u`, the first map of `i.cosheaf` is `i.toFun u` when
components are read in the merge trees at `u` and `u + ε`. -/
theorem SetInterleaving.ray_cosheaf_φ {g : Grid n} {X Y : Merge n} {ε : ℝ≥0}
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) {I : OpenInterval} {u : ℝ}
    (hu : I.upper = (u : EReal)) (x : (X.layers.data.toCosheaf g.real).obj I) :
    ray g Y (u + ε) ((Y.layers.data.toCosheaf g.real).map
        (homOfLE ((thicken_mono (le_iio_of_upper_eq hu)).trans (thicken_iio u ε).le))
        (i.cosheaf.φ.app I x)) =
      i.toFun u (ray g X u ((X.layers.data.toCosheaf g.real).map
        (homOfLE (le_iio_of_upper_eq hu)) x)) := by
  by_cases hI : Live g I
  · have h := extendForward_finite g X Y ε i hI hu x
    rw [Equiv.eq_symm_apply] at h
    exact h
  · exact ((dead_empty g X hI).false x).elim

/-- On an interval with upper endpoint `u`, the second map of `i.cosheaf` is `i.invFun u` when
components are read in the merge trees at `u` and `u + ε`. -/
theorem SetInterleaving.ray_cosheaf_ψ {g : Grid n} {X Y : Merge n} {ε : ℝ≥0}
    (i : SetInterleaving ε (tree g X .strict) (tree g Y .strict)) {I : OpenInterval} {u : ℝ}
    (hu : I.upper = (u : EReal)) (y : (Y.layers.data.toCosheaf g.real).obj I) :
    ray g X (u + ε) ((X.layers.data.toCosheaf g.real).map
        (homOfLE ((thicken_mono (le_iio_of_upper_eq hu)).trans (thicken_iio u ε).le))
        (i.cosheaf.ψ.app I y)) =
      i.invFun u (ray g Y u ((Y.layers.data.toCosheaf g.real).map
        (homOfLE (le_iio_of_upper_eq hu)) y)) :=
  SetInterleaving.ray_cosheaf_φ (X := Y) (Y := X) i.symm hu y

private noncomputable def thickRay (g : Grid n) (X : Merge n) (ε : ℝ≥0) (t : ℝ) :
    (X.layers.data.toCosheaf g.real).obj (thicken ε (iio t)) ≃
      (tree g X .strict).obj (t + ε) :=
  (Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj (thicken_iio t ε))).trans
    (ray g X (t + ε))

private theorem cast_map_interval {F : OpenInterval ⥤ Type} {I I' J J' : OpenInterval}
    (hI : I = I') (hJ : J = J') (f : I ⟶ J) (f' : I' ⟶ J') (x : F.obj I) :
    Equiv.cast (congrArg F.obj hJ) (F.map f x) = F.map f' (Equiv.cast (congrArg F.obj hI) x) := by
  cases hI
  cases hJ
  have hf : f = f' := Subsingleton.elim _ _
  subst f'
  rfl

private theorem cast_eq_map {F : OpenInterval ⥤ Type} {I J : OpenInterval}
    (e : I = J) (x : F.obj I) :
    Equiv.cast (congrArg F.obj e) x = F.map (homOfLE e.le) x := by
  cases e
  simp [Equiv.cast]

private theorem cast_trans {α β γ : Sort _} (e : α = β) (h : β = γ) (x : α) :
    Equiv.cast h (Equiv.cast e x) = Equiv.cast (e.trans h) x := by
  cases e
  cases h
  rfl

private theorem natTrans_cast {F G : OpenInterval ⥤ Type} (α : F ⟶ G)
    {I J : OpenInterval} (e : I = J) (x : F.obj I) :
    α.app J (Equiv.cast (congrArg F.obj e) x) =
      Equiv.cast (congrArg G.obj e) (α.app I x) := by
  rw [cast_eq_map e x]
  have h := types_congr_hom (α.naturality (homOfLE e.le)) x
  calc
    α.app J (F.map (homOfLE e.le) x) = G.map (homOfLE e.le) (α.app I x) := by
      simpa only [types_comp_apply] using h
    _ = Equiv.cast (congrArg G.obj e) (α.app I x) := (cast_eq_map e _).symm

private theorem thickRay_natural (g : Grid n) (X : Merge n) (ε : ℝ≥0) {s t : ℝ}
    (h : s ≤ t) (f : thicken ε (iio s) ⟶ thicken ε (iio t))
    (x : (X.layers.data.toCosheaf g.real).obj (thicken ε (iio s))) :
    thickRay g X ε t ((X.layers.data.toCosheaf g.real).map f x) =
      (tree g X .strict).map (homOfLE (add_le_add_left h _)) (thickRay g X ε s x) := by
  change ray g X (t + ε)
      (Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj (thicken_iio t ε))
        ((X.layers.data.toCosheaf g.real).map f x)) = _
  let h' : iio (s + (ε : ℝ)) ≤ iio (t + (ε : ℝ)) := fun _ hx =>
    mem_iio.2 ((mem_iio.1 hx).trans_le (add_le_add_left h _))
  rw [cast_map_interval (thicken_iio s ε) (thicken_iio t ε) f
    (homOfLE h') x]
  exact ray_natural g X (add_le_add_left h (ε : ℝ))
    ((Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj (thicken_iio s ε))) x)

private noncomputable def restrictForward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    (t : ℝ) : (tree g X .strict).obj t → (tree g Y .strict).obj (t + ε) :=
  fun x => thickRay g Y ε t (i.φ.app (iio t) ((ray g X t).symm x))

private noncomputable def restrictBackward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    (t : ℝ) : (tree g Y .strict).obj t → (tree g X .strict).obj (t + ε) :=
  fun y => thickRay g X ε t (i.ψ.app (iio t) ((ray g Y t).symm y))

private theorem restrictForward_natural (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    {s t : ℝ} (h : s ≤ t) (x : (tree g X .strict).obj s) :
    restrictForward g X Y ε i t ((tree g X .strict).map (homOfLE h) x) =
      (tree g Y .strict).map (homOfLE (add_le_add_left h _))
        (restrictForward g X Y ε i s x) := by
  let hI : iio s ≤ iio t := fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le h)
  have hsrc : (ray g X t).symm ((tree g X .strict).map (homOfLE h) x) =
      (X.layers.data.toCosheaf g.real).map (homOfLE hI) ((ray g X s).symm x) := by
    have hr : ray g X t ((X.layers.data.toCosheaf g.real).map (homOfLE hI)
        ((ray g X s).symm x)) = (tree g X .strict).map (homOfLE h) x := by
      simpa using ray_natural g X h ((ray g X s).symm x)
    simpa only [Equiv.symm_apply_apply] using (congrArg (ray g X t).symm hr).symm
  change thickRay g Y ε t (i.φ.app (iio t)
      ((ray g X t).symm ((tree g X .strict).map (homOfLE h) x))) = _
  rw [hsrc]
  have hφ := types_congr_hom (i.φ.naturality (homOfLE hI)) ((ray g X s).symm x)
  have hφ' : i.φ.app (iio t) ((X.layers.data.toCosheaf g.real).map (homOfLE hI)
      ((ray g X s).symm x)) =
      (Y.layers.data.toCosheaf g.real).map ((thickenFunctor ε).map (homOfLE hI))
        (i.φ.app (iio s) ((ray g X s).symm x)) := by
    exact hφ
  rw [hφ']
  exact thickRay_natural g Y ε h ((thickenFunctor ε).map (homOfLE hI))
    (i.φ.app (iio s) ((ray g X s).symm x))

private theorem restrictBackward_natural (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    {s t : ℝ} (h : s ≤ t) (y : (tree g Y .strict).obj s) :
    restrictBackward g X Y ε i t ((tree g Y .strict).map (homOfLE h) y) =
      (tree g X .strict).map (homOfLE (add_le_add_left h _))
        (restrictBackward g X Y ε i s y) := by
  change restrictForward g Y X ε i.symm t ((tree g Y .strict).map (homOfLE h) y) = _
  exact restrictForward_natural g Y X ε i.symm h y

private theorem restrictForward_backward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    (t : ℝ) (x : (tree g X .strict).obj t) :
    restrictBackward g X Y ε i (t + ε) (restrictForward g X Y ε i t x) =
      (tree g X .strict).map (homOfLE (SetInterleaving.le_add_add t ε)) x := by
  let I := iio t
  let J := iio (t + ε)
  let K := iio (t + ε + ε)
  let e₁ : thicken ε I = J := thicken_iio t ε
  let e₂ : thicken ε J = K := thicken_iio (t + ε) ε
  let e₁₂ : thicken ε (thicken ε I) = K := (congrArg (thicken ε) e₁).trans e₂
  let z := (ray g X t).symm x
  have hsq := types_congr_hom (i.φ_ψ_app I) z
  have hcomp : i.ψ.app (thicken ε I) (i.φ.app I z) =
      (X.layers.data.toCosheaf g.real).map (homOfLE ((le_thicken ε I).trans
        (le_thicken ε (thicken ε I)))) z := by
    simpa only [types_comp_apply] using hsq
  have hψ := natTrans_cast i.ψ e₁ (i.φ.app I z)
  have hcast :
      Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj e₂)
          (i.ψ.app J (Equiv.cast (congrArg (Y.layers.data.toCosheaf g.real).obj e₁)
            (i.φ.app I z))) =
        (X.layers.data.toCosheaf g.real).map
          (homOfLE (fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le
            (SetInterleaving.le_add_add t ε)))) z := by
    calc
      _ = Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj e₁₂)
            (i.ψ.app (thicken ε I) (i.φ.app I z)) := by
          rw [hψ]
          exact cast_trans _ _ _
      _ = Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj e₁₂)
            ((X.layers.data.toCosheaf g.real).map
              (homOfLE ((le_thicken ε I).trans (le_thicken ε (thicken ε I)))) z) :=
          congrArg _ hcomp
      _ = (X.layers.data.toCosheaf g.real).map
            (homOfLE (fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le
              (SetInterleaving.le_add_add t ε)))) z := by
          simpa using cast_map_interval rfl e₁₂
            (homOfLE ((le_thicken ε I).trans (le_thicken ε (thicken ε I))))
            (homOfLE (fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le
              (SetInterleaving.le_add_add t ε)))) z
  calc
    restrictBackward g X Y ε i (t + ε) (restrictForward g X Y ε i t x) =
        ray g X (t + ε + ε)
          (Equiv.cast (congrArg (X.layers.data.toCosheaf g.real).obj e₂)
            (i.ψ.app J (Equiv.cast (congrArg (Y.layers.data.toCosheaf g.real).obj e₁)
              (i.φ.app I z)))) := by
      simp [restrictBackward, restrictForward, thickRay, I, J, z]
    _ = ray g X (t + ε + ε)
        ((X.layers.data.toCosheaf g.real).map
          (homOfLE (fun _ hx => mem_iio.2 ((mem_iio.1 hx).trans_le
            (SetInterleaving.le_add_add t ε)))) z) := congrArg _ hcast
    _ = (tree g X .strict).map (homOfLE (SetInterleaving.le_add_add t ε)) x := by
      simpa [z] using ray_natural g X (SetInterleaving.le_add_add t ε) z

private theorem restrictBackward_forward (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
    (t : ℝ) (y : (tree g Y .strict).obj t) :
    restrictForward g X Y ε i (t + ε) (restrictBackward g X Y ε i t y) =
      (tree g Y .strict).map (homOfLE (SetInterleaving.le_add_add t ε)) y := by
  exact restrictForward_backward g Y X ε i.symm t y

private noncomputable def restrictInterleaving (g : Grid n) (X Y : Merge n) (ε : ℝ≥0)
    (i : Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real)) :
    SetInterleaving ε (tree g X .strict) (tree g Y .strict) :=
  SetInterleaving.ofPointwise (restrictForward g X Y ε i) (restrictBackward g X Y ε i)
    (fun h x => restrictForward_natural g X Y ε i h x)
    (fun h y => restrictBackward_natural g X Y ε i h y)
    (fun t x => restrictForward_backward g X Y ε i t x)
    (fun t y => restrictBackward_forward g X Y ε i t y)

/-- A strict merge-tree interleaving over a common grid exists at a radius exactly when the
component cosheaves of its layer data have an interleaving at that radius. -/
theorem treeAt_strict_iff (g : Grid n) (X Y : Merge n) (ε : ℝ≥0) :
    TreeAt g X Y .strict ε ↔ ReebAt g X.layers Y.layers ε := by
  change Nonempty (SetInterleaving ε (tree g X .strict) (tree g Y .strict)) ↔
    Nonempty (Interleaving ε (X.layers.data.toCosheaf g.real) (Y.layers.data.toCosheaf g.real))
  constructor
  · rintro ⟨i⟩
    exact ⟨SetInterleaving.cosheaf i⟩
  · rintro ⟨i⟩
    exact ⟨restrictInterleaving g X Y ε i⟩

/-- A merge-tree interleaving for either cut exists at a radius exactly when its component
cosheaves have an interleaving at that radius. -/
theorem treeAt_iff (g : Grid n) (X Y : Merge n) (b : Cut) (ε : ℝ≥0) :
    TreeAt g X Y b ε ↔ ReebAt g X.layers Y.layers ε := by
  cases b
  · exact treeAt_strict_iff g X Y ε
  · exact (treeAt_cut_iff g X Y ε).symm.trans (treeAt_strict_iff g X Y ε)

/-- A merge-tree interleaving is equivalent to a geometric interleaving of the realized graphs
over the same grid. -/
theorem treeAt_geometric_iff (g : Grid n) (X Y : Merge n) (b : Cut) (ε : ℝ≥0) :
    TreeAt g X Y b ε ↔ Nonempty (RGraph.GeometricInterleaving ε
      ((RGraph.toRGraph g.real).obj X.layers.data)
      ((RGraph.toRGraph g.real).obj Y.layers.data)) := by
  exact (treeAt_iff g X Y b ε).trans (reebAt_iff g X.layers Y.layers ε)

end TDA.Reeb.Complexity
