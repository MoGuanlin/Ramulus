import DelaunayDirect.EndRegions.NumericAux
import DelaunayDirect.EndRegions.TableAngle

noncomputable section
namespace DelaunayDirect.EndRegions.MatchInputs

open DirectModel Real Set ProfileRatInterval ProfileRowTime

variable {a c r : ℝ} {i : ℕ} {X E : ProfileRatInterval}
  {rows : ℕ → ProfileRatRow} {V Z : ℝ → ℝ → ℝ}

abbrev InStep (X : ProfileRatInterval) (i : ℕ) : Prop :=
  0 ≤ (X - entry i).fst ∧ (X - entry i).snd ≤ 1 / 1024

lemma InStep.mem (h : InStep X i) (ha : IsCosineRoot a) (hr : r ∈ X.real) :
    r ∈ profileCell (profileTime a i) ∧ r - profileTime a i ∈ (X - entry i).real := by
  have ho : r - profileTime a i ∈ (X - entry i).real := by
    rw [real_sub]
    exact NonemptyInterval.sub_mem_sub _ _ hr (mem_entry ha i)
  have hl : (0 : ℝ) ≤ (X - entry i).fst := by exact_mod_cast h.1
  have hu : ((X - entry i).snd : ℝ) ≤ 1 / 1024 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h.2
  exact ⟨⟨sub_nonneg.mp (hl.trans ho.1), sub_le_iff_le_add'.mp (ho.2.trans hu)⟩, ho⟩

theorem value_mem (ht : IsProfileTable a 1238 (fun j => (rows j).real) V Z)
    (ha : IsCosineRoot a) (hc : c ∈ boxI) (hi : i < 1238)
    (hs : InStep X i) (hr : r ∈ X.real) :
    V c r ∈ (value (rows i) i X).real := by
  obtain ⟨hm, ho⟩ := hs.mem ha hr
  have row := ht.row i hi
  have hv := (row.polynomial r hm _ ho).1
  have hz := row.sensitivity
  have hd := profile_level_increment_mem (x := fun d => V d r) (Z := fun d => Z d r)
    (z := (rows i).mesh.zz.real) (fun d h => hz.level d h r hm)
    (fun d h => interior_subset (hz.mem d h r hm)) hc
  rw [value, real_add, real_horner, real_mul]
  rw [← add_sub_cancel (V profileRef r) (V c r)]
  exact ProfileInterval.mem_add
    (ProfileInterval.horner_subset (fun _ _ => Subset.rfl) Subset.rfl hv)
    (ProfileInterval.mul_subset offsets_subset Subset.rfl hd)

abbrev Test (X E : ProfileRatInterval) (p q l u : ℚ) : Prop :=
  AngleCheck E (mul levels (cosRange 32 X)) (mul levels (sinRange 32 X False)) p q l u

lemma Test.bounds {p q l u : ℚ} (h : Test X E p q l u)
    (hx : 0 < X.fst ∧ X.snd ≤ 3 / 2) (hc : c ∈ boxI) (hr : r ∈ X.real)
    {v : ℝ} (hv : v ∈ E.real) : odeAngle c r v ∈ Ioo (l : ℝ) (u : ℝ) := by
  have hu : (X.snd : ℝ) ≤ 3 / 2 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hx.2
  have trig := (trigCheck 32 X False).bounds ⟨hx.1, hx.2.trans (by norm_num)⟩
    (fun hm => (hm.2.trans hu).not_gt (by linarith only [pi_gt_three]))
  have hc' := ProfileInterval.widen levels_round hc
  apply AngleCheck.bounds h hv <;> rw [real_mul]
  · exact ProfileInterval.mem_mul hc' (trig.cosine (mem_image_of_mem cos hr))
  · exact ProfileInterval.mem_mul hc' (trig.sine (mem_image_of_mem sin hr))

theorem x_test : Test xBox xValue 0.30699 0.30709 0.5957 0.5959 := by decide +kernel

theorem y_test : Test yBox yValue 0.35836 0.35846 0.6882 0.6884 := by decide +kernel

theorem Check.angles (h : Check rows) (ha : IsCosineRoot a) (hc : c ∈ boxI)
    (ht : IsProfileTable a 1238 (fun j => (rows j).real) V Z) :
    (∀ x ∈ Icc (1.28688 : ℝ) 1.28690, odeAngle c x (V c x) ∈ Ioo 0.5957 0.5959) ∧
    (∀ y ∈ Icc (1.17180 : ℝ) 1.17182, odeAngle c y (V c y) ∈ Ioo 0.6882 0.6884) := by
  constructor
  · intro x hx
    have hr : x ∈ xBox.real := by
      change x ∈ Icc ((1.28688 : ℚ) : ℝ) ((1.28690 : ℚ) : ℝ)
      simpa only [Rat.cast_ofScientific] using hx
    have hv := ProfileInterval.widen (real_mono h.1)
      (value_mem ht ha hc (by decide) (by decide +kernel) hr)
    simpa only [Rat.cast_ofScientific] using x_test.bounds (by decide +kernel) hc hr hv
  · intro y hy
    have hr : y ∈ yBox.real := by
      change y ∈ Icc ((1.17180 : ℚ) : ℝ) ((1.17182 : ℚ) : ℝ)
      simpa only [Rat.cast_ofScientific] using hy
    have hv := ProfileInterval.widen (real_mono h.2)
      (value_mem ht ha hc (by decide) (by decide +kernel) hr)
    simpa only [Rat.cast_ofScientific] using y_test.bounds (by decide +kernel) hc hr hv

end DelaunayDirect.EndRegions.MatchInputs
