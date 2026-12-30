import DelaunayDirect.EndRegions.ProfileRatMesh

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set
open scoped Pointwise

theorem IsProfileNewtonTest.restrict_state {W E A B F G : Set ℝ} {l u l' u' : ℝ}
    (h : IsProfileNewtonTest E A B F G l u l' u') (hw : W ⊆ E) :
    IsProfileNewtonTest W A B F G l u l' u' := by
  refine ⟨h.domain, Subset.trans ?_ h.numerator, Subset.trans ?_ h.curvature, h.pos, h.update⟩
  · exact Set.add_subset_add_right (Set.sub_subset_sub_right
      (Set.div_subset_div_right (Set.mul_subset_mul_right hw)))
  · exact Set.add_subset_add_right (Set.div_subset_div_right hw)

namespace ProfileRatMesh

open ProfileRatInterval

abbrev PassCheck (D : ProfileRatMesh) (E : ProfileRatInterval)
    (P F G : ℕ → ProfileRatInterval) : Prop :=
  ∀ i < 3, NewtonCheck E D.a D.b (P i) (F i) (G i) (P (i + 1))

theorem PassCheck.pass {D : ProfileRatMesh} {E : ProfileRatInterval}
    {P F G : ℕ → ProfileRatInterval} {W : Set ℝ} (h : D.PassCheck E P F G)
    (hw : W ⊆ (E.real : Set ℝ)) :
    IsProfileNewtonPass D.real W (fun i => (P i).real) :=
  fun i hi => ⟨(F i).real, (G i).real, (h i hi).test.restrict_state hw⟩

end ProfileRatMesh

namespace ProfileRatInterval

theorem inside_nominal {R P : ProfileRatInterval}
    (h : R.mid - 0.012 ≤ P.fst ∧ P.snd ≤ R.mid + 0.012) :
    (P.real : Set ℝ) ⊆ Icc (R.real.center - 0.012) (R.real.center + 0.012) := by
  rw [real_center]
  apply Icc_subset_Icc
  · simpa only [real, Rat.cast_sub, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr h.1
  · simpa only [real, Rat.cast_add, Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr h.2

theorem inside_unit {P : ProfileRatInterval} (h : 0 < P.fst ∧ P.snd < 1) :
    0 < P.real.fst ∧ P.real.snd < 1 := by
  change (0 : ℝ) < P.fst ∧ (P.snd : ℝ) < 1
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

end ProfileRatInterval

theorem IsProfileNewtonPass.mem {D : ProfileMeshData} {P : ℕ → ProfileInterval}
    {t m ρ q c r v : ℝ} {W : Set ℝ} (h : IsProfileNewtonPass D W P)
    (hm : IsProfileMeshTest t m ρ q D) (hc : c ∈ boxI) (hr : r ∈ profileCell t)
    (hv : v ∈ W) (hv₀ : 0 < v) (hp : odeP c r v ∈ P 0) :
    ∀ i ≤ 3, odeP c r v ∈ P i := by
  have hb := hm.products.2 (Set.mul_mem_mul hc (mem_image_of_mem sin hr))
  have hb₀ : 1 < c * sin r := lt_trans (by norm_num) (hm.regular.trans_le hb.1)
  intro i hi
  exact odeP_mem_newton_steps (L := fun j => (P j).fst) (U := fun j => (P j).snd)
    (n := i) (fun j hj => h.steps hm Subset.rfl j (hj.trans_le hi)) hc hr hv hv₀ hb₀ hp

end DelaunayDirect.EndRegions
