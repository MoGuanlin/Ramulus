import DelaunayDirect.EndRegions.ProfilePicard

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set Topology
open scoped Pointwise

variable {a b t r m ρ l u B : ℝ} {z zz zp : Set ℝ}

lemma profile_increment_mem {f g : ℝ → ℝ} {I D S : Set ℝ}
    (hd : ∀ y ∈ I, HasDerivWithinAt f (g y) I y) (hI : Convex ℝ I)
    (ha : a ∈ I) (hb : b ∈ I) (hD : b - a ∈ D) (hg : ∀ y ∈ uIcc a b, g y ∈ S) :
    f b - f a ∈ D * S := by
  obtain ⟨y, hy, he⟩ := domain_mvt (fun x hx => (hd x hx).hasFDerivWithinAt) hI ha hb
  rw [segment_eq_uIcc] at hy
  rw [he]
  exact Set.mul_mem_mul hD (hg y hy)

lemma profileCell_offset (hr : r ∈ profileCell t) : r - t ∈ Icc (0 : ℝ) (1 / 1024) :=
  ⟨sub_nonneg.mpr hr.1, sub_le_iff_le_add'.mpr hr.2⟩

theorem profileCell_first_exit {Y : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hY : IsIntegralCurveOn Y f (profileCell t)) (he : Y t ∈ z)
    (h₀ : z ⊆ zz) (hclosed : IsClosed zz)
    (hf : ∀ s ∈ profileCell t, Y s ∈ zz → f s (Y s) ∈ zp)
    (hi : z + Icc (0 : ℝ) (1 / 1024) * zp ⊆ interior zz) :
    ∀ r ∈ profileCell t, Y r ∈ interior zz ∧ Y r ∈ z + {r - t} * zp := by
  have ht : t ∈ profileCell t := left_mem_Icc.mpr (by linarith)
  have step (s : ℝ) (hs : s ∈ profileCell t) (hm : MapsTo Y (Icc t s) zz) :
      Y s ∈ interior zz ∧ Y s ∈ z + {s - t} * zp := by
    have hd : Y s - Y t ∈ ({s - t} : Set ℝ) * zp := by
      refine profile_increment_mem (g := fun y => f y (Y y)) hY (convex_Icc _ _) ht hs
        (mem_singleton _) ?_
      intro y hy
      exact hf y (uIcc_subset_Icc ht hs hy) (hm (by rwa [uIcc_of_le hs.1] at hy))
    have hstep : Y s ∈ z + {s - t} * zp := by
      rw [← sub_add_cancel (Y s) (Y t), add_comm (Y s - Y t)]
      exact Set.add_mem_add he hd
    exact ⟨hi (Set.add_subset_add_left
      (Set.mul_subset_mul_right (singleton_subset_iff.mpr (profileCell_offset hs))) hstep), hstep⟩
  have hc : IsClosed (Y ⁻¹' zz ∩ profileCell t) := by
    rw [inter_comm]
    exact hY.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hclosed
  have hm : MapsTo Y (profileCell t) zz := by
    apply hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (h₀ he)
    intro s hs hsub
    have hs' := Ico_subset_Icc_self hs
    exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hs)
      (hY.continuousWithinAt hs' (mem_interior_iff_mem_nhds.mp (step s hs' hsub).1))
  exact fun s hs => step s hs (hm.mono_left (Icc_subset_Icc le_rfl hs.2))

structure IsProfileSensitivityBox (t l u : ℝ) (z zz zp : Set ℝ) : Prop where
  enlarged : z ⊆ zz
  closed : IsClosed zz
  field : ∀ r ∈ profileCell t, ∀ p ∈ Icc l u, ∀ y ∈ zz,
    profileHv p * y + profileHc r p ∈ zp
  margin : z + Icc (0 : ℝ) (1 / 1024) * zp ⊆ interior zz
  bound : ∀ y ∈ zz, |y| < 40

structure IsProfileSensitivity (V Y : ℝ → ℝ → ℝ) (t : ℝ) (z zz zp : Set ℝ) : Prop where
  level : ∀ c ∈ boxI, ∀ r ∈ profileCell t, HasDerivWithinAt (fun d => V d r) (Y c r) boxI c
  equation : ∀ c ∈ boxI, IsIntegralCurveOn (Y c) (fun r => profileZp c r (V c r)) (profileCell t)
  mem : ∀ c ∈ boxI, ∀ r ∈ profileCell t, Y c r ∈ interior zz
  slope : ∀ c ∈ boxI, ∀ r ∈ profileCell t, profileZp c r (V c r) (Y c r) ∈ zp
  bound : ∀ c ∈ boxI, ∀ r ∈ profileCell t, |Y c r| < 40
  endpoint : ∀ c ∈ boxI, Y c (t + 1 / 1024) ∈ z + {1 / 1024} * zp

theorem IsProfileSensitivity.next_entry {V Y : ℝ → ℝ → ℝ} {z' : Set ℝ}
    (h : IsProfileSensitivity V Y t z zz zp) (hn : z + {1 / 1024} * zp ⊆ z') :
    (∀ c ∈ boxI, HasDerivWithinAt (fun d => V d (t + 1 / 1024)) (Y c (t + 1 / 1024)) boxI c) ∧
    MapsTo (fun c => Y c (t + 1 / 1024)) boxI z' :=
  ⟨fun c hc => h.level c hc _ (right_mem_Icc.mpr (by linarith)),
    fun c hc => hn (h.endpoint c hc)⟩

variable {x Z : ℝ → ℝ} {V : ℝ → ℝ → ℝ}

lemma IsProfileSensitivityBox.entry_bound (hs : IsProfileSensitivityBox t l u z zz zp)
    (hz : MapsTo Z boxI z) : ∀ c ∈ boxI, |Z c| ≤ 40 :=
  fun _ hc => (hs.bound _ (hs.enlarged (hz hc))).le

namespace IsProfileMeshBox

variable (h : IsProfileMeshBox t m ρ l u B) (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ)
    (hdx : ∀ e ∈ boxI, HasDerivWithinAt x (Z e) boxI e)
    (he : ∀ e ∈ boxI, V e t = x e)
    (hV : ∀ e ∈ boxI, IsIntegralCurveOn (V e) (odeRHS e) (profileCell t))

include h ha ht hx hdx he hV

lemma solution_mem_bracket (hz : ∀ e ∈ boxI, |Z e| ≤ 40)
    {c : ℝ} (hc : c ∈ boxI) (hr : r ∈ profileCell t) :
    V c r ∈ closedBall m (ρ + 0.0009) ∧ odeP c r (V c r) ∈ Icc l u := by
  have hm := h.entry_margin hx hdx hz hc
  rw [← he c hc] at hm
  have hv := ball_subset_closedBall ((h.tube ha ht hc).solution_mem (hV c hc) hm hr)
  exact ⟨hv, Ioo_subset_Icc_self (h.bracket ha ht hc hr hv)⟩

end IsProfileMeshBox
end DelaunayDirect.EndRegions
