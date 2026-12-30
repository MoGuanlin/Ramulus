import DelaunayDirect.SignChanges.TimeCover

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

namespace Candidates

variable (D : Candidates)

def LA (w : FacePoint) (C u Y g : ℝ) :=
  let j := exitJ w.A w.f
  let h := cos w.A * cos w.φ + sin w.A * u
  stationH C w.A w.f j Y w.φ (D.G Y) g / sin w.A ^ 2 +
    C * (1 - j) * (stationN C w.f Y g - h * cos (exitR w.A w.f Y - w.φ)) / sin w.A

theorem LA_eq (w : FacePoint) (C u Y g : ℝ) (hC : C ≠ 0) (hs : sin w.A ≠ 0) :
    D.LA w C u Y g =
      let j := exitJ w.A w.f
      let r := exitR w.A w.f Y
      let θ := r - w.φ
      2 * (kappa w.A w.f j / sin w.A ^ 2) * D.G Y -
        C * (1 - cos θ) * sin w.φ / sin w.A ^ 2 -
        C * (1 - j) * (sin r + sin θ * sin w.φ * (cos w.A / sin w.A) + u * cos θ) := by
  have hN : -cos (Y - w.f) =
      (cos (exitR w.A w.f Y - w.φ) * cos w.φ - sin (exitR w.A w.f Y - w.φ) * sin w.φ) *
        cos w.A - sin (exitR w.A w.f Y) * sin w.A := by
    rw [← cos_add, sub_add_cancel, ← cos_add,
      show exitR w.A w.f Y + w.A = π - (Y - w.f) by unfold exitR; ring, cos_pi_sub]
  simp only [LA, stationH, stationBase, stationN, hN, kappa]
  field_simp
  ring

def gap (w : FacePoint) (C u Y v ι z : ℝ) :=
  let h := cos v * cos w.φ + ι * sin v * u
  sin v * D.L w C u Y -
    ι * (v - P_pi2 + C * cos v * sin w.φ + D.k v z - C * h * sin (w.φ + sin v - z))

theorem gap_nonpos_iff (w : FacePoint) (C u Y v ι z : ℝ) (hs : 0 < sin v) :
    D.gap w C u Y v ι z ≤ 0 ↔ D.L w C u Y ≤ ι * D.W C w.φ (ι * u) v z := by
  unfold gap W wQuotient
  rw [← mul_div_assoc, le_div_iff₀ hs, sub_nonpos]
  ring_nf

end Candidates

def FacePoint.Lφ (w : FacePoint) (C u Y : ℝ) :=
  let θ := exitR w.A w.f Y - w.φ
  C * (cos w.A * (cos w.φ - sin w.φ * sin θ) -
    (cos w.A * cos w.φ + sin w.A * u) * cos θ) / sin w.A

def FacePoint.Lu (w : FacePoint) (C Y : ℝ) := C * sin (exitR w.A w.f Y - w.φ)

structure GapSegment (w : FacePoint) (u z : ℝ) where
  A₀ : ℝ
  φ₀ : ℝ
  u₀ : ℝ
  z₀ : ℝ
  f : ℝ → ℝ
  hf : f 1 = w.f
  hs : ∀ q ∈ Icc (0 : ℝ) 1, sin (coord A₀ (w.A - A₀) q) ≠ 0
  df : ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f
    (exitJ (coord A₀ (w.A - A₀) q) (f q) * (w.A - A₀)) (Icc 0 1) q

namespace GapSegment

variable {w : FacePoint} {u z : ℝ} (S : GapSegment w u z)

def of_exit {T A₀ : ℝ} (φ₀ u₀ z₀ : ℝ) (f : ℝ → ℝ) (hT : 0 < T)
    (hm : A₀ ∈ Icc T (π - T)) (hw : w.A ∈ Icc T (π - T)) (he : f w.A = w.f)
    (hd : ∀ A ∈ Icc T (π - T), HasDerivWithinAt f (exitJ A (f A)) (Icc T (π - T)) A) :
    GapSegment w u z := by
  have h := coord_mapsTo (convex_Icc T (π - T)) hm hw
  refine ⟨A₀, φ₀, u₀, z₀, f ∘ coord A₀ (w.A - A₀), ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, coord, one_mul, add_sub_cancel] using he
  · intro q hq
    exact (sin_pos_of_pos_of_lt_pi (hT.trans_le (h hq).1)
      ((h hq).2.trans_lt (sub_lt_self _ hT))).ne'
  · intro q hq
    exact (hd _ (h hq)).comp q (coord_deriv _ _ _).hasDerivWithinAt h

def A := coord S.A₀ (w.A - S.A₀)
def φ := coord S.φ₀ (w.φ - S.φ₀)
def U := coord S.u₀ (u - S.u₀)
def X := coord S.z₀ (z - S.z₀)
def point (q : ℝ) := { w with A := S.A q, f := S.f q, φ := S.φ q }

theorem dL (D : Candidates) {C : ℝ} (hC : C ≠ 0) (Y g : ℝ)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => D.L (S.point t) C (S.U t) Y)
      (D.LA (S.point q) C (S.U q) Y g * (w.A - S.A₀) +
        (S.point q).Lφ C (S.U q) Y * (w.φ - S.φ₀) +
        (S.point q).Lu C Y * (u - S.u₀)) (Icc 0 1) q := by
  have hA : HasDerivWithinAt S.A (w.A - S.A₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hφ : HasDerivWithinAt S.φ (w.φ - S.φ₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hu : HasDerivWithinAt S.U (u - S.u₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hs : sin (S.A q) ≠ 0 := S.hs q hq
  have hf : HasDerivWithinAt S.f (exitJ (S.A q) (S.f q) * (w.A - S.A₀)) (Icc 0 1) q :=
    S.df q hq
  have hr := (hA.sub hf).const_sub (π - Y)
  have ht := hr.sub hφ
  have hp := hf.sin.div hA.sin hs
  have hc : HasDerivWithinAt (fun t => cos (S.A t) / sin (S.A t))
      (-(w.A - S.A₀) / sin (S.A q) ^ 2) (Icc 0 1) q := by
    refine (hA.cos.div hA.sin hs).congr_deriv ?_
    congr 1
    linarith only [congrArg (fun x => x * (w.A - S.A₀)) (sin_sq_add_cos_sq (S.A q))]
  have h₀ := ((hr.cos.const_mul C).const_sub 1).add ((hp.const_mul 2).mul_const (D.G Y))
  have h₁ := (((ht.cos.const_sub 1).const_mul C).mul hφ.sin).mul hc
  have h₂ := (hu.const_mul C).mul ht.sin
  refine ((h₀.add h₁).add h₂).congr_deriv ?_
  rw [D.LA_eq (S.point q) C (S.U q) Y g hC hs]
  simp only [point, FacePoint.Lφ, FacePoint.Lu, exitR, kappa, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem X_mem_piece {x : ℝ → ℝ} {l r : ℝ} (hc : ContinuousOn x (Icc l r))
    (hm : S.z₀ ∈ x '' Icc l r) (hz : z ∈ x '' Icc l r) :
    MapsTo S.X (Icc 0 1) (x '' Icc l r) :=
  coord_mapsTo (isPreconnected_Icc.image x hc).ordConnected.convex hm hz

def HasKSlope (D : Candidates) (v : ℝ) (k' : ℝ → ℝ) :=
  ∀ q ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (D.k v ∘ S.X)
    (k' (S.X q) * (z - S.z₀)) (Icc 0 1) q

theorem hasKSlope_of_piece {D : Candidates} {v : ℝ} {k' : ℝ → ℝ} {J : Set ℝ}
    (hx : MapsTo S.X (Icc 0 1) J) (hJ : J ⊆ D.X v)
    (hk : ∀ x ∈ J, HasDerivWithinAt (D.k v) (k' x) (D.X v) x) :
    S.HasKSlope D v k' := by
  intro q hq
  have hd : HasDerivWithinAt S.X (z - S.z₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  exact (hk _ (hx hq)).comp q hd (fun _ h => hJ (hx h))

theorem hasKSlope_single (D : Candidates) (v : ℝ) (k' : ℝ → ℝ) (he : S.z₀ = z) :
    S.HasKSlope D v k' := by
  intro q _
  simpa [Function.comp_def, X, coord, he] using
    (hasDerivWithinAt_const q (Icc (0 : ℝ) 1) (D.k v z))

def gapSlope (D : Candidates) (C Y g v ι k' q : ℝ) :=
  let θ := S.φ q + sin v - S.X q
  let h := cos v * cos (S.φ q) + ι * sin v * S.U q
  let dA := sin v * D.LA (S.point q) C (S.U q) Y g
  let dφ := sin v * (S.point q).Lφ C (S.U q) Y - ι * C * cos v * cos (S.φ q) +
    ι * C * (-cos v * sin (S.φ q) * sin θ + h * cos θ)
  let du := sin v * (S.point q).Lu C Y + C * sin v * sin θ
  let dx := -ι * (k' + C * h * cos θ)
  dA * (w.A - S.A₀) + dφ * (w.φ - S.φ₀) + du * (u - S.u₀) + dx * (z - S.z₀)

theorem dGap {D : Candidates} {C : ℝ} (hC : C ≠ 0) (Y g : ℝ)
    {v ι : ℝ} (hι : ι = 1 ∨ ι = -1) {k' : ℝ → ℝ} (hk : S.HasKSlope D v k')
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => D.gap (S.point t) C (S.U t) Y v ι (S.X t))
      (S.gapSlope D C Y g v ι (k' (S.X q)) q) (Icc 0 1) q := by
  have hφ : HasDerivWithinAt S.φ (w.φ - S.φ₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hu : HasDerivWithinAt S.U (u - S.u₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hx : HasDerivWithinAt S.X (z - S.z₀) (Icc 0 1) q := (coord_deriv _ _ _).hasDerivWithinAt
  have hh := (hφ.cos.const_mul (cos v)).add (hu.const_mul (ι * sin v))
  have ht := (hφ.add_const (sin v)).sub hx
  have h₁ := ((hφ.sin.const_mul (C * cos v)).const_add (v - P_pi2)).add (hk q hq)
  have h₂ := h₁.sub ((hh.const_mul C).mul ht.sin)
  refine (((S.dL D hC Y g hq).const_mul (sin v)).sub (h₂.const_mul ι)).congr_deriv ?_
  simp only [gapSlope, Pi.sub_apply, Pi.add_apply]
  rcases hι with rfl | rfl <;> ring

def gapForm (D : Candidates) (C Y g v ι : ℝ) (k' : ℝ → ℝ) (q : ℝ) :=
  D.gap (S.point 0) C (S.U 0) Y v ι (S.X 0) + S.gapSlope D C Y g v ι (k' (S.X q)) q

theorem centered_gap_mem {D : Candidates} {C : ℝ} (hC : C ≠ 0) {Y g v ι : ℝ}
    (hι : ι = 1 ∨ ι = -1) {k' : ℝ → ℝ} (hk : S.HasKSlope D v k')
    {K : Set ℝ} (hK : Convex ℝ K)
    (hb : ∀ q ∈ Ioo (0 : ℝ) 1, S.gapForm D C Y g v ι k' q ∈ K) :
    D.gap w C u Y v ι z ∈ K := by
  let B := fun q => D.gap (S.point q) C (S.U q) Y v ι (S.X q)
  have hc : ContinuousOn B (Icc 0 1) :=
    HasDerivWithinAt.continuousOn fun _ => S.dGap hC Y g hι hk
  suffices h : B 1 ∈ K by
    simpa only [B, point, A, φ, U, X, coord, S.hf, one_mul, add_sub_cancel] using h
  apply segment_value_mem 0 hc hK
  intro q hq _
  exact ⟨_, hb q hq, (S.dGap hC Y g hι hk (Ioo_subset_Icc_self hq)).hasDerivAt
    (Icc_mem_nhds hq.1 hq.2)⟩

theorem lower_gap {D : Candidates} {C : ℝ} (hC : C ≠ 0) {Y g v l r : ℝ}
    {x k' : ℝ → ℝ} (hc : ContinuousOn x (Icc l r))
    (hm : S.z₀ ∈ x '' Icc l r) (hz : z ∈ x '' Icc l r) (hX : x '' Icc l r ⊆ D.X v)
    (hk : ∀ y ∈ x '' Icc l r, HasDerivWithinAt (D.k v) (k' y) (D.X v) y)
    (hb : ∀ q ∈ Ioo (0 : ℝ) 1, S.gapForm D C Y g v 1 k' q ≤ 0) :
    D.gap w C u Y v 1 z ≤ 0 :=
  S.centered_gap_mem hC (Or.inl rfl)
    (S.hasKSlope_of_piece (S.X_mem_piece hc hm hz) hX hk) (convex_Iic 0) hb

end GapSegment

def testY (T m : ℝ) := min (π - T) (max T m)

variable {M : MatchingRootBounds} {P : ProfileBounds M}
local notation "T" => r0_of M.a0
local notation "C" => M.C_circ

theorem testY_mem (m : ℝ) : testY T m ∈ Icc T (π - T) :=
  ⟨le_min (by linarith [M.hr0_bounds.2, pi_gt_three]) (le_max_left _ _), min_le_left _ _⟩

variable {D : Candidates} {w : FacePoint} {u l r m z : ℝ}

theorem TimeLeaf.upper_of_centered (S : GapSegment w u z) (hb : D.b ∈ Ico T π)
    (hz : z ∈ D.X (D.σ T r)) (he : S.z₀ = z) {g : ℝ} {k' : ℝ → ℝ}
    (hgap : ∀ q ∈ Ioo (0 : ℝ) 1, S.gapForm D C (testY T m) g (D.σ T r) (-1) k' q ≤ 0) :
    TimeLeaf M P D w u l r := by
  have hC : C ≠ 0 := by
    have h := M.hC_lo
    unfold C_lo15 at h
    linarith
  have hs : 0 < sin (D.σ T r) := sin_pos_of_pos_of_lt_pi
    (lt_min (by linarith [M.hr0_bounds.1, hb.1])
      (lt_of_lt_of_le (by linarith [M.hr0_bounds.1] : 0 < T) (le_max_left _ _)))
    ((min_le_left _ _).trans_lt hb.2)
  have hg := S.centered_gap_mem hC (Or.inr rfl) (S.hasKSlope_single D _ k' he) (convex_Iic 0) hgap
  refine .upper (testY_mem (M := M) m) hz ?_
  have h := (D.gap_nonpos_iff w C u (testY T m) _ (-1) z hs).mp hg
  simpa only [neg_one_mul, ← le_neg_iff_add_nonpos_right] using h

theorem Candidates.sin_tau_pos (hb : T ≤ D.b) (hr : r ≤ π - D.b) : 0 < sin (max T r) :=
  sin_pos_of_pos_of_lt_pi
    (lt_of_lt_of_le (by linarith [M.hr0_bounds.1] : 0 < T) (le_max_left _ _))
    (max_lt (by linarith [M.hr0_bounds.2, pi_gt_three]) (by linarith [M.hr0_bounds.1]))

theorem TimeLeaf.lower_of_gap (hb : T ≤ D.b) (hr : r ≤ π - D.b)
    (hgap : ∀ z ∈ D.X (max T r), IsMinOn (D.W C w.φ u (max T r)) (D.X (max T r)) z →
      D.gap w C u (testY T m) (max T r) 1 z ≤ 0) :
    TimeLeaf M P D w u l r := by
  have hs := Candidates.sin_tau_pos hb hr
  refine .lower (testY_mem (M := M) m) hr ?_
  intro x hx hmin
  simpa only [one_mul] using
    (D.gap_nonpos_iff w C u (testY T m) _ 1 x hs).mp (hgap x hx hmin)

end

end DelaunayDirect.SignChanges
