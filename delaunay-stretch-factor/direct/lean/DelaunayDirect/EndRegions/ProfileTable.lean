import DelaunayDirect.EndRegions.ProfileGrid
import DelaunayDirect.EndRegions.ProfileMeshPolynomial
import DelaunayDirect.EndRegions.ProfileRowArithmetic
import DelaunayDirect.EndRegions.ProfileSensitivityBounds
import DelaunayDirect.EndRegions.ProfileTimeBounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

structure ProfileRowData where
  v : ProfileInterval
  mesh : ProfileMeshData
  p : ℕ → ProfileInterval
  pt : ℕ → ProfileInterval
  vc : ℕ → ProfileInterval
  vm : ProfileInterval
  vp : ProfileInterval
  vpp : ProfileInterval

def ProfileRowData.coeff (R : ProfileRowData) (i : ℕ) : Set ℝ := R.vc i

def profileDH : ProfileInterval := ⟨(0, 1 / 1024), by norm_num⟩

structure IsProfileEntry (x Z : ℝ → ℝ) (v z : ProfileInterval) : Prop where
  reference : x profileRef ∈ v
  level : ∀ c ∈ boxI, HasDerivWithinAt x (Z c) boxI c
  sensitivity : MapsTo Z boxI z

structure IsProfileRow (V Y : ℝ → ℝ → ℝ) (t : ℝ) (A : ℕ → Set ℝ)
    (z zz zp D₂ P : Set ℝ) : Prop where
  equation : ∀ c ∈ boxI, IsIntegralCurveOn (V c) (odeRHS c) (profileCell t)
  polynomial : IsProfilePolynomial (V profileRef) t A
  sensitivity : IsProfileSensitivity V Y t z zz zp
  coord : ∀ c ∈ boxI, ∀ r ∈ profileCell t, odeP c r (V c r) ∈ P
  second : ∀ c ∈ boxI, ∀ r ∈ profileCell t, profileVpp c r (V c r) ∈ D₂
  bounds : ∀ c ∈ boxI, ∀ r ∈ profileCell t, ProfileBoundsAt c r (V c r) (Y c r)

structure IsProfileTable (a : ℝ) (n : ℕ) (R : ℕ → ProfileRowData) (V Y : ℝ → ℝ → ℝ) : Prop where
  nonempty : 0 < n
  regular : ∀ c ∈ boxI, IsRegularODE a c (Icc (r0_of a) (profileTime a n)) (V c)
  initial : ∀ c ∈ boxI, Y c (r0_of a) = cos (r0_of a)
  sensitivity : ∀ c ∈ boxI, IsIntegralCurveOn (Y c) (fun r => profileZp c r (V c r))
    (Icc (r0_of a) (profileTime a n))
  row : ∀ i < n, IsProfileRow V Y (profileTime a i) (R i).coeff (R i).mesh.z
    (R i).mesh.zz (R i).mesh.zp (R i).vpp ((R i).pt 6)
  entry : IsProfileEntry (fun c => V c (profileTime a n)) (fun c => Y c (profileTime a n))
    (R n).v (R n).mesh.z
  accurate : ∀ i < n, dist (V profileRef (profileTime a (i + 1))) (R (i + 1)).v.center <
    1 / 10 ^ 17

variable {a c r : ℝ} {n : ℕ} {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ}

namespace IsProfileTable

variable (h : IsProfileTable a n R V Y)
include h

lemma uniqueDiff : UniqueDiffOn ℝ (Icc (r0_of a) (profileTime a n)) := by
  apply uniqueDiffOn_Icc
  simpa only [profileTime_zero] using (profileTime_strictMono a) h.nonempty

theorem level (hc : c ∈ boxI) (hr : r ∈ Icc (r0_of a) (profileTime a n)) :
    HasDerivWithinAt (fun d => V d r) (Y c r) boxI c :=
  (h.row _ (profileCellIndex_lt h.nonempty _)).sensitivity.level c hc r
    (profileCellIndex_mem h.nonempty hr)

theorem bounds (hc : c ∈ boxI) (hr : r ∈ Icc (r0_of a) (profileTime a n)) :
    ProfileBoundsAt c r (V c r) (Y c r) :=
  (h.row _ (profileCellIndex_lt h.nonempty _)).bounds c hc r (profileCellIndex_mem h.nonempty hr)

theorem variations (hc : c ∈ boxI) (hr : r ∈ Icc (r0_of a) (profileTime a n)) :
    let J := Icc (r0_of a) (profileTime a n)
    let zp := profileZp c r (V c r) (Y c r)
    HasDerivWithinAt (derivWithin (V c) J) (profileVpp c r (V c r)) J r ∧
    HasDerivWithinAt (Y c) zp J r ∧
    HasDerivWithinAt (fun d => derivWithin (V d) J r) zp boxI c := by
  have hb := (h.bounds hc hr).regular
  exact ⟨regularODE_second_within (h.regular c hc) h.uniqueDiff hr hb,
    h.sensitivity c hc r hr, regularODE_slope_level h.regular hc h.uniqueDiff hr hb (h.level hc hr)⟩

theorem derivative_bounds (hc : c ∈ boxI) (hr : r ∈ Icc (r0_of a) (profileTime a n)) :
    let J := Icc (r0_of a) (profileTime a n)
    |derivWithin (V c) J r| < 0.22 ∧
    derivWithin (derivWithin (V c) J) J r ∈ Ioo (0 : ℝ) 0.8 ∧
    derivWithin (G_of c (V c)) J r ∈ Ioo (0.95 : ℝ) 1.6 ∧
    |derivWithin (derivWithin (G_of c (V c)) J) J r| < 1.9 :=
  (h.bounds hc hr).derivatives (fun s hs => ((h.regular c hc).2 s hs).2) h.uniqueDiff hr

theorem ranges {i : ℕ} (hi : i < n) (hc : c ∈ boxI) (hr : r ∈ profileCell (profileTime a i)) :
    let J := Icc (r0_of a) (profileTime a n)
    derivWithin (derivWithin (V c) J) J r ∈ (R i).vpp ∧
    Y c r ∈ (R i).mesh.zz ∧ derivWithin (Y c) J r ∈ (R i).mesh.zp ∧
    odeP c r (V c r) ∈ (R i).pt 6 := by
  have hm := profileCell_subset hi hr
  have hu := h.uniqueDiff r hm
  obtain ⟨hv, hy, _⟩ := h.variations hc hm
  have hs := h.row i hi
  dsimp only
  rw [hv.derivWithin hu, hy.derivWithin hu]
  exact ⟨hs.second c hc r hr, interior_subset (hs.sensitivity.mem c hc r hr),
    hs.sensitivity.slope c hc r hr, hs.coord c hc r hr⟩

open scoped ContDiff

theorem smooth (hc : c ∈ boxI) :
    let J := Icc (r0_of a) (profileTime a n)
    ContDiffOn ℝ ∞ (V c) J ∧ ContDiffOn ℝ ∞ (fun r => odeAngle c r (V c r)) J := by
  have hb (r : ℝ) (hr : r ∈ Icc (r0_of a) (profileTime a n)) := (h.bounds hc hr).regular
  exact ⟨regularODE_contDiffOn (h.regular c hc) h.uniqueDiff hb,
    regularODE_angle_contDiffOn (h.regular c hc) h.uniqueDiff hb⟩

end IsProfileTable

end DelaunayDirect.EndRegions
