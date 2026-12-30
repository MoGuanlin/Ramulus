import DelaunayDirect.EndRegions.ProfileQueryGrid
import DelaunayDirect.EndRegions.ProfileSparseTable
import DelaunayDirect.EndRegions.ProfileTable

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Set ProfileInterval

variable {a c r s : ℝ} {n : ℕ} {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ}
    {q : ProfileQuery}

structure ProfileHulls where
  vpp : ProfileInterval
  z : ProfileInterval
  zp : ProfileInterval
  p : ProfileInterval

structure IsProfileQueryHull (n : ℕ) (R : ℕ → ProfileRowData) (q : ProfileQuery)
    (H : ProfileHulls) : Prop where
  vpp : IsProfileHull n (fun i => (R i).vpp) (q.first n) (q.last n) H.vpp
  z : IsProfileHull n (fun i => (R i).mesh.zz) (q.first n) (q.last n) H.z
  zp : IsProfileHull n (fun i => (R i).mesh.zp) (q.first n) (q.last n) H.zp
  p : IsProfileHull n (fun i => (R i).pt 6) (q.first n) (q.last n) H.p

def ProfileQuery.hulls (q : ProfileQuery) (n : ℕ) (R : ℕ → ProfileRowData) : ProfileHulls :=
  let get := fun X => profileHull (profileTree X) (q.first n) (q.last n)
  ⟨get (fun i => (R i).vpp), get (fun i => (R i).mesh.zz),
    get (fun i => (R i).mesh.zp), get (fun i => (R i).pt 6)⟩

lemma ProfileQuery.isHull (q : ProfileQuery) (n : ℕ) (R : ℕ → ProfileRowData) :
    IsProfileQueryHull n R q (q.hulls n R) := by
  constructor <;> exact ⟨_, isProfileTree_exact _ _, le_rfl⟩

def ProfileHulls.Contains (H : ProfileHulls) (J : Set ℝ) (v z : ℝ → ℝ) (c r : ℝ) : Prop :=
  derivWithin (derivWithin v J) J r ∈ H.vpp ∧ z r ∈ H.z ∧
    derivWithin z J r ∈ H.zp ∧ odeP c r (v r) ∈ H.p

namespace IsProfileTable

variable {H : ProfileHulls} (h : IsProfileTable a n R V Y)
include h

theorem span_ranges (hh : IsProfileQueryHull n R q H) (hc : c ∈ boxI) (hr : r ∈ q.span a n) :
    H.Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) c r := by
  obtain ⟨k, hk, ht⟩ := q.mem_span_iff.mp hr
  have hj := q.last_lt h.nonempty
  obtain ⟨hv, hz, hz', hp⟩ := h.ranges (hk.2.trans_lt hj) hc ht
  exact ⟨widen (hh.vpp.row hj hk) hv, widen (hh.z.row hj hk) hz,
    widen (hh.zp.row hj hk) hz', widen (hh.p.row hj hk) hp⟩

theorem query_ranges (hy : q.Covers a) (hh : IsProfileQueryHull n R q H) (hc : c ∈ boxI)
    (hr : r ∈ q.smoothPart a n) :
    H.Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) c r :=
  h.span_ranges hh hc (ProfileQuery.smoothPart_subset hy h.nonempty hr)

theorem segment_ranges (hy : q.Covers a) (hh : IsProfileQueryHull n R q H) (hc : c ∈ boxI)
    (hr : r ∈ q.smoothPart a n) (hs : s ∈ uIcc (q.center a n) r) :
    H.Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) c s :=
  h.span_ranges hh hc (ProfileQuery.segment_subset hy h.nonempty hr hs)

theorem level_ranges (hh : IsProfileQueryHull n R q H) (hc : c ∈ boxI) (hr : r ∈ q.span a n) :
    let J := Icc (r0_of a) (profileTime a n)
    derivWithin (fun d => V d r) boxI c ∈ H.z ∧
      derivWithin (fun d => derivWithin (V d) J r) boxI c ∈ H.zp := by
  have hm := q.span_subset h.nonempty hr
  have hu : UniqueDiffOn ℝ boxI := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨_, hz, hz', _⟩ := h.span_ranges hh hc hr
  obtain ⟨_, ht, hl⟩ := h.variations hc hm
  dsimp only
  rw [(h.level hc hm).derivWithin (hu c hc), hl.derivWithin (hu c hc)]
  rw [ht.derivWithin (h.uniqueDiff _ hm)] at hz'
  exact ⟨hz, hz'⟩

end IsProfileTable
end DelaunayDirect.EndRegions
