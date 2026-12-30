import DelaunayDirect.EndRegions.ProfileNewtonArithmetic
import DelaunayDirect.EndRegions.ProfileQueryTaylor

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set ProfileInterval
open scoped Pointwise

variable {a c r v : ℝ} {T C A B P Co Si : ProfileInterval}

structure IsProfileQueryProducts (T C A B : ProfileInterval) : Prop where
  cosine : (C : Set ℝ) * (cos '' (T : Set ℝ)) ⊆ (A : Set ℝ)
  sine : (C : Set ℝ) * (sin '' (T : Set ℝ)) ⊆ (B : Set ℝ)

namespace IsProfileQueryProducts

theorem of_ranges (hco : cos '' (T : Set ℝ) ⊆ (Co : Set ℝ))
    (hsi : sin '' (T : Set ℝ) ⊆ (Si : Set ℝ))
    (ha : mul C Co ≤ A) (hb : mul C Si ≤ B) : IsProfileQueryProducts T C A B :=
  ⟨(mul_subset Subset.rfl hco).trans (NonemptyInterval.coe_subset_coe.mpr ha),
    (mul_subset Subset.rfl hsi).trans (NonemptyInterval.coe_subset_coe.mpr hb)⟩

theorem of_endpoints (ht : IsProfileTrigBounds T.fst T.snd Co Si)
    (ha : mul C Co ≤ A) (hb : mul C Si ≤ B) : IsProfileQueryProducts T C A B :=
  of_ranges ht.cosine ht.sine ha hb

lemma mem (h : IsProfileQueryProducts T C A B) (hc : c ∈ C) (hr : r ∈ T) :
    c * cos r ∈ A ∧ c * sin r ∈ B :=
  ⟨h.cosine (Set.mul_mem_mul hc (mem_image_of_mem cos hr)),
    h.sine (Set.mul_mem_mul hc (mem_image_of_mem sin hr))⟩

end IsProfileQueryProducts

structure ProfileSharpData where
  v : ProfileInterval
  vp : ProfileInterval
  a : ProfileInterval
  b : ProfileInterval
  p : ℕ → ProfileInterval
  vpp : ProfileInterval

def ProfileEval.sharp (E : ProfileEval) (D : ProfileSharpData) : ProfileEval :=
  { E with vpp := D.vpp }

structure IsProfileSharpTest (T C P : ProfileInterval) (E : ProfileEval)
    (D : ProfileSharpData) : Prop where
  state : E.v ≤ D.v
  slope : E.vp ≤ D.vp
  start : D.p 0 = P
  products : IsProfileQueryProducts T C D.a D.b
  newton : ∀ i < 3, ∃ F G : ProfileInterval,
    IsProfileNewtonRound D.v D.a D.b (D.p i) F G (D.p (i + 1))
  domain : 0 < (D.p 3).fst ∧ (D.p 3).snd < 1
  curvature : vpp D.a D.b (D.p 3) D.vp ≤ D.vpp

variable {E : ProfileEval} {D : ProfileSharpData}

namespace IsProfileSharpTest

variable (h : IsProfileSharpTest T C P E D)
include h

theorem coord (hc : c ∈ C) (hr : r ∈ T) (hv : v ∈ E.v) (hv₀ : 0 < v)
    (hb₀ : 1 < c * sin r) (hp : odeP c r v ∈ P) :
    ∀ i ≤ 3, odeP c r v ∈ D.p i := by
  obtain ⟨ha, hb⟩ := h.products.mem hc hr
  intro i hi
  induction i with
  | zero => rwa [h.start]
  | succ i ih =>
    obtain ⟨_, _, hn⟩ := h.newton i hi
    exact hn.test.mem (widen h.state hv) ha hb hv₀ hb₀ (ih (Nat.le_of_succ_le hi))

theorem second_subset : profileVppRange C T (D.p 3) E.vp ⊆ (D.vpp : Set ℝ) :=
  (vpp_subset h.products.cosine h.products.sine (NonemptyInterval.coe_subset_coe.mpr h.slope)
    h.domain.1 h.domain.2).trans (NonemptyInterval.coe_subset_coe.mpr h.curvature)

theorem second (hc : c ∈ C) (hr : r ∈ T) (hv : v ∈ E.v) (hd : odeRHS c r v ∈ E.vp)
    (hv₀ : 0 < v) (hb₀ : 1 < c * sin r) (hp : odeP c r v ∈ P) :
    profileVpp c r v ∈ D.vpp :=
  h.second_subset (profileVpp_mem hc hr (h.coord hc hr hv hv₀ hb₀ hp 3 le_rfl) hd)

end IsProfileSharpTest

namespace IsProfileTable

variable {n : ℕ} {R : ℕ → ProfileRowData} {V Y : ℝ → ℝ → ℝ} {q : ProfileQuery}
    {H : ProfileHulls} {R₀ Δ : ProfileInterval} (h : IsProfileTable a n R V Y)
include h

theorem sharp (hs : IsProfileSharpTest T C P E D) (hc : c ∈ boxI) (hC : c ∈ C)
    (hr : r ∈ Icc (r0_of a) (profileTime a n)) (hT : r ∈ T)
    (he : E.Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r)
    (hp : odeP c r (V c r) ∈ P) :
    (E.sharp D).Contains (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r := by
  have hu := h.uniqueDiff r hr
  have hb := h.bounds hc hr
  have hd := he.slope
  rw [((h.regular c hc).2 r hr).2.derivWithin hu] at hd
  refine ⟨he.state, he.slope, ?_, he.level, he.levelSlope⟩
  rw [(h.variations hc hr).1.derivWithin hu]
  exact hs.second hC hT he.state hd hb.pos hb.regular hp

theorem eval_sharp (hy : q.Covers a) (hh : IsProfileQueryHull n R q H)
    (ha : r0_of a ∈ R₀) (hδ : q.offset n ∈ Δ)
    (hs : IsProfileSharpTest q.time C H.p (q.eval n R H C R₀ Δ) D)
    (hc : c ∈ boxI) (hC : c ∈ C) (hr : r ∈ q.smoothPart a n) :
    ((q.eval n R H C R₀ Δ).sharp D).Contains
      (Icc (r0_of a) (profileTime a n)) (V c) (Y c) r :=
  h.sharp hs hc hC hr.2 hr.1 (h.eval hy hh ha hδ hc hC hr)
    (h.query_ranges hy hh hc hr).2.2.2

end IsProfileTable
end DelaunayDirect.EndRegions
