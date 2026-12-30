import DelaunayDirect.EndRegions.StoppingLipschitz

noncomputable section
namespace DelaunayDirect.EndRegions

open Filter Real Set Topology
open scoped ContDiff

def faceCoords (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1 - x.2.2, x.1 + x.2.2, x.1 + x.2.1 * sin x.2.2)

def stoppingFaceDomain := faceCoords '' stoppingDomain

def ofFaceCoords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let φ := (p.1 + p.2.1) / 2
  let t := (p.2.1 - p.1) / 2
  (φ, (p.2.2 - φ) / sin t, t)

variable {x p : ℝ × ℝ × ℝ}

lemma ofFaceCoords_faceCoords (ht : x.2.2 ∈ Ioc 0 bCap) : ofFaceCoords (faceCoords x) = x := by
  rcases x with ⟨φ, z, t⟩
  simp only [ofFaceCoords, faceCoords, show (φ - t + (φ + t)) / 2 = φ by ring,
    show (φ + t - (φ - t)) / 2 = t by ring, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (sin_pos_on_cap ht).ne']

lemma faceCoords_ofFaceCoords (hn : sin ((p.2.1 - p.1) / 2) ≠ 0) :
    faceCoords (ofFaceCoords p) = p := by
  simp only [faceCoords, ofFaceCoords]
  rw [div_mul_cancel₀ _ hn, add_sub_cancel]
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) rfl)

lemma mem_stoppingFaceDomain_iff : p ∈ stoppingFaceDomain ↔ ofFaceCoords p ∈ stoppingDomain := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [ofFaceCoords_faceCoords hx.2.2]
  exact fun hx => ⟨_, hx, faceCoords_ofFaceCoords (sin_pos_on_cap hx.2.2).ne'⟩

lemma faceCoords_ofFaceCoords_eventually (hp : p ∈ stoppingFaceDomain) :
    faceCoords ∘ ofFaceCoords =ᶠ[𝓝 p] id := by
  have hc : Continuous (fun y : ℝ × ℝ × ℝ => sin ((y.2.1 - y.1) / 2)) := by fun_prop
  have hs : 0 < sin ((p.2.1 - p.1) / 2) := sin_pos_on_cap (mem_stoppingFaceDomain_iff.mp hp).2.2
  filter_upwards [hc.continuousAt (Ioi_mem_nhds hs)] with y hy
  exact faceCoords_ofFaceCoords (show 0 < sin ((y.2.1 - y.1) / 2) from hy).ne'

theorem ofFaceCoords_contDiffAt (hp : p ∈ stoppingFaceDomain) :
    ContDiffAt ℝ ∞ ofFaceCoords p := by
  have hn := (sin_pos_on_cap (mem_stoppingFaceDomain_iff.mp hp).2.2).ne'
  unfold ofFaceCoords
  fun_prop (disch := exact hn)

def inFaceCoords (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) :=
  f (ofFaceCoords p).1 (ofFaceCoords p).2.1 (ofFaceCoords p).2.2

lemma inFaceCoords_eval (f : ℝ → ℝ → ℝ → ℝ) (ht : x.2.2 ∈ Ioc 0 bCap) :
    inFaceCoords f (faceCoords x) = f x.1 x.2.1 x.2.2 := by
  rw [inFaceCoords, ofFaceCoords_faceCoords ht]

theorem inFaceCoords_locallyLipschitzOn {f : ℝ → ℝ → ℝ → ℝ}
    (hf : LocallyLipschitzOn stoppingDomain (fun x => f x.1 x.2.1 x.2.2)) :
    LocallyLipschitzOn stoppingFaceDomain (inFaceCoords f) := by
  intro p hp
  have hm : MapsTo ofFaceCoords stoppingFaceDomain stoppingDomain :=
    fun _ h => mem_stoppingFaceDomain_iff.mp h
  have hd : ContDiffAt ℝ 1 ofFaceCoords p := (ofFaceCoords_contDiffAt hp).of_le (by simp)
  obtain ⟨L, s, hs, hL⟩ := hd.exists_lipschitzOnWith
  obtain ⟨K, t, ht, hK⟩ := hf (hm hp)
  have ht' := hd.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm ht
  refine ⟨K * L, s ∩ ofFaceCoords ⁻¹' t,
    inter_mem (mem_nhdsWithin_of_mem_nhds hs) ht', ?_⟩
  exact hK.comp (hL.mono inter_subset_left) (fun _ hx => hx.2)

variable {M : MatchingRootBounds} (P : ProfileBounds M)

theorem W_face_locallyLipschitzOn :
    LocallyLipschitzOn stoppingFaceDomain (inFaceCoords (W P)) :=
  inFaceCoords_locallyLipschitzOn (W_locallyLipschitzOn P)

theorem K₀_face_locallyLipschitzOn :
    LocallyLipschitzOn stoppingFaceDomain (inFaceCoords (K₀ P)) :=
  inFaceCoords_locallyLipschitzOn (K₀_locallyLipschitzOn P)

theorem K₀_continuousOn_along {s : Set ℝ} {φ z t : ℝ → ℝ}
    (hadm : ∀ i ∈ s, (φ i, z i, t i) ∈ stoppingDomain)
    (hu : ContinuousOn (fun i => φ i - t i) s)
    (hv : ContinuousOn (fun i => φ i + t i) s)
    (hα : ContinuousOn (fun i => φ i + z i * sin (t i)) s) :
    ContinuousOn (fun i => K₀ P (φ i) (z i) (t i)) s := by
  have hc : ContinuousOn (fun i => faceCoords (φ i, z i, t i)) s :=
    hu.prodMk (hv.prodMk hα)
  have hm : MapsTo (fun i => faceCoords (φ i, z i, t i)) s stoppingFaceDomain :=
    fun i hi => mem_image_of_mem _ (hadm i hi)
  apply ((K₀_face_locallyLipschitzOn P).continuousOn.comp hc hm).congr
  exact fun i hi => (inFaceCoords_eval (K₀ P) (x := (φ i, z i, t i)) (hadm i hi).2.2).symm

end DelaunayDirect.EndRegions
