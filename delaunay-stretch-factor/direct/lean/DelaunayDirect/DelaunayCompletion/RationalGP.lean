import DelaunayDirect.Basic.GeneralPosition
import DelaunayDirect.DelaunayCompletion.Determinants

noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open Filter Topology

variable {ι : Type*} {a p q : ι → Pt} {η δ : ℝ}

def motion (a w : ι → Pt) (index : ι ↪ ℕ) (τ : ℝ) (i : ι) : Pt :=
  let n := (index i : ℝ) + 1
  a i + τ • w i + τ ^ 2 • !₂[n, n ^ 2]

theorem tendsto_motion (a w : ι → Pt) (index : ι ↪ ℕ) :
    Tendsto (motion a w index) (𝓝[>] 0) (𝓝 a) := by
  have hc : Continuous (motion a w index) := by
    apply continuous_pi
    intro i
    unfold motion
    fun_prop
  have hz : motion a w index 0 = a := by
    funext i
    simp [motion]
  simpa only [hz] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

structure MetricTests (a p : ι → Pt) (η : ℝ) : Prop where
  displacement : ∀ i, dist (p i) (a i) < η
  lengths : ∀ i j, i ≠ j →
    (1 - η) * dist (a i) (a j) < dist (p i) (p j) ∧
    dist (p i) (p j) < (1 + η) * dist (a i) (a j)

theorem MetricTests.injective (h : MetricTests a p η) (hη : η < 1) : Function.Injective p := by
  intro i j hij
  by_contra hne
  have hpos := (mul_nonneg (sub_nonneg.mpr hη.le) dist_nonneg).trans_lt
    (h.lengths i j hne).1
  exact dist_pos.mp hpos hij

theorem MetricTests.mono (h : MetricTests a p δ) (hle : δ ≤ η) : MetricTests a p η where
  displacement i := (h.displacement i).trans_le hle
  lengths i j hij := by
    obtain ⟨hl, hu⟩ := h.lengths i j hij
    exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) dist_nonneg).trans_lt hl,
      hu.trans_le (mul_le_mul_of_nonneg_right (add_le_add_right hle 1) dist_nonneg)⟩

theorem metricTests_self (ha : Function.Injective a) (hη : 0 < η) : MetricTests a a η where
  displacement i := by simpa using hη
  lengths i j hij := by
    have hd := dist_pos.mpr (ha.ne hij)
    exact ⟨mul_lt_of_lt_one_left hd (sub_lt_self _ hη),
      lt_mul_of_one_lt_left hd (lt_add_of_pos_right _ hη)⟩

private theorem eventually_same_sign {α : Type*} [TopologicalSpace α] (f : α → ℝ)
    (hf : Continuous f) {z : α} (hz : f z ≠ 0) :
    ∀ᶠ w in 𝓝 z, 0 < f z * f w :=
  continuousAt_const.eventually_lt (continuousAt_const.mul hf.continuousAt)
    (mul_self_pos.mpr hz)

private theorem dense_rational_plane :
    DenseRange (fun r : Fin 2 → ℚ => (WithLp.toLp 2 fun i => (r i : ℝ) : Pt)) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have h : DenseRange (fun r : Fin 2 → ℚ => fun i => (r i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin 2 => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast
  exact e.surjective.denseRange.comp h e.continuous

variable [Fintype ι]

def siteSet (p : ι → Pt) : Finset Pt := Finset.univ.image p

theorem mem_siteSet {a : Pt} : a ∈ siteSet p ↔ ∃ i, p i = a := by
  simp [siteSet]

theorem StrictTests.generalPosition (hp : StrictTests p) : GeneralPosition (siteSet p) := by
  unfold GeneralPosition
  simp only [mem_siteSet]
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hik hjk hcol
    exact hp.triple i j k (ne_of_apply_ne p hij) (ne_of_apply_ne p hik) (ne_of_apply_ne p hjk)
      (orient_eq_zero_of_collinear hcol)
  · rintro O _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hij hik hil hjk hjl hkl
      ⟨hi, hj, hk, hl⟩
    apply hp.quad i j k l (ne_of_apply_ne p hij) (ne_of_apply_ne p hik) (ne_of_apply_ne p hil)
      (ne_of_apply_ne p hjk) (ne_of_apply_ne p hjl) (ne_of_apply_ne p hkl)
    rw [liftDet_eq_neg_power hi hj hk, (O.power_eq_zero_iff _).mpr hl, mul_zero]

theorem eventually_preservesSigns (p : ι → Pt) : ∀ᶠ q in 𝓝 p, PreservesSigns p q := by
  have ht : ∀ᶠ q in 𝓝 p, ∀ i j k, orient (p i) (p j) (p k) ≠ 0 →
      0 < orient (p i) (p j) (p k) * orient (q i) (q j) (q k) := by
    simp only [eventually_all]
    intro i j k
    exact eventually_same_sign (fun q : ι → Pt => orient (q i) (q j) (q k))
      (by unfold orient x y; fun_prop)
  have hd : ∀ᶠ q in 𝓝 p, ∀ i j k l, liftDet (p i) (p j) (p k) (p l) ≠ 0 →
      0 < liftDet (p i) (p j) (p k) (p l) * liftDet (q i) (q j) (q k) (q l) := by
    simp only [eventually_all]
    intro i j k l
    exact eventually_same_sign (fun q : ι → Pt => liftDet (q i) (q j) (q k) (q l))
      (by unfold liftDet orient x y; fun_prop)
  exact (ht.and hd).mono fun _ h => ⟨h.1, h.2⟩

theorem MetricTests.eventually (h : MetricTests a p η) : ∀ᶠ q in 𝓝 p, MetricTests a q η := by
  have hd : ∀ᶠ q in 𝓝 p, ∀ i, dist (q i) (a i) < η := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun q : ι → Pt => dist (q i) (a i)) p :=
      ((continuous_apply i).dist continuous_const).continuousAt
    exact hc.eventually_lt continuousAt_const (h.displacement i)
  have hl : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j →
      (1 - η) * dist (a i) (a j) < dist (q i) (q j) ∧
      dist (q i) (q j) < (1 + η) * dist (a i) (a j) := by
    simp only [eventually_all]
    intro i j hij
    have hc : ContinuousAt (fun q : ι → Pt => dist (q i) (q j)) p :=
      ((continuous_apply i).dist (continuous_apply j)).continuousAt
    exact (continuousAt_const.eventually_lt hc (h.lengths i j hij).1).and
      (hc.eventually_lt continuousAt_const (h.lengths i j hij).2)
  exact (hd.and hl).mono fun _ hq => ⟨hq.1, hq.2⟩

theorem exists_rational_of_eventually {P : (ι → Pt) → Prop} (h : ∀ᶠ q in 𝓝 p, P q) :
    ∃ q : ι → Pt, RationalSites (siteSet q) ∧ P q := by
  let castPt := fun r : Fin 2 → ℚ => (WithLp.toLp 2 fun i => (r i : ℝ) : Pt)
  have hd : DenseRange (fun r : ι → Fin 2 → ℚ => fun i => castPt (r i)) :=
    DenseRange.piMap (f := fun _ : ι => castPt) fun _ => dense_rational_plane
  obtain ⟨r, hr⟩ := hd.mem_nhds (s := {q | P q}) h
  refine ⟨_, ?_, hr⟩
  intro z hz
  obtain ⟨i, rfl⟩ := mem_siteSet.mp hz
  exact ⟨⟨r i 0, rfl⟩, ⟨r i 1, rfl⟩⟩

def siteEquiv (q : ι → Pt) (hq : Function.Injective q) : ι ≃ siteSet q :=
  Equiv.ofBijective (fun i => ⟨q i, mem_siteSet.mpr ⟨i, rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => hq (congrArg Subtype.val h)
    · intro z
      obtain ⟨i, hi⟩ := mem_siteSet.mp z.property
      exact ⟨i, Subtype.ext hi⟩)

@[simp] theorem siteEquiv_apply (hq : Function.Injective q) (i : ι) :
    (siteEquiv q hq i).val = q i := rfl

theorem exists_rational_sameSigns (hp : StrictTests p) (hm : MetricTests a p (η / 2))
    (hη : 0 < η) (hη' : η < 1) :
    ∃ (X : Finset Pt) (e : ι ≃ X), RationalSites X ∧ GeneralPosition X ∧
      PreservesSigns p (fun i => (e i).val) ∧ MetricTests a (fun i => (e i).val) η := by
  have hh := (hm.mono (half_le_self hη.le)).eventually
  obtain ⟨q, hrat, hs, hq⟩ :=
    exists_rational_of_eventually ((eventually_preservesSigns p).and hh)
  exact ⟨siteSet q, siteEquiv q (hq.injective hη'), hrat, (hp.transfer hs).generalPosition, hs, hq⟩

end DelaunayDirect.DelaunayCompletion
