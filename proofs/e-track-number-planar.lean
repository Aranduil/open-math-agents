import OMAStatements.S_e_track_number_planar

-- Problem: Track number of planar graphs: between 8 and 180
-- Upstream: open-math-agents statements/e-track-number-planar.lean (OMA.S_e_track_number_planar.main)
-- Credit: @HenryHe520
-- Sources for the constructions
-- Dujmović, Pór and Wood, Track Layouts of Graphs, Lemma 22.
-- Dujmović et al., arXiv:1904.04791, Theorem 15 and Lemma 17.
-- Pupyrev, arXiv:1910.14153, Lemmas 4 and 6, and arXiv:2611.14817, Sections 2 and 4.
-- Bekos, Da Lozzo, Hliněný and Kaufmann, arXiv:2612.26600v2, Lemma 1 and Theorem 1.

open OMA.S_e_track_number_planar

-- The grid, connected regions and contacts

namespace GridTrack

abbrev Pt (N : ℕ) := Fin (N + 1) × Fin (N + 1)

def Rim {N : ℕ} (v : Pt N) : Prop :=
  v.1.val = 0 ∨ v.2.val = 0 ∨ v.1.val = N ∨ v.2.val = N

def Step {N : ℕ} (v w : Pt N) : Prop :=
  v.1.val ≤ w.1.val ∧ w.1.val ≤ v.1.val + 1 ∧ v.2.val ≤ w.2.val ∧ w.2.val ≤ v.2.val + 1

def Near {N : ℕ} (v w : Pt N) : Prop := Step v w ∨ Step w v

def Linked {V : Type} (E : V → V → Prop) (S : Set V) : Prop :=
  ∀ P : V → Prop, (∀ x y, x ∈ S → y ∈ S → E x y → P x → P y) →
    ∀ x y, x ∈ S → y ∈ S → P x → P y

def Touch {V : Type} (E : V → V → Prop) (A B : Set V) : Prop :=
  ∃ x y, x ∈ A ∧ y ∈ B ∧ E x y

def FullMap {V : Type} {k : ℕ} (E : V → V → Prop) (c : V → Fin k) : Prop :=
  Function.Surjective c ∧ ∀ i, Linked E {x | c x = i}

def Monochrome {N k : ℕ} (c : Pt N → Fin k) : Prop :=
  ∀ u v, Rim u → Rim v → c u = c v

end GridTrack

namespace GridTrack

def Regions {V : Type} {I : Type} (G : SimpleGraph V) (A : I → Set V) : Prop :=
  (∀ i, (A i).Nonempty) ∧ (∀ i, Linked G.Adj (A i)) ∧
    ∀ i j, ∀ x ∈ A i, x ∈ A j → i = j

structure Frame {V : Type} (G : SimpleGraph V) (root : V) : Prop where
  conn : Linked G.Adj Set.univ
  five : ∀ A : Fin 5 → Set V, Regions G A →
    (∀ i j, i ≠ j → Touch G.Adj (A i) (A j)) → False
  bip : ∀ A B : Fin 3 → Set V, Regions G A → Regions G B →
    (∀ i j, ∀ x ∈ A i, x ∉ B j) → (∀ i j, Touch G.Adj (A i) (B j)) → False
  split : ∀ (A : Fin 3 → Set V) (D : Set V), Regions G A →
    (∀ i j, i ≠ j → Touch G.Adj (A i) (A j)) →
    D.Nonempty → Linked G.Adj D → root ∉ D →
    (∀ i, ∀ v ∈ A i, v ∉ D) → (∀ i, Touch G.Adj D (A i)) →
    (∀ z ∈ D, ∀ w, G.Adj z w → w ∉ D → ∃ i, w ∈ A i) →
    ∀ f : V → Fin 3, ∃ w : Fin 3 → V,
      (∀ i j, i ≠ j → G.Adj (w i) (w j)) ∧ (∃ i, w i ∈ D) ∧
      ∀ i, w i ∈ A i ∨ (w i ∈ D ∧ f (w i) = i)

end GridTrack

-- From a straight-line plane drawing to disjoint grid regions

namespace GridTrack

open Set Metric Filter Topology

lemma geomSegment (x y : ℝ × ℝ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma geomSep {ι : Type} [Finite ι] (K : ι → Set (ℝ × ℝ)) (hK : ∀ i, IsCompact (K i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, dist x y < r →
      ∃ z ∈ K i, z ∈ K j := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j,
      dist x y < r → ∃ z ∈ K i, z ∈ K j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : ∃ z ∈ K i, z ∈ K j
    · exact Eventually.of_forall fun _ _ _ _ _ _ => hij
    let D := (fun v : (ℝ × ℝ) × (ℝ × ℝ) => dist v.1 v.2) '' (K i ×ˢ K j)
    have hc : IsClosed D := (((hK i).prod (hK j)).image continuous_dist).isClosed
    have h0 : (0 : ℝ) ∈ Dᶜ := by
      rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩
      have e : x = y := dist_eq_zero.mp he
      exact hij ⟨x, hx, e.symm ▸ hy⟩
    obtain ⟨s, hs, hsD⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds h0)
    filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    intro x hx y hy hd
    have hball : dist x y ∈ ball (0 : ℝ) s := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      exact lt_trans hd hr.2
    exact False.elim (hsD hball ⟨(x, y), ⟨hx, hy⟩, rfl⟩)
  exact ((show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and h).exists

def geomHit {N : ℕ} (t c : ℝ) (v : Pt N) (x : ℝ × ℝ) : Prop :=
  |x.1 * t + c - (v.1.val : ℝ)| < 1 ∧ |x.2 * t + c - (v.2.val : ℝ)| < 1

def geomPix (N : ℕ) (t c : ℝ) (S : Set (ℝ × ℝ)) : Set (Pt N) :=
  {v | ∃ x ∈ S, geomHit t c v x}

lemma geomSide {a : ℝ} {i j : ℕ} (hi : |a - (i : ℝ)| < 1) (hj : |a - (j : ℝ)| < 1) :
    i ≤ j + 1 ∧ j ≤ i + 1 := by
  rw [abs_lt] at hi hj
  have h : (i : ℝ) < (j : ℝ) + 2 ∧ (j : ℝ) < (i : ℝ) + 2 := by constructor <;> linarith
  norm_cast at h
  omega

lemma geomBridge {N : ℕ} {t c : ℝ} {v w : Pt N} {x : ℝ × ℝ}
    (hv : geomHit t c v x) (hw : geomHit t c w x) :
    ∃ z : Pt N, geomHit t c z x ∧ Near v z ∧ Near z w := by
  have h1 := geomSide hv.1 hw.1
  have h2 := geomSide hv.2 hw.2
  refine ⟨(w.1, v.2), ⟨hw.1, hv.2⟩, ?_, ?_⟩
  · simp only [Near, Step]
    omega
  · simp only [Near, Step]
    omega

lemma geomLinked {N : ℕ} {t c : ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hc : ∀ x ∈ S, ∃ v : Pt N, geomHit t c v x) :
    Linked Near (geomPix N t c S) := by
  classical
  intro P hp u v hu hv hpu
  let U := fun Q : Pt N → Prop => ⋃ w, ⋃ (_ : Q w), {x | geomHit t c w x}
  have ho (Q : Pt N → Prop) : IsOpen (U Q) := by
    refine isOpen_iUnion fun w => isOpen_iUnion fun _ => ?_
    have h₁ : Continuous (fun x : ℝ × ℝ => |x.1 * t + c - (w.1.val : ℝ)|) := by fun_prop
    have h₂ : Continuous (fun x : ℝ × ℝ => |x.2 * t + c - (w.2.val : ℝ)|) := by fun_prop
    have hc1 : Continuous (fun _ : ℝ × ℝ => (1 : ℝ)) := continuous_const
    exact (isOpen_lt h₁ hc1).inter (isOpen_lt h₂ hc1)
  have hsub : S ⊆ U P ∪ U (fun w => ¬ P w) := by
    intro x hx
    obtain ⟨w, hw⟩ := hc x hx
    by_cases h : P w
    · exact Or.inl (mem_iUnion₂.mpr ⟨w, h, hw⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨w, h, hw⟩)
  by_contra hpv
  obtain ⟨a, ha, hua⟩ := hu
  obtain ⟨b, hb, hvb⟩ := hv
  obtain ⟨z, hz, h1, h2⟩ := hS _ _ (ho P) (ho (fun w => ¬ P w)) hsub
    ⟨a, ha, mem_iUnion₂.mpr ⟨u, hpu, hua⟩⟩ ⟨b, hb, mem_iUnion₂.mpr ⟨v, hpv, hvb⟩⟩
  obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.mp h1
  obtain ⟨w', hw', hwz'⟩ := mem_iUnion₂.mp h2
  obtain ⟨m, hm, hm1, hm2⟩ := geomBridge hwz hwz'
  have hpm := hp w m ⟨z, hz, hwz⟩ ⟨z, hz, hm⟩ hm1 hw
  exact hw' (hp m w' ⟨z, hz, hm⟩ ⟨z, hz, hwz'⟩ hm2 hpm)

lemma geomInterval {N : ℕ} {R t a : ℝ}
    (ht : 0 < t) (hN : 2 * R * t + 4 < N) (ha : |a| ≤ R) :
    1 < a * t + (R * t + 2) ∧ a * t + (R * t + 2) + 1 < N := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  have h₃ := mul_le_mul_of_nonneg_right h₁ ht.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ ht.le
  constructor <;> linarith

lemma geomFloor {N : ℕ} {a : ℝ} (ha : 1 < a ∧ a + 1 < N) :
    ∃ i : Fin (N + 1), |a - (i.val : ℝ)| < 1 := by
  have hp : 0 ≤ a := by linarith
  have hi : ⌊a⌋₊ < N := (Nat.floor_lt hp).mpr (by linarith)
  refine ⟨⟨⌊a⌋₊, by omega⟩, ?_⟩
  change |a - (⌊a⌋₊ : ℝ)| < 1
  rw [abs_lt]
  constructor <;> linarith [Nat.floor_le hp, Nat.lt_floor_add_one a]

lemma geomInterior {N : ℕ} {a : ℝ} {i : ℕ} (ha : 1 < a ∧ a + 1 < N)
    (hi : |a - (i : ℝ)| < 1) : i ≠ 0 ∧ i ≠ N := by
  rw [abs_lt] at hi
  have h : 0 < (i : ℝ) ∧ (i : ℝ) < N := by constructor <;> linarith
  norm_cast at h
  omega

lemma geomClose {r t c a b : ℝ} {i : ℕ} (ht : 0 < t) (hr : 2 < r * t)
    (ha : |a * t + c - (i : ℝ)| < 1) (hb : |b * t + c - (i : ℝ)| < 1) :
    dist a b < r := by
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at ha hb
  constructor <;> apply (mul_lt_mul_iff_left₀ ht).mp <;> linarith

lemma geomGrid {ι : Type} [Finite ι] (K : ι → Set (ℝ × ℝ)) (hK : ∀ i, IsCompact (K i)) :
    ∃ (N : ℕ) (t c : ℝ), (∀ i, ∀ x ∈ K i, ∃ v : Pt N, geomHit t c v x) ∧
      (∀ i, ∀ v ∈ geomPix N t c (K i), ¬ Rim v) ∧
      (∀ i j, ∀ v ∈ geomPix N t c (K i), v ∈ geomPix N t c (K j) →
        ∃ x ∈ K i, x ∈ K j) := by
  obtain ⟨r, hr, hsep⟩ := geomSep K hK
  let t := 3 / r
  have ht : 0 < t := by unfold t; positivity
  have hrt : 2 < r * t := by
    unfold t
    rw [mul_div_cancel₀ _ hr.ne']
    norm_num
  obtain ⟨R, _, hb⟩ := (isCompact_iUnion hK).isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R * t + 4)
  have hxy (i : ι) (x : ℝ × ℝ) (hx : x ∈ K i) : |x.1| ≤ R ∧ |x.2| ≤ R := by
    have h := hb x (mem_iUnion_of_mem i hx)
    rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
  refine ⟨N, t, R * t + 2, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨a, ha⟩ := geomFloor (geomInterval ht hN (hxy i x hx).1)
    obtain ⟨b, hbb⟩ := geomFloor (geomInterval ht hN (hxy i x hx).2)
    exact ⟨(a, b), ha, hbb⟩
  · rintro i v ⟨x, hx, hv⟩
    obtain ⟨ha, hc⟩ := geomInterior (geomInterval ht hN (hxy i x hx).1) hv.1
    obtain ⟨hd, he⟩ := geomInterior (geomInterval ht hN (hxy i x hx).2) hv.2
    exact fun h => h.elim ha (fun h => h.elim hd (fun h => h.elim hc he))
  · rintro i j v ⟨x, hx, hv⟩ ⟨y, hy, hw⟩
    apply hsep i j x hx y hy
    rw [Prod.dist_eq]
    exact max_lt (geomClose ht hrt hv.1 hw.1) (geomClose ht hrt hv.2 hw.2)

lemma geomRoute {n N : ℕ} (G : SimpleGraph (Fin n))
    (A : Fin n → Set (Pt N)) (L : Fin n → Fin n → Set (Pt N))
    (ha : ∀ i, (A i).Nonempty) (hla : ∀ i, Linked Near (A i))
    (hda : ∀ i j, ∀ x ∈ A i, x ∈ A j → i = j)
    (hra : ∀ i, ∀ x ∈ A i, ¬ Rim x)
    (hll : ∀ i j, Linked Near (L i j))
    (hrl : ∀ i j, ∀ x ∈ L i j, ¬ Rim x)
    (he : ∀ i j, (∃ x ∈ A i, x ∈ L i j) ∧ ∃ x ∈ A j, x ∈ L i j)
    (hinc : ∀ i j k, G.Adj i j → ∀ x ∈ L i j, x ∈ A k → k = i ∨ k = j)
    (hsep : ∀ i j k l, G.Adj i j → G.Adj k l → ∀ x ∈ L i j, x ∈ L k l →
      (∀ a, x ∉ A a) → s(i, j) = s(k, l)) :
    ∃ B : Fin n → Set (Pt N),
      (∀ i, (B i).Nonempty) ∧ (∀ i, Linked Near (B i)) ∧
      (∀ i j, ∀ x ∈ B i, x ∈ B j → i = j) ∧
      (∀ i, ∀ x ∈ B i, ¬ Rim x) ∧
      (∀ i j, G.Adj i j → Touch Near (B i) (B j)) := by
  classical
  let F := fun i => {x | x ∈ A i ∨ ((∀ a, x ∉ A a) ∧ ∃ j, i < j ∧ G.Adj i j ∧ x ∈ L i j)}
  let B := fun i => {x | ∀ P : Pt N → Prop, (∀ y ∈ A i, P y) →
      (∀ y z, P y → z ∈ F i → Near y z → P z) → P x}
  have hAB (i) : A i ⊆ B i := fun x hx _ hp _ => hp x hx
  have hBF (i) : B i ⊆ F i := fun _ hx =>
    hx (fun y => y ∈ F i) (fun _ hy => Or.inl hy) (fun _ _ _ hz _ => hz)
  have hstep (i) (x y) (hx : x ∈ B i) (hy : y ∈ F i) (hxy : Near x y) : y ∈ B i :=
    fun P hp hs => hs x y (hx P hp hs) hy hxy
  have hd (i j) (x) (hi : x ∈ B i) (hj : x ∈ B j) : i = j := by
    rcases hBF i hi with hi | ⟨hxi, k, hik, hik', hki⟩
    · rcases hBF j hj with hj | ⟨hxj, _⟩
      · exact hda i j x hi hj
      · exact False.elim (hxj i hi)
    · rcases hBF j hj with hj | ⟨_, l, hjl, hjl', hlj⟩
      · exact False.elim (hxi j hj)
      · rcases Sym2.eq_iff.mp (hsep i k j l hik' hjl' x hki hlj hxi) with h | h
        · exact h.1
        · exact False.elim ((lt_asymm hik) (h.1.symm ▸ h.2.symm ▸ hjl))
  have htouch (i j) (hij : i < j) (hG : G.Adj i j) : Touch Near (B i) (B j) := by
    by_contra h
    obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := he i j
    have hclose (x y) (_ : x ∈ L i j) (hy : y ∈ L i j) (hxy : Near x y)
        (hx : x ∈ B i) : y ∈ B i := by
      apply hstep i x y hx _ hxy
      by_cases hay : y ∈ A i
      · exact Or.inl hay
      refine Or.inr ⟨?_, j, hij, hG, hy⟩
      intro a ha'
      rcases hinc i j a hG y hy ha' with e | e
      · exact hay (e ▸ ha')
      · exact h ⟨x, y, hx, hAB j (e ▸ ha'), hxy⟩
    have hvb := hll i j (fun y => y ∈ B i) hclose u v hu' hv' (hAB i hu)
    exact hij.ne (hd i j v hvb (hAB j hv))
  refine ⟨B, fun i => (ha i).mono (hAB i), ?_, hd, ?_, ?_⟩
  · intro i P hp x y hx hy hpx
    have hback : ∀ a ∈ A i, P a := by
      intro a ha'
      by_contra hna
      have hn : ¬ P x := by
        refine hx (fun z => z ∈ B i ∧ ¬ P z) ?_ ?_ |>.2
        · intro b hb
          refine ⟨hAB i hb, fun hpb => hna ?_⟩
          exact hla i P (fun u v hu hv => hp u v (hAB i hu) (hAB i hv)) b a hb ha' hpb
        · intro u v hu hv huv
          have hvb := hstep i u v hu.1 hv huv
          exact ⟨hvb, fun hpv => hu.2 (hp v u hvb hu.1 (Or.symm huv) hpv)⟩
      exact hn hpx
    refine hy (fun z => z ∈ B i ∧ P z) (fun u hu => ⟨hAB i hu, hback u hu⟩) ?_ |>.2
    intro u v hu hv huv
    have hvb := hstep i u v hu.1 hv huv
    exact ⟨hvb, hp u v hu.1 hvb huv hu.2⟩
  · intro i x hx
    rcases hBF i hx with h | ⟨_, j, _, _, h⟩
    · exact hra i x h
    · exact hrl i j x h
  · intro i j hG
    rcases lt_or_gt_of_ne hG.ne with h | h
    · exact htouch i j h hG
    · obtain ⟨u, v, hu, hv, huv⟩ := htouch j i h hG.symm
      exact ⟨v, u, hv, hu, Or.symm huv⟩

lemma geomStars {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → ℝ × ℝ} (h : IsPlaneDrawing G p) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i j, ∀ x ∈ closedBall (p i) r, x ∈ closedBall (p j) r → i = j) ∧
      (∀ i j k, G.Adj i j → ∀ x ∈ segment ℝ (p i) (p j),
        x ∈ closedBall (p k) r → k = i ∨ k = j) := by
  let E := fun e : Fin n × Fin n => segment ℝ (p e.1) (p e.2)
  obtain ⟨s, hs, hsep⟩ := geomSep E (fun _ => geomSegment _ _)
  have hone (i j k) (x) (hx : x ∈ segment ℝ (p i) (p j)) (hd : dist x (p k) < s) :
      p k ∈ segment ℝ (p i) (p j) := by
    obtain ⟨y, hy, hy'⟩ := hsep (i,j) (k,k) x hx (p k) (left_mem_segment ℝ _ _) hd
    have he : y = p k := by simpa only [E, segment_same, mem_singleton_iff] using hy'
    exact he ▸ hy
  refine ⟨s / 3, by positivity, ?_, ?_⟩
  · intro i j x hx hy
    rw [mem_closedBall] at hx hy
    have hd : dist (p i) (p j) < s := by
      linarith [dist_triangle_left (p i) (p j) x]
    have he := hone i i j (p i) (left_mem_segment ℝ _ _) hd
    rw [segment_same, mem_singleton_iff] at he
    exact h.1 he.symm
  · intro i j k hag x hx hy
    rw [mem_closedBall] at hy
    by_contra! hne
    exact h.2.1 i j k hag hne.1 hne.2 (hone i j k x hx (by linarith))

lemma geomMiddle {n : ℕ} {G : SimpleGraph (Fin n)} {p : Fin n → ℝ × ℝ}
    (h : IsPlaneDrawing G p) {r : ℝ} (hr : 0 < r)
    (i j k l : Fin n) (ha : G.Adj i j) (hb : G.Adj k l)
    (x : ℝ × ℝ) (h₁ : x ∈ segment ℝ (p i) (p j) \ ⋃ a, ball (p a) r)
    (h₂ : x ∈ segment ℝ (p k) (p l) \ ⋃ a, ball (p a) r) :
    s(i,j) = s(k,l) := by
  by_contra hn
  have hmem := (h.2.2 i j k l ha hb hn ⟨h₁.1, h₂.1⟩).1
  rcases mem_insert_iff.mp hmem with hi | hj
  · exact h₁.2 (mem_iUnion_of_mem i (hi.symm ▸ mem_ball_self hr))
  · have hj' := mem_singleton_iff.mp hj
    exact h₁.2 (mem_iUnion_of_mem j (hj'.symm ▸ mem_ball_self hr))

theorem gridEmbed {n : ℕ} (G : SimpleGraph (Fin n)) (hp : IsPlanar G) :
    ∃ (N : ℕ) (B : Fin n → Set (Pt N)),
      (∀ i, (B i).Nonempty) ∧
      (∀ i, Linked Near (B i)) ∧
      (∀ i j, ∀ x ∈ B i, x ∈ B j → i = j) ∧
      (∀ i, ∀ x ∈ B i, ¬ Rim x) ∧
      (∀ i j, G.Adj i j → Touch Near (B i) (B j)) := by
  obtain ⟨p, h⟩ := hp
  obtain ⟨r, hr, hstar, hinc⟩ := geomStars h
  let S := fun i => closedBall (p i) r
  let E := fun i j => segment ℝ (p i) (p j)
  let M := fun i j => E i j \ ⋃ a, ball (p a) r
  let K := fun a : Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n)) =>
    Sum.elim S (Sum.elim (fun e => E e.1 e.2) (fun e => M e.1 e.2)) a
  have hK : ∀ a, IsCompact (K a) := by
    rintro (i | (e | e))
    · exact isCompact_closedBall _ _
    · exact geomSegment _ _
    · exact (geomSegment _ _).diff (isOpen_iUnion (fun _ => isOpen_ball))
  obtain ⟨N, t, c, hc, hR, hD⟩ := geomGrid K hK
  let A := fun i => geomPix N t c (S i)
  let L := fun i j => geomPix N t c (E i j)
  have hpi (i) : p i ∈ S i := mem_closedBall_self hr.le
  have hhit (i) : ∃ v : Pt N, geomHit t c v (p i) := hc (.inl i) _ (hpi i)
  have hM (i j) (v : Pt N) (hv : v ∈ L i j) (ha : ∀ a, v ∉ A a) :
      v ∈ geomPix N t c (M i j) := by
    obtain ⟨x, hx, hvx⟩ := hv
    refine ⟨x, ⟨hx, ?_⟩, hvx⟩
    intro ho
    obtain ⟨a, ha'⟩ := mem_iUnion.mp ho
    exact ha a ⟨x, (mem_closedBall.mpr (mem_ball.mp ha').le), hvx⟩
  refine ⟨N, geomRoute G A L ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    obtain ⟨v, hv⟩ := hhit i
    exact ⟨v, p i, hpi i, hv⟩
  · intro i
    exact geomLinked (convex_closedBall (p i) r).isPreconnected (hc (.inl i))
  · intro i j v hi hj
    obtain ⟨x, hx, hy⟩ := hD (.inl i) (.inl j) v hi hj
    exact hstar i j x hx hy
  · exact fun i => hR (.inl i)
  · intro i j
    exact geomLinked (convex_segment (p i) (p j)).isPreconnected (hc (.inr (.inl (i,j))))
  · exact fun i j => hR (.inr (.inl (i,j)))
  · intro i j
    obtain ⟨v, hv⟩ := hhit i
    obtain ⟨w, hw⟩ := hhit j
    exact ⟨⟨v, ⟨p i, hpi i, hv⟩, p i, left_mem_segment ℝ _ _, hv⟩,
      w, ⟨p j, hpi j, hw⟩, p j, right_mem_segment ℝ _ _, hw⟩
  · intro i j k hij v he hs
    obtain ⟨x, hx, hy⟩ := hD (.inr (.inl (i,j))) (.inl k) v he hs
    exact hinc i j k hij x hx hy
  · intro i j k l hij hkl v h1 h2 h3
    obtain ⟨x, hx, hy⟩ := hD (.inr (.inr (i,j))) (.inr (.inr (k,l))) v
      (hM i j v h1 h3) (hM k l v h2 h3)
    exact geomMiddle h hr i j k l hij hkl x hx hy

end GridTrack

-- Edges and triangles in a triangulated square grid

namespace GridTrack.Dual

abbrev Edge (N : ℕ) :=
  (Fin N × Fin (N + 1)) ⊕ (Fin (N + 1) × Fin N) ⊕ (Fin N × Fin N)

abbrev Face (N : ℕ) := (Fin N × Fin N) ⊕ (Fin N × Fin N)

variable {N k : ℕ}

def hor (i : Fin N) (j : Fin (N + 1)) : Edge N := .inl (i, j)

def ver (i : Fin (N + 1)) (j : Fin N) : Edge N := .inr (.inl (i, j))

def dia (i j : Fin N) : Edge N := .inr (.inr (i, j))

def src : Edge N → Pt N
  | .inl (i, j) => (i.castSucc, j)
  | .inr (.inl (i, j)) => (i, j.castSucc)
  | .inr (.inr (i, j)) => (i.castSucc, j.castSucc)

def dst : Edge N → Pt N
  | .inl (i, j) => (i.succ, j)
  | .inr (.inl (i, j)) => (i, j.succ)
  | .inr (.inr (i, j)) => (i.succ, j.succ)

def ab : Face N → Edge N
  | .inl (i, j) => hor i j.castSucc
  | .inr (i, j) => ver i.castSucc j

def bc : Face N → Edge N
  | .inl (i, j) => ver i.succ j
  | .inr (i, j) => hor i j.succ

def ac : Face N → Edge N
  | .inl (i, j) => dia i j
  | .inr (i, j) => dia i j

def a (t : Face N) := src (ab t)
def b (t : Face N) := dst (ab t)
def d (t : Face N) := dst (ac t)

lemma bc_src (t : Face N) : src (bc t) = b t := by cases t <;> rfl
lemma bc_dst (t : Face N) : dst (bc t) = d t := by cases t <;> rfl
lemma ac_src (t : Face N) : src (ac t) = a t := by cases t <;> rfl

lemma edge_near (e : Edge N) : Near (src e) (dst e) := by
  left
  rcases e with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩) <;>
    simp [Step, src, dst]

lemma face_near (t : Face N) : Near (a t) (b t) ∧ Near (a t) (d t) ∧ Near (b t) (d t) := by
  refine ⟨edge_near (ab t), ?_, ?_⟩
  · rw [← ac_src]
    exact edge_near (ac t)
  · rw [← bc_src, ← bc_dst]
    exact edge_near (bc t)

lemma step_edge {x y : Pt N} (h : Step x y) (hn : x ≠ y) :
    ∃ e : Edge N, src e = x ∧ dst e = y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨s,t⟩ := y
  simp only [Step] at h
  have hn' : i = s → j ≠ t := fun hi hj => hn (Prod.ext hi hj)
  by_cases hi : i = s
  · have hj := hn' hi
    subst s
    refine ⟨ver i ⟨j.val, by omega⟩, rfl, ?_⟩
    exact Prod.ext rfl (Fin.ext (show j.val + 1 = t.val from by omega))
  · by_cases hj : j = t
    · subst t
      refine ⟨hor ⟨i.val, by omega⟩ j, rfl, ?_⟩
      exact Prod.ext (Fin.ext (show i.val + 1 = s.val from by omega)) rfl
    · refine ⟨dia ⟨i.val, by omega⟩ ⟨j.val, by omega⟩, rfl, ?_⟩
      simp only [dst, dia, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ]
      omega

variable {R : Type} [AddCommMonoid R]

def faceSum (u : Edge N → R) (t : Face N) := u (ab t) + u (bc t) + u (ac t)

lemma sum_faces (u : Edge N → R)
    (hz : ∀ e, Rim (src e) → Rim (dst e) → u e = 0) :
    (∑ t, faceSum u t) = (∑ e, u e) + (∑ e, u e) := by
  have h₀ (i : Fin N) : u (hor i 0) = 0 :=
    hz _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have h₁ (i : Fin N) : u (hor i (Fin.last N)) = 0 :=
    hz _ (Or.inr (Or.inr (Or.inr rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  have v₀ (j : Fin N) : u (ver 0 j) = 0 := hz _ (Or.inl rfl) (Or.inl rfl)
  have v₁ (j : Fin N) : u (ver (Fin.last N) j) = 0 :=
    hz _ (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
  have hv₀ : (∑ i : Fin N, ∑ j : Fin N, u (ver i.castSucc j)) =
      ∑ i : Fin (N + 1), ∑ j : Fin N, u (ver i j) := by
    rw [Fin.sum_univ_castSucc (fun i => ∑ j, u (ver i j))]
    simp [v₁]
  have hv₁ : (∑ i : Fin N, ∑ j : Fin N, u (ver i.succ j)) =
      ∑ i : Fin (N + 1), ∑ j : Fin N, u (ver i j) := by
    rw [Fin.sum_univ_succ (fun i => ∑ j, u (ver i j))]
    simp [v₀]
  have hh₀ (i : Fin N) : (∑ j : Fin N, u (hor i j.castSucc)) = ∑ j, u (hor i j) := by
    rw [Fin.sum_univ_castSucc (fun j => u (hor i j)), h₁, add_zero]
  have hh₁ (i : Fin N) : (∑ j : Fin N, u (hor i j.succ)) = ∑ j, u (hor i j) := by
    rw [Fin.sum_univ_succ (fun j => u (hor i j)), h₀, zero_add]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, faceSum, ab, bc, ac,
    Finset.sum_add_distrib, hh₀, hh₁, hv₀, hv₁]
  unfold hor ver dia
  ac_rfl

abbrev Bit := ZMod 2

lemma twice (x : Bit) : x + x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 from rfl, zero_mul]

lemma eq_of_cancel {x y : Bit} (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans (twice y).symm)

def accum (u : Fin N → Bit) (i : Fin (N + 1)) : Bit :=
  Fin.induction (motive := fun _ => Bit) 0 (fun j z => z + u j) i

lemma accum_zero (u : Fin N → Bit) : accum u 0 = 0 := by
  unfold accum
  exact Fin.induction_zero _ _

lemma accum_succ (u : Fin N → Bit) (i : Fin N) :
    accum u i.succ = accum u i.castSucc + u i := by
  unfold accum
  exact Fin.induction_succ _ _ _

lemma accum_add (u v : Fin N → Bit) (i : Fin (N + 1)) :
    accum (fun j => u j + v j) i = accum u i + accum v i := by
  induction i using Fin.induction with
  | zero => rw [accum_zero, accum_zero, accum_zero, zero_add]
  | succ i ih => rw [accum_succ, accum_succ, accum_succ, ih]; ac_rfl

def pot (u : Edge N → Bit) (x : Pt N) :=
  accum (fun i => u (hor i 0)) x.1 + accum (fun j => u (ver x.1 j)) x.2

lemma pot_add (u v : Edge N → Bit) (x : Pt N) :
    pot (fun e => u e + v e) x = pot u x + pot v x := by
  unfold pot
  rw [accum_add (fun i => u (hor i 0)) (fun i => v (hor i 0)),
      accum_add (fun j => u (ver x.1 j)) (fun j => v (ver x.1 j))]
  ac_rfl

lemma pot_v (u : Edge N → Bit) (i : Fin (N + 1)) (j : Fin N) :
    pot u (i, j.succ) = pot u (i, j.castSucc) + u (ver i j) := by
  simp [pot, accum_succ, add_assoc]

lemma pot_h (u : Edge N → Bit) (closed : ∀ t, faceSum u t = 0)
    (i : Fin N) (j : Fin (N + 1)) :
    pot u (i.succ, j) = pot u (i.castSucc, j) + u (hor i j) := by
  induction j using Fin.induction with
  | zero => simp [pot, accum_zero, accum_succ]
  | succ j ih =>
    have sq : u (hor i j.castSucc) + u (ver i.succ j) =
        u (ver i.castSucc j) + u (hor i j.succ) :=
      add_right_cancel (b := u (dia i j))
        ((closed (.inl (i,j))).trans (closed (.inr (i,j))).symm)
    rw [pot_v, pot_v, ih, add_assoc, sq, add_assoc]

lemma pot_edge (u : Edge N → Bit) (closed : ∀ t, faceSum u t = 0) (e : Edge N) :
    pot u (dst e) = pot u (src e) + u e := by
  rcases e with ⟨i,j⟩ | (⟨i,j⟩ | ⟨i,j⟩)
  · exact pot_h u closed i j
  · exact pot_v u i j
  · change pot u (i.succ, j.succ) = pot u (i.castSucc, j.castSucc) + u (dia i j)
    have eq : u (hor i j.castSucc) + u (ver i.succ j) = u (dia i j) :=
      eq_of_cancel (closed (.inl (i,j)))
    rw [pot_v, pot_h u closed, add_assoc, eq]

end GridTrack.Dual

-- Parity of cuts and connected colour classes

namespace GridTrack.Dual

variable {N k : ℕ}

lemma color_pot {c : Pt N → Fin k} (h : FullMap Near c) (u : Edge N → Bit)
    (zero : ∀ e, c (src e) = c (dst e) → u e = 0)
    (closed : ∀ t, faceSum u t = 0) (x y : Pt N) (hc : c x = c y) :
    pot u x = pot u y := by
  have aux (v w : Pt N) (hs : Step v w) (hv : c v = c w) : pot u v = pot u w := by
    by_cases he : v = w
    · rw [he]
    obtain ⟨e, rfl, rfl⟩ := step_edge hs he
    rw [pot_edge _ closed, zero _ hv, add_zero]
  refine h.2 (c x) (fun v => pot u x = pot u v) ?_ x y rfl hc.symm rfl
  intro v w hv hw hs hp
  change c v = c x at hv
  change c w = c x at hw
  apply hp.trans
  rcases hs with hs|hs
  · exact aux _ _ hs (hv.trans hw.symm)
  · exact (aux _ _ hs (hw.trans hv.symm)).symm

abbrev CE (c : Pt N → Fin k) := {e : Edge N // c (src e) ≠ c (dst e)}

abbrev CF (c : Pt N → Fin k) :=
  {t : Face N // c (a t) ≠ c (b t) ∨ c (b t) ≠ c (d t)}

def liftE (c : Pt N → Fin k) (u : CE c → Bit) (e : Edge N) : Bit :=
  if h : c (src e) ≠ c (dst e) then u ⟨e, h⟩ else 0

lemma lift_zero {c : Pt N → Fin k} (u : CE c → Bit) (e : Edge N)
    (he : c (src e) = c (dst e)) : liftE c u e = 0 := by simp [liftE, he]

lemma face_zero {c : Pt N → Fin k} (u : CE c → Bit) (t : Face N)
    (ha : c (a t) = c (b t)) (hb : c (b t) = c (d t)) : faceSum (liftE c u) t = 0 := by
  unfold faceSum
  rw [lift_zero u _ ha, lift_zero u _ (by rw [bc_src, bc_dst, hb]),
    lift_zero u _ (by rw [ac_src]; exact ha.trans hb), add_zero, add_zero]

lemma parity {c : Pt N → Fin k} (hm : Monochrome c)
    (u : Edge N → Bit) (zero : ∀ e, c (src e) = c (dst e) → u e = 0) :
    ∑ t, faceSum u t = 0 :=
  (sum_faces u (fun e hs hd => zero e (hm _ _ hs hd))).trans (twice _)

def code (c : Pt N → Fin k) (r : Fin k → Pt N) (t₀ : CF c)
    (x : (CE c → Bit) × Bit × Bit) : (CF c → Bit) × (Fin k → Bit) :=
  (fun t => faceSum (liftE c x.1) t.val + if t.val = t₀.val then x.2.1 else 0,
   fun i => pot (liftE c x.1) (r i) + x.2.2)

lemma code_fst {c : Pt N → Fin k} (hm : Monochrome c) (t₀ : CF c) (u v : CE c → Bit)
    (p q : Bit) (he : ∀ t : CF c,
      faceSum (liftE c u) t.val + (if t.val = t₀.val then p else 0) =
      faceSum (liftE c v) t.val + (if t.val = t₀.val then q else 0)) :
    p = q ∧ ∀ t, faceSum (fun e => liftE c u e + liftE c v e) t = 0 := by
  have allF (t : Face N) :
      faceSum (liftE c u) t + (if t = t₀.val then p else 0) =
      faceSum (liftE c v) t + (if t = t₀.val then q else 0) := by
    by_cases ht : c (a t) ≠ c (b t) ∨ c (b t) ≠ c (d t)
    · exact he ⟨t, ht⟩
    have hne : t ≠ t₀.val := fun e => ht (e.symm ▸ t₀.property)
    push Not at ht
    rw [face_zero u t ht.1 ht.2, face_zero v t ht.1 ht.2, if_neg hne, if_neg hne]
  have eq : p = q := by
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => allF t)
    simpa [Finset.sum_add_distrib, parity hm _ (lift_zero u), parity hm _ (lift_zero v)] using hs
  refine ⟨eq, ?_⟩
  subst q
  intro t
  have ht := add_right_cancel (allF t)
  calc
    _ = faceSum (liftE c u) t + faceSum (liftE c v) t := by simp only [faceSum]; ac_rfl
    _ = 0 := by rw [ht, twice]

lemma code_inj {c : Pt N → Fin k} (h : FullMap Near c) (hm : Monochrome c)
    (r : Fin k → Pt N) (hr : ∀ i, c (r i) = i) (t₀ : CF c) :
    Function.Injective (code c r t₀) := by
  rintro ⟨u,p,s⟩ ⟨v,q,z⟩ he
  obtain ⟨rfl, hc⟩ := code_fst hm t₀ u v p q (congrFun (congrArg Prod.fst he))
  have he' (i : Fin k) : pot (liftE c u) (r i) + s = pot (liftE c v) (r i) + z :=
    congrFun (congrArg Prod.snd he) i
  let w := fun e => liftE c u e + liftE c v e
  have hw (e : Edge N) (heq : c (src e) = c (dst e)) : w e = 0 := by
    dsimp only [w]
    rw [lift_zero u e heq, lift_zero v e heq, add_zero]
  have hp (x : Pt N) : pot w x = s + z := by
    rw [color_pot h w hw hc x (r (c x)) (hr _).symm]
    unfold w
    rw [pot_add]
    apply eq_of_cancel
    calc
      _ = (pot (liftE c u) (r (c x)) + s) + (pot (liftE c v) (r (c x)) + z) := by ac_rfl
      _ = 0 := by rw [he', twice]
  have huv : u = v := by
    funext e
    have heq := pot_edge w hc e.val
    rw [hp, hp] at heq
    have hz : w e.val = 0 := add_left_cancel (heq.symm.trans (add_zero _).symm)
    apply eq_of_cancel
    simpa [w, liftE, e.property] using hz
  subst v
  have hsz : s = z := add_left_cancel (he' (c (0,0)))
  rw [hsz]

lemma edge_bound {c : Pt N → Fin k} (h : FullMap Near c) (hm : Monochrome c)
    (t₀ : CF c) : Fintype.card (CE c) + 2 ≤ Fintype.card (CF c) + k := by
  choose r hr using h.1
  have hb := Fintype.card_le_of_injective _ (code_inj h hm r hr t₀)
  simp only [Fintype.card_prod, Fintype.card_fun, Bit, ZMod.card, Fintype.card_fin] at hb
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  rw [pow_add, pow_add, pow_two]
  exact hb

def tri (x y z : Fin k) : ℕ :=
  if x ≠ y ∧ y ≠ z ∧ x ≠ z then 1 else 0

def total (c : Pt N → Fin k) := ∑ t : Face N, tri (c (a t)) (c (b t)) (c (d t))

lemma count_point (x y z : Fin k) :
    (if x ≠ y then 1 else 0) + (if y ≠ z then 1 else 0) + (if x ≠ z then 1 else 0) =
    (if x ≠ y ∨ y ≠ z then 1 else 0) + (if x ≠ y ∨ y ≠ z then 1 else 0) + tri x y z := by
  unfold tri
  split_ifs <;> first | rfl | grind

lemma count_all {c : Pt N → Fin k} (hm : Monochrome c) :
    Fintype.card (CF c) + Fintype.card (CF c) + total c =
    Fintype.card (CE c) + Fintype.card (CE c) := by
  let w (e : Edge N) : ℕ := if c (src e) ≠ c (dst e) then 1 else 0
  have hz (e : Edge N) (hs : Rim (src e)) (hd : Rim (dst e)) : w e = 0 :=
    if_neg (not_not.mpr (hm _ _ hs hd))
  have hp (t : Face N) : faceSum w t =
      (if c (a t) ≠ c (b t) ∨ c (b t) ≠ c (d t) then 1 else 0) +
      (if c (a t) ≠ c (b t) ∨ c (b t) ≠ c (d t) then 1 else 0) +
      tri (c (a t)) (c (b t)) (c (d t)) := by
    simp only [faceSum, w, bc_src, bc_dst, ac_src]
    exact count_point _ _ _
  have hs := sum_faces w hz
  simp only [hp, Finset.sum_add_distrib] at hs
  simpa only [CE, CF, Fintype.card_subtype, Finset.card_filter, total, w] using hs

lemma total_bound {c : Pt N → Fin k} (h : FullMap Near c) (hm : Monochrome c)
    (hk : 2 ≤ k) : total c + 4 ≤ 2 * k := by
  by_cases ht : Nonempty (CF c)
  · obtain ⟨t⟩ := ht
    have h₁ := edge_bound h hm t
    have h₂ := count_all hm
    omega
  have hz : total c = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    unfold tri
    exact if_neg (fun h' => ht ⟨⟨t, Or.inl h'.1⟩⟩)
  omega

end GridTrack.Dual

-- Contacts and tricoloured faces

namespace GridTrack.Dual

variable {N k : ℕ}

def pick (i j x y : Fin k) : Bit :=
  if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then 1 else 0

def hit (i j x y z : Fin k) : ℕ :=
  if x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ (x = i ∨ y = i ∨ z = i) ∧ (x = j ∨ y = j ∨ z = j)
  then 1 else 0

def hits (c : Pt N → Fin k) (i j : Fin k) :=
  ∑ t : Face N, hit i j (c (a t)) (c (b t)) (c (d t))

lemma pick_symm (i j x y : Fin k) : pick i j x y = pick i j y x := by
  unfold pick
  split_ifs <;> first | rfl | grind

lemma pick_zero {i j : Fin k} (h : i ≠ j) (x : Fin k) : pick i j x x = 0 := by
  unfold pick
  split <;> first | rfl | grind

lemma pick_hit {i j : Fin k} (h : i ≠ j) (x y z : Fin k) :
    pick i j x y + pick i j y z + pick i j x z = (hit i j x y z : Bit) := by
  unfold hit pick
  split_ifs <;> first | rfl | grind

def wall (c : Pt N → Fin k) (i j : Fin k) (e : Edge N) := pick i j (c (src e)) (c (dst e))

lemma wall_zero {i j : Fin k} (h : i ≠ j) (c : Pt N → Fin k) (e : Edge N)
    (hc : c (src e) = c (dst e)) : wall c i j e = 0 := by
  rw [wall, hc, pick_zero h]

lemma wall_face {i j : Fin k} (h : i ≠ j) (c : Pt N → Fin k) (t : Face N) :
    faceSum (wall c i j) t = (hit i j (c (a t)) (c (b t)) (c (d t)) : Bit) := by
  simp only [faceSum, wall, bc_src, bc_dst, ac_src]
  exact pick_hit h _ _ _

lemma hit_parity {i j : Fin k} (h : i ≠ j) {c : Pt N → Fin k} (hm : Monochrome c) :
    (hits c i j : Bit) = 0 := by
  unfold hits
  rw [Nat.cast_sum]
  simpa only [wall_face h] using parity hm (wall c i j) (wall_zero h c)

lemma wall_eq {c : Pt N → Fin k} {i j : Fin k} (h : i ≠ j)
    (hc : ∀ t, faceSum (wall c i j) t = 0) {x y : Pt N} (hs : Near x y) :
    pot (wall c i j) y = pot (wall c i j) x + pick i j (c x) (c y) := by
  have dir (v w : Pt N) (hw : Step v w) :
      pot (wall c i j) w = pot (wall c i j) v + pick i j (c v) (c w) := by
    by_cases he : v = w
    · rw [he, pick_zero h, add_zero]
    obtain ⟨e, rfl, rfl⟩ := step_edge hw he
    exact pot_edge _ hc e
  rcases hs with hs|hs
  · exact dir _ _ hs
  · rw [dir y x hs, pick_symm i j (c x) (c y), add_assoc, twice, add_zero]

lemma hit_lower {c : Pt N → Fin k} (h : FullMap Near c) (hm : Monochrome c)
    {i j : Fin k} (hij : i ≠ j)
    (cycle : ∀ p : Fin k → Bit, (∀ r s, Touch Near {v | c v = r} {v | c v = s} →
      p s = p r + pick i j r s) → False) : 2 ≤ hits c i j := by
  by_contra hlt
  have hz : hits c i j = 0 := by
    have he := hit_parity hij hm
    by_contra hn
    rw [show hits c i j = 1 by omega, Nat.cast_one] at he
    exact one_ne_zero he
  have hc (t : Face N) : faceSum (wall c i j) t = 0 := by
    unfold hits at hz
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz t
      (Finset.mem_univ _)
    rw [wall_face hij, ht, Nat.cast_zero]
  choose rep hr using h.1
  apply cycle (fun s => pot (wall c i j) (rep s))
  rintro r s ⟨x,y,hx,hy,hxy⟩
  change c x = r at hx
  change c y = s at hy
  rw [color_pot h _ (wall_zero hij c) hc (rep s) y ((hr s).trans hy.symm),
    color_pot h _ (wall_zero hij c) hc (rep r) x ((hr r).trans hx.symm),
    wall_eq hij hc hxy, hx, hy]

lemma hit_complete {c : Pt N → Fin k} (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i ≠ j → Touch Near {v | c v = i} {v | c v = j})
    (i j l : Fin k) (hn : i ≠ j ∧ i ≠ l ∧ j ≠ l) : 2 ≤ hits c i j := by
  obtain ⟨hij,hil,hjl⟩ := hn
  apply hit_lower h hm hij
  intro p hp
  have h₁ := hp i j (ha i j hij)
  have h₂ := hp i l (ha i l hil)
  have h₃ := hp j l (ha j l hjl)
  simp [pick, hij, hil.symm, hjl.symm, hij.symm] at h₁ h₂ h₃
  have eq : p i + 1 = p i + 0 := by rw [← h₁, ← h₃, ← h₂, add_zero]
  exact one_ne_zero (add_left_cancel eq)

lemma hit_bip {c : Pt N → Fin 6} (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i.val < 3 → 3 ≤ j.val → Touch Near {v | c v = i} {v | c v = j})
    (i j l m : Fin 6)
    (hn : i.val < 3 ∧ 3 ≤ j.val ∧ l.val < 3 ∧ 3 ≤ m.val ∧ i ≠ l ∧ j ≠ m) :
    2 ≤ hits c i j := by
  obtain ⟨hi,hj,hl,hm',hil,hjm⟩ := hn
  have hij : i ≠ j := by omega
  have hjl : j ≠ l := by omega
  apply hit_lower h hm hij
  intro p hp
  have h₁ := hp i j (ha i j hi hj)
  have h₂ := hp i m (ha i m hi hm')
  have h₃ := hp l m (ha l m hl hm')
  have h₄ := hp l j (ha l j hl hj)
  simp [pick, hij, hil.symm, hjl.symm, hjm.symm] at h₁ h₂ h₃ h₄
  have eq : p i + 1 = p i + 0 := by rw [← h₁, h₄, ← h₃, h₂, add_zero]
  exact one_ne_zero (add_left_cancel eq)

end GridTrack.Dual

namespace GridTrack.Dual

set_option maxHeartbeats 1000000 in
lemma local_five : ∀ x y z : Fin 5,
    hit 0 1 x y z + hit 0 2 x y z + hit 0 3 x y z + hit 0 4 x y z +
    hit 1 2 x y z + hit 1 3 x y z + hit 1 4 x y z + hit 2 3 x y z +
    hit 2 4 x y z + hit 3 4 x y z ≤ 3 * tri x y z := by decide +kernel

set_option maxHeartbeats 1000000 in
lemma local_bip : ∀ x y z : Fin 6,
    hit 0 3 x y z + hit 0 4 x y z + hit 0 5 x y z +
    hit 1 3 x y z + hit 1 4 x y z + hit 1 5 x y z +
    hit 2 3 x y z + hit 2 4 x y z + hit 2 5 x y z ≤ 2 * tri x y z := by decide +kernel

def keep (x y z : Fin 4) : ℕ :=
  if x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3 then tri x y z else 0

lemma local_keep : ∀ x y z : Fin 4,
    hit 0 1 x y z + hit 0 2 x y z + hit 1 2 x y z ≤ tri x y z + 2 * keep x y z := by
  decide +kernel

lemma local_drop : ∀ x y z : Fin 4,
    hit 0 3 x y z + hit 1 3 x y z + hit 2 3 x y z + 2 * keep x y z ≤ 2 * tri x y z := by
  decide +kernel

lemma local_three : ∀ x y z : Fin 3, hit 0 1 x y z = tri x y z := by decide +kernel

lemma local_new (x y z : Fin 4) (p q r : Fin 3) (hx : x ≠ 3 → p.val = x.val)
    (hy : y ≠ 3 → q.val = y.val) (hz : z ≠ 3 → r.val = z.val)
    (hn : p ≠ q → q ≠ r → p ≠ r → ¬ (x = 3 ∨ y = 3 ∨ z = 3)) :
    tri p q r = keep x y z := by
  by_cases h : x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3
  · have x' := hx h.1
    have y' := hy h.2.1
    have z' := hz h.2.2
    rw [keep, if_pos h]
    unfold tri
    split_ifs <;> first | rfl | omega
  · rw [keep, if_neg h]
    unfold tri
    split <;> first | rfl | grind

end GridTrack.Dual

namespace GridTrack.Dual

variable {N : ℕ}

lemma five_count (c : Pt N → Fin 5) :
    hits c 0 1 + hits c 0 2 + hits c 0 3 + hits c 0 4 +
    hits c 1 2 + hits c 1 3 + hits c 1 4 + hits c 2 3 +
    hits c 2 4 + hits c 3 4 ≤ 3 * total c := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    local_five (c (a t)) (c (b t)) (c (d t)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact hs

lemma bip_count (c : Pt N → Fin 6) :
    hits c 0 3 + hits c 0 4 + hits c 0 5 +
    hits c 1 3 + hits c 1 4 + hits c 1 5 +
    hits c 2 3 + hits c 2 4 + hits c 2 5 ≤ 2 * total c := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    local_bip (c (a t)) (c (b t)) (c (d t)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact hs

lemma keep_count (c : Pt N → Fin 4) (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i ≠ j → Touch Near {v | c v = i} {v | c v = j}) :
    (∑ t, keep (c (a t)) (c (b t)) (c (d t))) = 1 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    local_keep (c (a t)) (c (b t)) (c (d t)))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    local_drop (c (a t)) (c (b t)) (c (d t)))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs ht
  have h₀ := total_bound h hm (by decide)
  have h₁ := hit_complete h hm ha 0 1 2 (by decide)
  have h₂ := hit_complete h hm ha 0 2 1 (by decide)
  have h₃ := hit_complete h hm ha 1 2 0 (by decide)
  have h₄ := hit_complete h hm ha 0 3 1 (by decide)
  have h₅ := hit_complete h hm ha 1 3 0 (by decide)
  have h₆ := hit_complete h hm ha 2 3 0 (by decide)
  unfold total at h₀
  unfold hits at h₁ h₂ h₃ h₄ h₅ h₆
  omega

lemma three_cases : ∀ x y z : Fin 3, x ≠ y → y ≠ z → x ≠ z →
    (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ z = 1 ∧ y = 2) ∨
    (y = 0 ∧ x = 1 ∧ z = 2) ∨ (y = 0 ∧ z = 1 ∧ x = 2) ∨
    (z = 0 ∧ x = 1 ∧ y = 2) ∨ (z = 0 ∧ y = 1 ∧ x = 2) := by decide

lemma orient (c : Pt N → Fin 4) (f : Pt N → Fin 3) (t : Face N)
    (h₁ : f (a t) ≠ f (b t)) (h₂ : f (b t) ≠ f (d t)) (h₃ : f (a t) ≠ f (d t))
    (h₄ : c (a t) = 3 ∨ c (b t) = 3 ∨ c (d t) = 3) :
    ∃ x y z, Near x y ∧ Near x z ∧ Near y z ∧
      f x = 0 ∧ f y = 1 ∧ f z = 2 ∧ (c x = 3 ∨ c y = 3 ∨ c z = 3) := by
  obtain ⟨ab',ad',bd'⟩ := face_near t
  have sym {x y : Pt N} (h : Near x y) : Near y x := Or.symm h
  rcases three_cases _ _ _ h₁ h₂ h₃ with
    ⟨hu,hv,hw⟩|⟨hu,hv,hw⟩|⟨hu,hv,hw⟩|⟨hu,hv,hw⟩|⟨hu,hv,hw⟩|⟨hu,hv,hw⟩
  · exact ⟨_,_,_,ab',ad',bd',hu,hv,hw,h₄⟩
  · exact ⟨_,_,_,ad',ab',sym bd',hu,hv,hw,by tauto⟩
  · exact ⟨_,_,_,sym ab',bd',ad',hu,hv,hw,by tauto⟩
  · exact ⟨_,_,_,bd',sym ab',sym ad',hu,hv,hw,by tauto⟩
  · exact ⟨_,_,_,sym ad',sym bd',ab',hu,hv,hw,by tauto⟩
  · exact ⟨_,_,_,sym bd',sym ad',sym ab',hu,hv,hw,by tauto⟩

end GridTrack.Dual

namespace GridTrack

open GridTrack.Dual

theorem gridFive {N : ℕ} (c : Pt N → Fin 5) (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i ≠ j → Touch Near {v | c v = i} {v | c v = j}) : False := by
  have hub := total_bound h hm (by decide)
  have hsum := five_count c
  have h01 := hit_complete h hm ha 0 1 2 (by decide)
  have h02 := hit_complete h hm ha 0 2 1 (by decide)
  have h03 := hit_complete h hm ha 0 3 1 (by decide)
  have h04 := hit_complete h hm ha 0 4 1 (by decide)
  have h12 := hit_complete h hm ha 1 2 0 (by decide)
  have h13 := hit_complete h hm ha 1 3 0 (by decide)
  have h14 := hit_complete h hm ha 1 4 0 (by decide)
  have h23 := hit_complete h hm ha 2 3 0 (by decide)
  have h24 := hit_complete h hm ha 2 4 0 (by decide)
  have h34 := hit_complete h hm ha 3 4 0 (by decide)
  omega

theorem gridBip {N : ℕ} (c : Pt N → Fin 6) (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i.val < 3 → 3 ≤ j.val → Touch Near {v | c v = i} {v | c v = j}) : False := by
  have hub := total_bound h hm (by decide)
  have hsum := bip_count c
  have h03 := hit_bip h hm ha 0 3 1 4 (by decide)
  have h04 := hit_bip h hm ha 0 4 1 3 (by decide)
  have h05 := hit_bip h hm ha 0 5 1 3 (by decide)
  have h13 := hit_bip h hm ha 1 3 0 4 (by decide)
  have h14 := hit_bip h hm ha 1 4 0 3 (by decide)
  have h15 := hit_bip h hm ha 1 5 0 3 (by decide)
  have h23 := hit_bip h hm ha 2 3 0 4 (by decide)
  have h24 := hit_bip h hm ha 2 4 0 3 (by decide)
  have h25 := hit_bip h hm ha 2 5 0 3 (by decide)
  omega

theorem gridSplit {N : ℕ} (c : Pt N → Fin 4) (h : FullMap Near c) (hm : Monochrome c)
    (ha : ∀ i j, i ≠ j → Touch Near {v | c v = i} {v | c v = j})
    (hout : ∀ v, Rim v → c v ≠ 3)
    (f : Pt N → Fin 3) (hf : ∀ v, c v ≠ 3 → (f v).val = (c v).val) :
    ∃ x y z, Near x y ∧ Near x z ∧ Near y z ∧
      f x = 0 ∧ f y = 1 ∧ f z = 2 ∧ (c x = 3 ∨ c y = 3 ∨ c z = 3) := by
  by_contra hn
  have hmf : Monochrome f := by
    intro x y hx hy
    apply Fin.ext
    rw [hf x (hout x hx), hf y (hout y hy), hm x y hx hy]
  have he : hits f 0 1 = 1 := by
    rw [← keep_count c h hm ha]
    apply Finset.sum_congr rfl
    intro t _
    rw [local_three]
    exact local_new _ _ _ _ _ _ (hf _) (hf _) (hf _)
      (fun h₁ h₂ h₃ h₄ => hn (orient c f t h₁ h₂ h₃ h₄))
  have hz := hit_parity (show (0 : Fin 3) ≠ 1 by decide) hmf
  rw [he, Nat.cast_one] at hz
  exact one_ne_zero hz

end GridTrack

-- Extending a family of connected regions to a partition

namespace GridTrack.Dual

variable {V : Type} {E : V → V → Prop} {k : ℕ}

def Seeds (E : V → V → Prop) (A : Fin k → Set V) : Prop :=
  (∀ i, (A i).Nonempty) ∧ (∀ i, Linked E (A i)) ∧
    ∀ i j, ∀ x ∈ A i, x ∈ A j → i = j

lemma linked_insert {S : Set V} {u v : V}
    (sym : ∀ x y, E x y → E y x) (h : Linked E S) (hu : u ∈ S) (he : E u v) :
    Linked E (insert v S) := by
  intro P step x y hx hy px
  have old : ∀ r s, r ∈ S → s ∈ S → P r → P s :=
    h P (fun r s hr hs => step r s (Or.inr hr) (Or.inr hs))
  have pu : P u := by
    rcases Set.mem_insert_iff.mp hx with rfl|hxs
    · exact step _ _ (Or.inl rfl) (Or.inr hu) (sym _ _ he) px
    · exact old _ _ hxs hu px
  rcases Set.mem_insert_iff.mp hy with rfl|hys
  · exact step _ _ (Or.inr hu) (Or.inl rfl) he pu
  · exact old _ _ hu hys pu

lemma append_seed {A : Fin k → Set V} {D : Set V} (ha : Seeds E A) (hd : D.Nonempty)
    (hl : Linked E D) (sep : ∀ i, ∀ x ∈ A i, x ∉ D) :
    Seeds E (Fin.snoc (α := fun _ => Set V) A D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hd
    | cast j => rw [Fin.snoc_castSucc]; exact ha.1 j
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hl
    | cast j => rw [Fin.snoc_castSucc]; exact ha.2.1 j
  · intro i j x hx hy
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast q =>
        rw [Fin.snoc_last] at hx
        rw [Fin.snoc_castSucc] at hy
        exact (sep q x hy hx).elim
    | cast p =>
      rw [Fin.snoc_castSucc] at hx
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hy
        exact (sep p x hx hy).elim
      | cast q =>
        rw [Fin.snoc_castSucc] at hy
        rw [ha.2.2 p q x hx hy]

lemma combine_seeds {l : ℕ} {A : Fin k → Set V} {B : Fin l → Set V}
    (ha : Seeds E A) (hb : Seeds E B) (sep : ∀ i j, ∀ x ∈ A i, x ∉ B j) :
    Seeds E (Fin.append A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left p => rw [Fin.append_left]; exact ha.1 p
    | right q => rw [Fin.append_right]; exact hb.1 q
  · intro i
    cases i using Fin.addCases with
    | left p => rw [Fin.append_left]; exact ha.2.1 p
    | right q => rw [Fin.append_right]; exact hb.2.1 q
  · intro i j x hx hy
    cases i using Fin.addCases with
    | left p =>
      rw [Fin.append_left] at hx
      cases j using Fin.addCases with
      | left q =>
        rw [Fin.append_left] at hy
        rw [ha.2.2 p q x hx hy]
      | right q =>
        rw [Fin.append_right] at hy
        exact (sep p q x hx hy).elim
    | right p =>
      rw [Fin.append_right] at hx
      cases j using Fin.addCases with
      | left q =>
        rw [Fin.append_left] at hy
        exact (sep q p x hy hx).elim
      | right q =>
        rw [Fin.append_right] at hy
        rw [hb.2.2 p q x hx hy]

lemma enlarge {A : Fin k → Set V} (sym : ∀ x y, E x y → E y x)
    (conn : Linked E Set.univ) (ha : Seeds E A) (i₀ : Fin k)
    (hn : ¬∀ v, ∃ i, v ∈ A i) :
    ∃ B : Fin k → Set V, Seeds E B ∧ (∀ i, A i ⊆ B i) ∧
      ∃ v, (∃ i, v ∈ B i) ∧ ¬∃ i, v ∈ A i := by
  classical
  have frontier : ∃ u v, E u v ∧ (∃ i, u ∈ A i) ∧ ¬∃ i, v ∈ A i := by
    by_contra hno
    apply hn
    obtain ⟨u, hu⟩ := ha.1 i₀
    intro v
    refine conn (fun x => ∃ i, x ∈ A i) ?_ u v (Set.mem_univ _) (Set.mem_univ _) ⟨i₀, hu⟩
    intro x y _ _ hxy hx
    exact by_contra (fun hy => hno ⟨x, y, hxy, hx, hy⟩)
  obtain ⟨u,v,he,⟨i,hu⟩,hv⟩ := frontier
  let B := fun j => if j = i then insert v (A i) else A j
  have memB (j : Fin k) (x : V) : x ∈ B j ↔ x ∈ A j ∨ (j = i ∧ x = v) := by
    by_cases hj : j = i
    · simp [B, hj, or_comm]
    · simp [B, hj]
  have inc (j : Fin k) : A j ⊆ B j := fun x hx => (memB j x).mpr (Or.inl hx)
  refine ⟨B, ⟨?_, ?_, ?_⟩, inc, v, ⟨i, (memB i v).mpr (Or.inr ⟨rfl, rfl⟩)⟩, hv⟩
  · exact fun j => (ha.1 j).mono (inc j)
  · intro j
    by_cases hj : j = i
    · rw [hj, show B i = insert v (A i) by simp [B]]
      exact linked_insert sym (ha.2.1 i) hu he
    · rw [show B j = A j by simp [B, hj]]
      exact ha.2.1 j
  · intro j l x hx hy
    rcases (memB j x).mp hx with hj|⟨hj,hx⟩ <;> rcases (memB l x).mp hy with hl|⟨hl,hy⟩
    · exact ha.2.2 _ _ _ hj hl
    · exact (hv ⟨j, hy ▸ hj⟩).elim
    · exact (hv ⟨l, hx ▸ hl⟩).elim
    · exact hj.trans hl.symm

lemma color_seeds [Fintype V] {A : Fin k → Set V} (sym : ∀ x y, E x y → E y x)
    (conn : Linked E Set.univ) (ha : Seeds E A) (i₀ : Fin k) :
    ∃ c : V → Fin k, FullMap E c ∧ ∀ i, ∀ x ∈ A i, c x = i := by
  classical
  let outside (B : Fin k → Set V) := Finset.univ.filter (fun v => ¬∃ i, v ∈ B i)
  suffices aux : ∀ m, ∀ B : Fin k → Set V, Seeds E B → (∀ i, A i ⊆ B i) →
      (outside B).card = m → ∃ c : V → Fin k, FullMap E c ∧ ∀ i, ∀ x ∈ A i, c x = i by
    exact aux _ A ha (fun _ => Set.Subset.rfl) rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B hb hab hm
    by_cases cover : ∀ v, ∃ i, v ∈ B i
    · choose c hc using cover
      have eq (i : Fin k) (x : V) : c x = i ↔ x ∈ B i :=
        ⟨fun e => e ▸ hc x, fun hx => hb.2.2 _ _ _ (hc x) hx⟩
      refine ⟨c, ⟨?_, ?_⟩, fun i x hx => (eq i x).mpr (hab i hx)⟩
      · intro i
        obtain ⟨x,hx⟩ := hb.1 i
        exact ⟨x, (eq i x).mpr hx⟩
      · intro i
        rw [show {x | c x = i} = B i from Set.ext (fun x => eq i x)]
        exact hb.2.1 i
    obtain ⟨C,hc,hbc,v,hv,hv'⟩ := enlarge sym conn hb i₀ cover
    have lt : (outside C).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      constructor
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨i,hi⟩
        exact (Finset.mem_filter.mp hx).2 ⟨i,hbc i hi⟩
      · intro hsub
        have hvb : v ∈ outside B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩
        exact (Finset.mem_filter.mp (hsub hvb)).2 hv
    exact ih _ lt C hc (fun i => (hab i).trans (hbc i)) rfl

lemma fixed_color {c : V → Fin k} (hc : FullMap E c) (D : Set V) (hd : D.Nonempty)
    (i : Fin k) (inc : ∀ z ∈ D, c z = i)
    (sep : ∀ z ∈ D, ∀ w, E z w → w ∉ D → c w ≠ i) :
    ∀ z, c z = i → z ∈ D := by
  obtain ⟨x,hx⟩ := hd
  intro z hz
  refine hc.2 i (fun v => v ∈ D) ?_ x z (inc x hx) hz hx
  intro u v _ hv he hu
  exact by_contra (fun hn => sep u hu v he hn hv)

end GridTrack.Dual

namespace GridTrack.Dual

variable {N k l : ℕ}

lemma path_iff (Q : Fin (N + 1) → Prop) (h : ∀ i : Fin N, Q i.castSucc ↔ Q i.succ)
    (j : Fin (N + 1)) : Q 0 ↔ Q j := by
  induction j using Fin.induction with
  | zero => exact Iff.rfl
  | succ i ih => exact ih.trans (h i)

lemma route_link {S : Set (Pt N)} (bottom : ∀ i, (i, 0) ∈ S) (left : ∀ j, (0, j) ∈ S)
    (route : ∀ v ∈ S, (∀ i, (i, v.2) ∈ S) ∨ (∀ j, (v.1, j) ∈ S)) :
    Linked Near S := by
  intro P step x y hx hy hp
  have eq (u v : Pt N) (hu : u ∈ S) (hv : v ∈ S) (he : Near u v) : P u ↔ P v :=
    ⟨step _ _ hu hv he, step _ _ hv hu (Or.symm he)⟩
  have row (j : Fin (N + 1)) (hj : ∀ i, (i, j) ∈ S) (i : Fin (N + 1)) :
      P (0, j) ↔ P (i, j) :=
    path_iff (fun t => P (t,j)) (fun t => eq _ _ (hj _) (hj _) (edge_near (hor t j))) i
  have col (i : Fin (N + 1)) (hi : ∀ j, (i, j) ∈ S) (j : Fin (N + 1)) :
      P (i, 0) ↔ P (i, j) :=
    path_iff (fun t => P (i,t)) (fun t => eq _ _ (hi _) (hi _) (edge_near (ver i t))) j
  have all (v : Pt N) (hv : v ∈ S) : P (0,0) ↔ P v := by
    rcases route v hv with hr|hc
    · exact (col 0 left _).trans (row _ hr _)
    · exact (row 0 bottom _).trans (col _ hc _)
  exact (all y hy).mp ((all x hx).mpr hp)

lemma near_conn : Linked (Near (N := N)) Set.univ :=
  route_link (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    (fun _ _ => Or.inl (fun _ => Set.mem_univ _))

lemma rim_conn : Linked (Near (N := N)) {v | Rim v} := by
  apply route_link (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inl rfl)
  intro v hv
  rcases hv with h|h|h|h
  · exact Or.inr (fun _ => Or.inl h)
  · exact Or.inl (fun _ => Or.inr (Or.inl h))
  · exact Or.inr (fun _ => Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (fun _ => Or.inr (Or.inr (Or.inr h)))

def quotient (q : Pt N → Fin k) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ Touch Near {x | q x = i} {x | q x = j}
  symm := ⟨by
    rintro i j ⟨hij,x,y,hx,hy,he⟩
    exact ⟨hij.symm,y,x,hy,hx,Or.symm he⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma qconn {q : Pt N → Fin k} (hq : FullMap Near q) :
    Linked (quotient q).Adj Set.univ := by
  intro P step i j _ _ hi
  obtain ⟨x,rfl⟩ := hq.1 i
  obtain ⟨y,rfl⟩ := hq.1 j
  refine near_conn (fun v => P (q v)) ?_ x y (Set.mem_univ _) (Set.mem_univ _) hi
  intro u v _ _ he hu
  by_cases eq : q u = q v
  · exact eq ▸ hu
  exact step _ _ (Set.mem_univ _) (Set.mem_univ _) ⟨eq,u,v,rfl,rfl,he⟩ hu

lemma qmap {q : Pt N → Fin k} (hq : FullMap Near q) {c : Fin k → Fin l}
    (hc : FullMap (quotient q).Adj c) : FullMap Near (c ∘ q) := by
  refine ⟨hc.1.comp hq.1, ?_⟩
  intro i P step x y hx hy hp
  have fibre (u : Fin k) (hu : c u = i) (v w : Pt N) (hv : q v = u) (hw : q w = u) :
      P v → P w := by
    refine hq.2 u P ?_ v w hv hw
    intro r s hr hs he
    change q r = u at hr
    change q s = u at hs
    exact step r s ((congrArg c hr).trans hu) ((congrArg c hs).trans hu) he
  let Q (u : Fin k) := ∀ v, q v = u → P v
  have hqx : Q (q x) := fun v hv => fibre (q x) hx x v rfl hv hp
  have hqy : Q (q y) := by
    refine hc.2 i Q ?_ (q x) (q y) hx hy hqx
    rintro u v hu hv ⟨_,r,s,hr,hs,he⟩ hqu w hw
    change q r = u at hr
    change q s = v at hs
    change c v = i at hv
    have hri : c (q r) = i := (congrArg c hr).trans hu
    exact fibre v hv s w hs hw (step r s hri ((congrArg c hs).trans hv) he (hqu r hr))
  exact hqy y rfl

lemma qtouch {q : Pt N → Fin k} {A B : Set (Fin k)} {c : Fin k → Fin l} {i j : Fin l}
    (he : Touch (quotient q).Adj A B) (ha : ∀ x ∈ A, c x = i) (hb : ∀ y ∈ B, c y = j) :
    Touch Near {v | (c ∘ q) v = i} {v | (c ∘ q) v = j} := by
  obtain ⟨x,y,hx,hy,_,r,s,hr,hs,h⟩ := he
  exact ⟨r,s,(congrArg c hr).trans (ha x hx), (congrArg c hs).trans (hb y hy), h⟩

lemma qmono {q : Pt N → Fin k} {root : Fin k} (hr : ∀ v, Rim v → q v = root)
    (c : Fin k → Fin l) : Monochrome (c ∘ q) := by
  intro x y hx hy
  exact congrArg c ((hr x hx).trans (hr y hy).symm)

lemma qfive {q : Pt N → Fin k} (hq : FullMap Near q) {root : Fin k}
    (hr : ∀ v, Rim v → q v = root) (A : Fin 5 → Set (Fin k)) (ha : Regions (quotient q) A)
    (he : ∀ i j, i ≠ j → Touch (quotient q).Adj (A i) (A j)) : False := by
  obtain ⟨c,hc,hinc⟩ := color_seeds (E := (quotient q).Adj) (A := A)
    (fun _ _ h => h.symm) (qconn hq) ha 0
  exact gridFive (c ∘ q) (qmap hq hc) (qmono hr c)
    (fun i j hn => qtouch (he i j hn) (hinc i) (hinc j))

lemma qbip {q : Pt N → Fin k} (hq : FullMap Near q) {root : Fin k}
    (hr : ∀ v, Rim v → q v = root) (A B : Fin 3 → Set (Fin k))
    (ha : Regions (quotient q) A) (hb : Regions (quotient q) B)
    (sep : ∀ i j, ∀ x ∈ A i, x ∉ B j) (he : ∀ i j, Touch (quotient q).Adj (A i) (B j)) :
    False := by
  have hall := combine_seeds (E := (quotient q).Adj) (A := A) (B := B) ha hb sep
  obtain ⟨c,hc,hinc⟩ := color_seeds (fun _ _ h => h.symm) (qconn hq) hall 0
  apply gridBip (c ∘ q) (qmap hq hc) (qmono hr c)
  intro i j hi hj
  let r : Fin 3 := ⟨i.val,hi⟩
  let s : Fin 3 := ⟨j.val - 3, by omega⟩
  have ir : i = Fin.castAdd 3 r := rfl
  have js : j = Fin.natAdd 3 s := by
    apply Fin.ext
    simp only [Fin.val_natAdd, s]
    omega
  apply qtouch (he r s)
  · rw [ir]
    simpa only [Fin.append_left] using hinc (Fin.castAdd 3 r)
  · rw [js]
    simpa only [Fin.append_right] using hinc (Fin.natAdd 3 s)

end GridTrack.Dual

-- The structural properties inherited from the grid

namespace GridTrack.Dual

variable {N k : ℕ}

lemma qtetra {q : Pt N → Fin k} {A : Fin 3 → Set (Fin k)} {D : Set (Fin k)}
    {c : Fin k → Fin 4} (ha : ∀ i, ∀ v ∈ A i, c v = i.castSucc)
    (hd : ∀ v ∈ D, c v = 3)
    (he : ∀ i j, i ≠ j → Touch (quotient q).Adj (A i) (A j))
    (ht : ∀ i, Touch (quotient q).Adj D (A i)) :
    ∀ i j, i ≠ j → Touch Near {v | (c ∘ q) v = i} {v | (c ∘ q) v = j} := by
  intro i j hn
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact (hn rfl).elim
    | cast s => exact qtouch (ht s) hd (ha s)
  | cast r =>
    cases j using Fin.lastCases with
    | last =>
      obtain ⟨x,y,hx,hy,hxy⟩ := ht r
      exact qtouch (q := q) (A := A r) (B := D) ⟨y,x,hy,hx,hxy.symm⟩ (ha r) hd
    | cast s =>
      exact qtouch (he r s (fun e => hn (congrArg Fin.castSucc e))) (ha r) (ha s)

def paint (c : Fin k → Fin 4) (f : Fin k → Fin 3) (v : Fin k) : Fin 3 :=
  if h : c v = 3 then f v else ⟨(c v).val, by omega⟩

lemma project_face (q : Pt N → Fin k) (c : Fin k → Fin 4) (f : Fin k → Fin 3)
    (D : Set (Fin k)) (hinv : ∀ v, c v = 3 → v ∈ D)
    (x y z : Pt N) (hxy : Near x y) (hxz : Near x z) (hyz : Near y z)
    (fx : paint c f (q x) = 0) (fy : paint c f (q y) = 1) (fz : paint c f (q z) = 2)
    (hd : c (q x) = 3 ∨ c (q y) = 3 ∨ c (q z) = 3) :
    ∃ w : Fin 3 → Fin k, (∀ i j, i ≠ j → (quotient q).Adj (w i) (w j)) ∧
      (∃ i, w i ∈ D) ∧ ∀ i, paint c f (w i) = i := by
  let X : Fin 3 → Pt N := ![x,y,z]
  let w := q ∘ X
  have hw (i : Fin 3) : paint c f (w i) = i := by
    fin_cases i
    · exact fx
    · exact fy
    · exact fz
  refine ⟨w, ?_, ?_, hw⟩
  · intro i j hn
    have hne : w i ≠ w j := fun e => hn (((hw i).symm.trans (congrArg (paint c f) e)).trans (hw j))
    refine ⟨hne, X i, X j, rfl, rfl, ?_⟩
    fin_cases i <;> fin_cases j <;>
      first | exact (hn rfl).elim | exact hxy | exact hxz | exact hyz |
        exact Or.symm hxy | exact Or.symm hxz | exact Or.symm hyz
  · rcases hd with h|h|h
    · exact ⟨0, hinv _ h⟩
    · exact ⟨1, hinv _ h⟩
    · exact ⟨2, hinv _ h⟩

lemma qsplit {q : Pt N → Fin k} (hq : FullMap Near q) {root : Fin k}
    (hr : ∀ v, Rim v → q v = root) (A : Fin 3 → Set (Fin k)) (D : Set (Fin k))
    (ha : Regions (quotient q) A)
    (he : ∀ i j, i ≠ j → Touch (quotient q).Adj (A i) (A j))
    (hd : D.Nonempty) (hl : Linked (quotient q).Adj D) (hrd : root ∉ D)
    (sep : ∀ i, ∀ v ∈ A i, v ∉ D) (ht : ∀ i, Touch (quotient q).Adj D (A i))
    (front : ∀ z ∈ D, ∀ w, (quotient q).Adj z w → w ∉ D → ∃ i, w ∈ A i)
    (f : Fin k → Fin 3) : ∃ w : Fin 3 → Fin k,
      (∀ i j, i ≠ j → (quotient q).Adj (w i) (w j)) ∧ (∃ i, w i ∈ D) ∧
      ∀ i, w i ∈ A i ∨ (w i ∈ D ∧ f (w i) = i) := by
  have hall := append_seed (E := (quotient q).Adj) (A := A) ha hd hl sep
  obtain ⟨c,hc,hinc⟩ := color_seeds (fun _ _ h => h.symm) (qconn hq) hall 0
  have ca (i : Fin 3) : ∀ v ∈ A i, c v = i.castSucc := by
    simpa only [Fin.snoc_castSucc] using hinc i.castSucc
  have cd : ∀ v ∈ D, c v = 3 := by
    change ∀ v ∈ D, c v = Fin.last 3
    simpa only [Fin.snoc_last] using hinc (Fin.last 3)
  have inv : ∀ v, c v = 3 → v ∈ D := by
    apply fixed_color hc D hd 3 cd
    intro z hz w hw hn
    obtain ⟨i,hi⟩ := front z hz w hw hn
    rw [ca i w hi]
    exact Fin.castSucc_ne_last i
  have out (v : Pt N) (hv : Rim v) : (c ∘ q) v ≠ 3 := by
    intro h
    exact hrd (hr v hv ▸ inv (q v) h)
  have agree (v : Pt N) (hv : (c ∘ q) v ≠ 3) :
      ((paint c f ∘ q) v).val = ((c ∘ q) v).val := by
    simp only [Function.comp_apply] at hv ⊢
    rw [paint, dif_neg hv]
  obtain ⟨x,y,z,hxy,hxz,hyz,fx,fy,fz,hD⟩ :=
    gridSplit (c ∘ q) (qmap hq hc) (qmono hr c) (qtetra ca cd he ht) out (paint c f ∘ q) agree
  obtain ⟨w,hw,hdw,hpw⟩ := project_face q c f D inv x y z hxy hxz hyz fx fy fz hD
  refine ⟨w,hw,hdw,?_⟩
  intro i
  have hpi := hpw i
  by_cases hwi : w i ∈ D
  · rw [paint, dif_pos (cd _ hwi)] at hpi
    exact Or.inr ⟨hwi,hpi⟩
  left
  obtain ⟨j,hj⟩ := hdw
  have hji : j ≠ i := fun e => hwi (e ▸ hj)
  obtain ⟨r,hr'⟩ := front _ hj _ (hw _ _ hji) hwi
  have h3 : c (w i) ≠ 3 := fun e => hwi (inv _ e)
  rw [paint, dif_neg h3] at hpi
  have hir : r = i := by
    apply Fin.ext
    have hval := congrArg Fin.val hpi
    change (c (w i)).val = i.val at hval
    rw [ca r _ hr'] at hval
    exact hval
  exact hir ▸ hr'

end GridTrack.Dual

namespace GridTrack

theorem gridFrame {n : ℕ} (G : SimpleGraph (Fin n)) {N : ℕ} (B : Fin n → Set (Pt N))
    (hne : ∀ i, (B i).Nonempty)
    (hlink : ∀ i, Linked Near (B i))
    (hdis : ∀ i j, ∀ x ∈ B i, x ∈ B j → i = j)
    (hint : ∀ i, ∀ x ∈ B i, ¬ Rim x)
    (hadj : ∀ i j, G.Adj i j → Touch Near (B i) (B j)) :
    ∃ H : SimpleGraph (Fin (n + 1)), Frame H (Fin.last n) ∧
      ∀ i j, G.Adj i j → H.Adj i.castSucc j.castSucc := by
  have hB : Dual.Seeds Near B := ⟨hne,hlink,hdis⟩
  have hrim : {v : Pt N | Rim v}.Nonempty := ⟨(0,0), Or.inl rfl⟩
  have hall := Dual.append_seed hB hrim Dual.rim_conn hint
  obtain ⟨q,hq,hinc⟩ := Dual.color_seeds (fun _ _ h => Or.symm h) Dual.near_conn hall (Fin.last n)
  have hr (v : Pt N) (hv : Rim v) : q v = Fin.last n := by
    apply hinc
    rw [Fin.snoc_last]
    exact hv
  have hb (i : Fin n) (v : Pt N) (hv : v ∈ B i) : q v = i.castSucc := by
    apply hinc
    rw [Fin.snoc_castSucc]
    exact hv
  refine ⟨Dual.quotient q, ⟨Dual.qconn hq, Dual.qfive hq hr, Dual.qbip hq hr, Dual.qsplit hq hr⟩, ?_⟩
  intro i j he
  obtain ⟨x,y,hx,hy,hxy⟩ := hadj i j he
  exact ⟨fun e => he.ne (Fin.castSucc_injective _ e), x, y, hb i x hx, hb j y hy, hxy⟩

end GridTrack

-- Connected components and distances

namespace GridTrack
namespace Atlas

variable {V : Type} {G : SimpleGraph V} {S T U : Set V} {u v w : V}

lemma touchFlip (e : Touch G.Adj S T) : Touch G.Adj T S := by
  obtain ⟨a, b, ha, hb, hab⟩ := e
  exact ⟨b, a, hb, ha, hab.symm⟩

lemma touchMono (e : Touch G.Adj S T) (h : S ⊆ U) : Touch G.Adj U T := by
  obtain ⟨a, b, ha, hb, hab⟩ := e
  exact ⟨a, b, h ha, hb, hab⟩

lemma singleLink (G : SimpleGraph V) (v : V) : Linked G.Adj {v} := by
  rintro P _ x y (hx : x = v) (hy : y = v) h
  exact hx.trans hy.symm ▸ h

lemma emptyLink (G : SimpleGraph V) : Linked G.Adj ∅ := by
  intro P _ x y hx
  exact False.elim hx

lemma insertLink (h : Linked G.Adj S) (hv : v ∈ S) (e : G.Adj u v) :
    Linked G.Adj (insert u S) := by
  intro P hp x y hx hy hpx
  have restr (a b) (ha : a ∈ S) (hb : b ∈ S) : P a → P b :=
    h P (fun i j hi hj => hp i j (Or.inr hi) (Or.inr hj)) a b ha hb
  have h₀ : P v := by
    rcases hx with rfl|hx
    · exact hp _ _ (Or.inl rfl) (Or.inr hv) e hpx
    · exact restr _ _ hx hv hpx
  rcases hy with rfl|hy
  · exact hp _ _ (Or.inr hv) (Or.inl rfl) e.symm h₀
  · exact restr _ _ hv hy h₀

def Zone (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  {w | w ∈ S ∧ ∀ P : V → Prop, (∀ a b, a ∈ S → b ∈ S → G.Adj a b → P a → P b) →
    P v → P w}

lemma zoneSelf (hu : u ∈ S) : u ∈ Zone G S u := ⟨hu, fun _ _ h => h⟩

lemma zoneStep (hu : u ∈ Zone G S v) (hw : w ∈ S) (e : G.Adj u w) : w ∈ Zone G S v :=
  ⟨hw, fun P hp h => hp _ _ hu.1 hw e (hu.2 P hp h)⟩

lemma zoneFlip (hv : v ∈ S) (hu : u ∈ Zone G S v) : v ∈ Zone G S u := by
  refine ⟨hv, fun P hp hu' => ?_⟩
  by_contra hn
  exact hu.2 (fun a => ¬ P a) (fun a b ha hb e h h' => h (hp b a hb ha e.symm h')) hn hu'

lemma zoneTrans (hu : u ∈ Zone G S v) (hw : w ∈ Zone G S u) : w ∈ Zone G S v :=
  ⟨hw.1, fun P hp h => hw.2 P hp (hu.2 P hp h)⟩

lemma zoneLink (hv : v ∈ S) : Linked G.Adj (Zone G S v) := by
  intro P hp x y hx hy hpx
  have hxy := zoneTrans (zoneFlip hv hx) hy
  exact (hxy.2 (fun z => z ∈ Zone G S v ∧ P z) (by
    intro a b _ hb e ha
    have h := zoneStep ha.1 hb e
    exact ⟨h, hp a b ha.1 h e ha.2⟩) ⟨hx, hpx⟩).2

lemma zoneContains (hu : u ∈ Zone G S v) (ht : u ∈ T) (hs : T ⊆ S) (hl : Linked G.Adj T) :
    T ⊆ Zone G S v :=
  fun _ hx => hl (fun z => z ∈ Zone G S v)
    (fun _ _ _ hy he h => zoneStep h (hs hy) he) _ _ ht hx hu

lemma globalReach (hc : Linked G.Adj Set.univ) (u v : V) : G.Reachable u v :=
  hc (G.Reachable u) (fun _ _ _ _ e h => h.trans e.reachable)
    u v (Set.mem_univ _) (Set.mem_univ _) (SimpleGraph.Reachable.refl _)

lemma closer (hc : Linked G.Adj Set.univ) (r x : V) (h : x ≠ r) :
    ∃ y, G.Adj x y ∧ G.dist r y < G.dist r x := by
  obtain ⟨p, eq⟩ := (globalReach hc x r).exists_walk_length_eq_dist
  cases p with
  | nil => exact False.elim (h rfl)
  | @cons a b c e p =>
    refine ⟨b, e, ?_⟩
    rw [G.dist_comm (v := b), G.dist_comm (u := r) (v := x), ← eq, SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (G.dist_le p)

lemma edgeDist (r : V) (e : G.Adj u v) :
    G.dist r u ≤ G.dist r v + 1 ∧ G.dist r v ≤ G.dist r u + 1 := by
  have h := e.diff_dist_adj (u := r)
  omega

lemma distZero (hc : Linked G.Adj Set.univ) (r : V) (u : V) :
    G.dist r u = 0 ↔ u = r := (globalReach hc r u).dist_eq_zero_iff.trans eq_comm

lemma baseZone (hc : Linked G.Adj Set.univ) (r : V) (S : Set V) (u : V)
    (h : ∀ v, G.dist r v ≤ G.dist r u → v ∈ S) : u ∈ Zone G S r := by
  induction u using (measure (G.dist r)).wf.induction with
  | h u ih =>
    by_cases e : u = r
    · subst u
      exact zoneSelf (h r le_rfl)
    obtain ⟨v, hv, hl⟩ := closer hc r u e
    exact zoneStep (ih v hl (fun z hz => h z (hz.trans hl.le))) (h u le_rfl) hv.symm

end Atlas
end GridTrack

-- Choosing a clique of tips along a boundary of size at most three

namespace GridTrack
namespace Atlas

variable {V : Type} {G : SimpleGraph V} {r : V} {D : Set V} {l : ℕ}

structure Piece (G : SimpleGraph V) (r : V) (U : Set V) : Prop where
  ne : U.Nonempty
  link : Linked G.Adj U
  legs : ∃ B : Fin 3 → Set V,
    (∀ x, x ∈ U ↔ ∃ i, x ∈ B i) ∧
    (∀ i, Linked G.Adj (B i)) ∧
    (∀ i, Set.InjOn (G.dist r) (B i)) ∧
    (∀ i j, ∀ x ∈ B i, x ∈ B j → i = j) ∧
    ∀ i j, i ≠ j → (B i).Nonempty → (B j).Nonempty → Touch G.Adj (B i) (B j)

lemma singlePiece (G : SimpleGraph V) (r : V) : Piece G r {r} := by
  let B := fun i : Fin 3 => if i = 0 then {r} else (∅ : Set V)
  have zero (i) {x} (hx : x ∈ B i) : i = 0 := by
    by_contra h
    simp [B, h] at hx
  refine ⟨⟨r, rfl⟩, singleLink G r, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · exact fun h => ⟨0, by simpa [B] using h⟩
    · rintro ⟨i, hi⟩
      simpa [B, zero _ hi] using hi
  · intro i
    by_cases h : i = 0
    · simpa [B, h] using singleLink G r
    · simpa [B, h] using emptyLink G
  · intro i
    by_cases h : i = 0 <;> simp [B, h]
  · exact fun i j _ hi hj => (zero i hi).trans (zero j hj).symm
  · rintro i j h ⟨_, hi⟩ ⟨_, hj⟩
    exact False.elim (h ((zero i hi).trans (zero j hj).symm))

lemma chooseTips (fr : Frame G r)
    (hn : D.Nonempty) (hl : Linked G.Adj D) (hr : r ∉ D)
    (hlo : 0 < l) (hhi : l ≤ 3) (A : Fin l → Set V)
    (har : Regions G A) (hac : ∀ i j, i ≠ j → Touch G.Adj (A i) (A j))
    (hnd : ∀ i, ∀ v ∈ A i, v ∉ D) (hat : ∀ i, Touch G.Adj D (A i))
    (hab : ∀ z ∈ D, ∀ w, G.Adj z w → w ∉ D → ∃ i, w ∈ A i)
    (f : V → Fin l) :
    ∃ w : Fin l → V,
      (∀ i j, i ≠ j → G.Adj (w i) (w j)) ∧ (∃ i, w i ∈ D) ∧
      ∀ i, w i ∈ A i ∨ (w i ∈ D ∧ f (w i) = i) := by
  interval_cases l
  · obtain ⟨x, hx⟩ := hn
    exact ⟨fun _ => x, fun i j h => False.elim (h (Subsingleton.elim _ _)),
      ⟨0, hx⟩, fun i => Or.inr ⟨hx, Subsingleton.elim _ _⟩⟩
  · have step : ∃ x y, G.Adj x y ∧ (x ∈ D ∨ y ∈ D) ∧
        (x ∈ A 0 ∨ (x ∈ D ∧ f x = 0)) ∧ (y ∈ A 1 ∨ (y ∈ D ∧ f y = 1)) := by
      by_contra h
      obtain ⟨x, v, hx, hv, e⟩ := hat 0
      have fx : f x = 0 := by
        by_contra ne
        exact h ⟨v, x, e.symm, Or.inr hx, Or.inl hv, Or.inr ⟨hx, by omega⟩⟩
      have fm (z) (hz : z ∈ D) : f z = 0 := by
        refine hl (fun v => f v = 0) ?_ _ _ hx hz fx
        intro u w hu hw he h0
        by_contra h'
        exact h ⟨u, w, he, Or.inl hu, Or.inr ⟨hu, h0⟩, Or.inr ⟨hw, by omega⟩⟩
      obtain ⟨y, w, hy, hw, ey⟩ := hat 1
      exact h ⟨y, w, ey, Or.inl hy, Or.inr ⟨hy, fm y hy⟩, Or.inl hw⟩
    obtain ⟨x, y, e, hor, hx, hy⟩ := step
    refine ⟨![x, y], ?_, hor.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩), ?_⟩
    · intro i j ne
      fin_cases i <;> fin_cases j
      · exact False.elim (ne rfl)
      · exact e
      · exact e.symm
      · exact False.elim (ne rfl)
    · intro i
      fin_cases i
      · exact hx
      · exact hy
  · exact fr.split A D har hac hn hl hr hnd hat hab f

end Atlas
end GridTrack

-- Following shortest paths to boundary regions

namespace GridTrack
namespace Atlas

variable {V : Type} {G : SimpleGraph V} {r : V} {D : Set V} {l : ℕ}

lemma stemColors (hc : Linked G.Adj Set.univ) (hr : r ∉ D)
    (hlo : 0 < l) (A : Fin l → Set V)
    (hab : ∀ z ∈ D, ∀ w, G.Adj z w → w ∉ D → ∃ i, w ∈ A i) :
    ∃ f : V → Fin l, ∀ z ∈ D, ∃ B : Set V, z ∈ B ∧ B ⊆ D ∧
      Linked G.Adj B ∧ Set.InjOn (G.dist r) B ∧ (∀ w ∈ B, f w = f z) ∧
      Touch G.Adj B (A (f z)) := by
  classical
  have pred : ∀ z, ∃ w, z ∈ D → G.Adj z w ∧ G.dist r w < G.dist r z := by
    intro z
    by_cases h : z ∈ D
    · obtain ⟨w, he⟩ := closer hc r z (fun e => hr (e ▸ h))
      exact ⟨w, fun _ => he⟩
    · exact ⟨z, fun hh => False.elim (h hh)⟩
  choose p hp using pred
  have label : ∀ z, ∃ i, z ∈ D → p z ∉ D → p z ∈ A i := by
    intro z
    by_cases h : z ∈ D ∧ p z ∉ D
    · obtain ⟨i, hi⟩ := hab z h.1 (p z) (hp z h.1).1 h.2
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨⟨0, hlo⟩, fun hz hn => False.elim (h ⟨hz, hn⟩)⟩
  choose idx hidx using label
  let wf := measure (G.dist r)
  let func := fun (z : V) (rec' : ∀ w, wf.rel w z → Fin l) =>
    if e : z ∈ D ∧ p z ∈ D then rec' (p z) (hp z e.1).2 else idx z
  let f := wf.wf.fix (C := fun _ => Fin l) func
  have unfoldF (z : V) : f z = if z ∈ D ∧ p z ∈ D then f (p z) else idx z := by
    rw [show f z = _ from wf.wf.fix_eq (C := fun _ => Fin l) func z]
    by_cases he : z ∈ D ∧ p z ∈ D <;> simp only [func, he, ↓reduceDIte, ↓reduceIte]
    rfl
  have strips : ∀ z ∈ D, ∃ B : Set V, z ∈ B ∧ B ⊆ D ∧ Linked G.Adj B ∧
      Set.InjOn (G.dist r) B ∧ (∀ w ∈ B, f w = f z) ∧
      Touch G.Adj B (A (f z)) ∧ (∀ w ∈ B, G.dist r w ≤ G.dist r z) := by
    intro z
    induction z using wf.wf.induction with
    | h z ih =>
      intro hz
      obtain ⟨e, lt⟩ := hp z hz
      by_cases py : p z ∈ D
      · have eq : f z = f (p z) := (unfoldF z).trans (if_pos ⟨hz, py⟩)
        obtain ⟨S, ha, hb, hl, hinj, hf, ha', hle⟩ := ih (p z) lt py
        refine ⟨insert z S, Or.inl rfl, Set.insert_subset hz hb, insertLink hl ha e, ?_, ?_, ?_, ?_⟩
        · have hnot : z ∉ S := fun h => (not_lt_of_ge (hle z h)) lt
          refine (Set.injOn_insert hnot).mpr ⟨hinj, ?_⟩
          rintro ⟨x, hx, ex⟩
          exact (not_lt_of_ge (hle x hx)) (by rwa [ex])
        · intro w hw
          rcases hw with rfl|hw
          · rfl
          · exact (hf w hw).trans eq.symm
        · rw [eq]
          exact touchMono ha' (Set.subset_insert _ _)
        · rintro w (rfl|hw)
          · exact le_rfl
          · exact (hle w hw).trans lt.le
      · have eq : f z = idx z := (unfoldF z).trans (if_neg (fun h => py h.2))
        refine ⟨{z}, rfl, Set.singleton_subset_iff.mpr hz, singleLink G z,
          Set.injOn_singleton _ _, ?_, ⟨z, p z, rfl, ?_, e⟩, ?_⟩
        · intro w hw
          exact congrArg f (Set.mem_singleton_iff.mp hw)
        · rw [eq]
          exact hidx z hz py
        · intro w hw
          exact le_of_eq (congrArg (G.dist r) (Set.mem_singleton_iff.mp hw))
  refine ⟨f, fun z hz => ?_⟩
  obtain ⟨S, a, b, c, d, e, g, _⟩ := strips z hz
  exact ⟨S, a, b, c, d, e, g⟩

end Atlas
end GridTrack

-- Joining the vertical paths of a single piece

namespace GridTrack.Atlas

variable {V : Type} {G : SimpleGraph V} {r : V} {D : Set V} {l : ℕ}

lemma assemblePiece (hhi : l ≤ 3) (B : Fin l → Set V)
    (hn : ∃ i, (B i).Nonempty) (hl : ∀ i, Linked G.Adj (B i))
    (hv : ∀ i, Set.InjOn (G.dist r) (B i))
    (hd : ∀ i j, ∀ x ∈ B i, x ∈ B j → i = j)
    (ht : ∀ i j, i ≠ j → (B i).Nonempty → (B j).Nonempty → Touch G.Adj (B i) (B j)) :
    Piece G r {x | ∃ i, x ∈ B i} := by
  let C (i : Fin 3) := if h : i.val < l then B ⟨i.val,h⟩ else ∅
  have repr (i : Fin 3) (hi : (C i).Nonempty) : ∃ j : Fin l, i.val = j.val ∧ C i = B j := by
    by_cases h : i.val < l
    · exact ⟨⟨i.val,h⟩,rfl,dif_pos h⟩
    · simp [C,h] at hi
  refine ⟨?_, ?_, C, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i,x,hx⟩ := hn
    exact ⟨x,i,hx⟩
  · rintro P step x y ⟨i,hx⟩ ⟨j,hy⟩ hp
    have within (s : Fin l) : ∀ u v, u ∈ B s → v ∈ B s → P u → P v :=
      hl s P (fun u v hu hv' => step u v ⟨s,hu⟩ ⟨s,hv'⟩)
    by_cases e : i = j
    · subst j
      exact within i x y hx hy hp
    obtain ⟨u,v,hu,hw,he⟩ := ht i j e ⟨x,hx⟩ ⟨y,hy⟩
    exact within j v y hw hy (step u v ⟨i,hu⟩ ⟨j,hw⟩ he (within i x u hx hu hp))
  · intro x
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨i.castLE hhi, by simpa [C] using hx⟩
    · rintro ⟨i,hx⟩
      obtain ⟨j,_,e⟩ := repr i ⟨x,hx⟩
      exact ⟨j, e ▸ hx⟩
  · intro i
    by_cases h : i.val < l
    · rw [show C i = B ⟨i.val,h⟩ from dif_pos h]
      exact hl _
    · rw [show C i = ∅ from dif_neg h]
      exact emptyLink G
  · intro i
    by_cases h : i.val < l
    · rw [show C i = B ⟨i.val,h⟩ from dif_pos h]
      exact hv _
    · simp [C,h]
  · intro i j x hx hy
    obtain ⟨u,hi,ei⟩ := repr i ⟨x,hx⟩
    obtain ⟨v,hj,ej⟩ := repr j ⟨x,hy⟩
    have e := hd u v x (ei ▸ hx) (ej ▸ hy)
    exact Fin.ext (hi.trans ((congrArg Fin.val e).trans hj.symm))
  · intro i j h hij hji
    obtain ⟨u,hi,ei⟩ := repr i hij
    obtain ⟨v,hj,ej⟩ := repr j hji
    have ne : u ≠ v := fun e => h (Fin.ext (hi.trans ((congrArg Fin.val e).trans hj.symm)))
    rw [ei,ej]
    exact ht u v ne (ei ▸ hij) (ej ▸ hji)

lemma takePiece (fr : Frame G r)
    (hn : D.Nonempty) (hl : Linked G.Adj D) (hr : r ∉ D)
    (hlo : 0 < l) (hhi : l ≤ 3) (A : Fin l → Set V)
    (har : Regions G A) (hac : ∀ i j, i ≠ j → Touch G.Adj (A i) (A j))
    (hnd : ∀ i, ∀ v ∈ A i, v ∉ D) (hat : ∀ i, Touch G.Adj D (A i))
    (hab : ∀ z ∈ D, ∀ w, G.Adj z w → w ∉ D → ∃ i, w ∈ A i) :
    ∃ U : Set V, U ⊆ D ∧ Piece G r U ∧ ∀ i, Touch G.Adj U (A i) := by
  obtain ⟨f,hf⟩ := stemColors fr.conn hr hlo A hab
  obtain ⟨w,hw,⟨k,hk⟩,hc⟩ := chooseTips fr hn hl hr hlo hhi A har hac hnd hat hab f
  have strips (i : Fin l) : ∃ S : Set V, S ⊆ D ∧ Linked G.Adj S ∧ Set.InjOn (G.dist r) S ∧
      (∀ x ∈ S, f x = i) ∧ (S.Nonempty → w i ∈ S) ∧
      (w i ∈ D → w i ∈ S ∧ Touch G.Adj S (A i)) := by
    by_cases hi : w i ∈ D
    · have col := ((hc i).resolve_left (fun e => hnd i _ e hi)).2
      obtain ⟨S,hs,sub,link,inj,mono,adj⟩ := hf _ hi
      rw [col] at mono adj
      exact ⟨S,sub,link,inj,mono,fun _ => hs,fun _ => ⟨hs,adj⟩⟩
    · exact ⟨∅,Set.empty_subset _,emptyLink G,by simp,fun _ h => False.elim h,
        fun h => False.elim (Set.not_nonempty_empty h),fun h => False.elim (hi h)⟩
  choose B hb using strips
  have color (i) := (hb i).2.2.2.1
  have tip (i) := (hb i).2.2.2.2.1
  have inside (i) := (hb i).2.2.2.2.2
  have wk : w k ∈ B k := (inside k hk).1
  refine ⟨{x | ∃ i, x ∈ B i}, ?_, ?_, ?_⟩
  · rintro x ⟨i,hx⟩
    exact (hb i).1 hx
  · refine assemblePiece hhi B ⟨k,w k,wk⟩ (fun i => (hb i).2.1) (fun i => (hb i).2.2.1) ?_ ?_
    · exact fun i j x hx hy => (color i x hx).symm.trans (color j x hy)
    · exact fun i j h hi hj => ⟨w i,w j,tip i hi,tip j hj,hw i j h⟩
  · intro i
    by_cases hi : w i ∈ D
    · exact touchMono (inside i hi).2 (fun _ h => ⟨i,h⟩)
    have ki : k ≠ i := fun e => hi (e ▸ hk)
    exact ⟨w k,w i,⟨k,wk⟩,(hc i).resolve_right (fun h => hi h.1),hw k i ki⟩

end GridTrack.Atlas

-- Minor exclusions within a layer and isolation of a column

namespace GridTrack.Atlas

section

variable {V I L : Type} {G : SimpleGraph V} {H : SimpleGraph I} {k : ℕ}

-- The union of connected regions indexed by a connected set is connected.
lemma apexLift {A : I → Set V} (ha : Regions G A)
    (he : ∀ i j, H.Adj i j → Touch G.Adj (A i) (A j))
    {S : Set I} (hne : S.Nonempty) (hl : Linked H.Adj S) :
    ∃ D : Set V, D.Nonempty ∧ Linked G.Adj D ∧
      (∀ i ∈ S, A i ⊆ D) ∧ (∀ i, i ∉ S → ∀ x ∈ A i, x ∉ D) := by
  let D := {x | ∃ i ∈ S, x ∈ A i}
  have inside : ∀ i ∈ S, A i ⊆ D := fun i hi _ hx => ⟨i,hi,hx⟩
  obtain ⟨i,hi⟩ := hne
  refine ⟨D,(ha.1 i).mono (inside i hi),?_,inside,?_⟩
  · rintro P hp x y ⟨a,ha',hx⟩ ⟨b,hb,hy⟩ hpx
    let Q := fun i => ∀ z ∈ A i, P z
    have within : ∀ u ∈ S, ∀ s ∈ A u, P s → Q u := by
      intro u hu s hs ps t ht
      exact ha.2.1 u P (fun v w hv hw => hp v w (inside u hu hv) (inside u hu hw))
        s t hs ht ps
    have step : ∀ u v, u ∈ S → v ∈ S → H.Adj u v → Q u → Q v := by
      intro u v hu hv e q
      obtain ⟨s,t,hs,ht,est⟩ := he u v e
      exact within v hv t ht (hp s t (inside u hu hs) (inside v hv ht) est (q s hs))
    exact hl Q step a b ha' hb (within a ha' x hx hpx) y hy
  · rintro j hj x hx ⟨t,ht,hx'⟩
    exact hj ((ha.2.2 j t x hx hx').symm ▸ ht)

lemma apexSub {A : I → Set V} (ha : Regions G A) {f : L → I} (hf : Function.Injective f) :
    Regions G (fun j => A (f j)) :=
  ⟨fun j => ha.1 (f j), fun j => ha.2.1 (f j),
    fun i j x hi hj => hf (ha.2.2 (f i) (f j) x hi hj)⟩

lemma apexExtend {A : Fin k → Set V} {D : Set V} (ha : Regions G A)
    (nd : D.Nonempty) (ld : Linked G.Adj D) (dis : ∀ i, ∀ x ∈ A i, x ∉ D) :
    Regions G (Matrix.vecCons D A) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact nd
    | succ j => exact ha.1 j
  · intro i
    cases i using Fin.cases with
    | zero => exact ld
    | succ j => exact ha.2.1 j
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact fun _ _ _ => rfl
      | succ j => exact fun x hx hy => (dis j x hy hx).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact fun x hx hy => (dis i x hx hy).elim
      | succ j => exact fun x hx hy => congrArg Fin.succ (ha.2.2 i j x hx hy)

lemma apexJoin {A : Fin k → Set V} {D : Set V}
    (ha : ∀ i j, i ≠ j → Touch G.Adj (A i) (A j))
    (ht : ∀ i, Touch G.Adj D (A i)) :
    ∀ i j, i ≠ j → Touch G.Adj (Matrix.vecCons D A i) (Matrix.vecCons D A j) := by
  intro i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact fun ne => (ne rfl).elim
    | succ j => exact fun _ => ht j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact fun _ => touchFlip (ht i)
    | succ j => exact fun ne => ha i j (fun e => ne (congrArg Fin.succ e))

lemma apexFar (hc : Linked H.Adj Set.univ) {u a b : I} (adj : H.Adj a b)
    (same : H.dist u a = H.dist u b) : a ≠ u ∧ b ≠ u := by
  constructor
  · intro e
    have ea := (distZero hc u a).mpr e
    have eb := (distZero hc u b).mp (same.symm.trans ea)
    exact adj.ne (e.trans eb.symm)
  · intro e
    have eb := (distZero hc u b).mpr e
    have ea := (distZero hc u a).mp (same.trans eb)
    exact adj.ne (ea.trans e.symm)

-- The lower ball gives one more branch set touching every region in a nonzero layer.
lemma apexLayer (hc : Linked H.Adj Set.univ) {A : I → Set V} (ha : Regions G A)
    (he : ∀ i j, H.Adj i j → Touch G.Adj (A i) (A j))
    {u a b : I} (adj : H.Adj a b) (same : H.dist u a = H.dist u b) :
    ∃ D : Set V, D.Nonempty ∧ Linked G.Adj D ∧
      ∀ w, H.dist u a = H.dist u w → (∀ x ∈ A w, x ∉ D) ∧ Touch G.Adj D (A w) := by
  have nz := (distZero hc u a).not.mpr (apexFar hc adj same).1
  let S := {w | H.dist u w < H.dist u a}
  have hu : u ∈ S := by
    change H.dist u u < H.dist u a
    rw [(distZero hc u u).mpr rfl]
    omega
  have hl : Linked H.Adj S := by
    have eq : S = Zone H S u := by
      ext x
      exact ⟨fun hx => baseZone hc u S x (fun _ h => lt_of_le_of_lt h hx), fun hx => hx.1⟩
    exact eq.symm ▸ zoneLink hu
  obtain ⟨D,nd,ld,sub,dis⟩ := apexLift ha he ⟨u,hu⟩ hl
  refine ⟨D,nd,ld,?_⟩
  intro w ew
  have n : w ≠ u := (distZero hc u w).not.mp (fun e => nz (ew.trans e))
  obtain ⟨t,e,ht⟩ := closer hc u w n
  exact ⟨dis w (not_lt.mpr ew.le),touchMono (he t w e.symm) (sub t (ht.trans_eq ew.symm))⟩

end

lemma apexBounds {V : Type} {G : SimpleGraph V} {r : V} (fr : Frame G r)
    {n : ℕ} (H : SimpleGraph (Fin n)) (u : Fin n) (hc : Linked H.Adj Set.univ)
    (A : Fin n → Set V) (ha : Regions G A)
    (he : ∀ i j, H.Adj i j → Touch G.Adj (A i) (A j)) :
    let E := fun i j => H.Adj i j ∧ H.dist u i = H.dist u j
    (∀ a b c d, E a b → E a c → E a d → E b c → E b d → E c d → False) ∧
    (∀ a b c d e, E a b → E a c → E a d → E a e → E b c → E b d → E b e →
        c ≠ d → c ≠ e → d ≠ e → False) := by
  dsimp only
  constructor
  · intro a b c d ab ac ad bc bd cd
    obtain ⟨D,nd,ld,pos⟩ := apexLayer hc ha he ab.1 ab.2
    let f : Fin 4 → Fin n := ![a,b,c,d]
    have join : ∀ i j, i ≠ j → H.Adj (f i) (f j) := by
      intro i j ne
      have h1 := ab.1
      have h2 := ac.1
      have h3 := ad.1
      have h4 := bc.1
      have h5 := bd.1
      have h6 := cd.1
      fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | assumption
      | apply SimpleGraph.Adj.symm; assumption
    have inj : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact (join i j ne).ne eq
    have lev : ∀ i, H.dist u a = H.dist u (f i) := by
      intro i
      fin_cases i
      · rfl
      · exact ab.2
      · exact ac.2
      · exact ad.2
    have clique : ∀ i j, i ≠ j → Touch G.Adj (A (f i)) (A (f j)) :=
      fun i j ne => he _ _ (join i j ne)
    exact fr.five _ (apexExtend (apexSub ha inj) nd ld (fun i => (pos _ (lev i)).1))
      (apexJoin clique (fun i => (pos _ (lev i)).2))
  · intro a b c d e ab ac ad ae bc bd be cd ce de
    obtain ⟨D,nd,ld,pos⟩ := apexLayer hc ha he ab.1 ab.2
    let f : Fin 2 → Fin n := ![a,b]
    let g : Fin 3 → Fin n := ![c,d,e]
    have inj : Function.Injective f := by
      intro i j eq
      have ne := ab.1.ne
      fin_cases i <;> fin_cases j
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    have inj' : Function.Injective g := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (cd eq).elim
      | exact (cd eq.symm).elim
      | exact (ce eq).elim
      | exact (ce eq.symm).elim
      | exact (de eq).elim
      | exact (de eq.symm).elim
    have cross : ∀ i j, H.Adj (f i) (g j) := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact ac.1
      · exact ad.1
      · exact ae.1
      · exact bc.1
      · exact bd.1
      · exact be.1
    have lev : ∀ i, H.dist u a = H.dist u (f i) := by
      intro i
      fin_cases i
      · rfl
      · exact ab.2
    have lev' : ∀ i, H.dist u a = H.dist u (g i) := by
      intro i
      fin_cases i
      · exact ac.2
      · exact ad.2
      · exact ae.2
    refine fr.bip _ _ (apexExtend (apexSub ha inj) nd ld (fun i => (pos _ (lev i)).1))
      (apexSub ha inj') ?_ ?_
    · intro i j
      cases i using Fin.cases with
      | zero => exact fun x hx hy => (pos _ (lev' j)).1 x hy hx
      | succ i => exact fun x hx hy => (cross i j).ne (ha.2.2 (f i) (g j) x hx hy)
    · intro i j
      cases i using Fin.cases with
      | zero => exact (pos _ (lev' j)).2
      | succ i => exact he _ _ (cross i j)

-- Three ports touching both the opposite region and the root component yield a forbidden minor.
lemma isolatePort {V : Type} {G : SimpleGraph V} {r : V} (fr : Frame G r)
    {n m : ℕ} (H : SimpleGraph (Fin n)) (root : Fin n) (hc : Linked H.Adj Set.univ)
    (A : Fin n → Set V) (ha : Regions G A)
    (he : ∀ i j, H.Adj i j → Touch G.Adj (A i) (A j))
    (B : Fin m → Set V) (hb : Regions G B) (T : Fin m → Fin n)
    (sub : ∀ z, B z ⊆ A (T z))
    (pair : ∀ z w, T z = T w → z ≠ w → Touch G.Adj (B z) (B w))
    (J : SimpleGraph (Fin m)) (hj : ∀ z w, J.Adj z w → Touch G.Adj (B z) (B w))
    (i : Fin m → Fin 3)
    (u v : Fin n) (adj : H.Adj u v) (same : H.dist root u = H.dist root v)
    (full : ∀ l, ∃ z w, T z = u ∧ i z = l ∧ J.Adj z w ∧ T w = v) :
    ∃ z, T z = u ∧ ∀ w, J.Adj z w → T w ∉ Zone H {x | x ≠ u ∧ x ≠ v} root := by
  classical
  let S := {x | x ≠ u ∧ x ≠ v}
  let Z := Zone H S root
  obtain ⟨nu,nv⟩ := apexFar hc adj same
  have hs : root ∈ S := ⟨nu.symm,nv.symm⟩
  have hu : u ∉ Z := fun h => h.1.1 rfl
  have hv : v ∉ Z := fun h => h.1.2 rfl
  obtain ⟨D,nd,ld,cover,away⟩ :=
    apexLift ha he (S := Z) ⟨root,zoneSelf hs⟩ (zoneLink hs)
  have dv : Touch G.Adj D (A v) := by
    obtain ⟨t,e,ht⟩ := closer hc root v nv
    have htZ : t ∈ Z := by
      apply baseZone hc root S t
      intro x hx
      exact ⟨fun h => by subst x; omega, fun h => by subst x; omega⟩
    exact touchMono (he t v e.symm) (cover t htZ)
  choose z w hz iz zw hw using full
  have inj : Function.Injective z := by
    intro a b eq
    exact (iz a).symm.trans ((congrArg i eq).trans (iz b))
  let C := fun a => B (z a)
  have reg : Regions G C := apexSub hb inj
  have ins : ∀ a, C a ⊆ A u := by
    intro a
    exact (hz a) ▸ sub (z a)
  have dis : ∀ a, ∀ x ∈ C a, x ∉ A v :=
    fun a x hx hy => adj.ne (ha.2.2 u v x (ins a hx) hy)
  have clique : ∀ a b, a ≠ b → Touch G.Adj (C a) (C b) :=
    fun a b ne => pair _ _ ((hz a).trans (hz b).symm) (inj.ne ne)
  have linkV : ∀ a, Touch G.Adj (A v) (C a) := by
    intro a
    have subset : B (w a) ⊆ A v := (hw a) ▸ sub (w a)
    exact touchMono (touchFlip (hj _ _ (zw a))) subset
  let P := Matrix.vecCons (A v) C
  have regP : Regions G P := apexExtend reg (ha.1 v) (ha.2.1 v) dis
  have disP : ∀ a, ∀ x ∈ P a, x ∉ D := by
    intro a
    cases a using Fin.cases with
    | zero => exact away v hv
    | succ a => exact fun x hx => away u hu x (ins a hx)
  by_contra bad
  have linkD : ∀ a, Touch G.Adj D (P a) := by
    intro a
    cases a using Fin.cases with
    | zero => exact dv
    | succ a =>
      have out : ∃ y, J.Adj (z a) y ∧ T y ∈ Z := by
        by_contra! no
        exact bad ⟨z a,hz a,no⟩
      obtain ⟨y,e,hy⟩ := out
      exact touchMono (touchFlip (hj _ _ e)) ((sub y).trans (cover _ hy))
  exact fr.five _ (apexExtend regP nd ld disP) (apexJoin (apexJoin clique linkV) linkD)

end GridTrack.Atlas

-- The boundary clique invariant

namespace GridTrack
namespace Atlas

variable {V : Type} {G : SimpleGraph V} {r : V} {D : Set V}
  {W : Finset (Set V)} {o : Set V → ℕ}

def Missing (W : Finset (Set V)) : Set V := {x | ∀ A ∈ W, x ∉ A}

structure Stage (G : SimpleGraph V) (r : V) (W : Finset (Set V)) (o : Set V → ℕ) :
    Prop where
  first : {r} ∈ W
  block : ∀ A ∈ W, Piece G r A
  disj : ∀ A ∈ W, ∀ B ∈ W, ∀ x ∈ A, x ∈ B → A = B
  fresh : ∀ A ∈ W, o A < W.card
  distinct : ∀ A ∈ W, ∀ B ∈ W, o A = o B → A = B
  earlier : ∀ A ∈ W, ∀ B ∈ W, ∀ C ∈ W, Touch G.Adj A B → Touch G.Adj A C →
    o B < o A → o C < o A → B ≠ C → Touch G.Adj B C
  boundary : ∀ D ⊆ Missing W, Linked G.Adj D → ∀ A ∈ W, ∀ B ∈ W,
    Touch G.Adj D A → Touch G.Adj D B → A ≠ B → Touch G.Adj A B

lemma startStage (G : SimpleGraph V) (r : V) :
    Stage G r {{r}} (fun _ => 0) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_singleton.mp hA]
    exact singlePiece G r
  · intro A hA B hB _ _ _
    exact (Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm
  · simp
  · intro A hA B hB _
    exact (Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm
  · intro _ _ _ _ _ _ _ _ h
    exact False.elim (Nat.lt_irrefl _ h)
  · intro _ _ _ A hA B hB _ _ h
    exact False.elim (h ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm))

lemma Stage.regions (st : Stage G r W o) {k : ℕ} (A : Fin k → Set V)
    (ha : ∀ i, A i ∈ W) (hi : Function.Injective A) : Regions G A :=
  ⟨fun i => (st.block _ (ha i)).ne, fun i => (st.block _ (ha i)).link,
    fun i j x hx hy => hi (st.disj _ (ha i) _ (ha j) x hx hy)⟩

lemma findBoundary (fr : Frame G r) (st : Stage G r W o)
    {x : V} (hx : x ∈ Missing W) :
    let D := Zone G (Missing W) x
    ∃ (l : ℕ) (A : Fin l → Set V), 0 < l ∧ l ≤ 3 ∧ Regions G A ∧
      (∀ i j, i ≠ j → Touch G.Adj (A i) (A j)) ∧
      (∀ i, ∀ v ∈ A i, v ∉ D) ∧ (∀ i, Touch G.Adj D (A i)) ∧
      (∀ z ∈ D, ∀ w, G.Adj z w → w ∉ D → ∃ i, w ∈ A i) ∧
      ∀ B ∈ W, Touch G.Adj D B → ∃ i, A i = B := by
  classical
  let D := Zone G (Missing W) x
  let N := W.filter (Touch G.Adj D)
  have hn (B) : B ∈ N ↔ B ∈ W ∧ Touch G.Adj D B := Finset.mem_filter
  have outside (z) (hz : z ∈ D) (w) (e : G.Adj z w) (hw : w ∉ D) :
      ∃ B ∈ N, w ∈ B := by
    by_contra none
    apply hw
    refine zoneStep hz ?_ e
    intro B hB hb
    exact none ⟨B, (hn B).mpr ⟨hB, z, w, hz, hb, e⟩, hb⟩
  have hne : N.Nonempty := by
    by_contra empty
    have hstep : ∀ a b, a ∈ Set.univ → b ∈ Set.univ → G.Adj a b → a ∈ D → b ∈ D := by
      intro a b _ _ e ha
      by_contra hb
      obtain ⟨B, hB, _⟩ := outside a ha b e hb
      exact empty ⟨B, hB⟩
    have hr : r ∈ D := fr.conn (fun a => a ∈ D) hstep x r trivial trivial (zoneSelf hx)
    exact hr.1 _ st.first rfl
  let A := fun i : Fin N.card => (N.equivFin.symm i).val
  have ha (i) : A i ∈ W ∧ Touch G.Adj D (A i) :=
    (hn _).mp (N.equivFin.symm i).property
  have hi : Function.Injective A :=
    fun _ _ h => N.equivFin.symm.injective (Subtype.ext h)
  have hsur (B) (hB : B ∈ N) : ∃ i, A i = B := by
    refine ⟨N.equivFin ⟨B, hB⟩, ?_⟩
    simp [A]
  have hr := st.regions A (fun i => (ha i).1) hi
  have clique (i j) (ne : i ≠ j) : Touch G.Adj (A i) (A j) :=
    st.boundary D (fun _ h => h.1) (zoneLink hx) _ (ha i).1 _ (ha j).1
      (ha i).2 (ha j).2 (fun e => ne (hi e))
  have avoid (i) (v) (hv : v ∈ A i) (h : v ∈ D) : False :=
    h.1 _ (ha i).1 hv
  have small : N.card ≤ 3 := by
    by_contra h
    let t := Fin.castLEEmb (show 4 ≤ N.card by omega)
    have four := apexSub hr t.injective
    exact fr.five _ (apexExtend four ⟨x, zoneSelf hx⟩ (zoneLink hx) (fun i => avoid (t i)))
      (apexJoin (fun i j ne => clique _ _ (fun e => ne (t.injective e))) (fun i => (ha (t i)).2))
  refine ⟨N.card, A, Finset.card_pos.mpr hne, small, hr, clique, avoid, fun i => (ha i).2,
    ?_, fun B hB ht => hsur B ((hn B).mpr ⟨hB, ht⟩)⟩
  intro z hz w e hw
  obtain ⟨B, hB, hb⟩ := outside z hz w e hw
  obtain ⟨i, rfl⟩ := hsur B hB
  exact ⟨i, hb⟩

end Atlas
end GridTrack

namespace GridTrack
namespace Atlas

variable {V : Type} {G : SimpleGraph V} {r : V}
  {W : Finset (Set V)} {o : Set V → ℕ}

lemma extendStage [DecidableEq (Set V)] (st : Stage G r W o)
    {x : V} (hx : x ∈ Missing W) (U : Set V) (sub : U ⊆ Zone G (Missing W) x)
    (hu : Piece G r U)
    (hit : ∀ B ∈ W, Touch G.Adj (Zone G (Missing W) x) B → Touch G.Adj U B) :
    U ∉ W ∧ ∃ o', Stage G r (insert U W) o' := by
  classical
  obtain ⟨y, hy⟩ := hu.ne
  have out : U ∉ W := fun h => (sub hy).1 _ h hy
  have card := Finset.card_insert_of_notMem out
  let o' := fun A => if A ∈ W then o A else W.card
  have old (A) (hA : A ∈ W) : o' A = o A := if_pos hA
  have newU : o' U = W.card := if_neg out
  have sm (A) (hA : A ∈ W) : o' A < W.card := (old A hA).symm ▸ st.fresh A hA
  have small (A) (hA : A ∈ insert U W) : o' A ≤ W.card := by
    rcases Finset.mem_insert.mp hA with rfl|hA
    · exact newU.le
    · exact (sm A hA).le
  have past (A) (hA : A ∈ insert U W) (hle : o' A < W.card) : A ∈ W := by
    rcases Finset.mem_insert.mp hA with rfl|hA
    · exact False.elim (ne_of_lt hle newU)
    · exact hA
  refine ⟨out, o', Finset.mem_insert_of_mem st.first, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl|hA
    · exact hu
    · exact st.block A hA
  · intro A hA B hB z hz hz'
    rcases Finset.mem_insert.mp hA with rfl|aOld <;> rcases Finset.mem_insert.mp hB with rfl|bOld
    · rfl
    · exact False.elim ((sub hz).1 _ bOld hz')
    · exact False.elim ((sub hz').1 _ aOld hz)
    · exact st.disj _ aOld _ bOld z hz hz'
  · intro A hA
    rw [card]
    exact Nat.lt_succ_of_le (small A hA)
  · intro A hA B hB eq
    rcases Finset.mem_insert.mp hA with rfl|aOld <;> rcases Finset.mem_insert.mp hB with rfl|bOld
    · rfl
    · exact False.elim (ne_of_lt (sm _ bOld) (eq.symm.trans newU))
    · exact False.elim (ne_of_lt (sm _ aOld) (eq.trans newU))
    · exact st.distinct _ aOld _ bOld ((old _ aOld).symm.trans (eq.trans (old _ bOld)))
  · intro A hA B hB C hC e f hn hm ne
    have hb := past B hB (hn.trans_le (small A hA))
    have hc := past C hC (hm.trans_le (small A hA))
    rcases Finset.mem_insert.mp hA with rfl|hA
    · exact st.boundary _ (fun _ h => h.1) (zoneLink hx) B hb C hc
        (touchMono e sub) (touchMono f sub) ne
    · rw [old A hA, old B hb] at hn
      rw [old A hA, old C hc] at hm
      exact st.earlier A hA B hb C hc e f hn hm ne
  · intro D hd hl A hA B hB e f ne
    have hs : D ⊆ Missing W :=
      fun _ h C hC => hd h C (Finset.mem_insert_of_mem hC)
    have incl (h : Touch G.Adj D U) : D ⊆ Zone G (Missing W) x := by
      obtain ⟨a, b, ha, hb, ab⟩ := h
      exact zoneContains (zoneStep (sub hb) (hs ha) ab.symm) ha hs hl
    rcases Finset.mem_insert.mp hA with rfl|aOld <;> rcases Finset.mem_insert.mp hB with rfl|bOld
    · exact False.elim (ne rfl)
    · exact hit _ bOld (touchMono f (incl e))
    · exact touchFlip (hit _ aOld (touchMono e (incl f)))
    · exact st.boundary D hs hl A aOld B bOld e f ne

end Atlas
end GridTrack

-- A partition into tripods with chordal quotient

namespace GridTrack
namespace Atlas

lemma makePartition {V : Type} [Fintype V] {G : SimpleGraph V} {r : V} (fr : Frame G r) :
    ∃ (n : ℕ) (A : Fin n → Set V) (ord : Fin n → ℕ),
      Regions G A ∧ (∀ x, ∃ a, x ∈ A a) ∧ (∀ a, Piece G r (A a)) ∧
      Function.Injective ord ∧
      ∀ a b c, Touch G.Adj (A a) (A b) → Touch G.Adj (A a) (A c) →
        ord b < ord a → ord c < ord a → b ≠ c → Touch G.Adj (A b) (A c) := by
  classical
  let S := Finset.univ.filter (fun W : Finset (Set V) => ∃ o, Stage G r W o)
  have ok (W) : W ∈ S ↔ ∃ o, Stage G r W o := by simp [S]
  obtain ⟨W, hw, hmax⟩ := S.exists_max_image Finset.card
    ⟨{{r}}, (ok _).mpr ⟨_, startStage G r⟩⟩
  obtain ⟨o, st⟩ := (ok W).mp hw
  have cover (x : V) : ∃ B ∈ W, x ∈ B := by
    by_contra hn
    have hx : x ∈ Missing W := fun B hB hb => hn ⟨B, hB, hb⟩
    obtain ⟨l, A, lo, hi, ha, hc, hd, ht, he, hs⟩ := findBoundary fr st hx
    have hroot : r ∉ Zone G (Missing W) x := fun h => h.1 _ st.first rfl
    obtain ⟨U, sub, hu, hit⟩ := takePiece fr ⟨x, zoneSelf hx⟩ (zoneLink hx) hroot
      lo hi A ha hc hd ht he
    obtain ⟨out, v⟩ := extendStage st hx U sub hu (by
      intro B hB hb
      obtain ⟨i, rfl⟩ := hs B hB hb
      exact hit i)
    have bad := hmax (insert U W) ((ok _).mpr v)
    rw [Finset.card_insert_of_notMem out] at bad
    omega
  let A := fun i : Fin W.card => (W.equivFin.symm i).val
  have ha (i) : A i ∈ W := (W.equivFin.symm i).property
  have hi : Function.Injective A := fun _ _ eq => W.equivFin.symm.injective (Subtype.ext eq)
  refine ⟨W.card, A, fun i => o (A i), st.regions A ha hi, ?_,
    fun a => st.block _ (ha a), ?_, ?_⟩
  · intro x
    obtain ⟨B, hB, hb⟩ := cover x
    exact ⟨W.equivFin ⟨B, hB⟩, by simpa [A] using hb⟩
  · intro a b e
    exact hi (st.distinct _ (ha a) _ (ha b) e)
  · intro a b c e f h k ne
    exact st.earlier _ (ha a) _ (ha b) _ (ha c) e f h k (fun m => ne (hi m))

end Atlas
end GridTrack

-- Quotients by tripods and by individual columns

namespace GridTrack.Atlas

lemma twoTouchGraph {V I : Type} (G : SimpleGraph V) (A : I → Set V) :
    ∃ H : SimpleGraph I, ∀ i j, H.Adj i j ↔ i ≠ j ∧ Touch G.Adj (A i) (A j) := by
  let H : SimpleGraph I :=
    ⟨fun i j => i ≠ j ∧ Touch G.Adj (A i) (A j),
      ⟨fun _ _ e => ⟨Ne.symm e.1, touchFlip e.2⟩⟩, ⟨fun _ e => e.1 rfl⟩⟩
  exact ⟨H,fun _ _ => Iff.rfl⟩

lemma twoLiftLinked {V I : Type} {G : SimpleGraph V} (hc : Linked G.Adj Set.univ)
    {A : I → Set V} (ha : Regions G A) (hcov : ∀ x, ∃ a, x ∈ A a)
    {H : SimpleGraph I} (he : ∀ i j, H.Adj i j ↔ i ≠ j ∧ Touch G.Adj (A i) (A j)) :
    Linked H.Adj Set.univ := by
  choose g hg using hcov
  intro P step i j _ _ hi
  obtain ⟨x,hx⟩ := ha.1 i
  obtain ⟨y,hy⟩ := ha.1 j
  have gx := ha.2.2 (g x) i x (hg x) hx
  have gy := ha.2.2 (g y) j y (hg y) hy
  have prop : ∀ u v, u ∈ (Set.univ : Set V) → v ∈ (Set.univ : Set V) →
      G.Adj u v → P (g u) → P (g v) := by
    intro u v _ _ euv pu
    by_cases eq : g u = g v
    · exact eq ▸ pu
    exact step (g u) (g v) (Set.mem_univ _) (Set.mem_univ _)
      ((he _ _).mpr ⟨eq,u,v,hg u,hg v,euv⟩) pu
  have pxy := hc (fun t => P (g t)) prop x y (Set.mem_univ _) (Set.mem_univ _)
  rw [gx,gy] at pxy
  exact pxy hi

lemma twoGraphs {V : Type} {G : SimpleGraph V} {r : V} (hc : Linked G.Adj Set.univ)
    {n : ℕ} (A : Fin n → Set V) (ha : Regions G A) (hcov : ∀ x, ∃ a, x ∈ A a)
    (hp : ∀ a, Piece G r (A a)) :
    ∃ (H : SimpleGraph (Fin n)) (m : ℕ) (B : Fin m → Set V) (J : SimpleGraph (Fin m))
      (T : Fin m → Fin n) (idx : Fin m → Fin 3),
      Linked H.Adj Set.univ ∧
      (∀ i j, H.Adj i j ↔ i ≠ j ∧ Touch G.Adj (A i) (A j)) ∧
      Regions G B ∧ (∀ x, ∃ z, x ∈ B z) ∧
      (∀ z, Set.InjOn (G.dist r) (B z)) ∧ (∀ z, B z ⊆ A (T z)) ∧
      (∀ z w, T z = T w → z ≠ w → Touch G.Adj (B z) (B w)) ∧
      (∀ z w, J.Adj z w ↔ z ≠ w ∧ Touch G.Adj (B z) (B w)) ∧
      (∀ z w, J.Adj z w → T z = T w ∨ H.Adj (T z) (T w)) ∧
      (∀ z w, T z = T w → idx z = idx w → z = w) := by
  classical
  obtain ⟨H,eH⟩ := twoTouchGraph G A
  choose L mem link inj uniq meet using fun a => (hp a).legs
  let I := {a : Fin n × Fin 3 // (L a.1 a.2).Nonempty}
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let T := fun z => (e z).val.1
  let idx := fun z => (e z).val.2
  let B := fun z => L (T z) (idx z)
  have ne : ∀ z, (B z).Nonempty := fun z => (e z).property
  have sub : ∀ z, B z ⊆ A (T z) :=
    fun z x hx => (mem _ _).mpr ⟨idx z,hx⟩
  have ext : ∀ z w, T z = T w → idx z = idx w → z = w := by
    intro z w ht hi
    exact e.injective (Subtype.ext (Prod.ext ht hi))
  have castB : ∀ z w, T z = T w → B w = L (T z) (idx w) := by
    intro z w eq
    rw [eq]
  have reg : Regions G B := by
    refine ⟨ne,fun z => link (T z) (idx z),?_⟩
    intro z w x hx hy
    have h := ha.2.2 _ _ x (sub z hx) (sub w hy)
    rw [castB z w h] at hy
    exact ext _ _ h (uniq (T z) (idx z) (idx w) x hx hy)
  have cover : ∀ x, ∃ z, x ∈ B z := by
    intro x
    obtain ⟨a,hx⟩ := hcov x
    obtain ⟨i,hi⟩ := (mem a x).mp hx
    let y : I := ⟨(a,i),x,hi⟩
    refine ⟨e.symm y,?_⟩
    change x ∈ L (e (e.symm y)).val.1 (e (e.symm y)).val.2
    rw [e.apply_symm_apply]
    exact hi
  have pair : ∀ z w, T z = T w → z ≠ w → Touch G.Adj (B z) (B w) := by
    intro z w h hn
    have hw := ne w
    rw [castB z w h] at hw ⊢
    exact meet (T z) (idx z) (idx w) (fun eq => hn (ext _ _ h eq)) (ne z) hw
  obtain ⟨J,eJ⟩ := twoTouchGraph G B
  refine ⟨H,m,B,J,T,idx,twoLiftLinked hc ha hcov eH,eH,reg,cover,
    fun z => inj (T z) (idx z),sub,pair,eJ,?_,ext⟩
  intro z w adj
  by_cases eq : T z = T w
  · exact Or.inl eq
  obtain ⟨x,y,hx,hy,exy⟩ := ((eJ z w).mp adj).2
  exact Or.inr ((eH _ _).mpr ⟨eq,x,y,sub z hx,sub w hy,exy⟩)

end GridTrack.Atlas

-- A tree of connected bags in a chordal graph

namespace GridTrack
namespace Atlas

variable {V : Type} {H : SimpleGraph V} {ord : V → ℕ}

lemma shellUphill (ho : Function.Injective ord)
    (hch : ∀ a b c, H.Adj a b → H.Adj a c → ord b < ord a → ord c < ord a →
      b ≠ c → H.Adj b c)
    {S : Set V} (hs : Linked H.Adj S) {a : V} (ha : a ∈ S)
    (P : V → Prop) (hp : ∀ x ∈ S, ord x ≤ ord a → P x)
    (ht : ∀ x y, x ∈ S → y ∈ S → H.Adj x y → ord x < ord y → P x → P y) :
    ∀ x ∈ S, P x := by
  let U := fun x => ∀ Q : V → Prop, (∀ z ∈ S, ord z ≤ ord a → Q z) →
    (∀ z w, z ∈ S → w ∈ S → H.Adj z w → ord z < ord w → Q z → Q w) → Q x
  have hbase (x) (hx : x ∈ S) (hl : ord x ≤ ord a) : U x :=
    fun _ h _ => h x hx hl
  have hup (x y) (hx : x ∈ S) (hy : y ∈ S) (e : H.Adj x y) (lt : ord x < ord y)
      (hu : U x) : U y :=
    fun Q h₁ h₂ => h₂ x y hx hy e lt (hu Q h₁ h₂)
  have hdown (x) (hu : U x) : ∀ y ∈ S, H.Adj x y → ord y < ord x → U y := by
    refine (hu (fun z => U z ∧ ∀ w ∈ S, H.Adj z w → ord w < ord z → U w) ?_ ?_).2
    · intro z hz hl
      exact ⟨hbase z hz hl, fun w hw _ h => hbase w hw (h.le.trans hl)⟩
    · intro z w hz hw e l h
      refine ⟨hup z w hz hw e l h.1, ?_⟩
      intro y hy he ly
      by_cases hzy : z = y
      · exact hzy ▸ h.1
      have ezy := hch w z y e.symm he l ly hzy
      rcases lt_or_gt_of_ne (ho.ne hzy) with h' | h'
      · exact hup z y hz hy ezy h' h.1
      · exact h.2 y hy ezy h'
  have step (x y) (hx : x ∈ S) (hy : y ∈ S) (e : H.Adj x y) (hu : U x) : U y := by
    rcases lt_or_gt_of_ne (ho.ne e.ne) with l | l
    · exact hup x y hx hy e l hu
    · exact hdown x hu y hy e l
  intro x hx
  exact (hs U step a x ha hx (hbase a ha le_rfl)) P hp ht

lemma shellLow (ho : Function.Injective ord)
    (hch : ∀ a b c, H.Adj a b → H.Adj a c → ord b < ord a → ord c < ord a →
      b ≠ c → H.Adj b c)
    {S : Set V} (hs : Linked H.Adj S) {a b : V} (hl : ord a < ord b)
    (hab : ¬ H.Adj a b) (hb : b ∉ S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (e : H.Adj a u) (f : H.Adj b v) :
    ∃ z ∈ S, H.Adj b z ∧ ord z < ord b := by
  by_contra hn
  have hhigh (y) (hy : y ∈ insert a S) (ey : H.Adj b y) : ord b < ord y := by
    rcases hy with rfl | hy
    · exact False.elim (hab ey.symm)
    exact (lt_or_gt_of_ne (ho.ne ey.ne)).resolve_right (fun lt => hn ⟨y, hy, ey, lt⟩)
  have hxne (x) (hx : x ∈ insert a S) : x ≠ b := by
    rintro rfl
    rcases hx with h | h
    · exact hl.ne (congrArg ord h.symm)
    · exact hb h
  refine shellUphill ho hch (insertLink hs hu e) (Set.mem_insert a S)
    (fun y => ¬ H.Adj b y) ?_ ?_ v (Or.inr hv) f
  · intro y hy le ey
    exact (lt_trans hl (hhigh y hy ey)).not_ge le
  · intro x y hx hy e' lt hnx ey
    exact hnx (hch y b x ey.symm e'.symm (hhigh y hy ey) lt (hxne x hx).symm)

lemma shellInner {root : V} (hc : Linked H.Adj Set.univ) (k : ℕ) :
    Linked H.Adj {z | H.dist root z < k} := by
  let T := {z | H.dist root z < k}
  have hz (z) (h : z ∈ T) : z ∈ Zone H T root :=
    baseZone hc root T z (fun _ le => lt_of_le_of_lt le h)
  intro P hp a b ha hb hpa
  have hr : root ∈ T := by
    change H.dist root root < k
    rw [(distZero hc root root).mpr rfl]
    exact lt_of_le_of_lt (Nat.zero_le _) ha
  exact (zoneTrans (zoneFlip hr (hz a ha)) (hz b hb)).2 P hp hpa

lemma shellClique (hc : Linked H.Adj Set.univ) (root : V) (ho : Function.Injective ord)
    (hch : ∀ a b c, H.Adj a b → H.Adj a c → ord b < ord a → ord c < ord a →
      b ≠ c → H.Adj b c)
    {S : Set V} (hs : Linked H.Adj S) {a b u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (e : H.Adj a u) (f : H.Adj b v)
    (hlevel : ∀ z ∈ S, H.dist root z = H.dist root u)
    (h₁ : H.dist root a < H.dist root u) (h₂ : H.dist root b < H.dist root v)
    (hne : a ≠ b) : H.Adj a b := by
  have h₃ := hlevel v hv
  have h₄ := edgeDist root e
  have h₅ := edgeDist root f
  have hd : H.dist root a = H.dist root b := by omega
  have hnr : a ≠ root := by
    intro he
    have hz := (distZero hc root a).mpr he
    exact hne (he.trans ((distZero hc root b).mp (hd.symm.trans hz)).symm)
  have hnr' : b ≠ root := fun he =>
    hnr ((distZero hc root a).mp (hd.trans ((distZero hc root b).mpr he)))
  obtain ⟨x, ex, hx⟩ := closer hc root a hnr
  obtain ⟨y, ey, hy⟩ := closer hc root b hnr'
  let T := {z | H.dist root z < H.dist root a}
  have ht : Linked H.Adj T := shellInner hc _
  have hxt : x ∈ T := hx
  have hyt : y ∈ T := lt_of_lt_of_eq hy hd.symm
  have has : a ∉ S := by
    intro h
    exact h₁.ne (hlevel a h)
  have hbs : b ∉ S := by
    intro h
    exact h₂.ne ((hlevel b h).trans h₃.symm)
  have hat : a ∉ T := lt_irrefl (H.dist root a)
  have hbt : b ∉ T := hd.symm.not_lt
  have hout {z w} (hz : z ∈ S) (hw : w ∈ T) :
      z ≠ w ∧ ¬ H.Adj z w := by
    have hz' := hlevel z hz
    change H.dist root w < H.dist root a at hw
    constructor
    · rintro rfl
      omega
    · intro he
      have := edgeDist root he
      omega
  by_contra h
  rcases lt_or_gt_of_ne (ho.ne hne) with l | l
  · obtain ⟨z, hz, ez, lz⟩ := shellLow ho hch hs l h hbs hu hv e f
    obtain ⟨w, hw, ew, lw⟩ := shellLow ho hch ht l h hbt hxt hyt ex ey
    exact (hout hz hw).2 (hch b z w ez ew lz lw (hout hz hw).1)
  · have h' : ¬ H.Adj b a := fun e' => h e'.symm
    obtain ⟨z, hz, ez, lz⟩ := shellLow ho hch hs l h' has hv hu f e
    obtain ⟨w, hw, ew, lw⟩ := shellLow ho hch ht l h' hat hyt hxt ey ex
    exact (hout hz hw).2 (hch a z w ez ew lz lw (hout hz hw).1)

lemma chordalBags {r : ℕ} (H : SimpleGraph (Fin r)) (root : Fin r)
    (hc : Linked H.Adj Set.univ)
    (ord : Fin r → ℕ) (ho : Function.Injective ord)
    (hch : ∀ a b c, H.Adj a b → H.Adj a c → ord b < ord a → ord c < ord a →
      b ≠ c → H.Adj b c) :
    ∃ b p : Fin r → Fin r,
      (∀ u, H.dist root (b u) = H.dist root u) ∧
      (∀ i, 0 < H.dist root i → H.dist root (p i) < H.dist root i) ∧
      (∀ i, Linked H.Adj {u | b u = i}) ∧
      (∀ u v, H.Adj u v → b u = b v ∨
        (0 < H.dist root (b v) ∧ p (b v) = b u) ∨
        (0 < H.dist root (b u) ∧ p (b u) = b v)) ∧
      ∀ u v x y, H.Adj u v → H.Adj x y → b v = b y →
        H.dist root u < H.dist root v → H.dist root x < H.dist root y →
        u ≠ x → H.Adj u x := by
  classical
  let C := fun u => Zone H {x | H.dist root x = H.dist root u} u
  have hself (u) : u ∈ C u := zoneSelf rfl
  have hconn (u) : Linked H.Adj (C u) := zoneLink rfl
  have hdist (u v) (hv : v ∈ C u) : H.dist root v = H.dist root u := hv.1
  have hC (u v) (hv : v ∈ C u) : C v = C u := by
    have hv' : C v = Zone H {x | H.dist root x = H.dist root u} v := by
      unfold C
      rw [hdist u v hv]
    rw [hv']
    have hu := zoneFlip (show u ∈ {x | H.dist root x = H.dist root u} from rfl) hv
    exact Set.Subset.antisymm (fun _ h => zoneTrans hv h) (fun _ h => zoneTrans hu h)
  have hkey (U : Set (Fin r)) : ∃ z, U.Nonempty → z ∈ U := by
    by_cases h : U.Nonempty
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨root, fun hh => False.elim (h hh)⟩
  choose key hkey' using hkey
  let b := fun u => key (C u)
  have hb (u) : b u ∈ C u := hkey' (C u) ⟨u, hself u⟩
  have hbd (u) : H.dist root (b u) = H.dist root u := hdist u _ (hb u)
  have hbc (u v) (hv : v ∈ C u) : b v = b u := congrArg key (hC u v hv)
  have hbe (u v) (he : b u = b v) : v ∈ C u := by
    rw [← hC u _ (hb u), he, hC v _ (hb v)]
    exact hself v
  have hsame (u v) (e : H.Adj u v) (h : H.dist root u = H.dist root v) :
      b u = b v := hbc v u (zoneStep (hself v) h e.symm)
  have hparent (i) : ∃ z, 0 < H.dist root i → H.Adj z i ∧ H.dist root z < H.dist root i := by
    by_cases h : i = root
    · exact ⟨root, fun hp => False.elim (hp.ne' ((distZero hc root i).mpr h))⟩
    obtain ⟨z, ez, hz⟩ := closer hc root i h
    exact ⟨z, fun _ => ⟨ez.symm, hz⟩⟩
  choose pred hp using hparent
  let p := fun i => b (pred i)
  have hprev (u v x y) (e : H.Adj u v) (f : H.Adj x y) (h : b v = b y)
      (hu : H.dist root u < H.dist root v) (hx : H.dist root x < H.dist root y)
      (hne : u ≠ x) : H.Adj u x :=
    shellClique hc root ho hch (hconn v) (hself v) (hbe v y h) e f (hdist v) hu hx hne
  have hup (u v) (e : H.Adj u v) (h : H.dist root u < H.dist root v) :
      0 < H.dist root (b v) ∧ p (b v) = b u := by
    have hd := hbd v
    have hpos : 0 < H.dist root (b v) := by omega
    obtain ⟨ef, hf⟩ := hp (b v) hpos
    refine ⟨hpos, ?_⟩
    by_cases he : pred (b v) = u
    · exact congrArg b he
    have ha := hprev _ _ _ _ ef e (hbc v _ (hb v)) hf h he
    have h₁ := edgeDist root ef
    have h₂ := edgeDist root e
    exact hsame _ _ ha (by omega)
  refine ⟨b, p, hbd, ?_, ?_, ?_, hprev⟩
  · intro i hi
    exact lt_of_eq_of_lt (hbd (pred i)) (hp i hi).2
  · intro i P h x y hx hy hpx
    change b x = i at hx
    change b y = i at hy
    have hy' := hbe x y (hx.trans hy.symm)
    exact hconn x P (fun u v hu hv =>
      h u v ((hbc x u hu).trans hx) ((hbc x v hv).trans hx)) x y (hself x) hy' hpx
  · intro u v e
    rcases lt_trichotomy (H.dist root u) (H.dist root v) with h | h | h
    · exact Or.inr (Or.inl (hup u v e h))
    · exact Or.inl (hsame u v e h)
    · exact Or.inr (Or.inr (hup v u e.symm h))

end Atlas
end GridTrack

-- Ordering tracks and wrapping layers modulo three

namespace GridTrack.Layout

lemma rankPerm {n : ℕ} {β : Type} [LinearOrder β] (f : Fin n → β)
    (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j, σ i < σ j ↔ f i < f j := by
  let e := Equiv.ofInjective f hf
  let _ := Fintype.ofEquiv (Fin n) e
  let o := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin n))
  exact ⟨e.trans o.symm.toEquiv, fun i j => o.symm.lt_iff_lt⟩

lemma layoutOfKeys {n k : ℕ} {G : SimpleGraph (Fin n)}
    {α β : Type} [Fintype α] [LinearOrder β]
    (c : Fin n → α) (p : Fin n → β) (size : Fintype.card α ≤ k)
    (hi : ∀ u v, c u = c v → p u = p v → u = v)
    (hp : ∀ u v, G.Adj u v → c u ≠ c v)
    (hx : ∀ u v x y, G.Adj u v → G.Adj x y → c u = c x → c v = c y →
      p u < p x → p y < p v → False) : HasTrackLayout G k := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin k) by simpa only [Fintype.card_fin] using size)
  let f := fun u => toLex (p u, u)
  have hf : Function.Injective f := by
    intro i j hij
    exact congrArg Prod.snd (toLex_inj.mp hij)
  obtain ⟨σ, hs⟩ := rankPerm f hf
  have ord : ∀ i j, c i = c j → σ i < σ j → p i < p j := by
    intro i j h hlt
    rcases Prod.Lex.lt_iff.mp ((hs i j).mp hlt) with h' | ⟨he, _⟩
    · exact h'
    · exact False.elim ((ne_of_lt hlt) (congrArg σ (hi i j h he)))
  refine ⟨fun u => a (c u), σ, fun u v huv he => hp u v huv (a.injective he), ?_⟩
  intro u v x y huv hxy hux hvy h1 h2
  have h3 : c u = c x := a.injective hux
  have h4 : c v = c y := a.injective hvy
  exact hx u v x y huv hxy h3 h4 (ord u x h3 h1) (ord y v h4.symm h2)

lemma wrapLayers {n k : ℕ} {G : SimpleGraph (Fin n)}
    {α β : Type} [Fintype α] [LinearOrder β]
    (d : Fin n → ℕ) (c : Fin n → α) (p : Fin n → β)
    (size : 3 * Fintype.card α ≤ k)
    (span : ∀ u v, G.Adj u v → d u ≤ d v + 1 ∧ d v ≤ d u + 1)
    (hi : ∀ u v, d u = d v → c u = c v → p u = p v → u = v)
    (hp : ∀ u v, G.Adj u v → d u = d v → c u ≠ c v)
    (hx : ∀ u v x y, G.Adj u v → G.Adj x y → d u = d x → d v = d y →
      c u = c x → c v = c y → p u < p x → p y < p v → False) : HasTrackLayout G k := by
  let r : Fin n → Fin 3 := fun u => ⟨d u % 3, Nat.mod_lt _ (by decide)⟩
  have hr : ∀ u v, r u = r v → d u % 3 = d v % 3 := fun _ _ h => congrArg Fin.val h
  apply layoutOfKeys (fun u => (r u, c u)) (fun u => toLex (d u, p u))
  · simpa only [Fintype.card_prod, Fintype.card_fin] using size
  · intro u v hc hh
    exact hi u v (congrArg Prod.fst (toLex_inj.mp hh)) (congrArg Prod.snd hc)
      (congrArg Prod.snd (toLex_inj.mp hh))
  · intro u v huv hc
    have hm := hr u v (congrArg Prod.fst hc)
    have ha := span u v huv
    exact hp u v huv (by omega) (congrArg Prod.snd hc)
  · intro u v x y huv hxy hc hc' h1 h2
    have hm := hr u x (congrArg Prod.fst hc)
    have hm' := hr v y (congrArg Prod.fst hc')
    have ha := span u v huv
    have hb := span x y hxy
    have hu : d u < d x ∨ d u = d x ∧ p u < p x := Prod.Lex.lt_iff.mp h1
    have hv : d y < d v ∨ d y = d v ∧ p y < p v := Prod.Lex.lt_iff.mp h2
    have e : d u = d x := by omega
    have e' : d v = d y := by omega
    exact hx u v x y huv hxy e e' (congrArg Prod.snd hc) (congrArg Prod.snd hc')
      ((hu.resolve_left (not_lt_of_ge e.ge)).2) ((hv.resolve_left (not_lt_of_ge e'.le)).2)

lemma layeredLift {n m k s t : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (b : Fin n → Fin m) (d : Fin n → ℕ) (r : Fin n → Fin s)
    (hi : ∀ u v, b u = b v → d u = d v → r u = r v → u = v)
    (ha : ∀ u v, G.Adj u v →
      (b u = b v ∨ H.Adj (b u) (b v)) ∧ d u ≤ d v + 1 ∧ d v ≤ d u + 1)
    (ht : HasTrackLayout H t) (hk : 3 * (t * s) ≤ k) : HasTrackLayout G k := by
  obtain ⟨c, σ, hp, hx⟩ := ht
  apply wrapLayers d (fun u => (c (b u), r u)) (fun u => σ (b u))
  · simpa only [Fintype.card_prod, Fintype.card_fin] using hk
  · exact fun u v h => (ha u v h).2
  · intro u v hd hc hσ
    exact hi u v (σ.injective hσ) hd (congrArg Prod.snd hc)
  · intro u v h hd hc
    rcases (ha u v h).1 with e|e
    · exact h.ne (hi u v e hd (congrArg Prod.snd hc))
    · exact hp _ _ e (congrArg Prod.fst hc)
  · intro u v x y h h' _ _ hc hc' h1 h2
    have e : c (b u) = c (b x) := congrArg Prod.fst hc
    have e' : c (b v) = c (b y) := congrArg Prod.fst hc'
    rcases (ha u v h).1 with uv|uv <;> rcases (ha x y h').1 with xy|xy
    · exact (not_lt_of_ge (le_of_lt h1)) (by simpa only [← uv, ← xy] using h2)
    · exact hp _ _ xy (e.symm.trans ((congrArg c uv).trans e'))
    · exact hp _ _ uv (e.trans ((congrArg c xy).trans e'.symm))
    · exact hx _ _ _ _ uv xy e e' h1 h2

end GridTrack.Layout

-- Ordering each layer without interleaving edges

namespace GridTrack.Layout

section

variable {V : Type} {E : V → V → Prop} {ord p : V → ℕ}

-- An edge with no common neighbor in its interval has a cut crossed by no proper subchord.
-- At an insertion, slide a blocked cut past the new simplicial vertex.
lemma chordGapInd
    (hp : Function.Injective p)
    (ho : Function.Injective ord)
    (sym : ∀ {u v}, E u v → E v u)
    (nc : ∀ {a b c d}, E a c → E b d → p a < p b → p b < p c → p c < p d → False)
    (hch : ∀ {a b c}, E a b → E a c → ord b < ord a → ord c < ord a → b ≠ c → E b c)
    {a b : V} (eab : E a b) (pl : p a < p b)
    (free : ∀ y, E a y → E b y → p a < p y → p y < p b → False)
    (n : ℕ) :
    ∃ k, p a ≤ k ∧ k < p b ∧
      ∀ u v, E u v → ord u < n → ord v < n →
        p a ≤ p u → p u ≤ k → k < p v → p v ≤ p b → p u = p a ∧ p v = p b := by
  classical
  have ordN : ∀ {u v}, p u ≠ p v → ord u ≠ ord v :=
    fun he h => he (congrArg p (ho h))
  have nAB := ordN pl.ne
  induction n with
  | zero => exact ⟨p a,le_rfl,pl,fun _ _ _ _ _ _ _ _ _ => by omega⟩
  | succ n ih =>
    by_cases top : n ≤ ord a ∧ ord b ≤ ord a
    · refine ⟨p a, le_rfl, pl, ?_⟩
      intro u v euv hu hv hau huk hkv hvb
      have e : u = a := hp (by omega)
      subst u
      refine ⟨rfl, ?_⟩
      by_contra ev
      have hne := ordN hkv.ne
      exact free v euv (hch eab euv (by omega) (by omega)
        (fun t => ev (congrArg p t.symm))) hkv (by omega)
    by_cases top' : n ≤ ord b
    · refine ⟨p b - 1, by omega, by omega, ?_⟩
      intro u v euv hu hv hau huk hkv hvb
      have e : v = b := hp (by omega)
      subst v
      refine ⟨?_,rfl⟩
      by_contra eu
      have hne := ordN (by omega : p u ≠ p b)
      exact free u (hch (sym eab) (sym euv) (by omega) (by omega)
        (fun t => eu (congrArg p t.symm))) (sym euv) (by omega) (by omega)
    have ina : ord a < n := by omega
    have inb : ord b < n := by omega
    obtain ⟨k,hak,hkb,hk⟩ := ih
    by_cases hgood : ∀ u v, E u v → ord u < n+1 → ord v < n+1 →
        p a ≤ p u → p u ≤ k → k < p v → p v ≤ p b → p u = p a ∧ p v = p b
    · exact ⟨k,hak,hkb,hgood⟩
    push Not at hgood
    obtain ⟨x,y,exy,hx,hy,hax,hxk,hky,hyb,bad⟩ := hgood
    have hxy : p x < p y := by omega
    have one := ordN hxy.ne
    have maxeq : ord x = n ∨ ord y = n := by
      by_contra! hne
      have eq := hk x y exy (by omega) (by omega) hax hxk hky hyb
      omega
    rcases maxeq with nx|ny
    · have hax' : p a < p x := by
        by_contra! he
        have e : a = x := hp (by omega)
        subst x
        omega
      refine ⟨p x - 1, by omega, by omega, ?_⟩
      intro u v euv hu hv hau huk hkv hvb
      have hux : p u < p x := by omega
      have hnu : ord u < n := by have := ordN hux.ne; omega
      by_cases ev : v = x
      · subst v
        have euy := hch (sym euv) exy (by omega) (by omega)
          (fun t => (show p u ≠ p y by omega) (congrArg p t))
        obtain ⟨eua,eyb⟩ := hk u y euy hnu (by omega) hau (by omega) hky hyb
        have eua' := hp eua
        have eyb' := hp eyb
        subst u y
        exact (free x euv (sym exy) hax' hxy).elim
      have hnv : ord v < n := by
        have ne : ord v ≠ ord x := fun t => ev (ho t)
        omega
      have hly : p y ≤ p v := by
        by_contra! h
        have ne : p v ≠ p x := fun t => ev (hp t)
        exact nc euv exy hux (by omega) h
      exact hk u v euv hnu hnv hau (by omega) (by omega) hvb
    · have hyb' : p y < p b := by
        by_contra! he
        have e : y = b := hp (by omega)
        subst y
        omega
      refine ⟨p y, by omega, hyb', ?_⟩
      intro u v euv hu hv hau huk hkv hvb
      have hnv : ord v < n := by have := ordN hkv.ne; omega
      by_cases eu : u = y
      · subst u
        have exv := hch (sym exy) euv (by omega) (by omega)
          (fun t => (show p x ≠ p v by omega) (congrArg p t))
        obtain ⟨exa,evb⟩ := hk x v exv (by omega) hnv hax hxk (by omega) hvb
        have exa' := hp exa
        have evb' := hp evb
        subst x v
        exact (free y exy (sym euv) hxy hyb').elim
      have hnu : ord u < n := by
        have ne : ord u ≠ ord y := fun t => eu (ho t)
        omega
      have hlx : p u ≤ p x := by
        by_contra! h
        have ne : p u ≠ p y := fun t => eu (hp t)
        exact nc exy euv h (by omega) hkv
      exact hk u v euv hnu hnv hau (by omega) (by omega) hvb

-- Rotate a common neighbor, when present, to the first position.
lemma chordRotate {V : Type} [Fintype V] {E : V → V → Prop} {p : V → ℕ}
    (hp : Function.Injective p)
    (sym : ∀ {u v}, E u v → E v u)
    (nc : ∀ {a b c d}, E a c → E b d → p a < p b → p b < p c → p c < p d → False)
    (z : V) :
    ∃ q : V → ℕ, Function.Injective q ∧
      (∀ {a b c d}, E a c → E b d → q a < q b → q b < q c → q c < q d → False) ∧
      ∀ y, q z ≤ q y := by
  classical
  let m := Finset.univ.sup p + 1
  have hm : ∀ u, p u < m := fun u => Nat.lt_succ_of_le
    (Finset.le_sup (f := p) (Finset.mem_univ u))
  let q := fun u => if p u < p z then p u + m else p u
  have hq : ∀ u, (p u < p z ∧ q u = p u + m) ∨ (p z ≤ p u ∧ q u = p u) := by
    intro u
    dsimp only [q]
    split <;> omega
  refine ⟨q,?_,?_,?_⟩
  · intro a b he
    have ha := hq a
    have hb := hq b
    have ma := hm a
    have mb := hm b
    apply hp
    omega
  · intro a b c d eac ebd hab hbc hcd
    have hc : (p a < p b ∧ p b < p c ∧ p c < p d) ∨
        (p b < p c ∧ p c < p d ∧ p d < p a) ∨
        (p c < p d ∧ p d < p a ∧ p a < p b) ∨
        (p d < p a ∧ p a < p b ∧ p b < p c) := by
      have qa := hq a
      have qb := hq b
      have qc := hq c
      have qd := hq d
      have ma := hm a
      have mb := hm b
      have mc := hm c
      have md := hm d
      omega
    rcases hc with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
    · exact nc eac ebd i j k
    · exact nc ebd (sym eac) i j k
    · exact nc (sym eac) (sym ebd) i j k
    · exact nc (sym ebd) eac i j k
  · intro y
    have hz := hq z
    have hy := hq y
    have mz := hm z
    omega

-- Insert one vertex into a gap visible from every prescribed neighbor.
lemma chordInsert
    (hp : Function.Injective p)
    (nc : ∀ {a b c d}, E a c → E b d → p a < p b → p b < p c → p c < p d → False)
    {x : V} {T : V → Prop} {k : ℕ}
    (fresh : ∀ {u v}, E u v → u ≠ x ∧ v ≠ x)
    (other : ∀ t, T t → t ≠ x)
    (safe : ∀ t, T t → ∀ u v, E u v → p u < p v →
      (p u ≤ k → k < p v → p u ≤ p t ∧ p t ≤ p v) ∧
      (p u < p t → p t < p v → p u ≤ k ∧ k < p v))
    {D : V → V → Prop}
    (sub : ∀ {u v}, D u v → E u v ∨ (u = x ∧ T v) ∨ (v = x ∧ T u)) :
    ∃ q : V → ℕ, Function.Injective q ∧
      ∀ {a b c d}, D a c → D b d → q a < q b → q b < q c → q c < q d → False := by
  classical
  let q := fun u => if u = x then 2*k + 1 else 2*p u
  have xx : q x = 2*k + 1 := if_pos rfl
  have off : ∀ {u}, u ≠ x → q u = 2*p u := fun e => if_neg e
  have keep : ∀ {u v}, u ≠ x → v ≠ x → q u < q v → p u < p v := by
    intro u v hu hv h
    rw [off hu, off hv] at h
    omega
  have test : ∀ {u v t}, E u v → T t → q u < q v →
        (q u < q x → q x < q v → q u ≤ q t ∧ q t ≤ q v) ∧
        (q u < q t → q t < q v → q u ≤ q x ∧ q x ≤ q v) := by
    intro u v t e h l
    obtain ⟨hu,hv⟩ := fresh e
    have hs := safe t h u v e (keep hu hv l)
    rw [off hu,off hv,off (other _ h),xx]
    omega
  refine ⟨q,?_,?_⟩
  · intro u v eq
    by_cases hu : u = x
    · subst u
      by_contra h
      have hv := Ne.symm h
      rw [xx,off hv] at eq
      omega
    by_cases hv : v = x
    · rw [hv,xx,off hu] at eq
      omega
    rw [off hu,off hv] at eq
    exact hp (by omega)
  · intro a b c d ac bd ab bc cd
    rcases sub ac with e|⟨ha,tc⟩|⟨hc,ta⟩
    · rcases sub bd with e'|⟨hb,td⟩|⟨hd,tb⟩
      · obtain ⟨ha,hc⟩ := fresh e
        obtain ⟨hb,hd⟩ := fresh e'
        exact nc e e' (keep ha hb ab) (keep hb hc bc) (keep hc hd cd)
      · subst b
        exact (not_le.mpr cd) ((test e td (ab.trans bc)).1 ab bc).2
      · subst d
        exact (not_le.mpr cd) ((test e tb (ab.trans bc)).2 ab bc).2
    · subst a
      rcases sub bd with e'|⟨hb,_⟩|⟨hd,_⟩
      · exact (not_le.mpr ab) ((test e' tc (bc.trans cd)).2 bc cd).1
      · subst b; omega
      · subst d; omega
    · subst c
      rcases sub bd with e'|⟨hb,_⟩|⟨hd,_⟩
      · exact (not_le.mpr ab) ((test e' ta (bc.trans cd)).1 bc cd).1
      · subst b; omega
      · subst d; omega

lemma chordSafePair [Fintype V]
    (hp : Function.Injective p)
    (ho : Function.Injective ord)
    (sym : ∀ {u v}, E u v → E v u)
    (nc : ∀ {a b c d}, E a c → E b d → p a < p b → p b < p c → p c < p d → False)
    (hch : ∀ {a b c}, E a b → E a c → ord b < ord a → ord c < ord a → b ≠ c → E b c)
    {a b : V} (eab : E a b) (pl : p a < p b)
    (free : ∀ y, E a y → E b y → p a < p y → p y < p b → False) :
    ∃ k, ∀ t, t = a ∨ t = b → ∀ u v, E u v → p u < p v →
      (p u ≤ k → k < p v → p u ≤ p t ∧ p t ≤ p v) ∧
      (p u < p t → p t < p v → p u ≤ k ∧ k < p v) := by
  classical
  let n := Finset.univ.sup ord + 1
  have hn : ∀ u, ord u < n := fun u => Nat.lt_succ_of_le
    (Finset.le_sup (f := ord) (Finset.mem_univ u))
  obtain ⟨k,hak,hkb,hk⟩ := chordGapInd hp ho sym nc hch eab pl free n
  refine ⟨k,?_⟩
  intro t ht u v euv puv
  have he := hk u v euv (hn u) (hn v)
  have l : ¬ (p a < p u ∧ p u < p b ∧ p b < p v) := fun x => nc eab euv x.1 x.2.1 x.2.2
  have r : ¬ (p u < p a ∧ p a < p v ∧ p v < p b) := fun x => nc euv eab x.1 x.2.1 x.2.2
  have g : ¬ (p a ≤ p u ∧ p u ≤ k ∧ k < p v ∧ p v ≤ p b ∧
      (p u ≠ p a ∨ p v ≠ p b)) := by
    rintro ⟨x,y,z,w,r⟩
    have eq := he x y z w
    omega
  rcases ht with ht|ht <;> subst t <;> omega

-- The absence of a fourth clique vertex leaves at most two earlier neighbors.
-- The absence of three common neighbors leaves at least one side of their edge free.
lemma chordPositions [Fintype V]
    (hp : Function.Injective p)
    (ho : Function.Injective ord)
    (sym : ∀ {u v}, E u v → E v u)
    (nc : ∀ {a b c d}, E a c → E b d → p a < p b → p b < p c → p c < p d → False)
    (hch : ∀ {a b c}, E a b → E a c → ord b < ord a → ord c < ord a → b ≠ c → E b c)
    {T : V → Prop}
    (tt : ∀ a b, T a → T b → a ≠ b → E a b)
    (two : ∀ a b c, T a → T b → T c → a ≠ b → a ≠ c → b ≠ c → False)
    (one : ∀ a b, T a → T b → a ≠ b → ∀ y z, E a y → E b y → E a z → E b z → y = z) :
    ∃ (q : V → ℕ) (k : ℕ), Function.Injective q ∧
      (∀ {a b c d}, E a c → E b d → q a < q b → q b < q c → q c < q d → False) ∧
      ∀ t, T t → ∀ u v, E u v → q u < q v →
        (q u ≤ k → k < q v → q u ≤ q t ∧ q t ≤ q v) ∧
        (q u < q t → q t < q v → q u ≤ k ∧ k < q v) := by
  classical
  by_cases existsA : ∃ a, T a
  swap
  · exact ⟨p,0,hp,nc,fun t ht => (existsA ⟨t,ht⟩).elim⟩
  obtain ⟨a,ha⟩ := existsA
  by_cases existsB : ∃ b, T b ∧ a ≠ b
  swap
  · refine ⟨p,p a,hp,nc,?_⟩
    intro t ht u v _ _
    have e : a = t := by
      by_contra h
      exact existsB ⟨t,ht,h⟩
    subst t
    omega
  obtain ⟨b,hb,ne⟩ := existsB
  have hab := tt a b ha hb ne
  have ht : ∀ t, T t → t = a ∨ t = b := by
    intro t h
    by_contra! n
    exact two a b t ha hb h ne n.1.symm n.2.symm
  obtain ⟨q,hq,qn,first⟩ :
      ∃ q : V → ℕ, Function.Injective q ∧
        (∀ {a b c d}, E a c → E b d → q a < q b → q b < q c → q c < q d → False) ∧
        ∀ y, E a y → E b y → ∀ u, q y ≤ q u := by
    by_cases common : ∃ y, E a y ∧ E b y
    · obtain ⟨y,ay,by'⟩ := common
      obtain ⟨q,hq,qn,low⟩ := chordRotate hp sym nc y
      refine ⟨q,hq,qn,?_⟩
      intro z az bz u
      rw [one a b ha hb ne z y az bz ay by']
      exact low u
    · exact ⟨p,hp,nc,fun y ay by' => (common ⟨y,ay,by'⟩).elim⟩
  rcases lt_or_gt_of_ne (hq.ne ne) with l|l
  · obtain ⟨k,ok⟩ := chordSafePair hq ho sym qn hch hab l (by
      intro y e f h _
      exact (not_le.mpr h) (first y e f a))
    exact ⟨q,k,hq,qn,fun t h => ok t (ht t h)⟩
  · obtain ⟨k,ok⟩ := chordSafePair hq ho sym qn hch (sym hab) l (by
      intro y e f h _
      exact (not_le.mpr h) (first y f e b))
    exact ⟨q,k,hq,qn,fun t h => ok t (ht t h).symm⟩

lemma chordalOuterOrder {r : ℕ} (G : SimpleGraph (Fin r)) (ord : Fin r → ℕ)
    (ho : Function.Injective ord)
    (hch : ∀ a b c, G.Adj a b → G.Adj a c → ord b < ord a → ord c < ord a → b ≠ c → G.Adj b c)
    (h4 : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d →
      G.Adj c d → False)
    (h23 : ∀ a b c d e, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj a e →
      G.Adj b c → G.Adj b d → G.Adj b e → c ≠ d → c ≠ e → d ≠ e → False) :
    ∃ σ : Equiv.Perm (Fin r), ∀ a b c d, G.Adj a c → G.Adj b d →
      σ a < σ b → σ b < σ c → σ c < σ d → False := by
  classical
  let D := fun (n : ℕ) (u v : Fin r) => G.Adj u v ∧ ord u < n ∧ ord v < n
  have build : ∀ n, ∃ p : Fin r → ℕ, Function.Injective p ∧
      ∀ {a b c d}, D n a c → D n b d → p a < p b → p b < p c → p c < p d → False := by
    intro n
    induction n with
    | zero =>
      refine ⟨ord,ho,?_⟩
      intro a b c d e
      exact (Nat.not_lt_zero _ e.2.1).elim
    | succ n ih =>
      obtain ⟨p,hp,nc⟩ := ih
      by_cases has : ∃ x, ord x = n
      swap
      · have old : ∀ {u v}, D (n+1) u v → D n u v := by
          rintro u v ⟨e,hu,hv⟩
          have nu : ord u ≠ n := fun eq => has ⟨u,eq⟩
          have nv : ord v ≠ n := fun eq => has ⟨v,eq⟩
          exact ⟨e,by omega,by omega⟩
        exact ⟨p,hp,fun e e' => nc (old e) (old e')⟩
      obtain ⟨x,hx⟩ := has
      let T := fun u => G.Adj x u ∧ ord u < n
      have sym : ∀ {u v}, D n u v → D n v u := fun e => ⟨e.1.symm,e.2.2,e.2.1⟩
      have ch : ∀ {a b c}, D n a b → D n a c → ord b < ord a → ord c < ord a →
          b ≠ c → D n b c := by
        intro a b c e f l l' ne
        exact ⟨hch _ _ _ e.1 f.1 l l' ne,e.2.2,f.2.2⟩
      have tt : ∀ a b, T a → T b → a ≠ b → D n a b := by
        rintro a b ⟨ea,ha⟩ ⟨eb,hb⟩ ne
        exact ⟨hch _ _ _ ea eb (by omega) (by omega) ne, ha, hb⟩
      have two : ∀ a b c, T a → T b → T c → a ≠ b → a ≠ c → b ≠ c → False := by
        intro a b c ta tb tc ab ac bc
        exact h4 x a b c ta.1 tb.1 tc.1 (tt _ _ ta tb ab).1
          (tt _ _ ta tc ac).1 (tt _ _ tb tc bc).1
      have one : ∀ a b, T a → T b → a ≠ b → ∀ y z,
          D n a y → D n b y → D n a z → D n b z → y = z := by
        intro a b ta tb ne y z ay by' az bz
        by_contra neq
        have hy := ay.2.2
        have hz := az.2.2
        exact h23 a b x y z (tt _ _ ta tb ne).1 ta.1.symm ay.1 az.1 tb.1.symm
          by'.1 bz.1 (fun e => by subst y; omega) (fun e => by subst z; omega) neq
      obtain ⟨q,k,hq,qn,safe⟩ :=
        chordPositions (E := D n) (T := T) hp ho sym nc ch tt two one
      have fresh : ∀ {u v}, D n u v → u ≠ x ∧ v ≠ x := by
        rintro u v ⟨_,hu,hv⟩
        exact ⟨fun e => by subst u; omega, fun e => by subst v; omega⟩
      have other : ∀ t, T t → t ≠ x := fun _ h => h.1.ne.symm
      refine chordInsert (E := D n) (D := D (n+1)) hq qn fresh other safe ?_
      rintro u v ⟨e,hu,hv⟩
      have ne := ho.ne e.ne
      by_cases eu : ord u = n
      · have eq := ho (eu.trans hx.symm)
        subst u
        exact Or.inr (Or.inl ⟨rfl,e,by omega⟩)
      by_cases ev : ord v = n
      · have eq := ho (ev.trans hx.symm)
        subst v
        exact Or.inr (Or.inr ⟨rfl,e.symm,by omega⟩)
      exact Or.inl ⟨e,by omega,by omega⟩
  let m := Finset.univ.sup ord + 1
  have hm : ∀ u, ord u < m := fun u => Nat.lt_succ_of_le
    (Finset.le_sup (f := ord) (Finset.mem_univ u))
  obtain ⟨p,hp,nc⟩ := build m
  obtain ⟨σ,hσ⟩ := rankPerm p hp
  refine ⟨σ,?_⟩
  intro a b c d eac ebd hab hbc hcd
  exact nc (a := a) (b := b) (c := c) (d := d) ⟨eac,hm a,hm c⟩ ⟨ebd,hm b,hm d⟩
    ((hσ a b).mp hab) ((hσ b c).mp hbc) ((hσ c d).mp hcd)

end

end GridTrack.Layout

-- Bags and their attachment sets

namespace GridTrack.Atlas

-- Deleting two adjacent vertices on the same layer still leaves each other
-- vertex of that layer connected to the root by a descending path.
lemma bridgeZone {U : Type} {H : SimpleGraph U} {root u v w : U}
    (hc : Linked H.Adj Set.univ) (e : H.Adj u v)
    (hs : H.dist root u = H.dist root v) (hw : H.dist root u = H.dist root w)
    (hwu : w ≠ u) (hwv : w ≠ v) :
    w ∈ Zone H {x | x ≠ u ∧ x ≠ v} root := by
  have nz : w ≠ root := by
    intro h
    exact (apexFar hc e hs).1
      ((distZero hc root u).mp (hw.trans ((distZero hc root w).mpr h)))
  obtain ⟨t,et,ht⟩ := closer hc root w nz
  refine zoneStep (baseZone hc root {x | x ≠ u ∧ x ≠ v} t ?_) ⟨hwu,hwv⟩ et.symm
  intro z hz
  exact ⟨fun he => by subst z; omega, fun he => by subst z; omega⟩

-- Once any third vertex on the layer sees a child bag, the whole child bag
-- lies in the root component after the deletion.
lemma bridgeChildZone {U : Type} {H : SimpleGraph U} {root u v w x y j : U}
    {b : U → U} (hbd : ∀ t, H.dist root (b t) = H.dist root t)
    (hl : Linked H.Adj {t | b t = j}) (hx : b x = j) (hy : b y = j)
    (hs : H.dist root u = H.dist root v) (hw : H.dist root u = H.dist root w)
    (hZ : w ∈ Zone H {t | t ≠ u ∧ t ≠ v} root)
    (e : H.Adj w y) (lt : H.dist root w < H.dist root y) :
    x ∈ Zone H {t | t ≠ u ∧ t ≠ v} root := by
  have hsub : {t | b t = j} ⊆ {t | t ≠ u ∧ t ≠ v} := by
    intro t (ht : b t = j)
    have dd : H.dist root t = H.dist root y :=
      (hbd t).symm.trans ((congrArg (H.dist root) (ht.trans hy.symm)).trans (hbd y))
    exact ⟨fun he => by subst t; omega, fun he => by subst t; omega⟩
  have hY := zoneStep hZ (hsub (show y ∈ {t | b t = j} from hy)) e
  exact zoneContains hY (show y ∈ {t | b t = j} from hy) hsub hl hx

set_option maxHeartbeats 700000 in
lemma portBags {V : Type} {G : SimpleGraph V} {r : V} (fr : Frame G r)
    {n m : ℕ} (H : SimpleGraph (Fin n)) (root : Fin n) (hc : Linked H.Adj Set.univ)
    (ord : Fin n → ℕ) (ho : Function.Injective ord)
    (hch : ∀ a b c, H.Adj a b → H.Adj a c → ord b < ord a → ord c < ord a →
      b ≠ c → H.Adj b c)
    (A : Fin n → Set V) (ha : Regions G A)
    (he : ∀ i j, H.Adj i j → Touch G.Adj (A i) (A j))
    (B : Fin m → Set V) (hb : Regions G B) (T : Fin m → Fin n)
    (sub : ∀ z, B z ⊆ A (T z))
    (pair : ∀ z w, T z = T w → z ≠ w → Touch G.Adj (B z) (B w))
    (J : SimpleGraph (Fin m)) (hj : ∀ z w, J.Adj z w → Touch G.Adj (B z) (B w))
    (hq : ∀ z w, J.Adj z w → T z = T w ∨ H.Adj (T z) (T w))
    (idx : Fin m → Fin 3) (unique : ∀ z w, T z = T w → idx z = idx w → z = w) :
      ∃ (r k : ℕ) (K : SimpleGraph (Fin r)) (T : Fin m → Fin r) (i : Fin m → Fin 3)
        (b : Fin m → Fin k) (d : Fin k → ℕ) (p : Fin k → Fin k),
        (∀ a b c e, K.Adj a c → K.Adj b e → a < b → b < c → c < e → False) ∧
        (∀ z w, T z = T w → i z = i w → z = w) ∧
        (∀ u, 0 < d u → d (p u) < d u) ∧
        (∀ u v, J.Adj u v → b u = b v ∨
          (0 < d (b v) ∧ p (b v) = b u) ∨ (0 < d (b u) ∧ p (b u) = b v)) ∧
        let E := fun z w => b z = b w ∧ J.Adj z w
        let R := fun z w => E z w ∨ ∃ j, 0 < d j ∧ p j = b z ∧ p j = b w ∧
          (∃ v, b v = j ∧ J.Adj z v) ∧ (∃ v, b v = j ∧ J.Adj w v)
        (∀ z w, R z w → T z ≠ T w → K.Adj (T z) (T w)) ∧
        (∀ u v, K.Adj u v →
          (∀ l, ∃ z w, T z = u ∧ i z = l ∧ E z w ∧ T w = v) →
          ∃ z, T z = u ∧ ∀ w, R z w → T w = u ∨ T w = v) := by
  let M : SimpleGraph (Fin n) :=
    { Adj := fun a c => H.Adj a c ∧ H.dist root a = H.dist root c
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hchM (a b c) (ab : M.Adj a b) (ac : M.Adj a c)
      (lb : ord b < ord a) (lc : ord c < ord a) (ne : b ≠ c) : M.Adj b c :=
    ⟨hch a b c ab.1 ac.1 lb lc ne, ab.2.symm.trans ac.2⟩
  obtain ⟨h4,h23⟩ := apexBounds fr H root hc A ha he
  obtain ⟨σ,nc⟩ := GridTrack.Layout.chordalOuterOrder M ord ho hchM h4 h23
  let K := M.comap σ.symm
  obtain ⟨b,p,hbd,hp,hbl,hjump,hprev⟩ := chordalBags H root hc ord ho hch
  let R := fun z w => (b (T z) = b (T w) ∧ J.Adj z w) ∨
    ∃ j, 0 < H.dist root j ∧ p j = b (T z) ∧ p j = b (T w) ∧
      (∃ v, b (T v) = j ∧ J.Adj z v) ∧ (∃ v, b (T v) = j ∧ J.Adj w v)
  have same (z w) (hr : R z w) : H.dist root (T z) = H.dist root (T w) := by
    have eq : b (T z) = b (T w) := by
      rcases hr with e | ⟨_,_,e,f,_⟩
      · exact e.1
      · exact e.symm.trans f
    exact (hbd _).symm.trans ((congrArg (H.dist root) eq).trans (hbd _))
  have child (z x j) (ht : 0 < H.dist root j) (hpz : p j = b (T z))
      (hx : b (T x) = j) (e : J.Adj z x) :
      H.Adj (T z) (T x) ∧ H.dist root (T z) < H.dist root (T x) := by
    have lt : H.dist root (T z) < H.dist root (T x) := by
      rw [← hbd (T z), ← hbd (T x), ← hpz, hx]
      exact hp j ht
    exact ⟨(hq z x e).resolve_left (fun h => lt.ne (congrArg (H.dist root) h)),lt⟩
  refine ⟨n,n,K,fun z => σ (T z),idx,fun z => b (T z),H.dist root,p,
    ?_,fun z w h => unique z w (σ.injective h),hp,?_,?_,?_⟩
  · intro a b c d ac bd ab bc cd
    apply nc (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d) ac bd
    · simpa only [Equiv.apply_symm_apply] using ab
    · simpa only [Equiv.apply_symm_apply] using bc
    · simpa only [Equiv.apply_symm_apply] using cd
  · intro z w e
    rcases hq z w e with eq | f
    · exact Or.inl (congrArg b eq)
    · exact hjump _ _ f
  · intro z w hr ne
    change R z w at hr
    have ht : T z ≠ T w := fun h => ne (congrArg σ h)
    change M.Adj (σ.symm (σ (T z))) (σ.symm (σ (T w)))
    rw [σ.symm_apply_apply,σ.symm_apply_apply]
    refine ⟨?_,same z w hr⟩
    rcases hr with e | ⟨j,htj,hpz,hpw,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    · exact (hq z w e.2).resolve_left ht
    · obtain ⟨f,lx⟩ := child z x j htj hpz hx ex
      obtain ⟨g,ly⟩ := child w y j htj hpw hy ey
      exact hprev _ _ _ _ f g (hx.trans hy.symm) lx ly ht
  · intro u v euv full
    obtain ⟨a,rfl⟩ := σ.surjective u
    obtain ⟨c,rfl⟩ := σ.surjective v
    change M.Adj (σ.symm (σ a)) (σ.symm (σ c)) at euv
    rw [σ.symm_apply_apply,σ.symm_apply_apply] at euv
    have hf (l) : ∃ z w, T z = a ∧ idx z = l ∧ J.Adj z w ∧ T w = c := by
      obtain ⟨z,w,hz,iz,e,hw⟩ := full l
      exact ⟨z,w,σ.injective hz,iz,e.2,σ.injective hw⟩
    obtain ⟨z,hz,hiso⟩ := isolatePort fr H root hc A ha he B hb T sub pair J hj idx
      a c euv.1 euv.2 hf
    refine ⟨z,congrArg σ hz,?_⟩
    intro w hr
    change R z w at hr
    by_cases h1 : T w = a
    · exact Or.inl (congrArg σ h1)
    by_cases h2 : T w = c
    · exact Or.inr (congrArg σ h2)
    have hw : H.dist root a = H.dist root (T w) :=
      (congrArg (H.dist root) hz).symm.trans (same z w hr)
    have hZ := bridgeZone hc euv.1 euv.2 hw h1 h2
    exfalso
    rcases hr with e | ⟨j,htj,_,hpw,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    · exact hiso w e.2 hZ
    · obtain ⟨g,ly⟩ := child w y j htj hpw hy ey
      exact hiso x ex (bridgeChildZone hbd (hbl j) hx hy euv.2 hw hZ g ly)

end GridTrack.Atlas

-- An upward drawing with two kinds of slots for each vertex

namespace GridTrack.Layout

section

variable {A : ℕ → ℕ → Prop} {N : ℕ} {h : ℕ → ℕ}

-- Maximal nonalternating completion on a padded interval, including the empty input.
lemma outerCompletion {r N : ℕ} (K : SimpleGraph (Fin r)) (hr : r ≤ N)
    (hK : ∀ a b c d, K.Adj a c → K.Adj b d → a < b → b < c → c < d → False) :
    ∃ A : ℕ → ℕ → Prop,
      (∀ u v, K.Adj u v → A u.val v.val) ∧
      (∀ {u v}, A u v → A v u) ∧
      (∀ {u v}, A u v → u ≠ v ∧ u ≤ N ∧ v ≤ N) ∧
      (∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False) ∧
      (∀ {a c}, a < c → c ≤ N →
        (∀ {b d}, A b d → a < b → b < c → c < d → False) →
        (∀ {b d}, A b d → b < a → a < d → d < c → False) → A a c) := by
  classical
  let U : Set (ℕ × ℕ) := {p | p.1 < p.2 ∧ p.2 ≤ N}
  let S : Set (ℕ × ℕ) := {p | ∃ u v : Fin r, K.Adj u v ∧ u < v ∧ p = (u.val, v.val)}
  let P : Set (Set (ℕ × ℕ)) := {s | S ⊆ s ∧ s ⊆ U ∧
    ∀ a b c d, (a,c) ∈ s → (b,d) ∈ s → a < b → b < c → c < d → False}
  have uf : U.Finite := by
    apply ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset
    exact fun _ hp => ⟨le_trans (le_of_lt hp.1) hp.2, hp.2⟩
  have pf : P.Finite := uf.powerset.subset (fun _ hp => hp.2.1)
  have sf : S ∈ P := by
    refine ⟨Set.Subset.rfl, ?_, ?_⟩
    · rintro _ ⟨u,v,_,huv,rfl⟩
      exact ⟨huv, le_trans (le_of_lt v.isLt) hr⟩
    · rintro a b c d ⟨u,v,huv,_,e⟩ ⟨w,x,hwx,_,e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact hK u w v x huv hwx
  obtain ⟨M, ⟨sm, mu, nc⟩, hm⟩ := pf.exists_maximal ⟨S, sf⟩
  have bd : ∀ {i j : ℕ}, (i,j) ∈ M → i < j ∧ j ≤ N := fun h => mu h
  let A := fun i j : ℕ => (i,j) ∈ M ∨ (j,i) ∈ M
  have ord : ∀ {i j}, A i j → i < j → (i,j) ∈ M := by
    rintro i j (h|h) hij
    · exact h
    · exact (lt_asymm hij (bd h).1).elim
  refine ⟨A, ?_, fun h => Or.symm h, ?_, ?_, ?_⟩
  · intro u v huv
    rcases lt_or_gt_of_ne huv.ne with e|e
    · exact Or.inl (sm ⟨u,v,huv,e,rfl⟩)
    · exact Or.inr (sm ⟨v,u,huv.symm,e,rfl⟩)
  · rintro u v (h|h) <;> have hb := bd h <;> omega
  · intro a b c d hac hbd hab hbc hcd
    exact nc a b c d (ord hac (hab.trans hbc)) (ord hbd (hbc.trans hcd)) hab hbc hcd
  · intro a c hac hc H J
    have hi : insert (a,c) M ∈ P := by
      refine ⟨sm.trans (Set.subset_insert _ _), Set.insert_subset ⟨hac,hc⟩ mu, ?_⟩
      intro i j k l hik hjl hij hjk hkl
      rcases Set.mem_insert_iff.mp hik with h|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rcases Set.mem_insert_iff.mp hjl with h'|h'
        · exact (ne_of_gt hij) (Prod.mk.inj h').1
        · exact H (Or.inl h') hij hjk hkl
      · rcases Set.mem_insert_iff.mp hjl with h'|h'
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
          exact J (Or.inl h) hij hjk hkl
        · exact nc i j k l h h' hij hjk hkl
    exact Or.inl (hm hi (Set.subset_insert _ _) (Set.mem_insert _ _))


lemma outerSplits
    (bd : ∀ {u v}, A u v → u ≠ v ∧ u ≤ N ∧ v ≤ N)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (mx : ∀ {a c}, a < c → c ≤ N →
        (∀ {b d}, A b d → a < b → b < c → c < d → False) →
        (∀ {b d}, A b d → b < a → a < d → d < c → False) → A a c) :
    ∀ {a b}, A a b → a + 1 < b → ∃ c, a < c ∧ c < b ∧ A a c ∧ A c b := by
  classical
  intro a b hab hg
  have hb := (bd hab).2.2
  have hx : A a (a+1) := mx (by omega) (by omega)
    (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega)
  let c := Nat.findGreatest (A a) (b-1)
  have hac : A a c := Nat.findGreatest_spec (by omega : a+1 ≤ b-1) hx
  have ha : a < c := Nat.le_findGreatest (by omega : a+1 ≤ b-1) hx
  have hb' : c ≤ b-1 := Nat.findGreatest_le _
  have hcb : c < b := by omega
  refine ⟨c, ha, hcb, hac, mx hcb hb ?_ ?_⟩
  · intro i j hij hci hib hbj
    exact nc hab hij (ha.trans hci) hib hbj
  · intro i j hij hic hcj hjb
    rcases lt_trichotomy i a with h|h|h
    · exact nc hij hab h (ha.trans hcj) hjb
    · subst i
      exact Nat.findGreatest_is_greatest hcj (by omega : j ≤ b-1) hij
    · exact nc hac hij h hic hcj

lemma outerCover
    (sym : ∀ {u v}, A u v → A v u)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (hs : ∀ {a b}, A a b → a + 1 < b → ∃ c, a < c ∧ c < b ∧ A a c ∧ A c b)
    {k a b : ℕ} (hab : A a b) (hg : a + 1 < b) (hk : b - a ≤ k)
    (S : Set ℕ) (hi : ∀ u ∈ S, a ≤ u ∧ u ≤ b)
    (cl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → A u v) :
    ∃ x y z, A x y ∧ A x z ∧ A y z ∧ ∀ u ∈ S, u = x ∨ u = y ∨ u = z := by
  classical
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    obtain ⟨c,hac,hcb,eac,ecb⟩ := hs hab hg
    by_cases hj : ∀ u ∈ S, u = a ∨ u = c ∨ u = b
    · exact ⟨a,c,b,eac,hab,ecb,hj⟩
    push Not at hj
    obtain ⟨u,hu,na,nc',nb⟩ := hj
    have hui := hi u hu
    rcases lt_or_gt_of_ne nc' with e|e
    · refine ih eac (by omega) (by omega) ?_
      intro v hv
      refine ⟨(hi v hv).1, ?_⟩
      by_contra! h
      exact nc eac (cl u hu v hv (by omega)) (by omega) e h
    · refine ih ecb (by omega) (by omega) ?_
      intro v hv
      refine ⟨?_, (hi v hv).2⟩
      by_contra! h
      exact nc (sym (cl u hu v hv (by omega))) ecb h e (by omega)

-- Use the upper-envelope insertion heights of Dujmović, Pór and Wood, Track Layouts of Graphs, Lemma 22.
-- Every index strictly inside a chord is above its lower endpoint.
lemma outerHeightsAux
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (hs : ∀ {a b}, A a b → a + 1 < b → ∃ c, a < c ∧ c < b ∧ A a c ∧ A c b)
    {k a b m n : ℕ} (ha : a < b) (hk : b - a ≤ k) (hab : A a b)
    (hn : m ≠ n) (h1 : m ≤ n + 2) (h2 : n ≤ m + 2) :
    ∃ h : ℕ → ℕ, h a = m ∧ h b = n ∧
      ∀ u v, a ≤ u → u < v → v ≤ b → A u v →
        h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2 ∧
        ∀ w, u < w → w < v → min (h u) (h v) < h w := by
  induction k generalizing a b m n with
  | zero => omega
  | succ k ih =>
    by_cases hg : a + 1 < b
    swap
    · refine ⟨fun i => if i = a then m else n, if_pos rfl, if_neg ha.ne', ?_⟩
      intro u v hu huv hv _
      have eu : u = a := by omega
      have ev : v = b := by omega
      subst u v
      simp only [if_neg ha.ne']
      exact ⟨hn,h1,h2,fun _ _ _ => by omega⟩
    obtain ⟨c,hac,hcb,eac,ecb⟩ := hs hab hg
    have hgap : ∃ t : ℕ, min m n < t ∧ m ≠ t ∧ t ≠ n ∧
        m ≤ t + 2 ∧ t ≤ m + 2 ∧ t ≤ n + 2 ∧ n ≤ t + 2 := by
      refine ⟨if m+1 = n ∨ n+1 = m then min m n + 2 else min m n + 1, ?_⟩
      split <;> omega
    obtain ⟨t,ht,hmt,htn,hmt',htm',htn',hnt'⟩ := hgap
    obtain ⟨L,La,Lc,HL⟩ := ih hac (by omega) eac hmt hmt' htm'
    obtain ⟨R,Rc,Rb,HR⟩ := ih hcb (by omega) ecb htn htn' hnt'
    let h := fun i => if i ≤ c then L i else R i
    have left : ∀ {i}, i ≤ c → h i = L i := fun hi => if_pos hi
    have right : ∀ {i}, c ≤ i → h i = R i := by
      intro i hi
      rcases hi.eq_or_lt with hci|hci
      · subst i
        exact (left le_rfl).trans (Lc.trans Rc.symm)
      · exact if_neg (not_le.mpr hci)
    have ham : h a = m := (left hac.le).trans La
    have hbn : h b = n := (right hcb.le).trans Rb
    refine ⟨h,ham,hbn,?_⟩
    intro u v hu huv hv euv
    by_cases hv' : v ≤ c
    · rw [left (huv.le.trans hv'), left hv']
      obtain ⟨h1',h2',h3',h4'⟩ := HL u v hu huv hv' euv
      refine ⟨h1',h2',h3',?_⟩
      intro w hwu hwv
      rw [left (hwv.le.trans hv')]
      exact h4' w hwu hwv
    by_cases hu' : c ≤ u
    · rw [right hu', right (hu'.trans huv.le)]
      obtain ⟨h1',h2',h3',h4'⟩ := HR u v hu' huv hv euv
      refine ⟨h1',h2',h3',?_⟩
      intro w hwu hwv
      rw [right (hu'.trans hwu.le)]
      exact h4' w hwu hwv
    have eu : u = a := by
      by_contra e
      exact nc eac euv (by omega) (by omega) (by omega)
    have ev : v = b := by
      by_contra e
      exact nc euv ecb (by omega) (by omega) (by omega)
    subst u v
    rw [ham,hbn]
    refine ⟨hn,h1,h2,?_⟩
    intro w hw hw'
    rcases lt_trichotomy w c with e|e|e
    · have he := (HL a c le_rfl hac le_rfl eac).2.2.2 w hw e
      rw [left e.le]
      omega
    · subst w
      rwa [left le_rfl,Lc]
    · have he := (HR c b le_rfl hcb le_rfl ecb).2.2.2 w e hw'
      rw [right e.le]
      omega

-- Two distinct lower neighbors at span two would force a chord between equal heights.
lemma outerUniqueAux
    (sym : ∀ {u v}, A u v → A v u)
    (bd : ∀ {u v}, A u v → u ≠ v ∧ u ≤ N ∧ v ≤ N)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (mx : ∀ {a c}, a < c → c ≤ N →
        (∀ {b d}, A b d → a < b → b < c → c < d → False) →
        (∀ {b d}, A b d → b < a → a < d → d < c → False) → A a c)
    (sp : ∀ {u v}, A u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2)
    (vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w)
    {u v w : ℕ} (huv : A u v) (huw : A u w)
    (ev : h u = h v + 2) (ew : h u = h w + 2) (hl : v < w) : False := by
  have hvu : v < u := by
    by_contra! H
    have huv' := (bd huv).1
    have hx := vis huw (by omega : u < v) hl
    omega
  have huw' : u < w := by
    by_contra! H
    have hw := (bd huw).1
    have hx := vis (sym huv) hl (by omega : w < u)
    omega
  have evw : A v w := by
    refine mx hl (bd huw).2.2 ?_ ?_
    · intro b d hbd hvb hbw hwd
      rcases lt_trichotomy b u with t|t|t
      · exact nc (sym huv) hbd hvb t (huw'.trans hwd)
      · subst b
        have hx := vis hbd huw' hwd
        have hy := sp hbd
        omega
      · exact nc huw hbd t hbw hwd
    · intro b d hbd hbv hvd hdw
      rcases lt_trichotomy d u with t|t|t
      · exact nc hbd (sym huv) hbv hvd t
      · subst d
        have hx := vis hbd hbv hvu
        have hy := sp hbd
        omega
      · exact nc hbd huw (hbv.trans hvu) t hdw
  have ne := (sp evw).1
  omega

lemma outerUnique
    (sym : ∀ {u v}, A u v → A v u)
    (bd : ∀ {u v}, A u v → u ≠ v ∧ u ≤ N ∧ v ≤ N)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (mx : ∀ {a c}, a < c → c ≤ N →
        (∀ {b d}, A b d → a < b → b < c → c < d → False) →
        (∀ {b d}, A b d → b < a → a < d → d < c → False) → A a c)
    (sp : ∀ {u v}, A u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2)
    (vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w) :
    ∀ {u v w}, A u v → A u w → h u = h v + 2 → h u = h w + 2 → v = w := by
  intro u v w huv huw ev ew
  rcases lt_trichotomy v w with t|t|t
  · exact (outerUniqueAux sym bd nc mx sp vis huv huw ev ew t).elim
  · exact t
  · exact (outerUniqueAux sym bd nc mx sp vis huw huv ew ev t).elim

-- A moved port stays visible at its new height because of the chord witnessing the move.
lemma outerVisible
    (sym : ∀ {u v}, A u v → A v u)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w)
    {a i u v : ℕ} (ha : h a = i ∨ ∃ z, A a z ∧ h z < i)
    (euv : A u v) (hu : i ≤ h u) (hv : i ≤ h v) (hua : u < a) (hav : a < v) : False := by
  rcases ha with H|⟨z,haz,hz⟩
  · have hw := vis euv hua hav
    omega
  by_cases hut : z < u
  · exact nc (sym haz) euv hut hua hav
  by_cases hvt : v < z
  · exact nc euv haz hua hav hvt
  have e1 : u ≠ z := by intro e; subst z; omega
  have e2 : v ≠ z := by intro e; subst z; omega
  have hw := vis euv (by omega : u < z) (by omega : z < v)
  omega

lemma outerOrdered
    (sym : ∀ {u v}, A u v → A v u)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w)
    {a b c d i : ℕ}
    (ha : i ≤ h a) (hb : i < h b) (hc : i ≤ h c) (hd : i < h d)
    (hab : (A a b ∧ h a = i) ∨ (a = b ∧ ∃ z, A a z ∧ h z < i))
    (hcd : (A c d ∧ h c = i) ∨ (c = d ∧ ∃ z, A c z ∧ h z < i))
    (hac : a < c) : b ≤ d := by
  by_contra! hdb
  have va : h a = i ∨ ∃ z, A a z ∧ h z < i := hab.imp And.right And.right
  have vc : h c = i ∨ ∃ z, A c z ∧ h z < i := hcd.imp And.right And.right
  have hbc : b < c := by
    rcases hab with ⟨e,_⟩|⟨e,_⟩
    · rcases lt_trichotomy b c with l|l|l
      · exact l
      · subst b
        rcases hcd with ⟨_,r⟩|⟨r,_⟩ <;> omega
      · exact (outerVisible sym nc vis vc e ha hb.le hac l).elim
    · omega
  have had : a < d := by
    rcases hcd with ⟨e,_⟩|⟨e,_⟩
    · rcases lt_trichotomy a d with l|l|l
      · exact l
      · subst d
        rcases hab with ⟨_,r⟩|⟨r,_⟩ <;> omega
      · exact (outerVisible sym nc vis va (sym e) hd.le hc l hac).elim
    · omega
  rcases hab with ⟨e1,_⟩|⟨e1,_⟩
  · rcases hcd with ⟨e2,_⟩|⟨e2,_⟩
    · exact nc e1 (sym e2) had hdb hbc
    · omega
  · omega

-- Encode ordinary positions by even ranks and a moved port by the following odd rank.
lemma outerTriangleRows
    (sym : ∀ {u v}, A u v → A v u)
    (sp : ∀ {u v}, A u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2)
    {x y z : ℕ} (exy : A x y) (exz : A x z) (eyz : A y z) :
    ∃ (s : ℕ) (p : ℕ → ℕ),
      (∀ i, s ≤ i → i ≤ s + 2 → h (p i) = i) ∧
      (∀ i j, s ≤ i → i < j → j ≤ s + 2 → A (p i) (p j)) ∧
      ∀ u, u = x ∨ u = y ∨ u = z → s ≤ h u ∧ h u ≤ s + 2 ∧ p (h u) = u := by
  let s := min (h x) (min (h y) (h z))
  let p := fun i => if h x = i then x else if h y = i then y else z
  have hxy := sp exy
  have hxz := sp exz
  have hyz := sp eyz
  have hm : ∀ i, s ≤ i → i ≤ s + 2 → h (p i) = i := by
    intro i hi hi'
    dsimp only [p]
    split
    · assumption
    · split
      · assumption
      · dsimp only [s] at hi hi'
        omega
  refine ⟨s,p,hm,?_,?_⟩
  · intro i j hi hij hj
    have ne : p i ≠ p j := by
      intro e
      have ei := hm i hi (by omega)
      have ej := hm j (by omega) hj
      rw [e, ej] at ei
      omega
    have hp : ∀ k, p k = x ∨ p k = y ∨ p k = z := by
      intro k
      dsimp only [p]
      split
      · exact Or.inl rfl
      · split <;> simp
    rcases hp i with e|e|e <;> rcases hp j with e'|e'|e' <;> rw [e,e'] at ne ⊢
    · exact (ne rfl).elim
    · exact exy
    · exact exz
    · exact sym exy
    · exact (ne rfl).elim
    · exact eyz
    · exact sym exz
    · exact sym eyz
    · exact (ne rfl).elim
  · rintro u (rfl|rfl|rfl)
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [s]; omega
      · dsimp only [s]; omega
      · simp [p]
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [s]; omega
      · dsimp only [s]; omega
      · simp [p, hxy.1]
    · refine ⟨?_, ?_, ?_⟩
      · dsimp only [s]; omega
      · dsimp only [s]; omega
      · simp [p, hxz.1, hyz.1]

lemma outerWindows
    (sym : ∀ {u v}, A u v → A v u)
    (nc : ∀ {a b c d}, A a c → A b d → a < b → b < c → c < d → False)
    (sp : ∀ {u v}, A u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2)
    (vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w) :
    ∃ F : ℕ → (ℕ → ℕ) → Prop,
      (∀ x y z, A x y → A x z → A y z →
        ∃ s f, F s f ∧ ∀ u, u = x ∨ u = y ∨ u = z →
            s ≤ h u ∧ h u ≤ s + 2 ∧ f (h u) = 2 * u) ∧
      (∀ u v, A u v → h u = h v + 2 →
        ∃ f, F (h v) f ∧ f (h v) = 2 * v ∧
          f (h v + 1) = 2 * u + 1 ∧ f (h u) = 2 * u) ∧
      (∀ s f t g, F s f → F t g → ∀ i j, s ≤ i → i ≤ s + 2 → t ≤ i → i ≤ t + 2 →
        s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f i < g i → f j ≤ g j) := by
  let F := fun (s : ℕ) (f : ℕ → ℕ) => ∃ p : ℕ → ℕ,
      (∀ i, s ≤ i → i ≤ s + 2 →
        (h (p i) = i ∧ f i = 2 * p i) ∨ (h (p i) = i+1 ∧ f i = 2 * p i + 1)) ∧
      (∀ i j, s ≤ i → i < j → j ≤ s + 2 →
        (A (p i) (p j) ∧ h (p i) = i) ∨
        (p i = p j ∧ ∃ z, A (p i) z ∧ h z < i))
  have mono : ∀ s f t g, F s f → F t g → ∀ i j,
      s ≤ i → t ≤ i → i < j → j ≤ s + 2 → j ≤ t + 2 → f i < g i → f j ≤ g j := by
    rintro s f t g ⟨p,hp,ap⟩ ⟨q,hq,aq⟩ i j hi hi' hij hj hj' hfg
    have hpi := hp i hi (by omega)
    have hqi := hq i hi' (by omega)
    have hpj := hp j (by omega) hj
    have hqj := hq j (by omega) hj'
    have hac : p i < q i := by
      by_contra! he
      rcases he.eq_or_lt with e|e
      · rw [e] at hqi
        omega
      · omega
    have hb := outerOrdered sym nc vis
      (by omega : i ≤ h (p i)) (by omega : i < h (p j))
      (by omega : i ≤ h (q i)) (by omega : i < h (q j))
      (ap i j hi hij hj) (aq i j hi' hij hj') hac
    rcases hb.eq_or_lt with e|e
    · rw [e] at hpj
      omega
    · omega
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y z exy exz eyz
    obtain ⟨s,p,hp,ep,hc⟩ := outerTriangleRows (A := A) (h := h)
      (x := x) (y := y) (z := z) sym sp exy exz eyz
    refine ⟨s, fun i => 2 * p i, ⟨p, fun i hi hi' => Or.inl ⟨hp i hi hi',rfl⟩, ?_⟩, ?_⟩
    · intro i j hi hij hj
      exact Or.inl ⟨ep i j hi hij hj, hp i hi (by omega)⟩
    · intro u hu
      obtain ⟨h1,h2,h3⟩ := hc u hu
      exact ⟨h1,h2,congrArg (2 * ·) h3⟩
  · intro u v e he
    let p := fun i => if i = h v then v else u
    let f := fun i => if i = h v then 2 * v else if i = h v + 1 then 2 * u + 1 else 2 * u
    have p0 : p (h v) = v := if_pos rfl
    have p1 : p (h v + 1) = u := if_neg (by omega)
    have p2 : p (h u) = u := if_neg (by omega)
    have f0 : f (h v) = 2 * v := if_pos rfl
    have f1 : f (h v + 1) = 2 * u + 1 := by simp [f]
    have f2 : f (h u) = 2 * u := by simp [f, he]
    refine ⟨f,⟨p,?_,?_⟩,f0,f1,f2⟩
    · intro i hi hi'
      rcases (show i = h v ∨ i = h v + 1 ∨ i = h u by omega) with e'|e'|e'
      · rw [e',p0,f0]
        exact Or.inl ⟨rfl,rfl⟩
      · rw [e',p1,f1]
        exact Or.inr ⟨he,rfl⟩
      · rw [e',p2,f2]
        exact Or.inl ⟨rfl,rfl⟩
    · intro i j hi hij hj
      have pj : p j = u := if_neg (by omega)
      rcases (show i = h v ∨ i = h v + 1 by omega) with e'|e'
      · rw [e',p0,pj]
        exact Or.inl ⟨sym e,rfl⟩
      · rw [e',p1,pj]
        exact Or.inr ⟨rfl,v,e,by omega⟩
  · intro s f t g hf hg i j h1 h2 h3 h4 h5 h6 h7 h8 hfg
    rcases lt_trichotomy i j with hij|hij|hij
    · exact mono s f t g hf hg i j h1 h3 hij h6 h8 hfg
    · subst j
      exact hfg.le
    · by_contra! H
      exact (not_le.mpr hfg) (mono t g s f hg hf j i h7 h5 hij h4 h2 H)

lemma outerDrawing :
  ∀ (r : ℕ) (K : SimpleGraph (Fin r)),
    (∀ a b c d, K.Adj a c → K.Adj b d → a < b → b < c → c < d → False) →
    ∃ (h : Fin r → ℕ) (x : Fin r → Bool → ℕ) (F : ℕ → (ℕ → ℕ) → Prop),
      (∀ u v i j, x u i = x v j → u = v ∧ i = j) ∧
      (∀ u v, K.Adj u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2) ∧
      (∀ u v w, K.Adj u v → K.Adj u w → h u = h v + 2 → h u = h w + 2 → v = w) ∧
      (∀ S : Set (Fin r), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → K.Adj u v) →
        ∃ s f, F s f ∧ ∀ u ∈ S, s ≤ h u ∧ h u ≤ s + 2 ∧ f (h u) = x u false) ∧
      (∀ u v, K.Adj u v → h u = h v + 2 →
        ∃ f, F (h v) f ∧ f (h v) = x v false ∧ f (h v + 1) = x u true ∧ f (h u) = x u false) ∧
      (∀ s f t g, F s f → F t g → ∀ i j, s ≤ i → i ≤ s + 2 → t ≤ i → i ≤ t + 2 →
        s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f i < g i → f j ≤ g j) := by
  intro r K hK
  let N := r + 2
  obtain ⟨A, inc, sym, bd, nc, mx⟩ := outerCompletion (N := N) K (by omega) hK
  have hs : ∀ {a b}, A a b → a + 1 < b → ∃ c, a < c ∧ c < b ∧ A a c ∧ A c b :=
    outerSplits bd nc mx
  have h0 : A 0 N := mx (by omega) le_rfl (by
    intro b d e _ _ h
    have hd := (bd e).2.2
    omega) (by intro b d _ _ _ _; omega)
  obtain ⟨h,_,_,ha⟩ := outerHeightsAux nc hs (by omega : 0 < N)
    (by omega : N - 0 ≤ N) h0 (by decide : (0 : ℕ) ≠ 1) (by decide) (by decide)
  have sp : ∀ {u v}, A u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2 := by
    intro u v e
    rcases lt_or_gt_of_ne (bd e).1 with l|l
    · obtain ⟨a,b,c,_⟩ := ha u v (Nat.zero_le _) l (bd e).2.2 e
      exact ⟨a,b,c⟩
    · obtain ⟨a,b,c,_⟩ := ha v u (Nat.zero_le _) l (bd e).2.1 (sym e)
      exact ⟨Ne.symm a,c,b⟩
  have vis : ∀ {u v w}, A u v → u < w → w < v → min (h u) (h v) < h w := by
    intro u v w e hw hw'
    exact (ha u v (Nat.zero_le _) (hw.trans hw') (bd e).2.2 e).2.2.2 w hw hw'
  obtain ⟨F,tri,mid,ord⟩ := outerWindows (A := A) (h := h) sym nc sp vis
  let x := fun (u : Fin r) (i : Bool) => if i then 2*u.val + 1 else 2*u.val
  refine ⟨fun u => h u.val, x, F, ?_, fun u v e => sp (inc u v e), ?_, ?_, ?_, ord⟩
  · intro u v i j e
    cases i <;> cases j <;> simp [x] at e ⊢ <;> omega
  · intro u v w eu ev hv hw
    exact Fin.ext (outerUnique sym bd nc mx sp vis (inc _ _ eu) (inc _ _ ev) hv hw)
  · intro S cl
    let T := Fin.val '' S
    have hT : ∀ u ∈ T, 0 ≤ u ∧ u ≤ N := by
      rintro _ ⟨u,_,rfl⟩
      exact ⟨Nat.zero_le _, by omega⟩
    have cT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → A u v := by
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ ne
      exact inc _ _ (cl _ hu _ hv (fun e => ne (congrArg Fin.val e)))
    obtain ⟨a,b,c,eab,eac,ebc,ht⟩ := outerCover sym nc hs h0 (by omega)
       (by omega : N-0 ≤ N) T hT cT
    obtain ⟨s,f,hf,hc⟩ := tri a b c eab eac ebc
    exact ⟨s,f,hf,fun u hu => hc _ (ht u.val ⟨u,hu,rfl⟩)⟩
  · intro u v e he
    exact mid _ _ (inc _ _ e) he

end

end GridTrack.Layout

-- Track orders for the forest of bags

namespace GridTrack.Layout

lemma forestRec {m : ℕ} {α : Type} (d : Fin m → ℕ) (p : Fin m → Fin m)
    (hd : ∀ u, 0 < d u → d (p u) < d u)
    (z : α) (step : Fin m → α → α) :
    ∃ f : Fin m → α, (∀ u, d u = 0 → f u = z) ∧
      ∀ u, 0 < d u → f u = step u (f (p u)) := by
  let F := fun (x : Fin m) (g : ∀ y : Fin m, (measure d).rel y x → α) =>
    if h : 0 < d x then step x (g (p x) (hd x h)) else z
  let f := (measure d).wf.fix (C := fun _ => α) F
  have eqn (x : Fin m) : f x = if 0 < d x then step x (f (p x)) else z := by
    rw [show f x = _ from (measure d).wf.fix_eq (C := fun _ => α) F x]
    by_cases h : 0 < d x <;> simp only [F, h, ↓reduceDIte, ↓reduceIte]
    rfl
  refine ⟨f, fun u h => ?_, fun u h => ?_⟩
  · rw [eqn u, if_neg (Nat.not_lt.mpr h.le)]
  · rw [eqn u, if_pos h]

lemma twoChoices :
    ∃ g : Fin 4 → Fin 4 → Fin 2 → Fin 4, ∀ a b,
      Function.Injective (g a b) ∧ ∀ i, g a b i ≠ a ∧ g a b i ≠ b := by
  have h : ∀ a b : Fin 4, ∃ x y : Fin 4,
      x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by decide
  choose x y hxy using h
  refine ⟨fun a b i => if i = 0 then x a b else y a b, ?_⟩
  intro a b
  obtain ⟨hne, hxa, hxb, hya, hyb⟩ := hxy a b
  constructor
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne] at he ⊢
  · intro i
    by_cases hi : i = 0 <;> simp [hi, hxa, hxb, hya, hyb]

lemma heightStep (a b c : Fin 4) (h : ℤ)
    (hh : h % 4 = ((a.val : ℤ) + b.val) % 4) (hc : c ≠ a) (hb : c ≠ b) :
    let r := (b.val : ℤ) + c.val
    let k := h + (r - h) % 4 - (if b < c then 0 else 4)
    k % 4 = r % 4 ∧
      ((b < c ∧ h < k ∧ k < h + 4) ∨ (c < b ∧ k < h ∧ h < k + 4)) := by
  dsimp only
  have ne : c.val ≠ a.val := fun e => hc (Fin.ext e)
  have ne' : c.val ≠ b.val := fun e => hb (Fin.ext e)
  split <;> omega

lemma forestPalette {m : ℕ} (d : Fin m → ℕ) (p : Fin m → Fin m)
    (hd : ∀ u, 0 < d u → d (p u) < d u) (a : Fin m → Fin 2) :
    ∃ (c : Fin m → Fin 4) (h : Fin m → ℤ),
      (∀ u v, 0 < d u → 0 < d v → p u = p v → c u = c v → a u = a v) ∧
      ∀ u, 0 < d u →
        (h u % 4 = ((c (p u) : ℕ) + ((c u).val : ℤ)) % 4) ∧
        ((c (p u) < c u ∧ h (p u) < h u ∧ h u < h (p u) + 4) ∨
         (c u < c (p u) ∧ h u < h (p u) ∧ h (p u) < h u + 4)) := by
  obtain ⟨g, hg⟩ := twoChoices
  let step := fun (u : Fin m) (w : Fin 4 × Fin 4 × ℤ) =>
    let b := w.2.1
    let c := g w.1 b (a u)
    let r := (b.val : ℤ) + c.val
    (b, c, w.2.2 + (r - w.2.2) % 4 - (if b < c then 0 else 4))
  obtain ⟨f, root, eqn⟩ := forestRec d p hd ((0, 0, 0) : Fin 4 × Fin 4 × ℤ) step
  have inv (u : Fin m) :
      (f u).2.2 % 4 = (((f u).1.val : ℤ) + (f u).2.1.val) % 4 := by
    induction u using (measure d).wf.induction with
    | h u ih =>
      by_cases h : 0 < d u
      · have hj := ih (p u) (hd u h)
        rw [eqn u h]
        exact (heightStep _ _ _ _ hj
          (((hg _ _).2 (a u)).1) (((hg _ _).2 (a u)).2)).1
      · rw [root u (by omega)]
        rfl
  refine ⟨fun u => (f u).2.1, fun u => (f u).2.2, ?_, ?_⟩
  · intro u v hu hv he hc
    dsimp only at hc
    rw [eqn u hu, eqn v hv, he] at hc
    exact (hg (f (p v)).1 (f (p v)).2.1).1 hc
  · intro u hu
    dsimp only
    rw [eqn u hu]
    exact heightStep (f (p u)).1 (f (p u)).2.1 _ _ (inv (p u))
      (((hg _ _).2 (a u)).1) (((hg _ _).2 (a u)).2)

end GridTrack.Layout

namespace GridTrack.Layout

lemma forestOrder {m : ℕ} (d : Fin m → ℕ) (p : Fin m → Fin m)
    (hd : ∀ u, 0 < d u → d (p u) < d u) (h : Fin m → ℤ) (o : Fin m → ℕ) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ u v, h u < h v → σ u < σ v) ∧
      ∀ u v, 0 < d u → 0 < d v → h u = h v →
        (σ (p u) < σ (p v) ∨ (p u = p v ∧ o u < o v)) → σ u < σ v := by
  let tag := fun (σ : Equiv.Perm (Fin m)) (u : Fin m) =>
    if 0 < d u then (σ (p u)).val.succ else 0
  let key := fun (σ : Equiv.Perm (Fin m)) (u : Fin m) =>
    toLex (h u, toLex (tag σ u, toLex (o u, u)))
  have hi (σ : Equiv.Perm (Fin m)) : Function.Injective (key σ) := by
    intro u v he
    simp only [key, toLex_inj, Prod.mk.injEq] at he
    exact he.2.2.2
  choose U hU using fun σ => rankPerm (key σ) (hi σ)
  have rule (σ : Equiv.Perm (Fin m)) (u v : Fin m) :
      U σ u < U σ v ↔ h u < h v ∨ h u = h v ∧
        (tag σ u < tag σ v ∨ tag σ u = tag σ v ∧
          (o u < o v ∨ o u = o v ∧ u < v)) := by
    simp only [hU, key, Prod.Lex.lt_iff, ofLex_toLex]
  have stable : ∀ n : ℕ, ∀ σ τ : Equiv.Perm (Fin m), ∀ u v, d u ≤ n → d v ≤ n →
      (U^[n+1] σ u < U^[n+1] σ v ↔ U^[n+1] τ u < U^[n+1] τ v) := by
    intro n
    induction n with
    | zero =>
      intro σ τ u v hu hv
      simp only [Function.iterate_succ_apply', rule, tag, if_neg (not_lt.mpr hu),
        if_neg (not_lt.mpr hv)]
    | succ n ih =>
      intro σ τ u v hu hv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' U (n + 1) τ, rule, rule]
      by_cases h1 : 0 < d u
      · by_cases h2 : 0 < d v
        · have hc := ih σ τ (p u) (p v) (by have := hd u h1; omega) (by have := hd v h2; omega)
          simp only [tag, h1, h2, ↓reduceIte, Nat.succ_lt_succ_iff, ← Fin.lt_def,
            Nat.succ.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq, hc]
        · simp [tag, h1, h2]
      · by_cases h2 : 0 < d v <;> simp [tag, h1, h2]
  let n := Finset.univ.sup d
  let σ := U^[n+1] (Equiv.refl (Fin m))
  have fixed (u v : Fin m) : σ u < σ v ↔ U σ u < U σ v := by
    have e := stable n (Equiv.refl (Fin m)) (U (Equiv.refl (Fin m))) u v
      (Finset.le_sup (Finset.mem_univ u)) (Finset.le_sup (Finset.mem_univ v))
    rw [← Function.iterate_succ_apply U (n + 1), Function.iterate_succ_apply' U (n + 1)] at e
    exact e
  refine ⟨σ, ?_, ?_⟩
  · intro u v hlt
    exact (fixed u v).mpr ((rule σ u v).mpr (Or.inl hlt))
  · intro u v hu hv he hh
    apply (fixed u v).mpr
    apply (rule σ u v).mpr
    refine Or.inr ⟨he, ?_⟩
    simp only [tag, hu, hv, ↓reduceIte, Nat.succ_lt_succ_iff, ← Fin.lt_def,
      Nat.succ.injEq, Fin.val_inj, Equiv.apply_eq_iff_eq]
    exact hh.imp_right (fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩)

end GridTrack.Layout

namespace GridTrack.Layout

lemma forestTracks {m : ℕ} (d : Fin m → ℕ) (p : Fin m → Fin m)
    (hd : ∀ u, 0 < d u → d (p u) < d u) (a : Fin m → Fin 2) (o : Fin m → ℕ) :
    ∃ (c : Fin m → Fin 4) (σ : Equiv.Perm (Fin m)),
      (∀ u, 0 < d u → c (p u) ≠ c u) ∧
      (∀ u v, 0 < d u → 0 < d v → p u = p v → c u = c v → a u = a v) ∧
      (∀ u v, 0 < d u → 0 < d v → c (p u) = c (p v) → c u = c v →
        (σ (p u) < σ (p v) ∨ (p u = p v ∧ o u < o v)) → σ u < σ v) ∧
      (∀ u v, 0 < d u → 0 < d v → c (p u) = c v → c u = c (p v) →
        ((σ (p u) ≤ σ v ∧ σ (p v) ≤ σ u) ∨ (σ v ≤ σ (p u) ∧ σ u ≤ σ (p v))) → False) := by
  obtain ⟨c, h, cs, edge⟩ := forestPalette d p hd a
  obtain ⟨σ, hs, tie⟩ := forestOrder d p hd h o
  have le (u v) (huv : σ u ≤ σ v) : h u ≤ h v :=
    le_of_not_gt (fun h' => (not_lt_of_ge huv) (hs v u h'))
  refine ⟨c, σ, ?_, cs, ?_, ?_⟩
  · intro u hu
    rcases (edge _ hu).2 with h1 | h1
    · exact ne_of_lt h1.1
    · exact ne_of_gt h1.1
  · intro u v hu hv hpar hc ho
    have hp : h (p u) ≤ h (p v) :=
      le _ _ (ho.elim le_of_lt (fun he => le_of_eq (congrArg σ he.1)))
    have hu' := edge u hu
    have hv' := edge v hv
    rw [hpar, hc] at hu'
    have huv : h u ≤ h v := by omega
    rcases lt_or_eq_of_le huv with hl|he
    · exact hs _ _ hl
    · exact tie _ _ hu hv he ho
  · intro u v hu hv h1 h2 ho
    have hu' := edge u hu
    have hv' := edge v hv
    rw [h1, h2, add_comm ((c v).val : ℤ)] at hu'
    rcases ho with ho|ho
    · have ha := le _ _ ho.1
      have hb := le _ _ ho.2
      omega
    · have ha := le _ _ ho.1
      have hb := le _ _ ho.2
      omega

end GridTrack.Layout

-- Combining ordered attachments in different bags

namespace GridTrack.Layout

lemma combineBags {n m t : ℕ} {G : SimpleGraph (Fin n)}
    {β : Type} [LinearOrder β] (b : Fin n → Fin m)
    (d : Fin m → ℕ) (p : Fin m → Fin m)
    (hd : ∀ q, 0 < d q → d (p q) < d q)
    (partition : ∀ u v, G.Adj u v → b u = b v ∨
      (0 < d (b v) ∧ p (b v) = b u) ∨ (0 < d (b u) ∧ p (b u) = b v))
    (a : Fin m → Fin 2) (o : Fin m → ℕ)
    (c : Fin n → Fin t) (w : Fin n → β)
    (hi : ∀ u v, b u = b v → c u = c v → w u = w v → u = v)
    (hp : ∀ u v, G.Adj u v → b u = b v → c u ≠ c v)
    (hx : ∀ u v x y, G.Adj u v → G.Adj x y → b u = b v → b x = b y → b u = b x →
      c u = c x → c v = c y → w u < w x → w y < w v → False)
    (hattach : ∀ u v x y, G.Adj u v → G.Adj x y →
      0 < d (b v) → p (b v) = b u → 0 < d (b y) → p (b y) = b x →
      b u = b x → a (b v) = a (b y) → c u = c x → c v = c y →
      w u < w x → o (b v) < o (b y)) :
    HasTrackLayout G (4 * t) := by
  obtain ⟨f, σ, proper, same, forward, backward⟩ := forestTracks d p hd a o
  have intra (u v) (e : G.Adj u v) : f (b u) = f (b v) ↔ b u = b v := by
    refine ⟨fun he => ?_, congrArg f⟩
    rcases partition u v e with h|⟨hdv, heq⟩|⟨hdu, heq⟩
    · exact h
    · exact False.elim (proper _ hdv ((congrArg f heq).trans he))
    · exact False.elim (proper _ hdu ((congrArg f heq).trans he.symm))
  let key := fun u => toLex (σ (b u), w u)
  have keyle (u x) (h : key u < key x) : σ (b u) ≤ σ (b x) :=
    (Prod.Lex.lt_iff.mp h).elim le_of_lt (fun a => le_of_eq a.1)
  have within (u x) (he : b u = b x) (h : key u < key x) : w u < w x :=
    ((Prod.Lex.lt_iff.mp h).resolve_left (not_lt_of_ge (congrArg σ he).ge)).2
  have both (u v x y) (e : G.Adj u v) (e' : G.Adj x y)
      (hv : 0 < d (b v)) (ev : p (b v) = b u)
      (hy : 0 < d (b y)) (ey : p (b y) = b x)
      (fu : f (b u) = f (b x)) (fv : f (b v) = f (b y))
      (cu : c u = c x) (cv : c v = c y)
      (hu : key u < key x) (hw : key y < key v) : False := by
    apply (not_lt_of_ge (keyle y v hw))
    apply forward _ _ hv hy (by rwa [ev, ey]) fv
    rw [ev, ey]
    rcases lt_or_eq_of_le (keyle u x hu) with h|h
    · exact Or.inl h
    · have he := σ.injective h
      have sa := same _ _ hv hy (ev.trans (he.trans ey.symm)) fv
      exact Or.inr ⟨he, hattach u v x y e e' hv ev hy ey he sa cu cv (within _ _ he hu)⟩
  apply layoutOfKeys (fun u => (f (b u), c u)) key
  · simp only [Fintype.card_prod, Fintype.card_fin, le_refl]
  · intro u v hc he
    have e : (σ (b u), w u) = (σ (b v), w v) := toLex_inj.mp he
    exact hi _ _ (σ.injective (congrArg Prod.fst e)) (congrArg Prod.snd hc) (congrArg Prod.snd e)
  · intro u v e hc
    exact hp u v e ((intra _ _ e).mp (congrArg Prod.fst hc)) (congrArg Prod.snd hc)
  · intro u v x y e e' hc hc' hu hw
    have fu : f (b u) = f (b x) := congrArg Prod.fst hc
    have fv : f (b v) = f (b y) := congrArg Prod.fst hc'
    have cu : c u = c x := congrArg Prod.snd hc
    have cv : c v = c y := congrArg Prod.snd hc'
    have h1 := keyle _ _ hu
    have h2 := keyle _ _ hw
    have eqq : b u = b v ↔ b x = b y := by rw [← intra _ _ e, ← intra _ _ e', fu, fv]
    by_cases h : b u = b v
    · have h' := eqq.mp h
      rw [← h, ← h'] at h2
      have he := σ.injective (le_antisymm h1 h2)
      exact hx u v x y e e' h h' he cu cv (within _ _ he hu)
        (within _ _ (h'.symm.trans (he.symm.trans h)) hw)
    rcases (partition u v e).resolve_left h with ⟨hv, ev⟩ | ⟨hv, ev⟩ <;>
      rcases (partition x y e').resolve_left (mt eqq.mpr h) with ⟨hy, ey⟩ | ⟨hy, ey⟩
    · exact both u v x y e e' hv ev hy ey fu fv cu cv hu hw
    · apply backward _ _ hv hy (by rwa [ev]) (by rwa [ey])
      exact Or.inl (by rw [ev, ey]; exact ⟨h1, h2⟩)
    · apply backward _ _ hv hy (by rwa [ev]) (by rwa [ey])
      exact Or.inr (by rw [ev, ey]; exact ⟨h2, h1⟩)
    · exact both y x v u e'.symm e.symm hy ey hv ev fv.symm fu.symm cv.symm cu.symm hw hu

end GridTrack.Layout

-- Moving a free column to the middle of a long edge

namespace GridTrack.Layout

lemma chooseSlots {m r : ℕ} (K : SimpleGraph (Fin r))
    (E R : Fin m → Fin m → Prop) (T : Fin m → Fin r) (i : Fin m → Fin 3)
    (hi : ∀ z w, T z = T w → i z = i w → z = w)
    (clean : ∀ u v, K.Adj u v →
      (∀ l, ∃ z w, T z = u ∧ i z = l ∧ E z w ∧ T w = v) →
      ∃ z, T z = u ∧ ∀ w, R z w → T w = u ∨ T w = v)
    (h : Fin r → ℕ)
    (unique : ∀ u v w, K.Adj u v → K.Adj u w → h u = h v + 2 → h u = h w + 2 → v = w)
    (move : Fin m → Prop)
    (hmove : ∀ z, move z ↔ ∃ v, K.Adj (T z) v ∧ h (T z) = h v + 2 ∧
      ∀ w, R z w → T w = T z ∨ T w = v) :
    ∃ j : Fin m → Fin 3, (∀ z w, T z = T w → j z = j w → z = w) ∧
      ∀ z w, E z w → K.Adj (T z) (T w) → h (T z) = h (T w) + 2 → ¬move z → j z ≠ 2 := by
  have pick (u : Fin r) : ∃ l, ∀ z w, T z = u → i z = l → E z w →
      K.Adj u (T w) → h u = h (T w) + 2 → move z := by
    by_contra! hn
    obtain ⟨a, b, _, _, _, hab, he, _⟩ := hn 0
    have all : ∀ l, ∃ z w, T z = u ∧ i z = l ∧ E z w ∧ T w = T b := by
      intro l
      obtain ⟨z, w, hz, hi', hw, hadj, hh, _⟩ := hn l
      exact ⟨z, w, hz, hi', hw, unique _ _ _ hadj hab hh he⟩
    obtain ⟨z, hz, free⟩ := clean _ _ hab all
    obtain ⟨w, _, hw, hil, _, _, _, bad⟩ := hn (i z)
    have ew := hi _ _ (hw.trans hz.symm) hil
    apply bad
    rw [ew, hmove, hz]
    exact ⟨T b, hab, he, free⟩
  choose k hk using pick
  let j := fun z => Equiv.swap (k (T z)) 2 (i z)
  refine ⟨j, ?_, ?_⟩
  · intro z w ht hj
    apply hi z w ht
    simp only [j, ht, Equiv.apply_eq_iff_eq] at hj
    exact hj
  · intro z w hzw hadj hh stay he
    have eq : i z = k (T z) := (Equiv.swap (k (T z)) 2).injective
      (he.trans (Equiv.swap_apply_left _ _).symm)
    exact stay (hk _ z w rfl eq hzw hadj hh)

lemma movePorts {m r : ℕ} (K : SimpleGraph (Fin r))
    (E R : Fin m → Fin m → Prop) (T : Fin m → Fin r) (i : Fin m → Fin 3)
    (hi : ∀ z w, T z = T w → i z = i w → z = w)
    (es : ∀ z w, E z w → E w z)
    (er : ∀ z w, E z w → R z w)
    (link : ∀ z w, R z w → T z ≠ T w → K.Adj (T z) (T w))
    (clean : ∀ u v, K.Adj u v →
      (∀ l, ∃ z w, T z = u ∧ i z = l ∧ E z w ∧ T w = v) →
      ∃ z, T z = u ∧ ∀ w, R z w → T w = u ∨ T w = v)
    (h : Fin r → ℕ) (x : Fin r → Bool → ℕ) (F : ℕ → (ℕ → ℕ) → Prop)
    (sep : ∀ u v i j, x u i = x v j → u = v ∧ i = j)
    (unique : ∀ u v w, K.Adj u v → K.Adj u w → h u = h v + 2 → h u = h w + 2 → v = w)
    (cover : ∀ S : Set (Fin r), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → K.Adj u v) →
        ∃ s f, F s f ∧ ∀ u ∈ S, s ≤ h u ∧ h u ≤ s + 2 ∧ f (h u) = x u false)
    (mid : ∀ u v, K.Adj u v → h u = h v + 2 →
        ∃ f, F (h v) f ∧ f (h v) = x v false ∧ f (h v + 1) = x u true ∧ f (h u) = x u false) :
    ∃ (Y X : Fin m → ℕ) (j : Fin m → Fin 3),
      (∀ z w, X z = X w → j z = j w → z = w) ∧
      (∀ z w, E z w → Y z = Y w + 2 → j z ≠ 2) ∧
      (∀ S : Set (Fin m), (∀ z ∈ S, ∀ w ∈ S, z ≠ w → R z w) →
        ∃ s f, F s f ∧ ∀ z ∈ S, s ≤ Y z ∧ Y z ≤ s + 2 ∧ f (Y z) = X z) := by
  classical
  let move := fun z => ∃ v, K.Adj (T z) v ∧ h (T z) = h v + 2 ∧
    ∀ w, R z w → T w = T z ∨ T w = v
  obtain ⟨j, ji, js⟩ := chooseSlots K E R T i hi clean h unique move (fun _ => Iff.rfl)
  let Y := fun z => if move z then h (T z) - 1 else h (T z)
  let X := fun z => x (T z) (decide (move z))
  have stayLow (z w : Fin m) (hr : R z w) (lt : h (T z) < h (T w)) : ¬move z := by
    rintro ⟨v, _, he, fr⟩
    rcases fr w hr with eq|eq <;> rw [eq] at lt <;> omega
  refine ⟨Y, X, j, ?_, ?_, ?_⟩
  · intro z w he hj
    exact ji z w (sep _ _ _ _ he).1 hj
  · intro z w he hy
    dsimp only [Y] at hy
    have lt : h (T w) < h (T z) := by split_ifs at hy <;> omega
    rw [if_neg (stayLow w z (er _ _ (es _ _ he)) lt)] at hy
    have hz : ¬move z := by
      intro hm
      rw [if_pos hm] at hy
      obtain ⟨v, _, hv, fr⟩ := hm
      rcases fr w (er _ _ he) with eq|eq <;> rw [eq] at hy <;> omega
    rw [if_neg hz] at hy
    exact js z w he (link z w (er _ _ he) (fun htw => (ne_of_gt lt) (congrArg h htw))) hy hz
  · intro S hS
    by_cases hm : ∃ z ∈ S, move z
    · obtain ⟨z, hz, v, hv, he, fr⟩ := hm
      obtain ⟨f, hf, left, center, right⟩ := mid _ _ hv he
      refine ⟨h v, f, hf, ?_⟩
      intro w hw
      have e : T w = T z ∨ T w = v := by
        by_cases eq : z = w
        · exact Or.inl (congrArg T eq.symm)
        · exact fr w (hS z hz w hw eq)
      rcases e with e|e
      · by_cases hmw : move w
        · simp only [X, Y, if_pos hmw, decide_eq_true hmw, e]
          rw [show h (T z) - 1 = h v + 1 by omega]
          exact ⟨by omega, by omega, center⟩
        · simp only [X, Y, if_neg hmw, decide_eq_false hmw, e]
          exact ⟨by omega, by omega, right⟩
      · have ne : w ≠ z := fun eq => hv.ne ((congrArg T eq.symm).trans e)
        have hmw := stayLow w z (hS w hw z hz ne) (by rw [e]; omega)
        simp only [X, Y, if_neg hmw, decide_eq_false hmw, e]
        exact ⟨le_rfl, by omega, left⟩
    · have hK : ∀ u ∈ T '' S, ∀ v ∈ T '' S, u ≠ v → K.Adj u v := by
        rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
        exact link _ _ (hS z hz w hw (fun eq => he (congrArg T eq))) he
      obtain ⟨s, f, hf, hpos⟩ := cover _ hK
      refine ⟨s, f, hf, ?_⟩
      intro z hz
      have hs : ¬move z := fun hc => hm ⟨z, hz, hc⟩
      simp only [Y, X, if_neg hs, decide_eq_false hs]
      exact hpos _ ⟨z, hz, rfl⟩

end GridTrack.Layout

-- Ordering the windows that contain attachment cliques

namespace GridTrack.Layout

lemma weakRank {k : ℕ} {β : Type} [LinearOrder β] (f : Fin k → β) :
    ∃ o : Fin k → ℕ, ∀ u v, f u < f v → o u < o v := by
  have hi : Function.Injective (fun i => toLex (f i, i)) := by
    intro u v he
    exact congrArg Prod.snd (toLex_inj.mp he)
  obtain ⟨σ, hs⟩ := rankPerm _ hi
  exact ⟨fun u => (σ u).val, fun u v he => (hs u v).mpr (Prod.Lex.lt_iff.mpr (Or.inl he))⟩

lemma labelGap {a b : ℕ} {i j : Fin 3}
    (hc : (3 * a + i.val) % 14 = (3 * b + j.val) % 14) (h : a < b) :
    a + 5 ≤ b ∨ (b = a + 4 ∧ j = 2) := by
  have h2 : (2 : Fin 3).val = 2 := rfl
  have hdiv : (3 * a + i.val) / 14 < (3 * b + j.val) / 14 := by
    have hlt : 3 * a + i.val < 3 * b + j.val := by omega
    omega
  omega

lemma centerIncreasing (s t i : ℕ) (f g : ℕ → ℕ)
    (h : s / 2 = t / 2) (h1 : s ≤ i) (h2 : i ≤ s + 2) (h3 : t ≤ i) (h4 : i ≤ t + 2)
    (hlt : f i < g i)
    (hm : ∀ j, s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f j ≤ g j) :
    let a := 2 * (s / 2) + 1
    f a + f (a+1) < g a + g (a+1) ∨
      (f a + f (a+1) = g a + g (a+1) ∧
        f s + f (s+1) + f (s+2) < g t + g (t+1) + g (t+2)) := by
  intro a
  have ha : a = 2 * (s / 2) + 1 := rfl
  have hA := hm a (by omega) (by omega) (by omega) (by omega)
  have hB := hm (a+1) (by omega) (by omega) (by omega) (by omega)
  by_cases e : s = t
  · subst t
    have hc := hm s le_rfl (by omega) le_rfl (by omega)
    have hd := hm (s+1) (by omega) (by omega) (by omega) (by omega)
    have he := hm (s+2) (by omega) le_rfl (by omega) le_rfl
    rcases (show i = s ∨ i = s+1 ∨ i = s+2 by omega) with rfl'|rfl'|rfl' <;>
      rw [rfl'] at hlt <;> omega
  · rcases (show i = a ∨ i = a+1 by omega) with hi|hi <;> rw [hi] at hlt <;> omega

lemma orderTriangles {k : ℕ} (F : ℕ → (ℕ → ℕ) → Prop)
    (mono : ∀ s f t g, F s f → F t g → ∀ i j, s ≤ i → i ≤ s + 2 → t ≤ i → i ≤ t + 2 →
        s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f i < g i → f j ≤ g j)
    (s : Fin k → ℕ) (f : Fin k → ℕ → ℕ) (hf : ∀ v, F (s v) (f v)) :
    ∃ (a : Fin k → Fin 2) (o : Fin k → ℕ), ∀ u v, a u = a v →
      ∀ m n, s u ≤ m → m ≤ s u + 2 → s v ≤ n → n ≤ s v + 2 →
      ∀ i j : Fin 3, (3 * m + i.val) % 14 = (3 * n + j.val) % 14 →
      (m < n ∨ (m = n ∧ f u m < f v n)) → o u < o v := by
  let a : Fin k → Fin 2 := fun u => ⟨s u / 2 % 2, Nat.mod_lt _ (by decide)⟩
  let center := fun u => 2 * (s u / 2) + 1
  let key := fun u => toLex (s u / 2, toLex
    (f u (center u) + f u (center u + 1), f u (s u) + f u (s u + 1) + f u (s u + 2)))
  obtain ⟨o, ho⟩ := weakRank key
  refine ⟨a, o, ?_⟩
  intro u v ha m n h1 h2 h3 h4 i j he hlt
  have heq : s u / 2 % 2 = s v / 2 % 2 := congrArg Fin.val ha
  have hmn : m ≤ n := hlt.elim le_of_lt (fun z => z.1.le)
  apply ho
  simp only [key, Prod.Lex.lt_iff, ofLex_toLex]
  rcases (show s u / 2 ≤ s v / 2 by omega).lt_or_eq with hs|hs
  · exact Or.inl hs
  refine Or.inr ⟨hs, ?_⟩
  have hlt' : m = n ∧ f u m < f v n := by
    apply hlt.resolve_left
    intro h
    have := labelGap he h
    omega
  obtain ⟨rfl, hi⟩ := hlt'
  have ce : center v = center u := by simp only [center, hs]
  rw [ce]
  exact centerIncreasing _ _ _ _ _ hs h1 h2 h3 h4 hi
    (fun l l1 l2 l3 l4 => mono _ _ _ _ (hf u) (hf v) _ _ h1 h2 h3 h4 l1 l2 l3 l4 hi)

end GridTrack.Layout

-- Fourteen local tracks per bag

namespace GridTrack.Layout

lemma noWrapCross {a b c d : ℕ} {i j k l : Fin 3}
    (h1 : (3 * a + i.val) % 14 = (3 * c + k.val) % 14)
    (h2 : (3 * b + j.val) % 14 = (3 * d + l.val) % 14)
    (h3 : a ≤ c) (h4 : d ≤ b) (h5 : b ≤ a + 2) (h6 : c ≤ d + 2)
    (h7 : b = a + 2 → j ≠ 2) (h8 : c = d + 2 → k ≠ 2) : a = c ∧ b = d := by
  constructor
  · by_contra hn
    have he := labelGap h1 (lt_of_le_of_ne h3 hn)
    have := h8 (by omega)
    omega
  · by_contra hn
    have he := labelGap h2.symm (lt_of_le_of_ne h4 (Ne.symm hn))
    have := h7 (by omega)
    omega

lemma fourteen {m k : ℕ} (J : SimpleGraph (Fin m)) (b : Fin m → Fin k)
    (d : Fin k → ℕ) (p : Fin k → Fin k)
    (hd : ∀ q, 0 < d q → d (p q) < d q)
    (partition : ∀ u v, J.Adj u v → b u = b v ∨
      (0 < d (b v) ∧ p (b v) = b u) ∨ (0 < d (b u) ∧ p (b u) = b v))
    (Y X : Fin m → ℕ) (j : Fin m → Fin 3)
    (hi : ∀ z w, X z = X w → j z = j w → z = w)
    (down : ∀ z w, b z = b w ∧ J.Adj z w → Y z = Y w + 2 → j z ≠ 2)
    (F : ℕ → (ℕ → ℕ) → Prop)
    (mono : ∀ s f t g, F s f → F t g → ∀ i j, s ≤ i → i ≤ s + 2 → t ≤ i → i ≤ t + 2 →
        s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f i < g i → f j ≤ g j)
    (cover : ∀ S : Set (Fin m), (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
        (b z = b w ∧ J.Adj z w) ∨ ∃ r, 0 < d r ∧ p r = b z ∧ p r = b w ∧
          (∃ v, b v = r ∧ J.Adj z v) ∧ (∃ v, b v = r ∧ J.Adj w v)) →
      ∃ s f, F s f ∧ ∀ z ∈ S, s ≤ Y z ∧ Y z ≤ s + 2 ∧ f (Y z) = X z) :
    HasTrackLayout J 56 := by
  let A := fun r => {z | 0 < d r ∧ p r = b z ∧ ∃ v, b v = r ∧ J.Adj z v}
  have att (r : Fin k) : ∃ s f, F s f ∧
      ∀ z ∈ A r, s ≤ Y z ∧ Y z ≤ s + 2 ∧ f (Y z) = X z :=
    cover _ (fun _ h _ h' _ => Or.inr ⟨r, h.1, h.2.1, h'.2.1, h.2.2, h'.2.2⟩)
  choose s f ht using att
  obtain ⟨a, o, ho⟩ := orderTriangles F mono s f (fun r => (ht r).1)
  have pair (z w) (e : J.Adj z w) (hb : b z = b w) :
      ∃ s f, F s f ∧ (s ≤ Y z ∧ Y z ≤ s + 2 ∧ f (Y z) = X z) ∧
                     (s ≤ Y w ∧ Y w ≤ s + 2 ∧ f (Y w) = X w) := by
    obtain ⟨l, g, hg, h⟩ := cover {z, w} (by
      intro u hu v hv hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨hb, e⟩
      · exact Or.inl ⟨hb.symm, e.symm⟩
      · exact False.elim (hne rfl))
    exact ⟨l, g, hg, h z (by simp), h w (by simp)⟩
  let c : Fin m → Fin 14 := fun z => ⟨(3 * Y z + (j z).val) % 14, Nat.mod_lt _ (by decide)⟩
  let key := fun z => toLex (Y z, X z)
  have modE (z w) (h : c z = c w) :
      (3 * Y z + (j z).val) % 14 = (3 * Y w + (j w).val) % 14 := congrArg Fin.val h
  have uniq (z w) (he : Y z = Y w) (hx : X z = X w) (hc : c z = c w) : z = w := by
    apply hi z w hx
    have m' := modE _ _ hc
    rw [he] at m'
    have hdv : (3 * Y w + (j z).val) / 14 = (3 * Y w + (j w).val) / 14 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h <;> omega
    omega
  apply combineBags (G := J) b d p hd partition a o c key
  · intro u v _ hc he
    obtain ⟨h1, h2⟩ := Prod.mk.inj (toLex_inj.mp he)
    exact uniq u v h1 h2 hc
  · intro u v huv hb hc
    obtain ⟨l, g, _, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := pair _ _ huv hb
    have he : Y u = Y v := by
      rcases lt_trichotomy (Y u) (Y v) with h|h|h
      · have := labelGap (modE _ _ hc) h
        omega
      · exact h
      · have := labelGap (modE _ _ hc.symm) h
        omega
    exact huv.ne (uniq _ _ he (by rw [← h3, ← h6, he]) hc)
  · intro u v x y e e' hb hb' _ hc hc' hu hv
    obtain ⟨l, g, hg, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := pair _ _ e hb
    obtain ⟨l', g', hg', ⟨r1, r2, r3⟩, r4, r5, r6⟩ := pair _ _ e' hb'
    have hu' : Y u < Y x ∨ Y u = Y x ∧ X u < X x := Prod.Lex.lt_iff.mp hu
    have hv' : Y y < Y v ∨ Y y = Y v ∧ X y < X v := Prod.Lex.lt_iff.mp hv
    obtain ⟨eq1, eq2⟩ := noWrapCross (modE _ _ hc) (modE _ _ hc')
      (by omega) (by omega) (by omega) (by omega) (down v u ⟨hb.symm, e.symm⟩)
        (down x y ⟨hb', e'⟩)
    have he1 := (hu'.resolve_left (not_lt_of_ge eq1.ge)).2
    have he2 := (hv'.resolve_left (not_lt_of_ge eq2.le)).2
    rw [← h3, ← r3, ← eq1] at he1
    rw [← h6, ← r6, ← eq2] at he2
    exact (not_lt_of_ge (mono _ _ _ _ hg hg' _ _ h1 h2 (by omega) (by omega)
      h4 h5 (by omega) (by omega) he1)) he2
  · intro u v x y e e' hv ev hy ey _ ha hc _ hu
    obtain ⟨h1, h2, h3⟩ := (ht (b v)).2 u ⟨hv, ev, v, rfl, e⟩
    obtain ⟨h4, h5, h6⟩ := (ht (b y)).2 x ⟨hy, ey, y, rfl, e'⟩
    apply ho _ _ ha _ _ h1 h2 h4 h5 _ _ (modE _ _ hc)
    rw [h3, h6]
    exact Prod.Lex.lt_iff.mp hu

end GridTrack.Layout

-- Combining fourteen local tracks, four forest tracks and three layer residues

namespace GridTrack.Layout

def PlanarDecomposition : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsPlanar G →
    ∃ (m : ℕ) (J : SimpleGraph (Fin m)) (L : Fin n → ℕ) (q : Fin n → Fin m),
      (∀ u v, q u = q v → L u = L v → u = v) ∧
      (∀ u v, G.Adj u v →
        (q u = q v ∨ J.Adj (q u) (q v)) ∧ L u ≤ L v + 1 ∧ L v ≤ L u + 1) ∧
      ∃ (r k : ℕ) (K : SimpleGraph (Fin r)) (T : Fin m → Fin r) (i : Fin m → Fin 3)
        (b : Fin m → Fin k) (d : Fin k → ℕ) (p : Fin k → Fin k),
        (∀ a b c e, K.Adj a c → K.Adj b e → a < b → b < c → c < e → False) ∧
        (∀ z w, T z = T w → i z = i w → z = w) ∧
        (∀ u, 0 < d u → d (p u) < d u) ∧
        (∀ u v, J.Adj u v → b u = b v ∨
          (0 < d (b v) ∧ p (b v) = b u) ∨ (0 < d (b u) ∧ p (b u) = b v)) ∧
        let E := fun z w => b z = b w ∧ J.Adj z w
        let R := fun z w => E z w ∨ ∃ j, 0 < d j ∧ p j = b z ∧ p j = b w ∧
          (∃ v, b v = j ∧ J.Adj z v) ∧ (∃ v, b v = j ∧ J.Adj w v)
        (∀ z w, R z w → T z ≠ T w → K.Adj (T z) (T w)) ∧
        (∀ u v, K.Adj u v →
          (∀ l, ∃ z w, T z = u ∧ i z = l ∧ E z w ∧ T w = v) →
          ∃ z, T z = u ∧ ∀ w, R z w → T w = u ∨ T w = v)

def OuterDrawingSpec : Prop :=
  ∀ (r : ℕ) (K : SimpleGraph (Fin r)),
    (∀ a b c d, K.Adj a c → K.Adj b d → a < b → b < c → c < d → False) →
    ∃ (h : Fin r → ℕ) (x : Fin r → Bool → ℕ) (F : ℕ → (ℕ → ℕ) → Prop),
      (∀ u v i j, x u i = x v j → u = v ∧ i = j) ∧
      (∀ u v, K.Adj u v → h u ≠ h v ∧ h u ≤ h v + 2 ∧ h v ≤ h u + 2) ∧
      (∀ u v w, K.Adj u v → K.Adj u w → h u = h v + 2 → h u = h w + 2 → v = w) ∧
      (∀ S : Set (Fin r), (∀ u ∈ S, ∀ v ∈ S, u ≠ v → K.Adj u v) →
        ∃ s f, F s f ∧ ∀ u ∈ S, s ≤ h u ∧ h u ≤ s + 2 ∧ f (h u) = x u false) ∧
      (∀ u v, K.Adj u v → h u = h v + 2 →
        ∃ f, F (h v) f ∧ f (h v) = x v false ∧ f (h v + 1) = x u true ∧ f (h u) = x u false) ∧
      (∀ s f t g, F s f → F t g → ∀ i j, s ≤ i → i ≤ s + 2 → t ≤ i → i ≤ t + 2 →
        s ≤ j → j ≤ s + 2 → t ≤ j → j ≤ t + 2 → f i < g i → f j ≤ g j)

lemma boundOfStructures (hl : PlanarDecomposition) (hout : OuterDrawingSpec) (n : ℕ) (G : SimpleGraph (Fin n))
    (hp : IsPlanar G) (k : ℕ) (hk : 168 ≤ k) : HasTrackLayout G k := by
  obtain ⟨m, J, L, q, hq, he, r, k', K, T, i, b, d, p, ordered, hi, hd, part, rest⟩ := hl n G hp
  let E := fun z w => b z = b w ∧ J.Adj z w
  let R := fun z w => E z w ∨ ∃ j, 0 < d j ∧ p j = b z ∧ p j = b w ∧
    (∃ v, b v = j ∧ J.Adj z v) ∧ (∃ v, b v = j ∧ J.Adj w v)
  obtain ⟨h, x, F, sep, _, unique, cover, mid, mono⟩ := hout r K ordered
  obtain ⟨Y, X, slot, hslot, hdown, trip⟩ := movePorts K E R T i hi
    (fun _ _ e => ⟨e.1.symm, e.2.symm⟩) (fun _ _ e => Or.inl e)
    rest.1 rest.2 h x F sep unique cover mid
  have ht := fourteen J b d p hd part Y X slot hslot hdown F mono trip
  exact layeredLift q L (fun _ => (0 : Fin 1)) (fun u v h1 h2 _ => hq u v h1 h2) he ht hk

end GridTrack.Layout

-- The planar track bound

namespace GridTrack.Atlas

lemma structurePlanar : GridTrack.Layout.PlanarDecomposition := by
  classical
  intro n G hp
  obtain ⟨N, S, hsn, hsl, hsd, hsi, hse⟩ := gridEmbed G hp
  obtain ⟨P, fr, hu⟩ := gridFrame G S hsn hsl hsd hsi hse
  obtain ⟨k, A, ord, ha, cov, piece, ho, early⟩ := makePartition fr
  obtain ⟨H, m, B, J, T, idx, hc, he, hb, hcov, inj, sub, pair, hj, hq, unique⟩ :=
    twoGraphs fr.conn A ha cov piece
  obtain ⟨root, _⟩ := cov (Fin.last n)
  have ch (a b c) (e : H.Adj a b) (f : H.Adj a c) (h : ord b < ord a)
      (l : ord c < ord a) (ne : b ≠ c) : H.Adj b c :=
    (he b c).mpr ⟨ne, early a b c ((he a b).mp e).2 ((he a c).mp f).2 h l ne⟩
  choose q hq' using hcov
  refine ⟨m, J, fun i => P.dist (Fin.last n) i.castSucc, fun i => q i.castSucc, ?_, ?_,
    portBags fr H root hc ord ho ch A ha (fun i j e => ((he i j).mp e).2)
      B hb T sub pair J (fun z w e => ((hj z w).mp e).2) hq idx unique⟩
  · intro i j eq level
    have hj' := hq' j.castSucc
    change q i.castSucc = q j.castSucc at eq
    rw [← eq] at hj'
    exact Fin.castSucc_injective n (inj _ (hq' i.castSucc) hj' level)
  · intro i j e
    refine ⟨?_, edgeDist _ (hu i j e)⟩
    by_cases eq : q i.castSucc = q j.castSucc
    · exact Or.inl eq
    · exact Or.inr ((hj _ _).mpr ⟨eq, _, _, hq' _, hq' _, hu i j e⟩)

end GridTrack.Atlas

open GridTrack.Layout in
theorem GridTrack.planar168 (n : ℕ) (G : SimpleGraph (Fin n)) (hp : IsPlanar G) :
    HasTrackLayout G 168 :=
  boundOfStructures GridTrack.Atlas.structurePlanar outerDrawing n G hp 168 le_rfl

theorem OMA.solution : type_of% @OMA.S_e_track_number_planar.main := by
  intro n G hp
  exact GridTrack.Layout.boundOfStructures GridTrack.Atlas.structurePlanar
    GridTrack.Layout.outerDrawing n G hp 179 (by decide)
