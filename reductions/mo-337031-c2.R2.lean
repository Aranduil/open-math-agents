import OMAStatements.S_mo_337031_c2
-- Credit: @Qwert-ly

open OMA.S_mo_337031_c2 Filter Topology TopologicalSpace
open scoped ContDiff

namespace OMA.R_mo_337031_c2_R2

noncomputable section

variable {n : ℕ} {p T : ℝ}

/- A family of finite tests gives a Banach space if the tests are
   pointwise continuous seminorms and control all singleton evaluations. -/
theorem testSpace {ι : Type} (F : ι → Increments n p T → ℝ)
    (add : ∀ i x y, F i (x + y) ≤ F i x + F i y)
    (smul : ∀ i (c : ℝ) x, F i (c • x) = |c| * F i x)
    (cont : ∀ i, Continuous (F i))
    (single : ∀ j w I, ∃ i, ∀ x, F i x = |x j w I|) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (L : E →ₗ[ℝ] Increments n p T), Function.Injective L ∧
      (∀ x, (∃ B : ℝ, 0 ≤ B ∧ ∀ i, F i x ≤ B) → ∃ y, L y = x) ∧
      (∀ y (B : ℝ), 0 ≤ B → (‖y‖ ≤ B ↔ ∀ i, F i (L y) ≤ B)) := by
  have zero : ∀ i, F i 0 = 0 := fun i => by
    simpa using smul i 0 0
  let V : Submodule ℝ (Increments n p T) :=
    { carrier := {x | ∃ B : ℝ, 0 ≤ B ∧ ∀ i, F i x ≤ B}
      zero_mem' := ⟨0, le_rfl, fun i => (zero i).le⟩
      add_mem' := by
        rintro x y ⟨a, ha, h⟩ ⟨b, hb, k⟩
        exact ⟨a+b, add_nonneg ha hb, fun i => (add i x y).trans (add_le_add (h i) (k i))⟩
      smul_mem' := by
        rintro c x ⟨a, ha, h⟩
        exact ⟨|c| * a, mul_nonneg (abs_nonneg _) ha, fun i =>
          (smul i c x).trans_le (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))⟩ }
  let S (x : V) := insert (0 : ℝ) (Set.range fun i => F i x.val)
  let N : Norm V := ⟨fun x => sSup (S x)⟩
  have bdd (x : V) : BddAbove (S x) := by
    obtain ⟨a, ha, h⟩ := x.property
    exact ⟨a, by rintro r (rfl | ⟨i, rfl⟩); exact ha; exact h i⟩
  have nn (x : V) : 0 ≤ ‖x‖ := le_csSup (bdd x) (Set.mem_insert _ _)
  have test (x : V) (i : ι) : F i x.val ≤ ‖x‖ :=
    le_csSup (bdd x) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have bound (x : V) (a : ℝ) (ha : 0 ≤ a) : ‖x‖ ≤ a ↔ ∀ i, F i x.val ≤ a := by
    refine ⟨fun h i => (test x i).trans h, fun h => csSup_le ⟨0, Set.mem_insert _ _⟩ ?_⟩
    rintro r (rfl | ⟨i, rfl⟩)
    · exact ha
    · exact h i
  have coord_le (x : V) (j w I) : |x.val j w I| ≤ ‖x‖ := by
    obtain ⟨i, hi⟩ := single j w I
    exact (hi x.val).symm.trans_le (test x i)
  have core : NormedSpace.Core ℝ V :=
    { norm_nonneg := nn
      norm_triangle := fun x y => (bound _ _ (add_nonneg (nn x) (nn y))).2 fun i =>
        (add i x.val y.val).trans (add_le_add (test x i) (test y i))
      norm_eq_zero_iff := by
        intro x
        constructor
        · intro hx
          apply Subtype.ext
          funext j w I
          exact abs_nonpos_iff.mp ((coord_le x j w I).trans_eq hx)
        · rintro rfl
          exact le_antisymm ((bound 0 0 le_rfl).2 fun i => (zero i).le) (nn 0)
      norm_smul := by
        intro c x
        rw [Real.norm_eq_abs]
        apply le_antisymm
        · apply (bound _ _ (mul_nonneg (abs_nonneg _) (nn x))).2
          exact fun i => (smul i c x.val).trans_le
            (mul_le_mul_of_nonneg_left (test x i) (abs_nonneg _))
        · by_cases hc : c = 0
          · simpa [hc] using nn (c • x)
          have h := abs_pos.mpr hc
          rw [mul_comm, ← le_div_iff₀ h]
          apply (bound _ _ (div_nonneg (nn _) h.le)).2
          intro i
          rw [le_div_iff₀ h, mul_comm, ← smul]
          exact test (c • x) i }
  let G := NormedAddCommGroup.ofCore core
  let M := NormedSpace.ofCore core
  refine ⟨V, G, M, ?_, V.subtype, Subtype.val_injective, fun x h => ⟨⟨x,h⟩,rfl⟩, bound⟩
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have lim (j w I) : ∃ a : ℝ, Tendsto (fun k => (u k).val j w I) atTop (𝓝 a) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨k, fun l hl m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (coord_le (u l - u m) j w I)
      (by rw [← dist_eq_norm]; exact hk l hl m hm)
  choose x hx using lim
  have tend : Tendsto (fun k => (u k).val) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun w => tendsto_pi_nhds.mpr (hx j w)
  have tail (ε : ℝ) (hε : 0 < ε) :
      ∃ k, ∀ l ≥ k, ∀ i, F i (x - (u l).val) ≤ ε := by
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨k, fun l hl i => ?_⟩
    apply le_of_tendsto ((cont i).continuousAt.tendsto.comp
      (tend.sub (tendsto_const_nhds (x := (u l).val))))
    filter_upwards [eventually_ge_atTop k] with m hm
    exact (test (u m - u l) i).trans (by rw [← dist_eq_norm]; exact (hk m hm l hl).le)
  obtain ⟨k,hk⟩ := tail 1 one_pos
  have mem : x ∈ V := by
    have h : x - (u k).val ∈ V := ⟨1, zero_le_one, hk k le_rfl⟩
    simpa using V.add_mem h (u k).property
  refine ⟨⟨x,mem⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨l,hl⟩ := tail _ (half_pos hε)
  filter_upwards [eventually_ge_atTop l] with m hm
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt ((bound _ _ (half_pos hε).le).2 (hl m hm)) (half_lt_self hε)

theorem sum_power {m : ℕ} (f : Fin m → ℝ) {q : ℝ} (hq : 1 ≤ q) :
    (∑ a, |f a| ^ q) ^ q⁻¹ ≤ ∑ a, |f a| := by
  have h : ∀ s : Finset (Fin m), ∑ a ∈ s, |f a| ^ q ≤ (∑ a ∈ s, |f a|) ^ q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow (show q ≠ 0 by linarith)]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (add_le_add le_rfl ih).trans
        (Real.add_rpow_le_rpow_add (abs_nonneg _) (by positivity) hq)
  exact (Real.rpow_le_rpow (by positivity) (h Finset.univ) (by positivity)).trans_eq
    (Real.rpow_rpow_inv (by positivity) (by linarith))

theorem variationTests (n : ℕ) {p : ℝ} (hp : 1 ≤ p) (T : ℝ) :
    ∃ (ι : Type) (F : ι → Increments n p T → ℝ) (q : Fin ⌊p⌋₊ → ℝ) (J : ι → Fin ⌊p⌋₊),
      (∀ j, 0 < q j) ∧
      (∀ i x y, F i (x + y) ≤ F i x + F i y) ∧
      (∀ i (c : ℝ) x, F i (c • x) = |c| * F i x) ∧
      (∀ i, Continuous (F i)) ∧
      (∀ j w I, ∃ i, ∀ x, F i x = |x j w I|) ∧
      (∀ x y ε, near x y ε ↔ ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧
        ∀ i, F i (x-y) ≤ b ^ (q (J i))⁻¹) ∧
      (∀ (x : Increments n p T) (B : ℝ), (∀ j w (m : ℕ) (I : Fin m → Segment T),
        (∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) →
        (∑ a, |x j w (I a)|) ≤ B) → ∀ i, F i x ≤ B) := by
  let ι := Σ j : Fin ⌊p⌋₊, (Fin (j.val+1) → Fin n) ×
    (Σ m : ℕ, {I : Fin m → Segment T // ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1})
  let q (j : Fin ⌊p⌋₊) := p / ((j.val : ℝ) + 1)
  have hq (j : Fin ⌊p⌋₊) : 1 ≤ q j := by
    apply (one_le_div (by positivity : 0 < (j.val : ℝ) + 1)).2
    exact le_trans (by exact_mod_cast j.isLt : (j.val : ℝ) + 1 ≤ (⌊p⌋₊ : ℝ))
      (Nat.floor_le (by linarith))
  have hpos (j) := lt_of_lt_of_le zero_lt_one (hq j)
  let F (i : ι) (x : Increments n p T) :=
    (∑ a, |x i.1 i.2.1 (i.2.2.2.val a)| ^ q i.1) ^ (q i.1)⁻¹
  refine ⟨ι,F,q,fun i => i.1,hpos,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨j,w,m,I,hI⟩ x y
    simpa only [one_div, F, Pi.add_apply] using Real.Lp_add_le Finset.univ
      (fun a => x j w (I a)) (fun a => y j w (I a)) (hq j)
  · rintro ⟨j,w,m,I,hI⟩ c x
    change (∑ a, |c * x j w (I a)| ^ q j) ^ (q j)⁻¹ =
      |c| * (∑ a, |x j w (I a)| ^ q j) ^ (q j)⁻¹
    simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_rpow_inv (abs_nonneg c) (hpos j).ne']
  · rintro ⟨j,w,m,I,hI⟩
    change Continuous fun x : Increments n p T =>
      (∑ a, |x j w (I a)| ^ q j) ^ (q j)⁻¹
    have := hpos j
    fun_prop (disch := positivity)
  · intro j w I
    refine ⟨⟨j,w,1,fun _ => I,by intro a b h; omega⟩, fun x => ?_⟩
    change (∑ _a : Fin 1, |x j w I| ^ q j) ^ (q j)⁻¹ = _
    rw [Fin.sum_univ_one, Real.rpow_rpow_inv (abs_nonneg _) (hpos j).ne']
  · intro x y ε
    unfold near
    refine exists_congr fun b => and_congr_right fun hb =>
      and_congr_right fun _ => ⟨?_,?_⟩
    · rintro h ⟨j,w,m,I,hI⟩
      exact Real.rpow_le_rpow (by positivity) (h j w m I hI) (inv_pos.mpr (hpos j)).le
    · intro h j w m I hI
      apply (Real.rpow_le_rpow_iff (by positivity) hb (inv_pos.mpr (hpos j))).mp
      exact h ⟨j,w,m,I,hI⟩
  · rintro x B h ⟨j,w,m,I,hI⟩
    exact (sum_power (fun a => x j w (I a)) (hq j)).trans (h j w m I hI)

theorem small_common {α : Type} [Finite α] (f : α → ℝ) (h : ∀ a, 0 < f a) :
    ∃ d : ℝ, 0 < d ∧ ∀ a, d < f a := by
  have e : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ a, d < f a :=
    eventually_all.mpr fun a => (gt_mem_nhds (h a)).filter_mono nhdsWithin_le_nhds
  exact (Filter.Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin) e).exists

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nearComparison {ι : Type} (F : ι → Increments n p T → ℝ)
    (q : Fin ⌊p⌋₊ → ℝ) (J : ι → Fin ⌊p⌋₊)
    (hq : ∀ j, 0 < q j)
    (add : ∀ i x y, F i (x + y) ≤ F i x + F i y)
    (criterion : ∀ x y ε, near x y ε ↔ ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧
      ∀ i, F i (x-y) ≤ b ^ (q (J i))⁻¹)
    (L : E →ₗ[ℝ] Increments n p T)
    (bound : ∀ y (B : ℝ), 0 ≤ B → (‖y‖ ≤ B ↔ ∀ i, F i (L y) ≤ B)) :
    (∀ x ε, IsOpen {y | near (L x) (L y) ε}) ∧
    (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, dist x y < d → near (L x) (L y) ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, near (L x) (L y) d → dist x y < ε) := by
  have close (x y : E) (i) : F i (L x - L y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub]
    exact (bound _ _ (norm_nonneg _)).mp le_rfl i
  refine ⟨?_,?_,?_⟩
  · intro x ε
    apply Metric.isOpen_iff.mpr
    intro y hy
    obtain ⟨b,hb,hbe,h⟩ := (criterion _ _ _).mp hy
    obtain ⟨c,hbc,hce⟩ := exists_between hbe
    obtain ⟨d,hd,hd'⟩ := small_common (fun j => c ^ (q j)⁻¹ - b ^ (q j)⁻¹)
      (fun j => sub_pos.mpr (Real.rpow_lt_rpow hb hbc (inv_pos.mpr (hq j))))
    refine ⟨d,hd,fun z hz => (criterion _ _ _).mpr ⟨c,hb.trans hbc.le,hce,fun i => ?_⟩⟩
    have hzy : dist y z < d := by rw [dist_comm]; exact hz
    rw [← sub_add_sub_cancel (L x) (L y) (L z)]
    exact (add i _ _).trans ((add_le_add (h i) (close y z i)).trans
      (by linarith only [hzy,hd' (J i)]))
  · intro ε hε
    obtain ⟨d,hd,hd'⟩ := small_common (fun j => (ε/2) ^ (q j)⁻¹)
      (fun j => Real.rpow_pos_of_pos (half_pos hε) _)
    exact ⟨d,hd,fun x y h => (criterion _ _ _).mpr ⟨_,(half_pos hε).le,half_lt_self hε,
      fun i => (close x y i).trans (h.trans (hd' (J i))).le⟩⟩
  · intro ε hε
    obtain ⟨d,hd,hd'⟩ := small_common (fun j => (ε/2) ^ q j)
      (fun j => Real.rpow_pos_of_pos (half_pos hε) _)
    refine ⟨d,hd,fun x y h => ?_⟩
    obtain ⟨b,hb,hbd,hb'⟩ := (criterion _ _ _).mp h
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((bound _ _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
    intro i
    rw [map_sub]
    exact (hb' i).trans ((Real.rpow_le_rpow hb (hbd.trans (hd' (J i))).le
      (inv_pos.mpr (hq _)).le).trans_eq (Real.rpow_rpow_inv (half_pos hε).le (hq _).ne'))

theorem geometricModel (L : E →ₗ[ℝ] Increments n p T) (inj : Function.Injective L)
    (S : Set E)
    (image : ∀ x, x ∈ S ↔ ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ L x = lift p T f)
    (covers : ∀ X : Geometric n p T, ∃ y, L y = X.val)
    (op : ∀ x ε, IsOpen {y | near (L x) (L y) ε})
    (small : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, dist x y < d → near (L x) (L y) ε)
    (tiny : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ x y, near (L x) (L y) d → dist x y < ε)
    (all : ∀ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) → ∃ y, L y = lift p T f) :
    Nonempty (@Homeomorph (Geometric n p T) (closure S) (variationTopology n p T)
      inferInstance) := by
  let t : TopologicalSpace (Geometric n p T) := variationTopology n p T
  have mem (x : E) : x ∈ closure S ↔ ∀ ε : ℝ, 0 < ε →
      ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ near (L x) (lift p T f) ε := by
    rw [Metric.mem_closure_iff]
    constructor
    · intro h ε hε
      obtain ⟨d,hd,hd'⟩ := small ε hε
      obtain ⟨y,hy,hxy⟩ := h d hd
      obtain ⟨f,hf,he⟩ := (image y).mp hy
      exact ⟨f,hf,he ▸ hd' x y hxy⟩
    · intro h ε hε
      obtain ⟨d,hd,hd'⟩ := tiny ε hε
      obtain ⟨f,hf,hxy⟩ := h d hd
      obtain ⟨y,hy⟩ := all f hf
      exact ⟨y,(image y).mpr ⟨f,hf,hy⟩,hd' x y (hy.symm ▸ hxy)⟩
  let g : closure S → Geometric n p T := fun x => ⟨L x.val, (mem _).mp x.property⟩
  have bij : Function.Bijective g := by
    constructor
    · exact fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
    · intro X
      obtain ⟨y,hy⟩ := covers X
      exact ⟨⟨y,(mem y).mpr (hy.symm ▸ X.property)⟩,Subtype.ext hy⟩
  let e := Equiv.ofBijective g bij
  have cg : Continuous g := by
    apply continuous_iff_coinduced_le.mpr
    apply le_generateFrom
    rintro U ⟨X,ε,_,rfl⟩
    obtain ⟨x,rfl⟩ := bij.2 X
    exact (op x.val ε).preimage (continuous_subtype_val (p := fun z => z ∈ closure S))
  have og : IsOpenMap g := by
    intro U hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨d,hd,hd'⟩ := tiny ε hε
    let W := {Y : Geometric n p T | near (g x).val Y.val d}
    refine ⟨W,?_,GenerateOpen.basic W ⟨g x,d,hd,rfl⟩,?_⟩
    · intro Y hY
      obtain ⟨y,rfl⟩ := bij.2 Y
      refine ⟨y,hb ?_,rfl⟩
      rw [Metric.mem_ball,dist_comm]
      exact hd' x.val y.val hY
    · obtain ⟨a,ha,ha'⟩ := small d hd
      exact ha' x.val x.val (by simpa using ha)
  exact ⟨(e.toHomeomorphOfContinuousOpen cg og).symm⟩

theorem lengths {m : ℕ} (hT : 0 ≤ T) (I : Fin m → Segment T)
    (h : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) :
    ∑ a, ((I a).val.2 - (I a).val.1) ≤ T := by
  suffices H : ∀ t : ℝ, 0 ≤ t → (∀ a, (I a).val.2 ≤ t) →
      ∑ a, ((I a).val.2 - (I a).val.1) ≤ t from
    H T hT fun a => (I a).property.2.2
  induction m with
  | zero => intro t ht _; simpa using ht
  | succ m ih =>
    intro t _ ht
    rw [Fin.sum_univ_castSucc]
    have h₁ := ih (fun a => I a.castSucc)
      (fun a b hab => h _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab))
      _ (I (Fin.last m)).property.1 (fun a => h _ _ (Fin.castSucc_lt_last a))
    exact (add_le_add_left h₁ _).trans (by linarith [ht (Fin.last m)])

theorem coordContinuous {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s : ℝ) (k : ℕ) (w : Fin k → Fin n) : Continuous (coord x s k w) := by
  induction k with
  | zero => rw [show coord x s 0 w = fun _ => 1 from by funext; rw [coord]]; exact continuous_const
  | succ k ih =>
    have h := (ih (fun i => w i.castSucc)).mul
      ((hx (w (Fin.last k))).continuous_deriv (by simp))
    rw [continuous_iff_continuousAt]
    intro t
    exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable s t)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt).continuousAt

theorem coordBounds (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Fin n → ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ i, ContDiff ℝ ∞ (x i)) → (∀ i, ContDiff ℝ ∞ (y i)) →
      (∀ i t, t ∈ Set.Icc 0 T → |deriv (x i) t| ≤ M ∧ |deriv (y i) t| ≤ M ∧
        |deriv (x i) t - deriv (y i) t| ≤ D) →
      ∀ (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T → ∀ w : Fin k → Fin n,
        |coord x s k w t| ≤ C ∧
        |coord x s k w t - coord y s k w t| ≤ C * D * (t-s) ∧
        (k ≠ 0 → |coord x s k w t| ≤ C * (t-s)) := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro x y D hD hx hy h s t hs hst ht w
    simp [coord, mul_nonneg hD (sub_nonneg.mpr hst)]
  | succ k ih =>
    obtain ⟨C,hC,ih⟩ := ih
    let B := C * M * T + C + C * M + 1
    have hB : 0 < B := by unfold B; positivity
    refine ⟨B,hB,?_⟩
    intro x y D hD hx hy h s t hs hst ht w
    let v := fun i : Fin k => w i.castSucc
    let l := w (Fin.last k)
    let f (z : Fin n → ℝ → ℝ) (u : ℝ) := coord z s k v u * deriv (z l) u
    have int (z : Fin n → ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i)) :
        IntervalIntegrable (f z) MeasureTheory.volume s t :=
      ((coordContinuous hz s k v).mul ((hz l).continuous_deriv (by simp))).intervalIntegrable _ _
    have aux (u : ℝ) (hu : u ∈ Set.uIoc s t) :
        ‖f x u‖ ≤ C * M ∧ ‖f x u - f y u‖ ≤ B * D := by
      rw [Set.uIoc_of_le hst] at hu
      obtain ⟨ha,hb,hc⟩ := h l u ⟨hs.trans hu.1.le,hu.2.trans ht⟩
      obtain ⟨h₁,h₂,_⟩ := ih x y D hD hx hy h s u hs hu.1.le (hu.2.trans ht) v
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      unfold f
      constructor
      · rw [abs_mul]
        exact mul_le_mul h₁ ha (abs_nonneg _) hC.le
      · rw [show coord x s k v u * deriv (x l) u - coord y s k v u * deriv (y l) u =
            coord x s k v u * (deriv (x l) u - deriv (y l) u) +
            (coord x s k v u - coord y s k v u) * deriv (y l) u by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        have huT : u - s ≤ T := by linarith [hu.2]
        have h₃ := h₂.trans (mul_le_mul_of_nonneg_left huT (mul_nonneg hC.le hD))
        apply (add_le_add (mul_le_mul h₁ hc (abs_nonneg _) hC.le)
          (mul_le_mul h₃ hb (abs_nonneg _) (by positivity))).trans
        unfold B
        nlinarith [show 0 ≤ C * M * D by positivity]
    have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (f := f x) (fun u hu => (aux u hu).1)
    have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (f := fun u => f x u - f y u) (fun u hu => (aux u hu).2)
    rw [intervalIntegral.integral_sub (int x hx) (int y hy)] at h₂
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h₁ h₂
    rw [coord,coord]
    refine ⟨h₁.trans ?_,h₂,fun _ => h₁.trans ?_⟩
    · apply (mul_le_mul_of_nonneg_left (show t-s ≤ T by linarith) (mul_nonneg hC.le hM)).trans
      unfold B
      nlinarith
    · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
      unfold B
      nlinarith [show 0 ≤ C * M * T by positivity]


theorem smoothModel {ι : Type} (F : ι → Increments n p T → ℝ)
    (dom : ∀ (x : Increments n p T) (B : ℝ), (∀ j w (m : ℕ) (I : Fin m → Segment T),
        (∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) →
        (∑ a, |x j w (I a)|) ≤ B) → ∀ i, F i x ≤ B)
    (L : E →ₗ[ℝ] Increments n p T) (inj : Function.Injective L)
    (full : ∀ x, (∃ B : ℝ, 0 ≤ B ∧ ∀ i, F i x ≤ B) → ∃ y, L y = x)
    (bound : ∀ y (B : ℝ), 0 ≤ B → (‖y‖ ≤ B ↔ ∀ i, F i (L y) ≤ B))
    (hT : 0 < T) :
    (∀ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) → ∃ y, L y = lift p T f) ∧
    IsSeparable {y | ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ L y = lift p T f} := by
  let X := {f : Fin n → ℝ → ℝ // ∀ i, ContDiff ℝ ∞ (f i)}
  let A := Fin n → C(Set.Icc (0 : ℝ) T, ℝ)
  let d : X → A := fun x i =>
    ⟨fun t => deriv (x.val i) t.val,
      ((x.property i).continuous_deriv (by simp)).comp continuous_subtype_val⟩
  have ev (v : A) (i : Fin n) (t : Set.Icc (0 : ℝ) T) : |v i t| ≤ ‖v‖ :=
    ((v i).norm_coe_le_norm t).trans (norm_le_pi_norm v i)
  have est {B : ℝ} (hB : 0 ≤ B) (x : Increments n p T)
      (h : ∀ j w I, |x j w I| ≤ B * (I.val.2 - I.val.1)) : ∀ i, F i x ≤ B * T := by
    apply dom
    intro j w m I hI
    exact (Finset.sum_le_sum fun a _ => h j w (I a)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (lengths hT.le I hI) hB)
  have all (x : X) : ∃ y, L y = lift p T x.val := by
    choose C hC h using fun j : Fin ⌊p⌋₊ =>
      coordBounds n (j.val+1) (norm_nonneg (d x)) hT.le
    obtain ⟨B,hB⟩ := Finite.exists_le C
    refine full _ ⟨max B 0 * T, by positivity, est (le_max_right B 0) _ ?_⟩
    intro j w I
    obtain ⟨hs,hst,ht⟩ := I.property
    have a := h j x.val x.val 0 le_rfl x.property x.property
      (fun i t ht => ⟨ev (d x) i ⟨t,ht⟩,ev (d x) i ⟨t,ht⟩,by simp⟩) _ _ hs hst.le ht w
    exact (a.2.2 (Nat.succ_ne_zero _)).trans
      (mul_le_mul_of_nonneg_right ((hB j).trans (le_max_left _ _)) (sub_nonneg.mpr hst.le))
  refine ⟨fun f hf => all ⟨f,hf⟩,?_⟩
  choose g hg using all
  let top : TopologicalSpace X := induced d inferInstance
  have sc : SecondCountableTopology X := secondCountableTopology_induced X A d
  have cd : Continuous d := continuous_induced_dom
  have cg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    let M := ‖d x‖ + 1
    have hM : 0 ≤ M := by unfold M; positivity
    choose C hC h using fun j : Fin ⌊p⌋₊ => coordBounds n (j.val+1) hM hT.le
    obtain ⟨B,hB⟩ := Finite.exists_le C
    have lim : Tendsto (fun y => max B 0 * ‖d y - d x‖ * T) (𝓝 x) (𝓝 0) := by
      simpa using (((cd.continuousAt (x := x)).sub_const (d x)).norm.const_mul
        (max B 0) |>.mul_const T)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε),
      cd.continuousAt (x := x) |>.eventually (Metric.ball_mem_nhds (d x) one_pos)] with y hy hy'
    have hxy : ‖d y‖ ≤ M := by
      have ht := dist_triangle (d y) (d x) 0
      rw [dist_zero_right,dist_zero_right,add_comm] at ht
      exact ht.trans (add_le_add le_rfl (Metric.mem_ball.mp hy').le)
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hy
    apply (bound _ _ (by positivity)).2
    rw [map_sub,hg,hg]
    apply est (by positivity)
    intro j w I
    obtain ⟨hs,hst,ht⟩ := I.property
    have a := h j y.val x.val ‖d y - d x‖ (norm_nonneg _) y.property x.property
      (fun i t ht => ⟨(ev (d y) i ⟨t,ht⟩).trans hxy,
        (ev (d x) i ⟨t,ht⟩).trans (le_add_of_nonneg_right zero_le_one),
        ev (d y - d x) i ⟨t,ht⟩⟩) _ _ hs hst.le ht w
    exact a.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((hB j).trans (le_max_left _ _)) (norm_nonneg _))
      (sub_nonneg.mpr hst.le))
  convert isSeparable_range cg using 1
  ext y
  constructor
  · rintro ⟨f,hf,he⟩
    exact ⟨⟨f,hf⟩,inj ((hg ⟨f,hf⟩).trans he.symm)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,hg x⟩

theorem firstCoord {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s t : ℝ) (w : Fin 1 → Fin n) :
    coord x s 1 w t = x (w 0) t - x (w 0) s := by
  rw [coord]
  simp only [coord, one_mul, show Fin.last 0 = 0 from rfl]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => ((hx _).differentiable (by simp) u).hasDerivAt)
    (((hx _).continuous_deriv (by simp)).intervalIntegrable _ _)

theorem linearClosure (L : E →ₗ[ℝ] Increments n p T)
    (hp₀ : 1 ≤ p) (h : n = 0 ∨ p < 2) :
    ∃ V : Submodule ℝ E, (V : Set E) =
      {y | ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ L y = lift p T f} := by
  have test (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n) : j.val = 0 := by
    rcases h with rfl | hp
    · exact Fin.elim0 (w 0)
    · have h₂ : ⌊p⌋₊ < 2 := (Nat.floor_lt (show 0 ≤ p by linarith)).mpr (by simpa using hp)
      omega
  let S := {y | ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ L y = lift p T f}
  refine ⟨{carrier := S, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_},rfl⟩
  · rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    have hxy : ∀ i, ContDiff ℝ ∞ (x i + y i) := fun i => (hx i).add (hy i)
    refine ⟨fun i => x i + y i,hxy,?_⟩
    rw [map_add,ha,hb]
    funext j w I
    simp only [Pi.add_apply, lift]
    have hj := test j w
    generalize j.val = k at w hj ⊢
    subst k
    rw [firstCoord hx,firstCoord hy,firstCoord hxy]
    simp only [Pi.add_apply]
    ring
  · have hz : ∀ _ : Fin n, ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := fun _ => contDiff_const
    refine ⟨fun _ _ => 0,hz,?_⟩
    rw [map_zero]
    funext j w I
    simp only [Pi.zero_apply, lift]
    have hj := test j w
    generalize j.val = k at w hj ⊢
    subst k
    rw [firstCoord hz]
    exact (sub_self _).symm
  · rintro c a ⟨x,hx,ha⟩
    have hc : ∀ i, ContDiff ℝ ∞ (c • x i) := fun i => (hx i).const_smul c
    refine ⟨fun i => c • x i,hc,?_⟩
    rw [map_smul,ha]
    funext j w I
    simp only [Pi.smul_apply, lift]
    have hj := test j w
    generalize j.val = k at w hj ⊢
    subst k
    rw [firstCoord hx,firstCoord hc]
    exact smul_sub c _ _

theorem ambient (n : ℕ) (hp : 1 ≤ p) (hT : 0 < T) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (L : V →ₗ[ℝ] Increments n p T) (S : Set V),
      S = {y | ∃ f : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧ L y = lift p T f} ∧
      IsSeparable S ∧
      Nonempty (@Homeomorph (Geometric n p T) (closure S) (variationTopology n p T)
        inferInstance) := by
  obtain ⟨ι,F,q,J,hq,add,smul,cont,single,criterion,dom⟩ := variationTests n hp T
  obtain ⟨V,G,M,C,L,inj,full,bound⟩ := testSpace F add smul cont single
  obtain ⟨all,sep⟩ := smoothModel F dom L inj full bound hT
  obtain ⟨op,small,tiny⟩ := nearComparison F q J hq add criterion L bound
  refine ⟨V,G,M,C,L,_,rfl,sep,geometricModel L inj _ (fun _ => Iff.rfl) ?_ op small tiny all⟩
  intro X
  obtain ⟨f,hf,h⟩ := X.property 1 one_pos
  obtain ⟨y,hy⟩ := all f hf
  obtain ⟨b,hb,_,hb'⟩ := (criterion _ _ _).mp h
  obtain ⟨B,hB⟩ := Finite.exists_le fun j => b ^ (q j)⁻¹
  obtain ⟨z,hz⟩ := full (X.val - lift p T f) ⟨max B 0,le_max_right _ _,
    fun i => (hb' i).trans ((hB (J i)).trans (le_max_left _ _))⟩
  exact ⟨z+y,by rw [map_add,hz,hy,sub_add_cancel]⟩

/- A continuous choice of duration for a family of simultaneous small perturbations. -/
theorem chooseTime {X : Type} [TopologicalSpace X] [PolishSpace X]
    (b : ℕ → X × ℝ → X) (U : Set (X × X)) (hu : IsOpen U) (diag : ∀ x, (x,x) ∈ U)
    (small : ∀ x (V : Set X), V ∈ 𝓝 x → ∀ᶠ z : X × ℝ in 𝓝 (x,0), ∀ k, b k z ∈ V) :
    ∃ a : C(X,ℝ), ∀ x, 0 < a x ∧ a x < 1 ∧ ∀ k, (x,b k (x,a x)) ∈ U := by
  let s (x : X) := {r : ℝ | 0 < r ∧ r < 1 ∧
    ∀ t : ℝ, 0 < t → t ≤ r → ∀ k, (x,b k (x,t)) ∈ U}
  have cv (x : X) : Convex ℝ (s x) := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro a ha c hc t ht
    exact ⟨ha.1.trans_le ht.1,ht.2.trans_lt hc.2.1,
      fun u hu hu' => hc.2.2 u hu (hu'.trans ht.2)⟩
  have loc (x : X) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ s y := by
    have hx := hu.mem_nhds (diag x)
    rw [nhds_prod_eq] at hx
    obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hx
    have e := small x B hB
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at e
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := e
    obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hQ
    refine ⟨min d 1 / 2,?_⟩
    have hm := lt_min hd one_pos
    filter_upwards [hA,hP] with y hy hy'
    refine ⟨half_pos hm,(half_lt_self hm).trans_le (min_le_right _ _),?_⟩
    intro t ht ht' k
    have htQ : Q t := hd' (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
      exact ht'.trans_lt ((half_lt_self hm).trans_le (min_le_left _ _)))
    exact hAB ⟨hy,hPQ hy' htQ k⟩
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨a,ha⟩ := exists_continuous_forall_mem_convex_of_local_const cv loc
  exact ⟨a,fun x => ⟨(ha x).1,(ha x).2.1,(ha x).2.2 _ (ha x).1 le_rfl⟩⟩

theorem oneNear {X Y : Increments n p T} {ε : ℝ} (he : 0 < ε) (hp : 1 ≤ p)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n) (I : Segment T)
    (h : near X Y (ε ^ (p / ((j.val : ℝ) + 1)))) : |X j w I - Y j w I| < ε := by
  have hp' : 0 < p := by linarith
  obtain ⟨b,_,hb,h⟩ := h
  have a := h j w 1 (fun _ => I) (by intro a b h; omega)
  rw [Fin.sum_univ_one] at a
  exact (Real.rpow_lt_rpow_iff (abs_nonneg _) he.le (by positivity :
    0 < p / ((j.val : ℝ) + 1))).mp (a.trans_lt hb)

theorem shrinking (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) (hj : j.val = 0)
    (w : Fin (j.val+1) → Fin n) (I : ℕ → Segment T)
    (hs : ∀ k, (I k).val.1 = 0) (ht : Tendsto (fun k => (I k).val.2) atTop (𝓝 0))
    (u : ℕ → Geometric n p T) (x : Geometric n p T)
    (hu : Tendsto u atTop (@nhds _ (variationTopology n p T) x)) :
    Tendsto (fun k => (u k).val j w (I k)) atTop (𝓝 0) := by
  let top : TopologicalSpace (Geometric n p T) := variationTopology n p T
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε/3
  have hr : 0 < r := by unfold r; positivity
  let δ := r ^ (p / ((j.val : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨f,hf,h⟩ := x.property δ hd
  have op : IsOpen {y : Geometric n p T | near x.val y.val δ} :=
    GenerateOpen.basic _ ⟨x,δ,hd,rfl⟩
  have hp' : 0 < p := by linarith
  have xx : near x.val x.val δ := by
    refine ⟨0,le_rfl,hd,?_⟩
    intro l v m J _
    have hl : 0 < p / ((l.val : ℝ) + 1) := by positivity
    simp [Real.zero_rpow hl.ne']
  have lim : Tendsto (fun k => lift p T f j w (I k)) atTop (𝓝 0) := by
    unfold lift
    simp_rw [hs]
    generalize j.val = l at w hj ⊢
    subst l
    simp_rw [firstCoord hf]
    simpa using (((hf (w 0)).continuous.tendsto 0).comp ht).sub_const (f (w 0) 0)
  filter_upwards [hu.eventually (op.mem_nhds xx), Metric.tendsto_nhds.mp lim r hr]
    with k hk hfk
  have ha := oneNear hr hp j w (I k) h
  have hb := oneNear hr hp j w (I k) (show near x.val (u k).val δ from hk)
  rw [Real.dist_eq,sub_zero] at hfk ⊢
  rw [abs_lt] at ha hb hfk ⊢
  unfold r at ha hb hfk
  constructor <;> linarith

/- Hilbert space recognition in the form needed here. The first premise
   is domination through a normed space at all positive times of a
   homotopy starting at the identity. The second is the locally finite
   approximation property, expressed sequentially.

   For the extension step one can try extending g on the closed subset
   times the open time ray by Dugundji, then letting time decrease to
   zero sufficiently slowly near the closed subset. For discrete cells,
   local finiteness lets one avoid the finitely many previously chosen
   compact images by passing to a sufficiently late index. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
    (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V)) (h : C(X × ℝ, X)),
        (∀ x, h (x,0) = x) ∧ ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))) →
    (∀ U : Set (X × X), IsOpen U → (∀ x, (x,x) ∈ U) →
      ∃ F : ℕ → C(X,X), (∀ k x, (x,F k x) ∈ U) ∧
        ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
          ∀ (y : ℕ → X) (x : X), ¬ Tendsto (fun i => F (u i) (y i)) atTop (𝓝 x)) →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E),
      Nonempty (X ≃ₜ E)

/- Continuous smoothing, with continuous choice of controls at positive
   times. The control space may be incomplete.

   A candidate construction uses a finite word of smooth horizontal
   pieces realizing each mesh increment, with length bounded by a
   constant times its homogeneous norm. To interpolate to a dyadic
   refinement, slide one split point from the left endpoint to the
   midpoint, giving the two pieces fixed time slots. The first piece
   starts trivial. Allowing the slot lengths to change while that
   piece is trivial connects this construction to the unsplit mesh.
   The required estimate is convergence in variation, including
   intervals crossing many mesh points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p T : ℝ), 0 < n → 2 ≤ p → 0 < T →
    let G := Geometric n p T
    let _top : TopologicalSpace G := variationTopology n p T
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (f : C(V,G)) (g : C(G × Set.Ioi (0 : ℝ), V)) (h : C(G × ℝ, G)),
        (∀ v, ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ (f v).val = lift p T x) ∧
        (∀ x, h (x,0) = x) ∧ ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))

/- Prefix insertion and recovery. Reserve a time slot depending on t,
   place an excursion of height t near its start, and run the old
   path on the remaining interval. Recovery discards the whole slot.
   The slot is independent of k so that a single recovery map suffices. -/
def H3 : Prop :=
  ∀ (n : ℕ) (p T : ℝ), 0 < n → 2 ≤ p → 0 < T →
    let G := Geometric n p T
    let _top : TopologicalSpace G := variationTopology n p T
    ∃ (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n) (b : ℕ → C(G × ℝ, G)) (r : G × ℝ → G),
      j.val = 0 ∧
      (∀ x (V : Set G), V ∈ 𝓝 x → ∀ᶠ z : G × ℝ in 𝓝 (x,0), ∀ k, b k z ∈ V) ∧
      (∀ x, ContinuousAt r (x,0) ∧ r (x,0) = x) ∧
      ∀ (k : ℕ) (x : G) (t : ℝ), 0 < t → t < 1 →
        r (b k (x,t),t) = x ∧ ∃ I : Segment T, I.val.1 = 0 ∧
          I.val.2 ≤ T / (↑k + 1) ∧ (b k (x,t)).val j w I = t

theorem escape (h : H3) (hn : 0 < n) (hp : 2 ≤ p) (hT : 0 < T)
    [pol : @PolishSpace (Geometric n p T) (variationTopology n p T)] :
    let G := Geometric n p T
    let _top : TopologicalSpace G := variationTopology n p T
    ∀ U : Set (G × G), IsOpen U → (∀ x, (x,x) ∈ U) →
      ∃ F : ℕ → C(G,G), (∀ k x, (x,F k x) ∈ U) ∧
        ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
          ∀ (y : ℕ → G) (x : G), ¬ Tendsto (fun i => F (u i) (y i)) atTop (𝓝 x) := by
  intro G top U hu diag
  obtain ⟨j,w,b,r,hj,small,recov,mark⟩ := h n p T hn hp hT
  obtain ⟨a,ha⟩ := chooseTime (fun k => b k) U hu diag small
  let F (k : ℕ) : C(G,G) := ⟨fun x => b k (x,a x),
    (b k).continuous.comp (continuous_id.prodMk a.continuous)⟩
  refine ⟨F,fun k x => (ha x).2.2 k,?_⟩
  intro u hu' y x hx
  let z := fun i => F (u i) (y i)
  have data (i : ℕ) := mark (u i) (y i) (a (y i)) (ha _).1 (ha _).2.1
  choose I hs ht he using fun i => (data i).2
  have ht' : Tendsto (fun i => (I i).val.2) atTop (𝓝 0) := by
    have lim : Tendsto (fun i => T / ((u i : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,mul_zero,← mul_div_assoc,mul_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp hu').const_mul T
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun i => (I i).property.1.trans (I i).property.2.1.le) ht
  have van := shrinking (by linarith : 1 ≤ p) j hj w I hs ht' z x hx
  have va : Tendsto (fun i => a (y i)) atTop (𝓝 0) :=
    van.congr he
  have back : Tendsto y atTop (𝓝 x) := by
    have hr := (recov x).1.tendsto.comp (hx.prodMk_nhds va)
    rw [(recov x).2] at hr
    exact hr.congr (fun i => (data i).1)
  exact (ha x).1.ne (tendsto_nhds_unique va ((a.continuous.tendsto x).comp back))

theorem polish (n : ℕ) (hp : 1 ≤ p) (hT : 0 < T) :
    @PolishSpace (Geometric n p T) (variationTopology n p T) := by
  let _top : TopologicalSpace (Geometric n p T) := variationTopology n p T
  obtain ⟨V,G,M,C,L,S,_,sep,⟨e⟩⟩ := ambient n hp hT
  have cs : CompleteSpace (closure S) := IsClosed.completeSpace_coe
    (hs := isClosed_closure)
  have ss : SeparableSpace (closure S) := (isSeparable_closure.mpr sep).separableSpace
  exact e.isClosedEmbedding.polishSpace

theorem firstLevel (hp : 1 ≤ p) (hT : 0 < T) (h : n = 0 ∨ p < 2) :
    ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B) (_ : CompleteSpace B),
      Nonempty (@Homeomorph (Geometric n p T) B (variationTopology n p T) inferInstance) := by
  let _top : TopologicalSpace (Geometric n p T) := variationTopology n p T
  obtain ⟨V,G,M,C,L,S,hS,_,⟨e⟩⟩ := ambient n hp hT
  obtain ⟨W,hW⟩ := linearClosure L hp h
  have eq : closure S = (W.topologicalClosure : Set V) := by
    rw [Submodule.topologicalClosure_coe,hS,hW]
  have cs : CompleteSpace W.topologicalClosure :=
    IsClosed.completeSpace_coe (hs := W.isClosed_topologicalClosure)
  exact ⟨W.topologicalClosure,inferInstance,inferInstance,cs,⟨e.trans (Homeomorph.setCongr eq)⟩⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_337031_c2.main := by
  intro recognize smooth prefixMaps n p T hp hT
  let _top : TopologicalSpace (Geometric n p T) := variationTopology n p T
  suffices result : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B)
      (_ : CompleteSpace B), Nonempty (Geometric n p T ≃ₜ B) by
    obtain ⟨B,G,M,C,e⟩ := result
    exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,C,inferInstance,inferInstance,e⟩
  by_cases h : n = 0 ∨ p < 2
  · exact firstLevel hp hT h
  push Not at h
  have hn : 0 < n := Nat.pos_of_ne_zero h.1
  have pol : PolishSpace (Geometric n p T) := polish n hp hT
  obtain ⟨V,A,M,f,g,d,_,start,factor⟩ := smooth n p T hn h.2 hT
  exact recognize (Geometric n p T) ⟨V,A,M,f,g,d,start,factor⟩
    (escape prefixMaps hn h.2 hT)

end
end OMA.R_mo_337031_c2_R2
