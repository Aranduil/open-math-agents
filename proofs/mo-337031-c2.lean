import OMAStatements.S_mo_337031_c2
import Mathlib

-- Credit: @EHRobinson, @Qwert-ly, @bigdegenenergy
/-!
# The space of geometric rough paths is homeomorphic to a Banach space

What is proved: the statement `OMA.S_mo_337031_c2.main`, for every n, every p ≥ 1 and every T > 0.
For n > 0 and p ≥ 2 the space of based geometric rough paths is homeomorphic to c₀, the real null
sequences with the supremum norm. For n = 0 or p < 2 it is homeomorphic to a closed linear subspace of
a Banach space.

Taken from other contributors to this problem, with small cuts and changed namespaces:
* section `RoughR2Part` is from the reduction mo-337031-c2.R2 by @Qwert-ly: the Banach space of finite
  test norms, the comparison with `near`, the estimates for iterated integrals, the Polish property and
  the case n = 0 or p < 2;
* section `SmoothingPart` is @Qwert-ly's proof of mo-337031-c2.R2.H2: the space is dominated by a normed
  space through a continuous smoothing. Its signature construction and estimates were adapted there from
  @bigdegenenergy's proof of mo-337031-c2.R1.H1. The line comments of the original are left out here.
The present file does not use the open steps mo-337031-c2.R1.H2 and mo-337031-c2.R2.H1, and does not
prove them. It uses no general characterization theorem for Hilbert space (Toruńczyk 1981).

The choice of times in `time_exists` follows `chooseTime` in mo-337031-c2.R2. The plan was made after
reading Dijkstra, Levin and van Mill, arXiv:1309.7491, whose proof is not used.

Section `MainPart` was written for this file. Its argument, for G the space with n > 0 and p ≥ 2:
1. For a Polish space X dominated by a normed space in the above sense, X × c₀ ≅ c₀ (`factor`). X is
   embedded as a closed set in a Banach space by blocks of bump functions, with a retraction r such that
   ‖r z - q‖ ≤ 23 ‖z - q‖ for every point q of the image; passing from a convergent sequence to its
   successive errors gives the homeomorphism (`successive`).
2. A second path can be stored in an arbitrarily small change of the first one, near its start
   (`compress`), so G ≅ G^ℕ with the product topology (`power`).
3. Adding a linear drift acts continuously on G (`drift`), so G ≅ Z × ℝ (`line`) and G × ℝ^ℕ ≅ G.
4. ℝ^ℕ × c₀ ≅ ℝ^ℕ (`real_absorb`), hence G × c₀ ≅ G, and G ≅ c₀ by 1 (`assemble`).
-/

section RoughR2Part
open OMA.S_mo_337031_c2 Filter Topology TopologicalSpace
open scoped ContDiff

namespace RoughR2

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

end
end RoughR2

end RoughR2Part

section SmoothingPart
open OMA.S_mo_337031_c2
open scoped ENNReal Topology ContDiff
namespace OMA.P_mo_337031_c2
noncomputable section

variable {n : ℕ} {p T : ℝ}

def exponent (j : Fin ⌊p⌋₊) : ℝ := p / ((j.val : ℝ) + 1)

theorem exponent_one_le (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) : 1 ≤ exponent j := by
  have hj : j.val + 1 ≤ ⌊p⌋₊ := j.isLt
  have hk : ((j.val : ℝ) + 1) ≤ p := by
    exact_mod_cast (le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by linarith : 0 ≤ p)) :
      ((j.val + 1 : ℕ) : ℝ) ≤ p)
  exact (le_div_iff₀ (by positivity)).2 (by simpa using hk)

def Test (n : ℕ) (p T : ℝ) :=
  Σ j : Fin ⌊p⌋₊, (Fin (j.val + 1) → Fin n) ×
    (Σ m : ℕ, {I : Fin m → Segment T // ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1})

def sample (a : Test n p T) (X : Increments n p T) :
    PiLp (ENNReal.ofReal (exponent a.1)) (fun _ : Fin a.2.2.1 => ℝ) :=
  WithLp.toLp _ (fun i => X a.1 a.2.1 (a.2.2.2.val i))

def testDist (a : Test n p T) (X Y : Increments n p T) : ℝ≥0∞ :=
  (ENNReal.ofReal (‖sample a X - sample a Y‖)) ^ (1 / ((a.1.val : ℝ) + 1))

def variationEDist (X Y : Increments n p T) : ℝ≥0∞ :=
  ⨆ a : Test n p T, testDist a X Y

theorem testDist_formula (hp : 1 ≤ p) (a : Test n p T) (X Y : Increments n p T) :
    testDist a X Y =
      ENNReal.ofReal (∑ i : Fin a.2.2.1,
        |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1) ^
      (1 / p) := by
  have hq : 0 < exponent a.1 := lt_of_lt_of_le zero_lt_one (exponent_one_le hp a.1)
  have hs : (0 : ℝ) ≤ ∑ i : Fin a.2.2.1,
      |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1 :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [testDist, PiLp.norm_eq_sum (by simpa [ENNReal.toReal_ofReal hq.le] using hq)]
  simp only [PiLp.sub_apply, sample, Real.norm_eq_abs,
    ENNReal.toReal_ofReal hq.le]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := 1 / exponent a.1) hs (by positivity), ← ENNReal.rpow_mul]
  congr 1
  have hk : (a.1.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  unfold exponent
  field_simp

theorem variationEDist_self (hp : 1 ≤ p) (X : Increments n p T) :
    variationEDist X X = 0 := by
  refine le_antisymm ?_ bot_le
  apply iSup_le
  intro a
  have hq : exponent a.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (exponent_one_le hp a.1)).ne'
  have hpow : 0 < 1 / p := by positivity
  simp [testDist_formula hp, Real.zero_rpow hq, (show 0 < p by linarith)]

theorem variationEDist_comm (hp : 1 ≤ p) (X Y : Increments n p T) :
    variationEDist X Y = variationEDist Y X := by
  apply iSup_congr
  intro a
  simp only [testDist_formula hp]
  simp_rw [abs_sub_comm (X a.1 a.2.1 _) (Y a.1 a.2.1 _)]

theorem testDist_triangle (hp : 1 ≤ p) (a : Test n p T) (X Y Z : Increments n p T) :
    testDist a X Z ≤ testDist a X Y + testDist a Y Z := by
  have : Fact (1 ≤ ENNReal.ofReal (exponent a.1)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (exponent_one_le hp a.1)⟩
  have hh : 0 ≤ 1 / ((a.1.val : ℝ) + 1) := by positivity
  have hb : 1 / ((a.1.val : ℝ) + 1) ≤ 1 := by
    apply div_le_one_of_le₀
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · positivity
  unfold testDist
  calc
    _ ≤ (ENNReal.ofReal (‖sample a X - sample a Y‖ + ‖sample a Y - sample a Z‖)) ^
        (1 / ((a.1.val : ℝ) + 1)) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by
        simpa only [dist_eq_norm] using dist_triangle (sample a X) (sample a Y) (sample a Z))) hh
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.rpow_add_le_add_rpow _ _ hh hb

theorem variationEDist_triangle (hp : 1 ≤ p) (X Y Z : Increments n p T) :
    variationEDist X Z ≤ variationEDist X Y + variationEDist Y Z := by
  apply iSup_le
  intro a
  exact (testDist_triangle hp a _ _ _).trans
    (add_le_add (le_iSup (fun b => testDist b X Y) a) (le_iSup (fun b => testDist b Y Z) a))

theorem variationEDist_eval_le (hp : 1 ≤ p) (X Y : Increments n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
    ENNReal.ofReal |X j w I - Y j w I| ^ (1 / ((j.val : ℝ) + 1)) ≤ variationEDist X Y := by
  let a : Test n p T := ⟨j, w, 1, ⟨fun _ => I, fun b c h => (not_lt_of_ge (Subsingleton.elim b c).ge h).elim⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup (fun b => testDist b X Y) a)
  rw [testDist_formula hp]
  simp only [a, Fin.sum_univ_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := exponent j) (abs_nonneg _)
    (zero_le_one.trans (exponent_one_le hp j)), ← ENNReal.rpow_mul]
  congr 1
  unfold exponent
  have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  field_simp

abbrev variationEMetric (hp : 1 ≤ p) : EMetricSpace (Increments n p T) where
  toPseudoEMetricSpace := PseudoEMetricSpace.ofEDist variationEDist
    (variationEDist_self hp) (variationEDist_comm hp) (variationEDist_triangle hp)
  eq_of_edist_eq_zero := by
    intro X Y h
    funext j w I
    have hle := variationEDist_eval_le hp X Y j w I
    change variationEDist X Y = 0 at h
    rw [h, ← ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / ((j.val : ℝ) + 1)),
      ENNReal.rpow_le_rpow_iff (by positivity)] at hle
    exact sub_eq_zero.mp (by simpa using hle)

theorem variationEDist_le (hp : 1 ≤ p) (X Y : Increments n p T)
    {b : ℝ} (hb : 0 ≤ b) :
    variationEDist X Y ≤ ENNReal.ofReal b ^ (1 / p) ↔
      ∀ a : Test n p T, (∑ i : Fin a.2.2.1,
        |X a.1 a.2.1 (a.2.2.2.val i) - Y a.1 a.2.1 (a.2.2.2.val i)| ^ exponent a.1) ≤ b := by
  have hp' : 0 < 1 / p := by positivity
  simp only [variationEDist, iSup_le_iff, testDist_formula hp, ENNReal.rpow_le_rpow_iff hp',
    ENNReal.ofReal_le_ofReal_iff hb]

theorem near_iff (hp : 1 ≤ p) (X Y : Increments n p T) {ε : ℝ} :
    near X Y ε ↔ variationEDist X Y < ENNReal.ofReal ε ^ (1 / p) := by
  have hpow : 0 < 1 / p := by positivity
  constructor
  · rintro ⟨b, hb, hlt, h⟩
    refine lt_of_le_of_lt ((variationEDist_le hp X Y hb).2 fun a => ?_) ?_
    · exact h a.1 a.2.1 a.2.2.1 _ a.2.2.2.property
    · exact (ENNReal.rpow_lt_rpow_iff hpow).2 ((ENNReal.ofReal_lt_ofReal_iff (hb.trans_lt hlt)).2 hlt)
  · intro h
    have hε : 0 < ε := by
      by_contra! hn
      rw [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.zero_rpow_of_pos hpow] at h
      exact not_lt_zero h
    have hh : variationEDist X Y ^ p < ENNReal.ofReal ε := by
      rw [← ENNReal.rpow_lt_rpow_iff hpow, ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0),
        ENNReal.rpow_one]
      exact h
    obtain ⟨b, hb, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
    refine ⟨b, hb, (ENNReal.ofReal_lt_ofReal_iff hε).1 h₂, ?_⟩
    intro j w m I hI
    have hd := (ENNReal.rpow_lt_rpow_iff hpow).2 h₁
    rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one] at hd
    exact (variationEDist_le hp X Y hb).1 hd.le ⟨j, w, m, I, hI⟩

open Filter in
theorem small_radius (hp : 1 ≤ p) {d : ℝ≥0∞} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ^ (1 / p) < d := by
  obtain ⟨r, hr, hpos, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hd
  have hr' := ENNReal.ofReal_pos.1 hpos
  refine ⟨r ^ p, Real.rpow_pos_of_pos hr' _, ?_⟩
  rw [← ENNReal.ofReal_rpow_of_nonneg hr (by linarith : 0 ≤ p),
    ← ENNReal.rpow_mul, mul_one_div_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
  exact hlt

def smoothLifts (n : ℕ) (p T : ℝ) : Set (Increments n p T) :=
  {X | ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ X = lift p T x}

theorem geometric_iff_closure (hp : 1 ≤ p) (X : Increments n p T) :
    (∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε) ↔
    X ∈ @closure _ (variationEMetric hp).toUniformSpace.toTopologicalSpace (smoothLifts n p T) := by
  let := variationEMetric (n := n) (T := T) hp
  let : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  rw [EMetric.mem_closure_iff]
  constructor
  · intro h δ hδ
    obtain ⟨ε, hε, hsmall⟩ := small_radius hp hδ
    obtain ⟨x, hx, hnear⟩ := h ε hε
    exact ⟨lift p T x, ⟨x, hx, rfl⟩, ((near_iff hp _ _).1 hnear).trans hsmall⟩
  · intro h ε hε
    have hpos : 0 < ENNReal.ofReal ε ^ (1 / p) :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top
    obtain ⟨Y, ⟨x, hx, rfl⟩, hlt⟩ := h _ hpos
    exact ⟨x, hx, (near_iff hp _ _).2 hlt⟩

abbrev geometricEMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) : EMetricSpace (Geometric n p T) :=
  letI := variationEMetric (n := n) (T := T) hp
  inferInstanceAs (EMetricSpace (Subtype _))

theorem topology_eq (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) :
    variationTopology n p T = (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace := by
  let := geometricEMetric n p T hp
  let : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  have hball (X : Geometric n p T) (ε : ℝ) :
      {Y : Geometric n p T | near X.val Y.val ε} =
        Metric.eball X (ENNReal.ofReal ε ^ (1 / p)) := by
    ext Y
    change near X.val Y.val ε ↔ variationEDist Y.val X.val < _
    rw [variationEDist_comm hp Y.val X.val]
    exact near_iff hp _ _
  apply le_antisymm
  · intro U hU
    rw [EMetric.isOpen_iff] at hU
    have hc (X : Geometric n p T) (ε : ℝ) (hε : 0 < ε) :
        @IsOpen _ (variationTopology n p T) (Metric.eball X (ENNReal.ofReal ε ^ (1 / p))) := by
      rw [← hball]
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, ε, hε, rfl⟩
    have hs : U = ⋃ X : U, ⋃ ε : {ε : ℝ // 0 < ε ∧
        Metric.eball X.val (ENNReal.ofReal ε ^ (1 / p)) ⊆ U},
        Metric.eball X.val (ENNReal.ofReal ε.val ^ (1 / p)) := by
      ext X
      simp only [Set.mem_iUnion]
      constructor
      · intro hX
        obtain ⟨d, hd, hdU⟩ := hU X hX
        obtain ⟨ε, hε, he⟩ := small_radius hp hd
        exact ⟨⟨X, hX⟩, ⟨ε, hε, (Metric.eball_subset_eball he.le).trans hdU⟩,
          Metric.mem_eball_self (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩
      · rintro ⟨Y, ε, h⟩
        exact ε.property.2 h
    rw [hs]
    let : TopologicalSpace (Geometric n p T) := variationTopology n p T
    exact isOpen_iUnion fun X => isOpen_iUnion fun ε => hc X.val ε.val ε.property.1
  · apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.2
    rintro U ⟨X, ε, _, rfl⟩
    rw [hball]
    exact Metric.isOpen_eball (x := X) (ε := ENNReal.ofReal ε ^ (1 / p))

theorem geometric_approx (hp : 1 ≤ p) (X : Increments n p T) :
    (∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (x i)) ∧ near X (lift p T x) ε) ↔
    ∀ d : ℝ≥0∞, 0 < d → ∃ Y ∈ smoothLifts n p T, variationEDist X Y < d := by
  let := variationEMetric (n := n) (T := T) hp
  let : TopologicalSpace (Increments n p T) := (variationEMetric hp).toUniformSpace.toTopologicalSpace
  exact (geometric_iff_closure hp X).trans EMetric.mem_closure_iff

theorem sum_segment_lengths (T : ℝ) (m : ℕ) (I : Fin m → Segment T)
    (hs : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) (L : ℝ) (hLT : L ≤ T)
    (hL : ∀ a, L ≤ (I a).val.1) :
    ∑ i, ((I i).val.2 - (I i).val.1) ≤ T - L := by
  induction m generalizing L with
  | zero => simpa using sub_nonneg.2 hLT
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have htail := ih (fun i => I i.succ) (fun a b h => hs _ _ (Fin.succ_lt_succ_iff.2 h))
      (I 0).val.2 (I 0).property.2.2 (fun a => hs 0 a.succ (Fin.succ_pos a))
    linarith [hL 0]

theorem coord_bound {x : Fin n → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (_hT : 0 ≤ T) (hder : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t‖ ≤ C)
    (k : ℕ) (w : Fin k → Fin n) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖coord x s k w t‖ ≤ (max 1 (C * T)) ^ k := by
  induction k generalizing t with
  | zero => simp [coord]
  | succ k ih =>
    rw [coord]
    have h (u : ℝ) (hu : u ∈ Set.uIoc s t) :
        ‖coord x s k (fun i => w i.castSucc) u * deriv (x (w (Fin.last k))) u‖ ≤
          max 1 (C * T) ^ k * C := by
      rw [Set.uIoc_of_le hst] at hu
      rw [norm_mul]
      exact mul_le_mul (ih _ hu.1.le (hu.2.trans ht))
        (hder _ _ ⟨hs.trans hu.1.le, hu.2.trans ht⟩) (norm_nonneg _) (by positivity)
    calc
      _ ≤ (max 1 (C * T) ^ k * C) * |t - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const h
      _ ≤ _ := by
        rw [abs_of_nonneg (sub_nonneg.2 hst), mul_assoc, pow_succ]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_left (by linarith) hC).trans (le_max_right _ _)

theorem smooth_finite (hp : 1 ≤ p) (hT : 0 < T)
    (Y : Increments n p T) (hY : Y ∈ smoothLifts n p T) :
    variationEDist Y 0 ≠ ⊤ := by
  obtain ⟨x, hx, rfl⟩ := hY
  have hcont : Continuous (fun z : ℝ => fun i : Fin n => deriv (x i) z) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT.le⟩)
  have hder (i : Fin n) (z : ℝ) (hz : z ∈ Set.Icc 0 T) : ‖deriv (x i) z‖ ≤ C :=
    (norm_le_pi_norm (fun i => deriv (x i) z) i).trans (hC z hz)
  let A : ℝ := max 1 (C * T)
  have hA : 1 ≤ A := le_max_left _ _
  let D : ℝ := A ^ ⌊p⌋₊ * C
  have hD : 0 ≤ D := by dsimp [D, A]; positivity
  have hinc (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T) :
      |lift p T x j w I| ≤ D * (I.val.2 - I.val.1) := by
    have h (u : ℝ) (hu : u ∈ Set.uIoc I.val.1 I.val.2) :
        ‖coord x I.val.1 j.val (fun i => w i.castSucc) u * deriv (x (w (Fin.last j.val))) u‖ ≤
          D := by
      rw [Set.uIoc_of_le I.property.2.1.le] at hu
      rw [norm_mul]
      apply mul_le_mul _ (hder _ _ ⟨I.property.1.trans hu.1.le, hu.2.trans I.property.2.2⟩)
        (norm_nonneg _) (by positivity)
      exact (coord_bound hC₀ hT.le hder _ _ I.property.1 hu.1.le
        (hu.2.trans I.property.2.2)).trans (pow_le_pow_right₀ hA j.isLt.le)
    simpa only [lift, coord, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 I.property.2.1.le)]
      using intervalIntegral.norm_integral_le_of_norm_le_const h
  let K : ℝ := max 1 (D * T)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
    ((variationEDist_le hp _ _ (Real.rpow_nonneg hK₀ p)).2 fun a => ?_)
  simp only [Pi.zero_apply, sub_zero]
  let L (i : Fin a.2.2.1) := (a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1
  have hlen (i) : 0 < L i := sub_pos.2 (a.2.2.2.val i).property.2.1
  have hq := exponent_one_le hp a.1
  have hq₀ : 0 ≤ exponent a.1 := zero_le_one.trans hq
  have hqmax : exponent a.1 ≤ p := by
    unfold exponent
    apply div_le_self (by linarith)
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, K ^ p * (L i / T) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : L i / T ≤ 1 := (div_le_iff₀ hT).2 (by
        dsimp [L]
        linarith [(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2])
      have hi₀ : 0 ≤ L i / T := div_nonneg (hlen i).le hT.le
      have hmul : D * L i ≤ K * (L i / T) := by
        calc
          _ = (D * T) * (L i / T) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hi₀
      calc
        _ ≤ (K * (L i / T)) ^ exponent a.1 :=
          Real.rpow_le_rpow (abs_nonneg _) ((hinc _ _ _).trans hmul) hq₀
        _ = K ^ exponent a.1 * (L i / T) ^ exponent a.1 := Real.mul_rpow hK₀ hi₀
        _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hqmax)
          (by simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos (hlen i) hT) hi hq)
          (Real.rpow_nonneg hi₀ _) (Real.rpow_nonneg hK₀ _)
    _ = K ^ p * ((∑ i, L i) / T) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := by
      nth_rw 2 [← mul_one (K ^ p)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hK₀ _)
      apply (div_le_iff₀ hT).2
      simpa [L] using (sum_segment_lengths T _ _ a.2.2.2.property 0 hT.le
        (fun i => (a.2.2.2.val i).property.1))

theorem geometric_finite (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T) :
    variationEDist X.val 0 ≠ ⊤ := by
  obtain ⟨Y, hY, hXY⟩ := (geometric_approx hp X.val).1 X.property 1 zero_lt_one
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨(hXY.trans_le le_top).ne, smooth_finite hp hT _ hY⟩) (variationEDist_triangle hp _ _ _)

theorem continuous_coord (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s : ℝ) (k : ℕ) (w : Fin k → Fin n) : Continuous (coord x s k w) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun t => ∫ u in s..t,
      coord x s k (fun i => w i.castSucc) u * deriv (x (w (Fin.last k))) u)
    exact intervalIntegral.continuous_primitive (fun a b =>
      ((ih _).mul ((hx _).continuous_deriv (by simp))).intervalIntegrable a b) s

theorem coord_difference_bound (n : ℕ) (T C : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x y : Fin n → ℝ → ℝ) (_hx : ∀ i, ContDiff ℝ ∞ (x i))
      (_hy : ∀ i, ContDiff ℝ ∞ (y i)) (δ : ℝ) (_hδ : 0 ≤ δ)
      (_hcx : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t‖ ≤ C)
      (_hcy : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (y i) t‖ ≤ C)
      (_hd : ∀ i t, t ∈ Set.Icc 0 T → ‖deriv (x i) t - deriv (y i) t‖ ≤ δ)
      (w : Fin k → Fin n) (s t : ℝ) (_hs : 0 ≤ s) (_hst : s ≤ t) (_ht : t ≤ T),
      ‖coord x s k w t - coord y s k w t‖ ≤ B * δ * (t - s) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intros
    simp [coord]
  | succ k ih =>
    obtain ⟨B, hB, ih⟩ := ih
    let A := max 1 (C * T)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    refine ⟨B * T * C + A ^ k, by positivity, ?_⟩
    intro x y hx hy δ hδ hcx hcy hd w s t hs hst ht
    let i := w (Fin.last k)
    let vx := coord x s k (fun i => w i.castSucc)
    let vy := coord y s k (fun i => w i.castSucc)
    have hvx := continuous_coord x hx s k (fun i => w i.castSucc)
    have hvy := continuous_coord y hy s k (fun i => w i.castSucc)
    change ‖(∫ u in s..t, vx u * deriv (x i) u) - (∫ u in s..t, vy u * deriv (y i) u)‖ ≤ _
    have hxInt : IntervalIntegrable (fun u => vx u * deriv (x i) u) MeasureTheory.volume s t :=
      (hvx.mul ((hx i).continuous_deriv (by simp))).intervalIntegrable s t
    have hyInt : IntervalIntegrable (fun u => vy u * deriv (y i) u) MeasureTheory.volume s t :=
      (hvy.mul ((hy i).continuous_deriv (by simp))).intervalIntegrable s t
    rw [← intervalIntegral.integral_sub hxInt hyInt]
    have hb (u : ℝ) (hu : u ∈ Set.uIoc s t) :
        ‖vx u * deriv (x i) u - vy u * deriv (y i) u‖ ≤ (B * T * C + A ^ k) * δ := by
      rw [Set.uIoc_of_le hst] at hu
      have hmem : u ∈ Set.Icc 0 T := ⟨hs.trans hu.1.le, hu.2.trans ht⟩
      have he :
          vx u * deriv (x i) u - vy u * deriv (y i) u =
          (vx u - vy u) * deriv (x i) u + vy u * (deriv (x i) u - deriv (y i) u) := by ring
      rw [he]
      calc
        _ ≤ ‖vx u - vy u‖ * ‖deriv (x i) u‖ + ‖vy u‖ * ‖deriv (x i) u - deriv (y i) u‖ := by
          simpa only [norm_mul] using norm_add_le ((vx u - vy u) * deriv (x i) u)
            (vy u * (deriv (x i) u - deriv (y i) u))
        _ ≤ (B * δ * T) * C + A ^ k * δ := by
          apply add_le_add
          · exact mul_le_mul ((ih x y hx hy δ hδ hcx hcy hd _ _ _ hs hu.1.le hmem.2).trans
              (mul_le_mul_of_nonneg_left (by linarith [hmem.2]) (by positivity)))
              (hcx _ _ hmem) (norm_nonneg _) (by positivity)
          · exact mul_le_mul (coord_bound hC hT hcy _ _ hs hu.1.le hmem.2)
              (hd _ _ hmem) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    simpa [abs_of_nonneg (sub_nonneg.2 hst)] using intervalIntegral.norm_integral_le_of_norm_le_const hb

theorem testDist_le_of_bound (hp : 1 ≤ p) (hT : 0 < T) (a : Test n p T)
    (X Y : Increments n p T) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin a.2.2.1, |X a.1 a.2.1 (a.2.2.2.val i) -
      Y a.1 a.2.1 (a.2.2.2.val i)| ≤ B * ((a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1)) :
    testDist a X Y ≤ ENNReal.ofReal (B * T) ^ (1 / ((a.1.val : ℝ) + 1)) := by
  have hq := exponent_one_le hp a.1
  have hq₀ : 0 ≤ exponent a.1 := zero_le_one.trans hq
  have he : exponent a.1 * (1 / p) = 1 / ((a.1.val : ℝ) + 1) := by
    unfold exponent
    have hk : (a.1.val : ℝ) + 1 ≠ 0 := by positivity
    have hn : p ≠ 0 := by linarith
    field_simp
  rw [testDist_formula hp, ← he, ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B * T) hq₀,
    ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1 / p)]
  apply ENNReal.ofReal_le_ofReal
  let L (i : Fin a.2.2.1) := (a.2.2.2.val i).val.2 - (a.2.2.2.val i).val.1
  have hlen (i) : 0 < L i / T := div_pos (sub_pos.2 (a.2.2.2.val i).property.2.1) hT
  calc
    _ ≤ ∑ i, (B * T) ^ exponent a.1 * (L i / T) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : L i / T ≤ 1 := (div_le_iff₀ hT).2 (by
        dsimp [L]
        linarith [(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2])
      calc
        _ ≤ (B * L i) ^ exponent a.1 := Real.rpow_le_rpow (abs_nonneg _) (h i) hq₀
        _ = (B * T) ^ exponent a.1 * (L i / T) ^ exponent a.1 := by
          rw [← Real.mul_rpow (by positivity) (hlen i).le]
          congr 1
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa using Real.rpow_le_rpow_of_exponent_ge (hlen i) hi hq)
          (Real.rpow_nonneg (by positivity) _)
    _ = (B * T) ^ exponent a.1 * ((∑ i, L i) / T) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ _ := by
      nth_rw 2 [← mul_one ((B * T) ^ exponent a.1)]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
      apply (div_le_iff₀ hT).2
      simpa [L] using (sum_segment_lengths T _ _ a.2.2.2.property 0 hT.le
        (fun i => (a.2.2.2.val i).property.1))

def SmoothPaths (n : ℕ) := {x : Fin n → ℝ → ℝ // ∀ i, ContDiff ℝ ∞ (x i)}

open scoped ContinuousMap in
def derivativeData (n : ℕ) (T : ℝ) (x : SmoothPaths n) :
    C(Set.Icc (0 : ℝ) T, Fin n → ℝ) :=
  ⟨fun t i => deriv (x.val i) t.val,
    continuous_pi fun i => ((x.property i).continuous_deriv (by simp)).comp continuous_subtype_val⟩

abbrev smoothPathTopology (n : ℕ) (T : ℝ) : TopologicalSpace (SmoothPaths n) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact TopologicalSpace.induced (derivativeData n T) inferInstance

def smoothToGeometric (hp : 1 ≤ p) (x : SmoothPaths n) : Geometric n p T :=
  ⟨lift p T x.val, fun ε hε => ⟨x.val, x.property, (near_iff hp _ _).2 (by
    rw [variationEDist_self hp]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩⟩

open Filter in
theorem continuous_smoothToGeometric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous _ _ (smoothPathTopology n T) (variationTopology n p T)
      (smoothToGeometric hp) := by
  let : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [topology_eq n p T hp]
  let := geometricEMetric n p T hp
  let : TopologicalSpace (Geometric n p T) :=
    (geometricEMetric n p T hp).toUniformSpace.toTopologicalSpace
  let : TopologicalSpace (SmoothPaths n) := smoothPathTopology n T
  have hg : Continuous (derivativeData n T) := continuous_induced_dom
  apply continuous_iff_continuousAt.2
  intro x
  let D (z : SmoothPaths n) := ‖derivativeData n T z - derivativeData n T x‖
  let C := ‖derivativeData n T x‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : Tendsto D (𝓝 x) (𝓝 0) := by
    simpa only [D, Pi.sub_apply, sub_self, norm_zero] using
      ((hg.sub (continuous_const (y := derivativeData n T x))).norm).tendsto x
  have hnear : ∀ᶠ z in 𝓝 x, D z < 1 := (tendsto_order.1 hD).2 1 zero_lt_one
  have hder (u : SmoothPaths n) (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖deriv (u.val i) t‖ ≤ ‖derivativeData n T u‖ :=
    (norm_le_pi_norm (derivativeData n T u ⟨t, ht⟩) i).trans
      (ContinuousMap.norm_coe_le_norm _ (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))
  have hdiff (z : SmoothPaths n) (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ‖deriv (z.val i) t - deriv (x.val i) t‖ ≤ D z :=
    (norm_le_pi_norm ((derivativeData n T z - derivativeData n T x) ⟨t, ht⟩) i).trans
      (ContinuousMap.norm_coe_le_norm _ (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))
  choose B hB hbd using fun j : Fin ⌊p⌋₊ => coord_difference_bound n T C hT.le hC (j.val + 1)
  apply EMetric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := exists_between hε
  have ht (j : Fin ⌊p⌋₊) :
      Tendsto (fun z => ENNReal.ofReal (B j * D z * T) ^ (1 / ((j.val : ℝ) + 1))) (𝓝 x) (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := B j)).mul hD |>.mul_const T
    simp only [mul_zero, zero_mul] at hd
    have hpj : 0 < 1 / ((j.val : ℝ) + 1) := by positivity
    simpa only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hpj, Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := 1 / ((j.val : ℝ) + 1))).tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp hd)
  have he := eventually_all.2 fun j => (tendsto_order.1 (ht j)).2 r hr
  filter_upwards [he, hnear] with z hz hn
  apply lt_of_le_of_lt _ hlt
  change (⨆ a : Test n p T, testDist a (lift p T z.val) (lift p T x.val)) ≤ r
  apply iSup_le
  intro a
  refine (testDist_le_of_bound hp hT a _ _ (mul_nonneg (hB a.1) (norm_nonneg _)) ?_).trans
    (hz a.1).le
  intro i
  have hnorm : ‖derivativeData n T z‖ ≤ C :=
    by
      have h' := norm_add_le (derivativeData n T z - derivativeData n T x) (derivativeData n T x)
      rw [sub_add_cancel] at h'
      exact h'.trans (by dsimp [C]; linarith)
  let I := a.2.2.2.val i
  simpa only [lift, Real.norm_eq_abs] using
    hbd a.1 z.val x.val z.property x.property (D z) (norm_nonneg _)
      (fun i t ht => (hder z i t ht).trans hnorm)
      (fun i t ht => (hder x i t ht).trans (le_add_of_nonneg_right zero_le_one))
      (hdiff z) a.2.1 I.val.1 I.val.2 I.property.1 I.property.2.1.le I.property.2.2

end
end OMA.P_mo_337031_c2

namespace RoughAlg

noncomputable section

variable {n : ℕ}

abbrev TAlg (n : ℕ) := List (Fin n) → ℝ

def tOne : TAlg n := fun w => if w = [] then 1 else 0

def tMul (a b : TAlg n) : TAlg n := fun w =>
  ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * b (w.drop i)

def tSingle (i : Fin n) : TAlg n := fun w => if w = [i] then 1 else 0

def tVec (v : Fin n → ℝ) : TAlg n := fun w =>
  match w with
  | [i] => v i
  | _ => 0

def tBracket (a b : TAlg n) : TAlg n := tMul a b - tMul b a

def tPow (a : TAlg n) : ℕ → TAlg n
  | 0 => tOne
  | m + 1 => tMul (tPow a m) a

def tInv (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * tPow (a - tOne) m w

def tExp (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tPow a m w

def tLog (a : TAlg n) : TAlg n := fun w =>
  ∑ m ∈ Finset.range (w.length + 1),
    if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow (a - tOne) m w

lemma tOne_mul (a : TAlg n) : tMul tOne a = a := by
  funext w
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne' : w.take i ≠ [] := by
      intro h
      have hlen := congr_arg List.length h
      simp only [List.length_take, List.length_nil] at hlen
      omega
    simp [hne']
  · simp

lemma tMul_one (a : TAlg n) : tMul a tOne = a := by
  funext w
  simp only [tMul, tOne]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hne
    have hlt : i < w.length := by
      have := Finset.mem_range.mp hi
      omega
    have hd : w.drop i ≠ [] := by
      intro h
      have hlen := congr_arg List.length h
      simp only [List.length_drop, List.length_nil] at hlen
      omega
    simp [hd]
  · simp

lemma tMul_add (a b c : TAlg n) : tMul a (b + c) = tMul a b + tMul a c := by
  funext w
  simp only [tMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma add_tMul (a b c : TAlg n) : tMul (a + b) c = tMul a c + tMul b c := by
  funext w
  simp only [tMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma tMul_sub (a b c : TAlg n) : tMul a (b - c) = tMul a b - tMul a c := by
  funext w
  simp only [tMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma sub_tMul (a b c : TAlg n) : tMul (a - b) c = tMul a c - tMul b c := by
  funext w
  simp only [tMul, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma tSmul_tMul (r : ℝ) (a b : TAlg n) : tMul (r • a) b = r • tMul a b := by
  funext w
  simp only [tMul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma tMul_tSmul (r : ℝ) (a b : TAlg n) : tMul a (r • b) = r • tMul a b := by
  funext w
  simp only [tMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma tMul_zero (a : TAlg n) : tMul a 0 = 0 := by
  funext w; simp [tMul]

lemma zero_tMul (a : TAlg n) : tMul 0 a = 0 := by
  funext w; simp [tMul]

lemma tMul_assoc (a b c : TAlg n) : tMul (tMul a b) c = tMul a (tMul b c) := by
  funext w
  simp only [tMul]
  have hL :
      ∑ j ∈ Finset.range (w.length + 1),
        (∑ i ∈ Finset.range ((w.take j).length + 1),
          a ((w.take j).take i) * b ((w.take j).drop i)) * c (w.drop j) =
      ∑ p ∈ (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).filter (fun p => p.1 ≤ p.2),
        a (w.take p.1) * b ((w.take p.2).drop p.1) * c (w.drop p.2) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_mul, List.length_take, Nat.min_eq_left hj']
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (w.length + 1)).filter (fun i => i ≤ j) = Finset.range (j + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [List.take_take, Nat.min_eq_left hi']
  have hR :
      ∑ i ∈ Finset.range (w.length + 1),
        a (w.take i) * ∑ k ∈ Finset.range ((w.drop i).length + 1),
          b ((w.drop i).take k) * c ((w.drop i).drop k) =
      ∑ p ∈ (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).filter (fun p => p.1 ≤ p.2),
        a (w.take p.1) * b ((w.take p.2).drop p.1) * c (w.drop p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum, List.length_drop]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => i + k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [List.drop_drop, List.take_drop]
      ring
  rw [hL, hR]

lemma tPow_eq_zero_of_lt {a : TAlg n} (ha : a [] = 0) :
    ∀ (m : ℕ) (w : List (Fin n)), w.length < m → tPow a m w = 0
  | 0, w, hw => by omega
  | m + 1, w, hw => by
    simp only [tPow, tMul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlt : i < m
    · have hlen : (w.take i).length < m := by simp [List.length_take]; omega
      rw [tPow_eq_zero_of_lt ha m (w.take i) hlen, zero_mul]
    · have heq : w.drop i = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [heq, ha, mul_zero]

lemma tPow_succ_left (a : TAlg n) (m : ℕ) : tPow a (m + 1) = tMul a (tPow a m) := by
  induction m with
  | zero => simp [tPow, tOne_mul, tMul_one]
  | succ m ih =>
    calc tPow a (m + 2) = tMul (tPow a (m + 1)) a := rfl
      _ = tMul (tMul a (tPow a m)) a := by rw [ih]
      _ = tMul a (tMul (tPow a m) a) := tMul_assoc _ _ _

lemma tPow_comm (a : TAlg n) (m k : ℕ) : tMul (tPow a m) (tPow a k) = tPow a (m + k) := by
  induction k with
  | zero => simp [tPow, tMul_one]
  | succ k ih =>
    calc tMul (tPow a m) (tPow a (k + 1))
        = tMul (tPow a m) (tMul (tPow a k) a) := rfl
      _ = tMul (tMul (tPow a m) (tPow a k)) a := (tMul_assoc _ _ _).symm
      _ = tMul (tPow a (m + k)) a := by rw [ih]
      _ = tPow a (m + (k + 1)) := rfl

lemma tInv_eq_trunc {a : TAlg n} (ha : a [] = 1) (N : ℕ) (w : List (Fin n)) (hw : w.length ≤ N) :
    tInv a w = ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow (a - tOne) m w := by
  have hu : (a - tOne (n := n)) [] = 0 := by simp [tOne, ha]
  unfold tInv
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) ?_
  intro m _ hm
  have hlt : w.length < m := by
    simp only [Finset.mem_range] at hm; omega
  rw [tPow_eq_zero_of_lt hu m w hlt, mul_zero]

lemma tMul_tInv {a : TAlg n} (ha : a [] = 1) : tMul a (tInv a) = tOne := by
  funext w
  set u : TAlg n := a - tOne
  have hu : u [] = 0 := by simp [u, tOne, ha]
  have ha_eq : a = tOne + u := by funext z; simp [u]
  set N := w.length
  let S : TAlg n := fun z => ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow u m z
  have hEq : tMul a (tInv a) w = tMul a S w := by
    simp only [tMul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : (w.drop i).length ≤ N := by simp [N]
    rw [tInv_eq_trunc ha N (w.drop i) hd]
  rw [hEq, ha_eq, add_tMul, tOne_mul]
  have hS_lin : tMul u S w = ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * tPow u (m + 1) w := by
    simp only [tMul, S]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : tPow u (m + 1) w = ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
      rw [tPow_succ_left]; rfl
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply, S, hS_lin]
  have hzero : (-1 : ℝ) ^ N * tPow u (N + 1) w = 0 := by
    rw [tPow_eq_zero_of_lt hu (N + 1) w (Nat.lt_succ_self _), mul_zero]
  have hshift : ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * tPow u m w +
      ∑ m ∈ Finset.range (M + 1), (-1 : ℝ) ^ m * tPow u (m + 1) w =
      (-1 : ℝ) ^ 0 * tPow u 0 w + (-1 : ℝ) ^ M * tPow u (M + 1) w := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have h1 := Finset.sum_range_succ (fun m => (-1 : ℝ) ^ m * tPow u m w) (k + 1)
      have h2 := Finset.sum_range_succ (fun m => (-1 : ℝ) ^ m * tPow u (m + 1) w) (k + 1)
      have hcancel : (-1 : ℝ) ^ (k + 1) * tPow u (k + 1) w + (-1 : ℝ) ^ k * tPow u (k + 1) w = 0 := by
        rw [pow_succ]; ring
      linarith [h1, h2, ih, hcancel]
  rw [hshift N, hzero]
  simp [tPow]

lemma tInv_tMul {a : TAlg n} (ha : a [] = 1) : tMul (tInv a) a = tOne := by
  have hinv0 : tInv a [] = 1 := by simp [tInv, tPow, tOne]
  have h1 := tMul_tInv ha
  have h2 := tMul_tInv hinv0
  calc tMul (tInv a) a
      = tMul (tMul (tInv a) a) tOne := (tMul_one _).symm
    _ = tMul (tMul (tInv a) a) (tMul (tInv a) (tInv (tInv a))) := by rw [h2]
    _ = tMul (tInv a) (tMul (tMul a (tInv a)) (tInv (tInv a))) := by simp only [tMul_assoc]
    _ = tMul (tInv a) (tInv (tInv a)) := by rw [h1, tOne_mul]
    _ = tOne := h2

def rcoord (x : Fin n → ℝ → ℝ) (s : ℝ) : List (Fin n) → ℝ → ℝ
  | [] => fun _ => 1
  | a :: l => fun t => ∫ u in s..t, rcoord x s l u * deriv (x a) u

def lcoord (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) (t : ℝ) : ℝ :=
  rcoord x s w.reverse t

lemma lcoord_nil (x : Fin n → ℝ → ℝ) (s t : ℝ) : lcoord x s [] t = 1 := rfl

lemma lcoord_append_singleton (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) (a : Fin n) (t : ℝ) :
    lcoord x s (w ++ [a]) t = ∫ u in s..t, lcoord x s w u * deriv (x a) u := by
  simp [lcoord, rcoord]

lemma lcoord_self (x : Fin n → ℝ → ℝ) (s : ℝ) (w : List (Fin n)) :
    lcoord x s w s = tOne w := by
  cases hw : w.reverse with
  | nil =>
    have : w = [] := List.reverse_eq_nil_iff.mp hw
    subst this; simp [lcoord, rcoord, tOne]
  | cons a l =>
    have hne : w ≠ [] := by intro h; subst h; simp at hw
    simp [lcoord, hw, rcoord, tOne, hne]

lemma rcoord_continuous {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    ∀ l : List (Fin n), Continuous (rcoord x s l)
  | [] => continuous_const
  | a :: l => by
    have hc : Continuous (fun u => rcoord x s l u * deriv (x a) u) :=
      (rcoord_continuous hx s l).mul ((hx a).continuous_deriv (by simp))
    exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) s

lemma lcoord_continuous {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) (w : List (Fin n)) :
    Continuous (lcoord x s w) :=
  rcoord_continuous hx s w.reverse

lemma lcoord_hasDerivAt {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s : ℝ) (w : List (Fin n)) (a : Fin n) (t : ℝ) :
    HasDerivAt (lcoord x s (w ++ [a])) (lcoord x s w t * deriv (x a) t) t := by
  have hc : Continuous (fun u => lcoord x s w u * deriv (x a) u) :=
    (lcoord_continuous hx s w).mul ((hx a).continuous_deriv (by simp))
  have h := intervalIntegral.integral_hasDerivAt_right (a := s) (b := t)
    (hc.intervalIntegrable s t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have heq : lcoord x s (w ++ [a]) = fun τ => ∫ u in s..τ, lcoord x s w u * deriv (x a) u :=
    funext (lcoord_append_singleton x s w a)
  rw [heq]
  exact h

/-- Chen's identity for smooth iterated integrals. -/
lemma lcoord_chen {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s u : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord x s w t = tMul (fun v => lcoord x s v u) (fun v => lcoord x u v t) w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro t
    simp [lcoord_nil, tMul]
  | append_singleton w a ih =>
    intro t
    let f : ℝ → ℝ := fun τ => lcoord x s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) (w ++ [a])
    have hf0 : f u = g u := by
      simp only [f, g, tMul]
      rw [Finset.sum_eq_single (w ++ [a]).length]
      · rw [List.take_length, List.drop_length, lcoord_self]; simp [tOne]
      · intro i hi hne
        have hi' : i < (w ++ [a]).length := by
          have := Finset.mem_range.mp hi; omega
        have hd : (w ++ [a]).drop i ≠ [] := by
          intro h; have hlen := congr_arg List.length h
          simp only [List.length_drop, List.length_nil] at hlen; omega
        simp [lcoord_self, tOne, hd]
      · simp
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord x s w τ * deriv (x a) τ) τ := lcoord_hasDerivAt hx s w a τ
      have hgd : HasDerivAt g (tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) w * deriv (x a) τ) τ := by
        have hg_eq : g = fun τ =>
            (∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * lcoord x u (w.drop i ++ [a]) τ) +
            lcoord x s (w ++ [a]) u * 1 := by
          funext τ
          simp only [g, tMul, List.length_append, List.length_singleton]
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [List.take_append_of_le_length hi', List.drop_append_of_le_length hi']
          · have ht : (w ++ [a]).take (w.length + 1) = w ++ [a] :=
              List.take_of_length_le (by simp)
            have hd : (w ++ [a]).drop (w.length + 1) = [] :=
              List.drop_eq_nil_iff.mpr (by simp)
            rw [ht, hd, lcoord_nil]
        rw [hg_eq]
        have hsum : HasDerivAt
            (fun τ => ∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * lcoord x u (w.drop i ++ [a]) τ)
            (∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * (lcoord x u (w.drop i) τ * deriv (x a) τ)) τ :=
          HasDerivAt.fun_sum fun i _ => (lcoord_hasDerivAt hx u (w.drop i) a τ).const_mul _
        have htot := hsum.add_const (lcoord x s (w ++ [a]) u * 1)
        have heq : ∑ i ∈ Finset.range (w.length + 1),
              lcoord x s (w.take i) u * (lcoord x u (w.drop i) τ * deriv (x a) τ) =
            tMul (fun v => lcoord x s v u) (fun v => lcoord x u v τ) w * deriv (x a) τ := by
          simp only [tMul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [heq] at htot
        exact htot
      have hsub := hfd.fun_sub hgd
      rw [ih τ, sub_self] at hsub
      exact hsub
    have hconst : ∀ τ, f τ - g τ = f u - g u := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ u
    linarith [hconst t, hf0]

/-- Smooth time reparametrization of iterated integrals. -/
lemma lcoord_comp {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord (fun i τ => x i (φ τ)) s w t = lcoord x (φ s) w (φ t) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro t; rfl
  | append_singleton w a ih =>
    intro t
    have hxφ : ∀ i, ContDiff ℝ ∞ (fun τ => x i (φ τ)) := fun i => (hx i).comp hφ
    let f : ℝ → ℝ := fun τ => lcoord (fun i r => x i (φ r)) s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => lcoord x (φ s) (w ++ [a]) (φ τ)
    have hf0 : f s = g s := by simp [f, g, lcoord_self]
    have hderiv : ∀ τ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord (fun i r => x i (φ r)) s w τ * deriv (fun r => x a (φ r)) τ) τ :=
        lcoord_hasDerivAt hxφ s w a τ
      have hcomp : HasDerivAt (fun r => x a (φ r)) (deriv (x a) (φ τ) * deriv φ τ) τ :=
        ((hx a).differentiable (by simp) _).hasDerivAt.comp τ (hφ.differentiable (by simp) _).hasDerivAt
      have hgd : HasDerivAt g ((lcoord x (φ s) w (φ τ) * deriv (x a) (φ τ)) * deriv φ τ) τ :=
        (lcoord_hasDerivAt hx (φ s) w a (φ τ)).comp τ (hφ.differentiable (by simp) _).hasDerivAt
      have hsub := hfd.fun_sub hgd
      rw [hcomp.deriv, ih τ] at hsub
      simpa [mul_assoc] using hsub
    have hconst : ∀ τ, f τ - g τ = f s - g s := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ s
    linarith [hconst t, hf0]

/-- Straight-line smooth segment signature equals tExp. -/
lemma tPow_tVec (v : Fin n → ℝ) :
    ∀ (m : ℕ) (w : List (Fin n)),
      tPow (tVec v) m w = if w.length = m then (w.map v).prod else 0
  | 0, w => by
    cases w with
    | nil => simp [tPow, tOne]
    | cons a l => simp [tPow, tOne]
  | m + 1, w => by
    simp only [tPow, tMul]
    cases w using List.reverseRecOn with
    | nil =>
      simp [tVec]
    | append_singleton w a =>
      rw [Finset.sum_eq_single w.length]
      · simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff]
        rw [List.take_left, List.drop_left, tPow_tVec v m w]
        simp only [tVec, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        split_ifs <;> ring
      · intro i hi hne
        have hi' : i ≤ w.length + 1 := by
          have := Finset.mem_range.mp hi; simp at this; omega
        have hdrop : (w ++ [a]).drop i ≠ [a] ∨ i ≠ w.length := Or.inr hne
        have hlen : ((w ++ [a]).drop i).length ≠ 1 := by
          simp only [List.length_drop, List.length_append, List.length_singleton]
          omega
        cases h : (w ++ [a]).drop i with
        | nil => simp [tVec]
        | cons b l =>
          cases l with
          | nil => exfalso; apply hlen; simp [h]
          | cons c l' => simp [tVec]
      · simp

lemma lcoord_straight (v : Fin n → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ∀ (w : List (Fin n)) (t : ℝ),
      lcoord (fun i τ => v i * φ τ) s w t = tExp ((φ t - φ s) • tVec v) w := by
  have hexp : ∀ (w : List (Fin n)) (r : ℝ),
      tExp (r • tVec v) w = ((w.length.factorial : ℝ)⁻¹) * r ^ w.length * (w.map v).prod := by
    intro w r
    simp only [tExp]
    have hpow : ∀ m, tPow (r • tVec v) m = (r ^ m) • tPow (tVec v) m := by
      intro m
      induction m with
      | zero => simp [tPow]
      | succ m ih =>
        rw [tPow, ih, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]
    rw [Finset.sum_eq_single w.length]
    · rw [hpow, Pi.smul_apply, smul_eq_mul, tPow_tVec]; simp; ring
    · intro m _ hm
      rw [hpow, Pi.smul_apply, smul_eq_mul, tPow_tVec, if_neg (Ne.symm hm)]; ring
    · simp
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro t
    rw [lcoord_nil, hexp]; simp
  | append_singleton w a ih =>
    intro t
    have hx : ∀ i, ContDiff ℝ ∞ (fun τ => v i * φ τ) := fun i => contDiff_const.mul hφ
    let f : ℝ → ℝ := fun τ => lcoord (fun i r => v i * φ r) s (w ++ [a]) τ
    let g : ℝ → ℝ := fun τ => tExp ((φ τ - φ s) • tVec v) (w ++ [a])
    have hf0 : f s = g s := by
      simp only [f, g, lcoord_self, tOne, hexp, sub_self, List.length_append, List.length_singleton]
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hderiv : ∀ τ, HasDerivAt (fun τ => f τ - g τ) 0 τ := by
      intro τ
      have hfd : HasDerivAt f (lcoord (fun i r => v i * φ r) s w τ * deriv (fun r => v a * φ r) τ) τ :=
        lcoord_hasDerivAt hx s w a τ
      have hφd : HasDerivAt φ (deriv φ τ) τ := (hφ.differentiable (by simp) _).hasDerivAt
      have hvφ : HasDerivAt (fun r => v a * φ r) (v a * deriv φ τ) τ := hφd.const_mul (v a)
      have hgd : HasDerivAt g
          (((w.length.factorial : ℝ)⁻¹) * (φ τ - φ s) ^ w.length * (w.map v).prod * (v a * deriv φ τ)) τ := by
        have hg_eq : g = fun τ =>
            (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a)) * (φ τ - φ s) ^ (w.length + 1) := by
          funext τ
          simp only [g, hexp, List.length_append, List.length_singleton,
            List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
          ring
        rw [hg_eq]
        have hpow_d := (hφd.sub_const (φ s)).pow (w.length + 1)
        have hmul_d := hpow_d.const_mul (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a))
        have heq : (((w.length + 1).factorial : ℝ)⁻¹ * ((w.map v).prod * v a)) *
            (((w.length + 1 : ℕ) : ℝ) * (φ τ - φ s) ^ (w.length + 1 - 1) * deriv φ τ) =
            ((w.length.factorial : ℝ)⁻¹) * (φ τ - φ s) ^ w.length * (w.map v).prod * (v a * deriv φ τ) := by
          rw [Nat.add_sub_cancel]
          have hfac : ((w.length + 1).factorial : ℝ) = ((w.length + 1 : ℕ) : ℝ) * (w.length.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have h1 : ((w.length + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (w.length.factorial : ℝ) ≠ 0 := by positivity
          rw [hfac]; field_simp
        rw [heq] at hmul_d
        exact hmul_d
      have hsub := hfd.fun_sub hgd
      rw [hvφ.deriv, ih τ, hexp] at hsub
      simpa using hsub
    have hconst : ∀ τ, f τ - g τ = f s - g s := fun τ =>
      is_const_of_deriv_eq_zero (fun r => (hderiv r).differentiableAt)
        (fun r => (hderiv r).deriv) τ s
    linarith [hconst t, hf0]

lemma tExp_smul_deriv {a : TAlg n} (ha : a [] = 0) (w : List (Fin n)) (r : ℝ) :
    HasDerivAt (fun τ => tExp (τ • a) w) (tMul (tExp (r • a)) a w) r := by
  have hpow : ∀ m (τ : ℝ), tPow (τ • a) m w = τ ^ m * tPow a m w := by
    intro m τ
    induction m generalizing w with
    | zero => simp [tPow]
    | succ m ih =>
      simp only [tPow, tMul, Pi.smul_apply, smul_eq_mul]
      simp_rw [ih]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
  have heq : (fun τ => tExp (τ • a) w) = fun τ =>
      ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * τ ^ m := by
    funext τ
    simp only [tExp, hpow]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [heq]
  have hd : HasDerivAt
      (fun τ => ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * τ ^ m)
      (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹ * tPow a m w) * ((m : ℝ) * r ^ (m - 1))) r :=
    HasDerivAt.fun_sum fun m _ => (hasDerivAt_pow m r).const_mul _
  have hderiv_eq : ∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹ * tPow a m w) * ((m : ℝ) * r ^ (m - 1)) =
      tMul (tExp (r • a)) a w := by
    have htrunc' : ∀ z : List (Fin n), z.length ≤ w.length →
        tExp (r • a) z = ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m z) := by
      intro z hz
      have hbase : tExp (r • a) z = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m z) := by
        simp only [tExp]
        refine Finset.sum_congr rfl fun m _ => by
          have hpm : tPow (r • a) m z = r ^ m * tPow a m z := by
            have hpm' : ∀ k, tPow (r • a) k = (r ^ k) • tPow a k := by
              intro k; induction k with
              | zero => simp [tPow]
              | succ k ih => rw [tPow, ih, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]
            rw [hpm' m]; rfl
          rw [hpm]
      rw [hbase]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
      intro m _ hm
      have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_eq_zero_of_lt ha m z hlt, mul_zero, mul_zero]
    have h1 : tMul (tExp (r • a)) a w =
        ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * r ^ m * tPow a (m + 1) w := by
      simp only [tMul]
      calc ∑ i ∈ Finset.range (w.length + 1), tExp (r • a) (w.take i) * a (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * (r ^ m * tPow a m (w.take i))) * a (w.drop i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [htrunc' (w.take i) (by simp)]
        _ = ∑ m ∈ Finset.range (w.length + 1),
              ((m.factorial : ℝ)⁻¹) * r ^ m * (∑ i ∈ Finset.range (w.length + 1), tPow a m (w.take i) * a (w.drop i)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := rfl
    rw [h1]
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw
      simp [tPow, tOne_mul, ha]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : ((k + 1).factorial : ℝ)⁻¹ * r ^ (k + 1) * tPow a (k + 1 + 1) w = 0 := by
        rw [tPow_eq_zero_of_lt ha (k + 2) w (by omega), mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp
  rw [hderiv_eq] at hd
  exact hd

section DSWAndBuild

def degPart (k : ℕ) (a : TAlg n) : TAlg n :=
  fun w => if w.length = k then a w else 0

lemma degPart_apply_eq (k : ℕ) (a : TAlg n) {w : List (Fin n)} (hw : w.length = k) :
    degPart k a w = a w := if_pos hw

lemma degPart_apply_ne (k : ℕ) (a : TAlg n) {w : List (Fin n)} (hw : w.length ≠ k) :
    degPart k a w = 0 := if_neg hw

def bracketWord : List (Fin n) → TAlg n
  | [] => 0
  | a :: l => l.foldl (fun acc c => tBracket acc (tSingle c)) (tSingle a)

lemma bracketWord_append_singleton (w : List (Fin n)) (hw : w ≠ []) (c : Fin n) :
    bracketWord (w ++ [c]) = tBracket (bracketWord w) (tSingle c) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a l =>
    simp [bracketWord, List.foldl_append]

lemma tMul_homog {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) :
    ∀ w, w.length ≠ j + k → tMul a b w = 0 := by
  intro w hw
  simp only [tMul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : (w.take i).length = j
  · have h2 : (w.drop i).length ≠ k := by
      simp only [List.length_take, List.length_drop] at h1 ⊢; omega
    rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]

lemma tBracket_homog {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (hb : ∀ w, w.length ≠ k → b w = 0) :
    ∀ w, w.length ≠ j + k → tBracket a b w = 0 := by
  intro w hw
  simp only [tBracket, Pi.sub_apply]
  rw [tMul_homog ha hb w hw, tMul_homog hb ha w (by omega), sub_self]

lemma tSingle_homog (i : Fin n) : ∀ w, w.length ≠ 1 → tSingle i w = 0 := by
  intro w hw
  simp only [tSingle]
  rw [if_neg]
  intro h; subst h; exact hw rfl

lemma bracketWord_homog : ∀ (w : List (Fin n)) (z : List (Fin n)),
    z.length ≠ w.length → bracketWord w z = 0 := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro z _; rfl
  | append_singleton w c ih =>
    by_cases hw : w = []
    · subst hw
      intro z hz
      exact tSingle_homog c z (by simpa using hz)
    · rw [bracketWord_append_singleton w hw c]
      intro z hz
      exact tBracket_homog ih (tSingle_homog c) z (by simpa using hz)

lemma tBracket_anticomm (a b : TAlg n) : tBracket a b = -tBracket b a := by
  funext w; simp [tBracket]

lemma tBracket_jacobi (a b c : TAlg n) :
    tBracket a (tBracket b c) = tBracket (tBracket a b) c + tBracket b (tBracket a c) := by
  funext w
  simp only [tBracket, tMul_sub, sub_tMul, tMul_assoc, Pi.add_apply, Pi.sub_apply]
  ring

lemma tBracket_add_left (a b c : TAlg n) : tBracket (a + b) c = tBracket a c + tBracket b c := by
  funext w; simp only [tBracket, add_tMul, tMul_add, Pi.add_apply, Pi.sub_apply]; ring

lemma tBracket_add_right (a b c : TAlg n) : tBracket a (b + c) = tBracket a b + tBracket a c := by
  funext w; simp only [tBracket, add_tMul, tMul_add, Pi.add_apply, Pi.sub_apply]; ring

lemma tBracket_smul_left (r : ℝ) (a b : TAlg n) : tBracket (r • a) b = r • tBracket a b := by
  funext w; simp only [tBracket, tSmul_tMul, tMul_tSmul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma tBracket_smul_right (r : ℝ) (a b : TAlg n) : tBracket a (r • b) = r • tBracket a b := by
  funext w; simp only [tBracket, tSmul_tMul, tMul_tSmul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma tBracket_zero_left (a : TAlg n) : tBracket 0 a = 0 := by
  funext w; simp [tBracket, tMul_zero, zero_tMul]

lemma tBracket_zero_right (a : TAlg n) : tBracket a 0 = 0 := by
  funext w; simp [tBracket, tMul_zero, zero_tMul]

def LieSpan (n : ℕ) (k : ℕ) : Submodule ℝ (TAlg n) :=
  Submodule.span ℝ {a | ∃ w : Fin k → Fin n, a = bracketWord (List.ofFn w)}

lemma bracketWord_mem_LieSpan (w : List (Fin n)) :
    bracketWord w ∈ LieSpan n w.length := by
  apply Submodule.subset_span
  refine ⟨fun i => w.get i, ?_⟩
  rw [List.ofFn_get]

lemma mem_LieSpan_homog {k : ℕ} {a : TAlg n} (ha : a ∈ LieSpan n k) :
    ∀ z, z.length ≠ k → a z = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, rfl⟩ z hz
    exact bracketWord_homog (List.ofFn w) z (by simpa using hz)
  · intro z _; rfl
  · intro x y _ _ hx hy z hz
    simp [hx z hz, hy z hz]
  · intro r x _ hx z hz
    simp [hx z hz]

lemma tBracket_mem_LieSpan_single {k : ℕ} (hk : 1 ≤ k) {a : TAlg n} (ha : a ∈ LieSpan n k) (c : Fin n) :
    tBracket a (tSingle c) ∈ LieSpan n (k + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨w, rfl⟩
    have hne : List.ofFn w ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    rw [← bracketWord_append_singleton (List.ofFn w) hne c]
    have hlen : (List.ofFn w ++ [c]).length = k + 1 := by simp
    rw [← hlen]
    exact bracketWord_mem_LieSpan _
  · rw [tBracket_zero_left]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [tBracket_add_left]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [tBracket_smul_left]; exact Submodule.smul_mem _ r hx

lemma tBracket_mem_LieSpan_word : ∀ (m : ℕ) (u : List (Fin n)), u.length = m → 1 ≤ m →
    ∀ (k : ℕ), 1 ≤ k → ∀ {a : TAlg n}, a ∈ LieSpan n k →
      tBracket a (bracketWord u) ∈ LieSpan n (k + m)
  | 0, _, _, hm, _, _, _, _ => by omega
  | 1, u, hu, _, k, hk, a, ha => by
    cases u with
    | nil => simp at hu
    | cons c rest =>
      cases rest with
      | nil => exact tBracket_mem_LieSpan_single hk ha c
      | cons _ _ => simp at hu
  | m + 2, u, hu, _, k, hk, a, ha => by
    cases u using List.reverseRecOn with
    | nil => simp at hu
    | append_singleton v c =>
      have hvlen : v.length = m + 1 := by simp at hu; omega
      have hvne : v ≠ [] := by intro h; subst h; simp at hvlen
      rw [bracketWord_append_singleton v hvne c, tBracket_jacobi]
      have h1 : tBracket a (bracketWord v) ∈ LieSpan n (k + (m + 1)) :=
        tBracket_mem_LieSpan_word (m + 1) v hvlen (by omega) k hk ha
      have h1' : tBracket (tBracket a (bracketWord v)) (tSingle c) ∈ LieSpan n (k + (m + 2)) := by
        simpa [Nat.add_assoc] using tBracket_mem_LieSpan_single (by omega) h1 c
      have h2 : tBracket a (tSingle c) ∈ LieSpan n (k + 1) :=
        tBracket_mem_LieSpan_single hk ha c
      have h2' : tBracket (tBracket a (tSingle c)) (bracketWord v) ∈ LieSpan n (k + 1 + (m + 1)) :=
        tBracket_mem_LieSpan_word (m + 1) v hvlen (by omega) (k + 1) (by omega) h2
      have h2'' : tBracket (bracketWord v) (tBracket a (tSingle c)) ∈ LieSpan n (k + (m + 2)) := by
        rw [tBracket_anticomm]
        have heq : k + 1 + (m + 1) = k + (m + 2) := by omega
        rw [heq] at h2'
        exact Submodule.neg_mem _ h2'
      exact Submodule.add_mem _ h1' h2''

lemma tBracket_mem_LieSpan {j m : ℕ} (hj : 1 ≤ j) (hm : 1 ≤ m)
    {a b : TAlg n} (ha : a ∈ LieSpan n j) (hb : b ∈ LieSpan n m) :
    tBracket a b ∈ LieSpan n (j + m) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨w, rfl⟩
    exact tBracket_mem_LieSpan_word m (List.ofFn w) (by simp) hm j hj ha
  · rw [tBracket_zero_right]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [tBracket_add_right]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [tBracket_smul_right]; exact Submodule.smul_mem _ r hx

def rAct (y : TAlg n) : List (Fin n) → TAlg n
  | [] => y
  | c :: l => rAct (tBracket y (tSingle c)) l

lemma rAct_append (y : TAlg n) (l₁ l₂ : List (Fin n)) :
    rAct y (l₁ ++ l₂) = rAct (rAct y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons c l₁ ih => simp [rAct, ih]

lemma bracketWord_eq_rAct (a : Fin n) (l : List (Fin n)) :
    bracketWord (a :: l) = rAct (tSingle a) l := by
  simp only [bracketWord]
  generalize tSingle a = y
  induction l generalizing y with
  | nil => rfl
  | cons c l ih => simp [rAct, ih]

def dynkin (k : ℕ) (u : TAlg n) : TAlg n :=
  ∑ w : Fin k → Fin n, u (List.ofFn w) • bracketWord (List.ofFn w)

def rActT (y : TAlg n) (m : ℕ) (v : TAlg n) : TAlg n :=
  ∑ w : Fin m → Fin n, v (List.ofFn w) • rAct y (List.ofFn w)

lemma dynkin_add (k : ℕ) (u v : TAlg n) : dynkin k (u + v) = dynkin k u + dynkin k v := by
  simp [dynkin, add_smul, Finset.sum_add_distrib]

lemma dynkin_sub (k : ℕ) (u v : TAlg n) : dynkin k (u - v) = dynkin k u - dynkin k v := by
  simp [dynkin, sub_smul, Finset.sum_sub_distrib]

lemma dynkin_smul (k : ℕ) (r : ℝ) (u : TAlg n) : dynkin k (r • u) = r • dynkin k u := by
  simp [dynkin, mul_smul, Finset.smul_sum]

lemma rActT_add_right (y : TAlg n) (m : ℕ) (u v : TAlg n) :
    rActT y m (u + v) = rActT y m u + rActT y m v := by
  simp [rActT, add_smul, Finset.sum_add_distrib]

lemma rActT_sub_right (y : TAlg n) (m : ℕ) (u v : TAlg n) :
    rActT y m (u - v) = rActT y m u - rActT y m v := by
  simp [rActT, sub_smul, Finset.sum_sub_distrib]

lemma rActT_smul_right (y : TAlg n) (m : ℕ) (r : ℝ) (u : TAlg n) :
    rActT y m (r • u) = r • rActT y m u := by
  simp [rActT, mul_smul, Finset.smul_sum]

lemma rAct_add_left (y₁ y₂ : TAlg n) (l : List (Fin n)) :
    rAct (y₁ + y₂) l = rAct y₁ l + rAct y₂ l := by
  induction l generalizing y₁ y₂ with
  | nil => rfl
  | cons c l ih => simp [rAct, tBracket_add_left, ih]

lemma rAct_smul_left (r : ℝ) (y : TAlg n) (l : List (Fin n)) :
    rAct (r • y) l = r • rAct y l := by
  induction l generalizing y with
  | nil => rfl
  | cons c l ih => simp [rAct, tBracket_smul_left, ih]

lemma rActT_add_left (y₁ y₂ : TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (y₁ + y₂) m v = rActT y₁ m v + rActT y₂ m v := by
  simp [rActT, rAct_add_left, smul_add, Finset.sum_add_distrib]

lemma rActT_smul_left (r : ℝ) (y : TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (r • y) m v = r • rActT y m v := by
  unfold rActT
  simp only [rAct_smul_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => smul_comm _ _ _

lemma rActT_sum_left {ι : Type*} (s : Finset ι) (f : ι → TAlg n) (m : ℕ) (v : TAlg n) :
    rActT (∑ i ∈ s, f i) m v = ∑ i ∈ s, rActT (f i) m v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, rActT]
    have hz : ∀ l, rAct (0 : TAlg n) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons c l ih => simp [rAct, tBracket_zero_left, ih]
    simp [hz]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, rActT_add_left, ih]

lemma rActT_tMul {a b : TAlg n} {j k : ℕ}
    (ha : ∀ w, w.length ≠ j → a w = 0) (_hb : ∀ w, w.length ≠ k → b w = 0) (y : TAlg n) :
    rActT y (j + k) (tMul a b) = rActT (rActT y j a) k b := by
  conv_lhs => unfold rActT
  let e : (Fin j → Fin n) × (Fin k → Fin n) ≃ (Fin (j + k) → Fin n) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd j i))
      left_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun w => by
        ext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  conv_rhs => arg 1; unfold rActT
  rw [rActT_sum_left]
  simp_rw [rActT_smul_left]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [rActT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hofFn : List.ofFn (e (w₁, w₂)) = List.ofFn w₁ ++ List.ofFn w₂ := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hijk : i < j + k := by simpa using h₁
    simp only [e, Equiv.coe_fn_mk, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.castAdd k ⟨i, hi⟩ := rfl
      rw [this, Fin.append_left]
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.natAdd j ⟨i - j, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
  rw [hofFn, rAct_append, smul_smul]
  congr 1
  simp only [tMul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    have hlen : ((List.ofFn w₁ ++ List.ofFn w₂).take i).length ≠ j := by
      simp only [List.length_take, List.length_append, List.length_ofFn]
      have hi' : i ≤ (List.ofFn w₁ ++ List.ofFn w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [List.length_append, List.length_ofFn] at hi'
      omega
    rw [ha _ hlen, zero_mul]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by simp)

lemma dynkin_tMul {a b : TAlg n} {j k : ℕ} (hj : 1 ≤ j)
    (ha : ∀ w, w.length ≠ j → a w = 0) (_hb : ∀ w, w.length ≠ k → b w = 0) :
    dynkin (j + k) (tMul a b) = rActT (dynkin j a) k b := by
  unfold dynkin
  let e : (Fin j → Fin n) × (Fin k → Fin n) ≃ (Fin (j + k) → Fin n) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun i => w (Fin.natAdd j i))
      left_inv := fun p => by ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun w => by
        ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [Fin.append_left, Fin.append_right] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, rActT_sum_left]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [rActT_smul_left, rActT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  have hofFn : List.ofFn (e (w₁, w₂)) = List.ofFn w₁ ++ List.ofFn w₂ := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hijk : i < j + k := by simpa using h₁
    simp only [e, Equiv.coe_fn_mk, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.castAdd k ⟨i, hi⟩ := rfl
      rw [this, Fin.append_left]
    · have : (⟨i, hijk⟩ : Fin (j + k)) = Fin.natAdd j ⟨i - j, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
  have hbw : bracketWord (List.ofFn w₁ ++ List.ofFn w₂) = rAct (bracketWord (List.ofFn w₁)) (List.ofFn w₂) := by
    cases hw : List.ofFn w₁ with
    | nil =>
      have := congr_arg List.length hw; simp at this; omega
    | cons c rest =>
      rw [List.cons_append, bracketWord_eq_rAct, bracketWord_eq_rAct, rAct_append]
  rw [hofFn, hbw, smul_smul]
  congr 1
  simp only [tMul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    have hlen : ((List.ofFn w₁ ++ List.ofFn w₂).take i).length ≠ j := by
      simp only [List.length_take, List.length_append, List.length_ofFn]
      have hi' : i ≤ (List.ofFn w₁ ++ List.ofFn w₂).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [List.length_append, List.length_ofFn] at hi'
      omega
    rw [ha _ hlen, zero_mul]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by simp)

lemma eq_const_of_ofFn_singleton {u : Fin 1 → Fin n} {c : Fin n} (h : List.ofFn u = [c]) :
    u = fun _ => c := by
  have h1 : [u 0] = [c] := by simpa [List.ofFn_succ] using h
  have h0 : u 0 = c := (List.cons.inj h1).1
  funext i
  rw [Subsingleton.elim i 0, h0]

lemma rActT_bracketWord : ∀ (w : List (Fin n)), w ≠ [] → ∀ (y : TAlg n),
    rActT y w.length (bracketWord w) = tBracket y (bracketWord w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _ y
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, bracketWord, List.foldl_nil, rActT]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
      · simp [tSingle, rAct]
      · intro u _ hu
        have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
        rw [tSingle, if_neg hne, zero_smul]
      · simp
    · rw [bracketWord_append_singleton w hw c]
      have hlen : (w ++ [c]).length = w.length + 1 := by simp
      rw [hlen]
      conv_lhs => rw [tBracket]
      rw [rActT_sub_right]
      have h1 := rActT_tMul (bracketWord_homog w) (tSingle_homog c) y
      have h2 := rActT_tMul (tSingle_homog c) (bracketWord_homog w) y
      have hlen2 : 1 + w.length = w.length + 1 := Nat.add_comm 1 w.length
      rw [hlen2] at h2
      rw [h1, h2, ih hw y]
      have hsing : ∀ z : TAlg n, rActT z 1 (tSingle c) = tBracket z (tSingle c) := by
        intro z
        simp only [rActT]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, rAct]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      rw [hsing, hsing, ih hw (tBracket y (tSingle c))]
      symm
      rw [tBracket_jacobi, tBracket_anticomm (bracketWord w) (tBracket y (tSingle c))]
      funext z; simp [tBracket]; ring

lemma dynkin_bracketWord : ∀ (w : List (Fin n)), w ≠ [] →
    dynkin w.length (bracketWord w) = (w.length : ℝ) • bracketWord w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, Nat.cast_one, one_smul,
        bracketWord, List.foldl_nil, dynkin]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
      · simp [tSingle]
      · intro u _ hu
        have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
        rw [tSingle, if_neg hne, zero_smul]
      · simp
    · have hwlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
      rw [bracketWord_append_singleton w hw c]
      have hlen : (w ++ [c]).length = w.length + 1 := by simp
      rw [hlen, tBracket, dynkin_sub]
      have h1 := dynkin_tMul hwlen (bracketWord_homog w) (tSingle_homog c)
      have h2 := dynkin_tMul (le_refl 1) (tSingle_homog c) (bracketWord_homog w)
      have hlen2 : 1 + w.length = w.length + 1 := Nat.add_comm 1 w.length
      rw [hlen2] at h2
      rw [h1, h2, ih hw]
      have hd1 : dynkin 1 (tSingle c) = tSingle c := by
        simp only [dynkin]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, bracketWord]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      have hsing : ∀ z : TAlg n, rActT z 1 (tSingle c) = tBracket z (tSingle c) := by
        intro z
        simp only [rActT]
        rw [Finset.sum_eq_single (fun _ : Fin 1 => c)]
        · simp [tSingle, rAct]
        · intro u _ hu
          have hne : List.ofFn u ≠ [c] := fun heq => hu (eq_const_of_ofFn_singleton heq)
          rw [tSingle, if_neg hne, zero_smul]
        · simp
      rw [hd1, hsing, rActT_bracketWord w hw (tSingle c), tBracket_smul_left,
        tBracket_anticomm (tSingle c) (bracketWord w)]
      push_cast
      rw [add_smul, one_smul, sub_neg_eq_add]
      rfl

theorem dynkin_eq_nsmul {k : ℕ} (hk : 1 ≤ k) {L : TAlg n} (hL : L ∈ LieSpan n k) :
    dynkin k L = (k : ℝ) • L := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨w, rfl⟩
    have hne : List.ofFn w ≠ [] := by
      intro h; have := congr_arg List.length h; simp at this; omega
    simpa using dynkin_bracketWord (List.ofFn w) hne
  · simp [dynkin]
  · intro x y _ _ hx hy
    rw [dynkin_add, hx, hy, smul_add]
  · intro r x _ hx
    rw [dynkin_smul, hx, smul_comm]

end DSWAndBuild

section MagnusAndPaths

lemma tPow_smul (r : ℝ) (a : TAlg n) : ∀ m, tPow (r • a) m = (r ^ m) • tPow a m
  | 0 => by simp [tPow]
  | m + 1 => by
    rw [tPow, tPow_smul r a m, tSmul_tMul, tMul_tSmul, smul_smul, pow_succ, tPow]

lemma tExp_trunc {a : TAlg n} (ha : a [] = 0) (N : ℕ) (w : List (Fin n)) (hw : w.length ≤ N) :
    tExp a w = ∑ m ∈ Finset.range (N + 1), ((m.factorial : ℝ)⁻¹) * tPow a m w := by
  unfold tExp
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) ?_
  intro m _ hm
  have hlt : w.length < m := by simp only [Finset.mem_range] at hm; omega
  rw [tPow_eq_zero_of_lt ha m w hlt, mul_zero]

lemma tExp_zero : tExp (0 : TAlg n) = tOne := by
  funext w; simp only [tExp]
  rw [Finset.sum_eq_single 0]
  · simp [tPow]
  · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
  · simp

lemma tMul_tPow_comm (u : TAlg n) (m : ℕ) : tMul (tPow u m) u = tMul u (tPow u m) := by
  rw [← tPow, tPow_succ_left]

lemma tMul_comm_tExp {a b : TAlg n} (hb : b [] = 0) (hcomm : tMul a b = tMul b a) (r : ℝ) :
    tMul a (tExp (r • b)) = tMul (tExp (r • b)) a := by
  funext z
  have hpa : ∀ m, tMul a (tPow b m) = tMul (tPow b m) a := by
    intro m; induction m with
    | zero => simp [tPow, tMul_one, tOne_mul]
    | succ m ih => rw [tPow, ← tMul_assoc, ih, tMul_assoc, hcomm, ← tMul_assoc]
  have htr : ∀ u : List (Fin n), u.length ≤ z.length →
      tExp (r • b) u = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tPow b m u := by
    intro u hu
    have hb' : tExp (r • b) u = ∑ m ∈ Finset.range (u.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tPow b m u := by
      simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hb']
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hu)) ?_
    intro m _ hm; have hlt : u.length < m := by simp only [Finset.mem_range] at hm; omega
    rw [tPow_eq_zero_of_lt hb m u hlt, mul_zero]
  simp only [tMul]
  calc ∑ i ∈ Finset.range (z.length + 1), a (z.take i) * tExp (r • b) (z.drop i)
      = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tMul a (tPow b m) z := by
        simp_rw [fun i => htr (z.drop i) (by simp), Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * r ^ m) * tMul (tPow b m) a z := by
        refine Finset.sum_congr rfl fun m _ => by rw [hpa m]
    _ = ∑ i ∈ Finset.range (z.length + 1), tExp (r • b) (z.take i) * a (z.drop i) := by
        simp_rw [fun i => htr (z.take i) (by simp), Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma tMul_hasDerivAt {f g f' g' : ℝ → TAlg n} {r : ℝ}
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hg : ∀ v, HasDerivAt (fun τ => g τ v) (g' r v) r)
    (w : List (Fin n)) :
    HasDerivAt (fun τ => tMul (f τ) (g τ) w) (tMul (f' r) (g r) w + tMul (f r) (g' r) w) r := by
  simp only [tMul]
  have hd := HasDerivAt.fun_sum (u := Finset.range (w.length + 1)) fun i _ =>
    (hf (w.take i)).mul (hg (w.drop i))
  have heq : ∑ i ∈ Finset.range (w.length + 1),
      (f' r (w.take i) * g r (w.drop i) + f r (w.take i) * g' r (w.drop i)) =
      tMul (f' r) (g r) w + tMul (f r) (g' r) w := Finset.sum_add_distrib
  rw [heq] at hd
  exact hd

lemma tExp_neg_smul_deriv {a : TAlg n} (ha : a [] = 0) (w : List (Fin n)) (r : ℝ) :
    HasDerivAt (fun τ => tExp ((-τ) • a) w) (tMul (tExp ((-r) • a)) (-a) w) r := by
  have h := (tExp_smul_deriv ha w (-r)).comp r (hasDerivAt_neg r)
  have heq : tMul (tExp ((-r) • a)) a w * -1 = tMul (tExp ((-r) • a)) (-a) w := by
    have hneg : (-a) = (-1 : ℝ) • a := by funext z; simp
    rw [hneg, tMul_tSmul]; simp
  rw [heq] at h
  exact h

lemma tPow_hasDerivAt_comm {f f' : ℝ → TAlg n} {r : ℝ}
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hcomm : tMul (f r) (f' r) = tMul (f' r) (f r)) :
    ∀ (m : ℕ) (w : List (Fin n)),
      HasDerivAt (fun τ => tPow (f τ) m w) ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w) r
  | 0, w => by
    simp only [tPow, Nat.cast_zero, zero_mul]
    exact hasDerivAt_const r (tOne w)
  | m + 1, w => by
    have hprev := tPow_hasDerivAt_comm hf hcomm m
    have hmul := tMul_hasDerivAt (f := fun τ => tPow (f τ) m) (g := f)
      (f' := fun _ => (m : ℝ) • tMul (tPow (f r) (m - 1)) (f' r)) (g' := f')
      (fun v => hprev v) hf w
    have heq : tMul ((m : ℝ) • tMul (tPow (f r) (m - 1)) (f' r)) (f r) w + tMul (tPow (f r) m) (f' r) w =
        (((m + 1 : ℕ) : ℝ) * tMul (tPow (f r) (m + 1 - 1)) (f' r) w) := by
      cases m with
      | zero =>
        simp [tPow, zero_tMul, tOne_mul]
      | succ k =>
        have hcomm_pow : tMul (tMul (tPow (f r) k) (f' r)) (f r) = tMul (tPow (f r) (k + 1)) (f' r) := by
          rw [tMul_assoc, ← hcomm, ← tMul_assoc, ← tPow]
        simp only [Nat.add_sub_cancel, tSmul_tMul, hcomm_pow, Pi.smul_apply, smul_eq_mul]
        push_cast; ring
    rw [heq] at hmul
    exact hmul

lemma tExp_hasDerivAt_comm {f f' : ℝ → TAlg n} {r : ℝ}
    (h0 : ∀ τ, f τ [] = 0)
    (hf : ∀ v, HasDerivAt (fun τ => f τ v) (f' r v) r)
    (hcomm : tMul (f r) (f' r) = tMul (f' r) (f r))
    (w : List (Fin n)) :
    HasDerivAt (fun τ => tExp (f τ) w) (tMul (tExp (f r)) (f' r) w) r := by
  have hd : HasDerivAt (fun τ => tExp (f τ) w)
      (∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹) * ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w)) r :=
    HasDerivAt.fun_sum fun m _ => (tPow_hasDerivAt_comm hf hcomm m w).const_mul _
  have heq : ∑ m ∈ Finset.range (w.length + 1),
        ((m.factorial : ℝ)⁻¹) * ((m : ℝ) * tMul (tPow (f r) (m - 1)) (f' r) w) =
      tMul (tExp (f r)) (f' r) w := by
    have h1 : tMul (tExp (f r)) (f' r) w =
        ∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tMul (tPow (f r) m) (f' r) w := by
      simp only [tMul]
      calc ∑ i ∈ Finset.range (w.length + 1), tExp (f r) (w.take i) * f' r (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1), ((m.factorial : ℝ)⁻¹) * tPow (f r) m (w.take i)) * f' r (w.drop i) := by
            refine Finset.sum_congr rfl fun i _ => by rw [tExp_trunc (h0 r) w.length (w.take i) (by simp)]
        _ = ∑ m ∈ Finset.range (w.length + 1),
              ((m.factorial : ℝ)⁻¹) * (∑ i ∈ Finset.range (w.length + 1), tPow (f r) m (w.take i) * f' r (w.drop i)) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have hf'0 : f' r [] = 0 := by
      have h1 := hf []
      have h2 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const r 0
      have heq0 : (fun τ => f τ []) = fun _ => 0 := funext h0
      rw [heq0] at h1
      exact h1.unique h2
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw; simp [tPow, tOne_mul, hf'0]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : ((k + 1).factorial : ℝ)⁻¹ * tMul (tPow (f r) (k + 1)) (f' r) w = 0 := by
        have hz : tMul (tPow (f r) (k + 1)) (f' r) w = 0 := by
          simp only [tMul]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hlt : i < k + 1
          · rw [tPow_eq_zero_of_lt (h0 r) (k + 1) (w.take i) (by simp; omega), zero_mul]
          · have hd0 : w.drop i = [] := by rw [List.drop_eq_nil_iff]; omega
            rw [hd0, hf'0, mul_zero]
        rw [hz, mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; field_simp
  rw [heq] at hd
  exact hd

lemma tMul_neg_right (a b : TAlg n) : tMul a (-b) = -(tMul a b) := by
  have hs : -b = (-1 : ℝ) • b := by funext z; simp
  rw [hs, tMul_tSmul]; funext z; simp

lemma tMul_cancel_comm (a b c : TAlg n) (hbc : tMul b c = tMul c b) (w : List (Fin n)) :
    tMul (tMul a (tMul b c)) c w + tMul a (-(tMul c (tMul b c))) w = 0 := by
  have h0 : tMul (tMul a (tMul b c)) c = tMul a (tMul c (tMul b c)) := by
    calc tMul (tMul a (tMul b c)) c
        = tMul a (tMul (tMul b c) c) := tMul_assoc _ _ _
      _ = tMul a (tMul (tMul c b) c) := by rw [hbc]
      _ = tMul a (tMul c (tMul b c)) := by rw [tMul_assoc]
  rw [h0, tMul_neg_right]; simp

lemma tLog_line_deriv {u : TAlg n} (hu : u [] = 0) (r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun τ : ℝ => tLog (tOne + τ • u) w) (tMul u (tInv (tOne + r • u)) w) r := by
  have hG0 : ∀ τ : ℝ, ((tOne + τ • u : TAlg n) []) = 1 := fun τ => by
    change tOne [] + τ * u [] = 1; simp [tOne, hu]
  have hGu : ∀ τ : ℝ, (tOne + τ • u : TAlg n) - tOne = τ • u := fun τ => by
    funext z; change (tOne z + τ * u z) - tOne z = τ * u z; ring
  have hAeq : (fun τ => tLog (tOne + τ • u) w) = fun τ =>
      ∑ m ∈ Finset.range (w.length + 1),
        (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w) * τ ^ m := by
    funext τ; simp only [tLog, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hAeq]
  have hd := HasDerivAt.fun_sum (u := Finset.range (w.length + 1)) fun m _ =>
    (hasDerivAt_pow m r).const_mul (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w)
  have hF : tMul u (tInv (tOne + r • u)) w =
      ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * r ^ m * tPow u (m + 1) w := by
    simp only [tMul]
    calc ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tInv (tOne + r • u) (w.drop i)
        = ∑ i ∈ Finset.range (w.length + 1),
            u (w.take i) * ∑ m ∈ Finset.range (w.length + 1), (-1 : ℝ) ^ m * (r ^ m * tPow u m (w.drop i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have htr := tInv_eq_trunc (hG0 r) w.length (w.drop i) (by simp)
          simp only [htr, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
      _ = ∑ m ∈ Finset.range (w.length + 1),
            (-1 : ℝ) ^ m * r ^ m * ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun m _ => by
            have : tPow u (m + 1) w = ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tPow u m (w.drop i) := by
              rw [tPow_succ_left]; rfl
            rw [this]
  have heq : ∑ m ∈ Finset.range (w.length + 1),
        (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * tPow u m w) * ((m : ℝ) * r ^ (m - 1)) =
      tMul u (tInv (tOne + r • u)) w := by
    rw [hF]
    cases hk : w.length with
    | zero =>
      have hw : w = [] := List.eq_nil_of_length_eq_zero hk
      subst hw; simp [tPow, tOne_mul, hu]
    | succ k =>
      conv_lhs => rw [Finset.sum_range_succ']
      simp only [ite_true, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      conv_rhs => rw [Finset.sum_range_succ]
      have htop : (-1 : ℝ) ^ (k + 1) * r ^ (k + 1) * tPow u (k + 1 + 1) w = 0 := by
        rw [tPow_eq_zero_of_lt hu (k + 2) w (by omega), mul_zero]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpow1 : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by rw [pow_succ, pow_succ]; ring
      rw [hpow1]; field_simp
  rw [heq] at hd
  exact hd

lemma tInv_line_deriv {u : TAlg n} (hu : u [] = 0) (r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun τ => tInv (tOne + τ • u) w)
      (-(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u))) w)) r := by
  let G : ℝ → TAlg n := fun τ => tOne + τ • u
  have hG0 : ∀ τ, G τ [] = 1 := fun τ => by simp [G, tOne, hu]
  have hGu : ∀ τ, G τ - tOne = τ • u := fun τ => by funext z; simp [G]
  let F : ℝ → TAlg n := fun τ => tInv (G τ)
  have hF_diff : ∀ v, DifferentiableAt ℝ (fun τ => F τ v) r := by
    intro v
    have hFeq : (fun τ => F τ v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1), ((-1 : ℝ) ^ m * tPow u m v) * τ ^ m := by
      funext τ; simp only [F, tInv, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hFeq]
    exact DifferentiableAt.fun_sum fun m _ => (differentiableAt_pow m).const_mul _
  let F' : TAlg n := fun v => deriv (fun τ => F τ v) r
  have hFd : ∀ v, HasDerivAt (fun τ => F τ v) (F' v) r := fun v => (hF_diff v).hasDerivAt
  have hGd : ∀ v, HasDerivAt (fun τ => G τ v) (u v) r := by
    intro v
    have : HasDerivAt (fun τ => tOne v + τ * u v) (0 + 1 * u v) r :=
      (hasDerivAt_const r (tOne v)).add ((hasDerivAt_id r).mul_const (u v))
    simpa [G] using this
  have hprod_d : ∀ z, tMul u (F r) z + tMul (G r) F' z = 0 := by
    intro z
    have h1 := tMul_hasDerivAt (f := G) (g := F) (f' := fun _ => u) (g' := fun _ => F') hGd hFd z
    have hconst : (fun τ => tMul (G τ) (F τ) z) = fun _ => tOne z := by
      funext τ; rw [tMul_tInv (hG0 τ)]
    rw [hconst] at h1
    exact h1.unique (hasDerivAt_const r (tOne z))
  have hGF' : tMul (G r) F' = -(tMul u (F r)) := by
    funext z; simp only [Pi.neg_apply]; linarith [hprod_d z]
  have hF'_eq : F' = -(tMul (F r) (tMul u (F r))) := by
    calc F' = tMul tOne F' := (tOne_mul _).symm
      _ = tMul (tMul (F r) (G r)) F' := by rw [tInv_tMul (hG0 r)]
      _ = tMul (F r) (tMul (G r) F') := tMul_assoc _ _ _
      _ = tMul (F r) (-(tMul u (F r))) := by rw [hGF']
      _ = -(tMul (F r) (tMul u (F r))) := by
        have hs : -(tMul u (F r)) = (-1 : ℝ) • tMul u (F r) := by funext z; simp
        rw [hs, tMul_tSmul]; funext z; simp
  have hval : F' w = -(tMul (F r) (tMul u (F r)) w) := congr_fun hF'_eq w
  rw [← hval]
  exact hFd w

lemma tLog_line_comm {u : TAlg n} (hu : u [] = 0) (r : ℝ) :
    tMul (tLog (tOne + r • u)) (tMul u (tInv (tOne + r • u))) =
      tMul (tMul u (tInv (tOne + r • u))) (tLog (tOne + r • u)) := by
  have hG0 : (tOne + r • u : TAlg n) [] = 1 := by
    change tOne [] + r * u [] = 1; simp [tOne, hu]
  have hGu : (tOne + r • u : TAlg n) - tOne = r • u := by
    funext w; change (tOne w + r * u w) - tOne w = r * u w; ring
  have hu_comm_pow : ∀ m, tMul u (tPow u m) = tMul (tPow u m) u := fun m => (tMul_tPow_comm u m).symm
  have hcomm_u : tMul (tLog (tOne + r • u)) u = tMul u (tLog (tOne + r • u)) := by
    funext w
    have htrunc : ∀ z : List (Fin n), z.length ≤ w.length →
        tLog (tOne + r • u) z = ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m z := by
      intro z hz
      have hbase : tLog (tOne + r • u) z = ∑ m ∈ Finset.range (z.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m z := by
        simp only [tLog, hGu, tPow_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hbase]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
      intro m _ hm; have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [tPow_eq_zero_of_lt hu m z hlt, mul_zero]
    simp only [tMul]
    have hL1 : ∑ i ∈ Finset.range (w.length + 1), tLog (tOne + r • u) (w.take i) * u (w.drop i) =
        ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tMul (tPow u m) u w := by
      calc ∑ i ∈ Finset.range (w.length + 1), tLog (tOne + r • u) (w.take i) * u (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              (∑ m ∈ Finset.range (w.length + 1),
                (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m (w.take i)) * u (w.drop i) :=
            Finset.sum_congr rfl fun i _ => by rw [htrunc (w.take i) (by simp)]
        _ = _ := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hR1 : ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tLog (tOne + r • u) (w.drop i) =
        ∑ m ∈ Finset.range (w.length + 1),
          (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tMul u (tPow u m) w := by
      calc ∑ i ∈ Finset.range (w.length + 1), u (w.take i) * tLog (tOne + r • u) (w.drop i)
          = ∑ i ∈ Finset.range (w.length + 1),
              u (w.take i) * ∑ m ∈ Finset.range (w.length + 1),
                (if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * r ^ m) * tPow u m (w.drop i) :=
            Finset.sum_congr rfl fun i _ => by rw [htrunc (w.drop i) (by simp)]
        _ = _ := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [tMul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hL1, hR1]
    refine Finset.sum_congr rfl fun m _ => by rw [hu_comm_pow m]
  have hcomm_F : tMul (tLog (tOne + r • u)) (tInv (tOne + r • u)) =
      tMul (tInv (tOne + r • u)) (tLog (tOne + r • u)) := by
    have hGcomm : tMul (tLog (tOne + r • u)) (tOne + r • u) = tMul (tOne + r • u) (tLog (tOne + r • u)) := by
      simp only [tMul_add, add_tMul, tMul_one, tOne_mul, tMul_tSmul, tSmul_tMul, hcomm_u]
    calc tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))
        = tMul tOne (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (tOne + r • u)) (tOne + r • u)) (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [tInv_tMul hG0]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tOne + r • u) (tLog (tOne + r • u))) (tInv (tOne + r • u))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tLog (tOne + r • u)) (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [hGcomm]
      _ = tMul (tInv (tOne + r • u)) (tMul (tLog (tOne + r • u)) (tMul (tOne + r • u) (tInv (tOne + r • u)))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tLog (tOne + r • u)) := by rw [tMul_tInv hG0, tMul_one]
  calc tMul (tLog (tOne + r • u)) (tMul u (tInv (tOne + r • u)))
      = tMul (tMul (tLog (tOne + r • u)) u) (tInv (tOne + r • u)) := (tMul_assoc _ _ _).symm
    _ = tMul (tMul u (tLog (tOne + r • u))) (tInv (tOne + r • u)) := by rw [hcomm_u]
    _ = tMul u (tMul (tLog (tOne + r • u)) (tInv (tOne + r • u))) := tMul_assoc _ _ _
    _ = tMul u (tMul (tInv (tOne + r • u)) (tLog (tOne + r • u))) := by rw [hcomm_F]
    _ = tMul (tMul u (tInv (tOne + r • u))) (tLog (tOne + r • u)) := (tMul_assoc _ _ _).symm

lemma tExp_tLog_aux {u : TAlg n} (hu : u [] = 0) : tExp (tLog (tOne + u)) = tOne + u := by
  have hG0 : ∀ τ : ℝ, (tOne + τ • u : TAlg n) [] = 1 := fun τ => by
    change tOne [] + τ * u [] = 1; simp [tOne, hu]
  have hA0 : ∀ τ : ℝ, tLog (tOne + τ • u) [] = 0 := fun τ => by simp [tLog]
  have hu_comm_F : ∀ r : ℝ, tMul u (tInv (tOne + r • u)) = tMul (tInv (tOne + r • u)) u := by
    intro r
    have hGcomm : tMul u (tOne + r • u) = tMul (tOne + r • u) u := by
      simp only [tMul_add, add_tMul, tMul_one, tOne_mul, tMul_tSmul, tSmul_tMul]
    calc tMul u (tInv (tOne + r • u))
        = tMul tOne (tMul u (tInv (tOne + r • u))) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (tOne + r • u)) (tOne + r • u)) (tMul u (tInv (tOne + r • u))) := by
          rw [tInv_tMul (hG0 r)]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul (tOne + r • u) u) (tInv (tOne + r • u))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) (tMul (tMul u (tOne + r • u)) (tInv (tOne + r • u))) := by
          rw [hGcomm]
      _ = tMul (tInv (tOne + r • u)) (tMul u (tMul (tOne + r • u) (tInv (tOne + r • u)))) := by
          simp only [tMul_assoc]
      _ = tMul (tInv (tOne + r • u)) u := by rw [tMul_tInv (hG0 r), tMul_one]
  have hQ : ∀ w, tMul (tExp (tLog (tOne + (1 : ℝ) • u))) (tInv (tOne + (1 : ℝ) • u)) w =
      tMul (tExp (tLog (tOne + (0 : ℝ) • u))) (tInv (tOne + (0 : ℝ) • u)) w := by
    intro w
    have hQd : ∀ r : ℝ, HasDerivAt (fun τ : ℝ => tMul (tExp (tLog (tOne + τ • u))) (tInv (tOne + τ • u)) w) 0 r := by
      intro r
      have hEd : ∀ v, HasDerivAt (fun τ : ℝ => tExp (tLog (tOne + τ • u)) v)
          (tMul (tExp (tLog (tOne + r • u))) (tMul u (tInv (tOne + r • u))) v) r :=
        fun v => tExp_hasDerivAt_comm
          (f := fun τ : ℝ => tLog (tOne + τ • u))
          (f' := fun r : ℝ => tMul u (tInv (tOne + r • u)))
          hA0 (tLog_line_deriv hu r) (tLog_line_comm hu r) v
      have hFd : ∀ v, HasDerivAt (fun τ : ℝ => tInv (tOne + τ • u) v)
          ((-(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u)))) : TAlg n) v) r :=
        fun v => by simpa only [Pi.neg_apply] using tInv_line_deriv hu r v
      have hmul := tMul_hasDerivAt
        (f := fun τ : ℝ => tExp (tLog (tOne + τ • u)))
        (g := fun τ : ℝ => tInv (tOne + τ • u))
        (f' := fun r : ℝ => tMul (tExp (tLog (tOne + r • u))) (tMul u (tInv (tOne + r • u))))
        (g' := fun r : ℝ => -(tMul (tInv (tOne + r • u)) (tMul u (tInv (tOne + r • u)))))
        hEd hFd w
      have hzero := tMul_cancel_comm (tExp (tLog (tOne + r • u))) u (tInv (tOne + r • u)) (hu_comm_F r) w
      rw [hzero] at hmul
      exact hmul
    exact is_const_of_deriv_eq_zero (fun r => (hQd r).differentiableAt)
      (fun r => (hQd r).deriv) 1 0
  have hA0_zero : tLog (tOne (n := n)) = 0 := by
    funext w; simp only [tLog, sub_self]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rfl
    · cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
  have hF0 : tInv (tOne (n := n)) = tOne := by
    funext w; simp only [tInv, sub_self]
    rw [Finset.sum_eq_single 0]
    · simp [tPow]
    · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [tPow, tMul_zero]
    · simp
  have hQ1 : tMul (tExp (tLog (tOne + u))) (tInv (tOne + u)) = tOne := by
    funext w
    have := hQ w
    simp only [one_smul, zero_smul, add_zero, hA0_zero, tExp_zero, hF0, tMul_one] at this
    exact this
  have hG10 : (tOne + u : TAlg n) [] = 1 := by change tOne [] + u [] = 1; simp [tOne, hu]
  calc tExp (tLog (tOne + u)) = tMul (tExp (tLog (tOne + u))) tOne := (tMul_one _).symm
    _ = tMul (tExp (tLog (tOne + u))) (tMul (tInv (tOne + u)) (tOne + u)) := by rw [tInv_tMul hG10]
    _ = tMul (tMul (tExp (tLog (tOne + u))) (tInv (tOne + u))) (tOne + u) := (tMul_assoc _ _ _).symm
    _ = tMul tOne (tOne + u) := by rw [hQ1]
    _ = tOne + u := tOne_mul _

lemma tExp_tLog {g : TAlg n} (hg : g [] = 1) : tExp (tLog g) = g := by
  have hu : (g - tOne : TAlg n) [] = 0 := by change g [] - tOne [] = 0; simp [tOne, hg]
  have heq : tOne + (g - tOne) = g := by funext w; change tOne w + (g w - tOne w) = g w; ring
  rw [← heq]
  exact tExp_tLog_aux hu

lemma tExp_neg_mul {a : TAlg n} (ha : a [] = 0) : tMul (tExp (-a)) (tExp a) = tOne := by
  have hQ : ∀ w, tMul (tExp ((-(1 : ℝ)) • a)) (tExp ((1 : ℝ) • a)) w =
      tMul (tExp ((-(0 : ℝ)) • a)) (tExp ((0 : ℝ) • a)) w := by
    intro w
    have hQd : ∀ r : ℝ, HasDerivAt (fun τ => tMul (tExp ((-τ) • a)) (tExp (τ • a)) w) 0 r := by
      intro r
      have h1 : ∀ v, HasDerivAt (fun τ => tExp ((-τ) • a) v) (tMul (tExp ((-r) • a)) (-a) v) r :=
        fun v => tExp_neg_smul_deriv ha v r
      have h2 : ∀ v, HasDerivAt (fun τ => tExp (τ • a) v) (tMul (tExp (r • a)) a v) r :=
        fun v => tExp_smul_deriv ha v r
      have hm := tMul_hasDerivAt (f := fun τ => tExp ((-τ) • a)) (g := fun τ => tExp (τ • a))
        (f' := fun r => tMul (tExp ((-r) • a)) (-a)) (g' := fun r => tMul (tExp (r • a)) a) h1 h2 w
      have hz : tMul (tMul (tExp ((-r) • a)) (-a)) (tExp (r • a)) w +
          tMul (tExp ((-r) • a)) (tMul (tExp (r • a)) a) w = 0 := by
        have h0 : tMul (tMul (tExp ((-r) • a)) (-a)) (tExp (r • a)) +
            tMul (tExp ((-r) • a)) (tMul (tExp (r • a)) a) = 0 := by
          have hneg : (-a) = (-1 : ℝ) • a := by funext z; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_assoc, tMul_comm_tExp ha rfl r]
          funext z; simp
        exact congr_fun h0 w
      rw [hz] at hm; exact hm
    exact is_const_of_deriv_eq_zero (fun r => (hQd r).differentiableAt) (fun r => (hQd r).deriv) 1 0
  funext w
  have := hQ w
  simp only [neg_smul, one_smul, zero_smul, neg_zero, tExp_zero, tMul_one] at this
  exact this

def adPow (a : TAlg n) : ℕ → TAlg n → TAlg n
  | 0, b => b
  | m + 1, b => tBracket a (adPow a m b)

lemma adPow_eq_zero_of_lt {a : TAlg n} (ha : a [] = 0) (b : TAlg n) :
    ∀ (m : ℕ) (w : List (Fin n)), w.length < m → adPow a m b w = 0
  | 0, w, hw => by omega
  | m + 1, w, hw => by
    simp only [adPow, tBracket, Pi.sub_apply, tMul]
    have h1 : ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * adPow a m b (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      cases i with
      | zero => simp [ha]
      | succ i' =>
        have hlen : (w.drop (i' + 1)).length < m := by simp; omega
        rw [adPow_eq_zero_of_lt ha b m _ hlen, mul_zero]
    have h2 : ∑ i ∈ Finset.range (w.length + 1), adPow a m b (w.take i) * a (w.drop i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : i < m
      · rw [adPow_eq_zero_of_lt ha b m (w.take i) (by simp; omega), zero_mul]
      · have hd : w.drop i = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hd, ha, mul_zero]
    rw [h1, h2, sub_self]

lemma conj_tExp_eq_adPow {a b : TAlg n} (ha : a [] = 0) (u : ℝ) (v : List (Fin n)) :
    tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) v =
      ∑ m ∈ Finset.range (v.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow a m b v := by
  let P : ℝ → TAlg n := fun r z =>
    ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b z
  have hP_d : ∀ r z, HasDerivAt (fun τ => P τ z) (-(tBracket a (P r) z)) r := by
    intro r z
    have hd : HasDerivAt (fun τ => P τ z)
        (∑ m ∈ Finset.range (z.length + 1),
          ((-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ)) * adPow a m b z) r := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have h1 : HasDerivAt (fun τ => (-τ) ^ m) ((m : ℝ) * (-r) ^ (m - 1) * (-1)) r :=
        (hasDerivAt_pow m (-r)).comp r (hasDerivAt_neg r)
      have h2 := (h1.div_const (m.factorial : ℝ)).mul_const (adPow a m b z)
      have hring : ((m : ℝ) * (-r) ^ (m - 1) * -1) / (m.factorial : ℝ) * adPow a m b z =
          (-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ) * adPow a m b z := by ring
      rw [hring] at h2; exact h2
    have htr : ∀ q : List (Fin n), q.length ≤ z.length →
        P r q = ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b q := by
      intro q hq; unfold P
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hq)) ?_
      intro m _ hm; have hlt : q.length < m := by simp only [Finset.mem_range] at hm; omega
      rw [adPow_eq_zero_of_lt ha b m q hlt, mul_zero]
    have hbr : tBracket a (P r) z =
        ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a (m + 1) b z := by
      have hL1 : tMul a (P r) z =
          ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * tMul a (adPow a m b) z := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (z.length + 1), a (z.take i) * P r (z.drop i)
            = ∑ i ∈ Finset.range (z.length + 1),
                a (z.take i) * ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b (z.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (z.drop i) (by simp)]
          _ = _ := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
      have hL2 : tMul (P r) a z =
          ∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * tMul (adPow a m b) a z := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (z.length + 1), P r (z.take i) * a (z.drop i)
            = ∑ i ∈ Finset.range (z.length + 1),
                (∑ m ∈ Finset.range (z.length + 1), ((-r) ^ m / (m.factorial : ℝ)) * adPow a m b (z.take i)) * a (z.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (z.take i) (by simp)]
          _ = _ := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp only [tBracket, Pi.sub_apply, hL1, hL2, ← Finset.sum_sub_distrib, adPow]
      refine Finset.sum_congr rfl fun m _ => by ring
    have heq : ∑ m ∈ Finset.range (z.length + 1),
          ((-(m : ℝ) * (-r) ^ (m - 1)) / (m.factorial : ℝ)) * adPow a m b z =
        -(tBracket a (P r) z) := by
      rw [hbr, ← Finset.sum_neg_distrib]
      cases hk : z.length with
      | zero =>
        have hz : z = [] := List.eq_nil_of_length_eq_zero hk
        subst hz; simp [adPow, tBracket, tMul, ha]
      | succ k =>
        conv_lhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, neg_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
        conv_rhs => rw [Finset.sum_range_succ]
        have htop : -(((-r) ^ (k + 1) / ((k + 1).factorial : ℝ)) * adPow a (k + 1 + 1) b z) = 0 := by
          rw [adPow_eq_zero_of_lt ha b (k + 2) z (by omega), mul_zero, neg_zero]
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
    rw [heq] at hd; exact hd
  have hM_const : ∀ z, tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a))) z = b z := by
    intro z
    have hMd : ∀ r, HasDerivAt (fun τ => tMul (tExp (τ • a)) (tMul (P τ) (tExp ((-τ) • a))) z) 0 r := by
      intro r
      have h1 : ∀ q, HasDerivAt (fun τ => tExp (τ • a) q) (tMul (tExp (r • a)) a q) r :=
        fun q => tExp_smul_deriv ha q r
      have h2 : ∀ q, HasDerivAt (fun τ => tExp ((-τ) • a) q) (tMul (-a) (tExp ((-r) • a)) q) r := by
        intro q
        have h := tExp_neg_smul_deriv ha q r
        have hc : tMul (tExp ((-r) • a)) (-a) = tMul (-a) (tExp ((-r) • a)) := by
          have hneg : (-a) = (-1 : ℝ) • a := by funext y; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_comm_tExp ha rfl (-r)]
        rw [hc] at h; exact h
      have h23 : ∀ q, HasDerivAt (fun τ => tMul (P τ) (tExp ((-τ) • a)) q)
          (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) q + tMul (P r) (tMul (-a) (tExp ((-r) • a))) q) r :=
        fun q => tMul_hasDerivAt (f := P) (g := fun τ => tExp ((-τ) • a))
          (f' := fun r => -(tBracket a (P r))) (g' := fun r => tMul (-a) (tExp ((-r) • a))) (hP_d r) h2 q
      have htot := tMul_hasDerivAt (f := fun τ => tExp (τ • a)) (g := fun τ => tMul (P τ) (tExp ((-τ) • a)))
        (f' := fun r => tMul (tExp (r • a)) a)
        (g' := fun r => tMul (-(tBracket a (P r))) (tExp ((-r) • a)) + tMul (P r) (tMul (-a) (tExp ((-r) • a))))
        h1 h23 z
      have hzero : tMul (tMul (tExp (r • a)) a) (tMul (P r) (tExp ((-r) • a))) z +
          tMul (tExp (r • a)) (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) +
            tMul (P r) (tMul (-a) (tExp ((-r) • a)))) z = 0 := by
        have h0 : tMul (tMul (tExp (r • a)) a) (tMul (P r) (tExp ((-r) • a))) +
            tMul (tExp (r • a)) (tMul (-(tBracket a (P r))) (tExp ((-r) • a)) +
              tMul (P r) (tMul (-a) (tExp ((-r) • a)))) = 0 := by
          have hn1 : -(tBracket a (P r)) = tMul (P r) a - tMul a (P r) := by funext y; simp [tBracket]
          have hn2 : (-a) = (-1 : ℝ) • a := by funext y; simp
          rw [hn1, hn2, tSmul_tMul, tMul_tSmul, sub_tMul, tMul_add, tMul_sub, tMul_tSmul]
          simp only [tMul_assoc]
          funext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
        exact congr_fun h0 z
      rw [hzero] at htot; exact htot
    have h0 := is_const_of_deriv_eq_zero (fun r => (hMd r).differentiableAt) (fun r => (hMd r).deriv) u 0
    have hP0 : P 0 z = b z := by
      simp only [P, neg_zero]
      rw [Finset.sum_eq_single 0]
      · simp [adPow]
      · intro m _ hm; cases m with | zero => exact (hm rfl).elim | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
      · simp
    rw [h0]; simp only [zero_smul, neg_zero, tExp_zero, tOne_mul, tMul_one, hP0]
  have hM : tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a))) = b := funext hM_const
  have hinvL : tMul (tExp ((-u) • a)) (tExp (u • a)) = tOne := by
    have := tExp_neg_mul (a := u • a) (by simp [ha])
    simpa [neg_smul] using this
  have heq : P u = tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) := by
    calc P u = tMul tOne (tMul (P u) tOne) := by rw [tMul_one, tOne_mul]
      _ = tMul (tMul (tExp ((-u) • a)) (tExp (u • a)))
            (tMul (P u) (tMul (tExp ((-u) • a)) (tExp (u • a)))) := by rw [hinvL]
      _ = tMul (tExp ((-u) • a))
            (tMul (tMul (tExp (u • a)) (tMul (P u) (tExp ((-u) • a)))) (tExp (u • a))) := by
          simp only [tMul_assoc]
      _ = tMul (tMul (tExp ((-u) • a)) b) (tExp (u • a)) := by rw [hM, ← tMul_assoc]
  exact (congr_fun heq v).symm

lemma tExp_logDeriv_formula {L L' : ℝ → TAlg n} {t : ℝ}
    (hL0 : ∀ τ, L τ [] = 0)
    (hLd : ∀ v, HasDerivAt (fun τ => L τ v) (L' t v) t)
    (w : List (Fin n)) :
    tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w =
      ∑ m ∈ Finset.range (w.length + 1),
        ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
  have hL_diff : ∀ v, DifferentiableAt ℝ (fun τ => L τ v) t := fun v => (hLd v).differentiableAt
  have hPow_diff : ∀ m v, DifferentiableAt ℝ (fun τ => tPow (L τ) m v) t := by
    intro m; induction m with
    | zero => intro v; exact differentiableAt_const _
    | succ m ih =>
      intro v; simp only [tPow, tMul]
      exact DifferentiableAt.fun_sum fun i _ => (ih _).mul (hL_diff _)
  let Ep : ℝ → TAlg n := fun u v =>
    ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * deriv (fun τ => tPow (L τ) m v) t
  have hEp_eq_deriv : ∀ u v, HasDerivAt (fun τ => tExp (u • L τ) v) (Ep u v) t := by
    intro u v
    have hEq : (fun τ => tExp (u • L τ) v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m v := by
      funext τ; simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hEq]
    exact HasDerivAt.fun_sum fun m _ => (hPow_diff m v).hasDerivAt.const_mul _
  have hEp1 : ∀ v, Ep 1 v = deriv (fun τ => tExp (L τ) v) t := by
    intro v; have h := hEp_eq_deriv 1 v; simp only [one_smul] at h; exact h.deriv.symm
  have hEp0 : Ep 0 = 0 := by
    funext v; simp only [Ep, Pi.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    cases m with
    | zero =>
      have : (fun τ => tPow (L τ) 0 v) = fun _ => tOne v := rfl
      rw [this, deriv_const, mul_zero]
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  have hEp_u_deriv : ∀ u v,
      HasDerivAt (fun r => Ep r v) (tMul (L' t) (tExp (u • L t)) v + tMul (L t) (Ep u) v) u := by
    intro u v
    have hd1 : HasDerivAt (fun r => Ep r v)
        (∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * deriv (fun τ => tPow (L τ) m v) t) u :=
      HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pow m u).const_mul (m.factorial : ℝ)⁻¹).mul_const _
    have hmul_tau : HasDerivAt (fun τ => tMul (L τ) (tExp (u • L τ)) v)
        (tMul (L' t) (tExp (u • L t)) v + tMul (L t) (Ep u) v) t :=
      tMul_hasDerivAt (f := L) (g := fun τ => tExp (u • L τ)) (f' := L') (g' := fun _ => Ep u) hLd (hEp_eq_deriv u) v
    have hmul_eq : (fun τ => tMul (L τ) (tExp (u • L τ)) v) = fun τ =>
        ∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * tPow (L τ) m v := by
      funext τ
      have htr : ∀ z : List (Fin n), z.length ≤ v.length →
          tExp (u • L τ) z = ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m z := by
        intro z hz
        have hb : tExp (u • L τ) z = ∑ m ∈ Finset.range (z.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m z := by
          simp only [tExp, tPow_smul, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hb]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hz)) ?_
        intro m _ hm; have hlt : z.length < m := by simp only [Finset.mem_range] at hm; omega
        rw [tPow_eq_zero_of_lt (hL0 τ) m z hlt, mul_zero]
      have h1 : tMul (L τ) (tExp (u • L τ)) v =
          ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) (m + 1) v := by
        simp only [tMul]
        calc ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tExp (u • L τ) (v.drop i)
            = ∑ i ∈ Finset.range (v.length + 1),
                L τ (v.take i) * ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) * tPow (L τ) m (v.drop i) :=
              Finset.sum_congr rfl fun i _ => by rw [htr (v.drop i) (by simp)]
          _ = ∑ m ∈ Finset.range (v.length + 1), ((m.factorial : ℝ)⁻¹ * u ^ m) *
                ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tPow (L τ) m (v.drop i) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have : tPow (L τ) (m + 1) v = ∑ i ∈ Finset.range (v.length + 1), L τ (v.take i) * tPow (L τ) m (v.drop i) := by
                rw [tPow_succ_left]; rfl
              rw [this]
      rw [h1]
      cases hk : v.length with
      | zero =>
        have hv : v = [] := List.eq_nil_of_length_eq_zero hk
        subst hv; simp [tPow, tMul, hL0 τ]
      | succ k =>
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
        conv_lhs => rw [Finset.sum_range_succ]
        have htop : ((k + 1).factorial : ℝ)⁻¹ * u ^ (k + 1) * tPow (L τ) (k + 1 + 1) v = 0 := by
          rw [tPow_eq_zero_of_lt (hL0 τ) (k + 2) v (by omega), mul_zero]
        rw [htop, add_zero]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]; field_simp
    rw [hmul_eq] at hmul_tau
    have hsum_d : HasDerivAt
        (fun τ => ∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * tPow (L τ) m v)
        (∑ m ∈ Finset.range (v.length + 1),
          ((m.factorial : ℝ)⁻¹ * ((m : ℝ) * u ^ (m - 1))) * deriv (fun τ => tPow (L τ) m v) t) t :=
      HasDerivAt.fun_sum fun m _ => (hPow_diff m v).hasDerivAt.const_mul _
    rw [hsum_d.unique hmul_tau] at hd1
    exact hd1
  let Φ : ℝ → ℝ := fun u => tMul (tExp ((-u) • L t)) (Ep u) w
  let Q : ℝ → ℝ := fun u =>
    ∑ m ∈ Finset.range (w.length + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w * u ^ (m + 1)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hEp0, tMul_zero]
  have hQ0 : Q 0 = 0 := by
    simp only [Q]; refine Finset.sum_eq_zero fun m _ => by simp [zero_pow (Nat.succ_ne_zero m)]
  have hdiff : ∀ u, HasDerivAt (fun r => Φ r - Q r) 0 u := by
    intro u
    have hΦd : HasDerivAt Φ (tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) w) u := by
      have hm := tMul_hasDerivAt (f := fun r => tExp ((-r) • L t)) (g := Ep)
        (f' := fun r => tMul (tExp ((-r) • L t)) (-(L t)))
        (g' := fun r => tMul (L' t) (tExp (r • L t)) + tMul (L t) (Ep r))
        (fun z => tExp_neg_smul_deriv (hL0 t) z u) (hEp_u_deriv u) w
      have heq : tMul (tMul (tExp ((-u) • L t)) (-(L t))) (Ep u) w +
          tMul (tExp ((-u) • L t)) (tMul (L' t) (tExp (u • L t)) + tMul (L t) (Ep u)) w =
          tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) w := by
        have h0 : tMul (tMul (tExp ((-u) • L t)) (-(L t))) (Ep u) +
            tMul (tExp ((-u) • L t)) (tMul (L' t) (tExp (u • L t)) + tMul (L t) (Ep u)) =
            tMul (tMul (tExp ((-u) • L t)) (L' t)) (tExp (u • L t)) := by
          have hneg : -(L t) = (-1 : ℝ) • L t := by funext y; simp
          rw [hneg, tMul_tSmul, tSmul_tMul, tMul_add]; simp only [tMul_assoc]; funext y; simp
        exact congr_fun h0 w
      rw [heq] at hm; exact hm
    have hQd : HasDerivAt Q (∑ m ∈ Finset.range (w.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow (L t) m (L' t) w) u := by
      have hd : HasDerivAt Q
          (∑ m ∈ Finset.range (w.length + 1),
            ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w *
              (((m + 1 : ℕ) : ℝ) * u ^ m)) u :=
        HasDerivAt.fun_sum fun m _ => by
          simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (m + 1) u).const_mul _
      have heq : ∑ m ∈ Finset.range (w.length + 1),
            ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w *
              (((m + 1 : ℕ) : ℝ) * u ^ m) =
          ∑ m ∈ Finset.range (w.length + 1), ((-u) ^ m / (m.factorial : ℝ)) * adPow (L t) m (L' t) w := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        have hpow : (-u) ^ m = (-1 : ℝ) ^ m * u ^ m := by rw [← mul_pow]; simp
        rw [hfac, hpow]; field_simp
      rw [heq] at hd; exact hd
    have hsub := hΦd.fun_sub hQd
    rw [conj_tExp_eq_adPow (hL0 t) u w, sub_self] at hsub
    exact hsub
  have h1 := is_const_of_deriv_eq_zero (fun r => (hdiff r).differentiableAt) (fun r => (hdiff r).deriv) 1 0
  have hΦQ1 : Φ 1 = Q 1 := by linarith [h1, hΦ0, hQ0]
  have hΦ1_eq : Φ 1 = tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w := by
    simp only [Φ, neg_smul, one_smul, tMul]
    refine Finset.sum_congr rfl fun i _ => by rw [hEp1]
  have hQ1_eq : Q 1 = ∑ m ∈ Finset.range (w.length + 1),
      ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
    simp only [Q, one_pow, mul_one]
  rw [← hΦ1_eq, ← hQ1_eq, hΦQ1]

end MagnusAndPaths

section BuildPath

lemma degPart_tBracket {a b : TAlg n} (ha0 : a [] = 0) (hb0 : b [] = 0) (k : ℕ) :
    degPart k (tBracket a b) =
      ∑ j ∈ Finset.Ico 1 k, tBracket (degPart j a) (degPart (k - j) b) := by
  funext w
  simp only [degPart, tBracket, Pi.sub_apply, Finset.sum_apply]
  by_cases hwk : w.length = k
  · rw [if_pos hwk]
    simp only [tMul]
    have hL : ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * b (w.drop i) =
        ∑ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range (w.length + 1),
          degPart j a (w.take i) * degPart (k - j) b (w.drop i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.take_zero, ha0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        rw [degPart_apply_ne j a (by simp; omega), zero_mul]
      · by_cases hik : i = k
        · rw [hik]
          have hd : w.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
          rw [hd, hb0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j < k := (Finset.mem_Ico.mp hj).2
          rw [degPart_apply_ne (k - j) b (by simp; omega), mul_zero]
        · rw [Finset.sum_eq_single i]
          · have h1 : (w.take i).length = i := by simp; omega
            have h2 : (w.drop i).length = k - i := by simp; omega
            simp [degPart, h1, h2]
          · intro j _ hji
            have h1 : (w.take i).length = i := by simp; omega
            simp [degPart, h1, Ne.symm hji]
          · intro hni; exfalso; apply hni; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hR : ∑ i ∈ Finset.range (w.length + 1), b (w.take i) * a (w.drop i) =
        ∑ j ∈ Finset.Ico 1 k, ∑ i ∈ Finset.range (w.length + 1),
          degPart (k - j) b (w.take i) * degPart j a (w.drop i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
      by_cases hi0 : i = 0
      · subst hi0
        rw [List.take_zero, hb0, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        rw [degPart_apply_ne (k - j) b (by simp; omega), zero_mul]
      · by_cases hik : i = k
        · rw [hik]
          have hd : w.drop k = [] := by rw [List.drop_eq_nil_iff]; omega
          rw [hd, ha0, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          rw [degPart_apply_ne j a (by simp; omega), mul_zero]
        · rw [Finset.sum_eq_single (k - i)]
          · have h1 : (w.take i).length = i := by simp; omega
            have h2 : (w.drop i).length = k - i := by simp; omega
            have hki : k - (k - i) = i := by omega
            simp [degPart, h1, h2, hki]
          · intro j hj hji
            have hjk : j < k := (Finset.mem_Ico.mp hj).2
            have h1 : (w.take i).length = i := by simp; omega
            have hne : i ≠ k - j := by omega
            simp [degPart, h1, hne]
          · intro hni; exfalso; apply hni; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [hL, hR, ← Finset.sum_sub_distrib]
  · rw [if_neg hwk]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have hsum : j + (k - j) = k := by omega
    exact tBracket_homog (fun z hz => degPart_apply_ne j a hz)
      (fun z hz => degPart_apply_ne (k - j) b hz) w (by omega)

lemma degPart_adPow_mem_LieSpan {a b : TAlg n} (ha0 : a [] = 0) (hb0 : b [] = 0)
    (k : ℕ) (ha : ∀ j, 1 ≤ j → j < k → degPart j a ∈ LieSpan n j)
    (hb : ∀ j, 1 ≤ j → j < k → degPart j b ∈ LieSpan n j) :
    ∀ m, 1 ≤ m → ∀ r, r ≤ k → degPart r (adPow a m b) ∈ LieSpan n r
  | 0, hm, _, _ => by omega
  | 1, _, r, hr => by
    simp only [adPow]
    rw [degPart_tBracket ha0 hb0 r]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hmem := tBracket_mem_LieSpan hj1 (by omega) (ha j hj1 (by omega)) (hb (r - j) (by omega) (by omega))
    simpa [Nat.add_sub_of_le hjr.le] using hmem
  | m + 2, _, r, hr => by
    have had0 : adPow a (m + 1) b [] = 0 := adPow_eq_zero_of_lt ha0 b (m + 1) [] (by simp)
    change degPart r (tBracket a (adPow a (m + 1) b)) ∈ LieSpan n r
    rw [degPart_tBracket ha0 had0 r]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hprev := degPart_adPow_mem_LieSpan ha0 hb0 k ha hb (m + 1) (by omega) (r - j) (by omega)
    have hmem := tBracket_mem_LieSpan hj1 (by omega) (ha j hj1 (by omega)) hprev
    simpa [Nat.add_sub_of_le hjr.le] using hmem

lemma integral_degPart_mem_LieSpan {k : ℕ} {f : ℝ → TAlg n} (s t : ℝ)
    (hcont : ∀ w : List (Fin n), Continuous (fun τ => f τ w))
    (hmem : ∀ τ, degPart k (f τ) ∈ LieSpan n k) :
    degPart k (fun w => ∫ τ in s..t, f τ w) ∈ LieSpan n k := by
  let V := (Fin k → Fin n) → ℝ
  let toV : TAlg n →ₗ[ℝ] V :=
    { toFun := fun a w => a (List.ofFn w)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ofV : V →ₗ[ℝ] TAlg n :=
    { toFun := fun v w => if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0
      map_add' := fun u v => by
        funext w
        change (if h : w.length = k then (u + v) (fun i => w.get (i.cast h.symm)) else 0) =
          (if h : w.length = k then u (fun i => w.get (i.cast h.symm)) else 0) +
          (if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0)
        split_ifs
        · rfl
        · simp
      map_smul' := fun r v => by
        funext w
        change (if h : w.length = k then (r • v) (fun i => w.get (i.cast h.symm)) else 0) =
          r * (if h : w.length = k then v (fun i => w.get (i.cast h.symm)) else 0)
        split_ifs
        · rfl
        · simp }
  have hofV_toV : ∀ a : TAlg n, ofV (toV a) = degPart k a := by
    intro a; funext w; simp only [ofV, toV, degPart, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · congr 1
      apply List.ext_getElem (by simp [h])
      intro i h₁ h₂
      simp [List.getElem_ofFn]
    · rfl
  have htoV_ofV : ∀ v : V, toV (ofV v) = v := by
    intro v; funext w; simp only [toV, ofV, LinearMap.coe_mk, AddHom.coe_mk, List.length_ofFn, dite_true]
    congr 1; ext i; simp
  let S : Submodule ℝ V := (LieSpan n k).map toV
  have hmem_iff : ∀ a : TAlg n, degPart k a ∈ LieSpan n k ↔ toV a ∈ S := by
    intro a; constructor
    · intro h
      refine ⟨degPart k a, h, ?_⟩
      funext w; simp [toV, degPart]
    · rintro ⟨b, hb, hba⟩
      have hdeg_b : degPart k b = b := by
        funext w; simp only [degPart]; split_ifs with h
        · rfl
        · exact (mem_LieSpan_homog hb w h).symm
      rw [← hofV_toV a, ← hba, hofV_toV b, hdeg_b]
      exact hb
  rw [hmem_iff]
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let P : V →ₗ[ℝ] V := S.subtype.comp (S.projectionOnto T hST)
  have hP_mem : ∀ v : V, P v ∈ S := fun v => (S.projectionOnto T hST v).property
  have hP_id : ∀ v ∈ S, P v = v := fun v hv => by
    have h := Submodule.projectionOnto_apply_left hST (⟨v, hv⟩ : S)
    exact congr_arg Subtype.val h
  classical
  have hP_coord : ∀ (v : V) (u : Fin k → Fin n),
      P v u = ∑ w : Fin k → Fin n, v w * P (Pi.single w 1) u := by
    intro v u
    have hv : v = ∑ w : Fin k → Fin n, v w • Pi.single w (1 : ℝ) := by
      funext z
      symm
      rw [Finset.sum_apply, Finset.sum_eq_single z]
      · simp
      · intro w _ hw
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Ne.symm hw), mul_zero]
      · simp
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have h_eq : P (toV (fun w => ∫ τ in s..t, f τ w)) = toV (fun w => ∫ τ in s..t, f τ w) := by
    funext u
    rw [hP_coord]
    have hint : ∀ w : Fin k → Fin n, IntervalIntegrable (fun τ => f τ (List.ofFn w) * P (Pi.single w 1) u) MeasureTheory.volume s t :=
      fun w => ((hcont (List.ofFn w)).mul continuous_const).intervalIntegrable s t
    change ∑ w : Fin k → Fin n, (∫ τ in s..t, f τ (List.ofFn w)) * P (Pi.single w 1) u = ∫ τ in s..t, f τ (List.ofFn u)
    calc ∑ w : Fin k → Fin n, (∫ τ in s..t, f τ (List.ofFn w)) * P (Pi.single w 1) u
        = ∑ w : Fin k → Fin n, ∫ τ in s..t, f τ (List.ofFn w) * P (Pi.single w 1) u := by
          refine Finset.sum_congr rfl fun w _ => (intervalIntegral.integral_mul_const _ _).symm
      _ = ∫ τ in s..t, ∑ w : Fin k → Fin n, f τ (List.ofFn w) * P (Pi.single w 1) u :=
          (intervalIntegral.integral_finsetSum fun w _ => hint w).symm
      _ = ∫ τ in s..t, P (toV (f τ)) u := by
          refine intervalIntegral.integral_congr fun τ _ => ?_
          exact (hP_coord (toV (f τ)) u).symm
      _ = ∫ τ in s..t, f τ (List.ofFn u) := by
          refine intervalIntegral.integral_congr fun τ _ => ?_
          have hτ : toV (f τ) ∈ S := (hmem_iff (f τ)).mp (hmem τ)
          rw [hP_id _ hτ]
          rfl
  rw [← h_eq]
  exact hP_mem _

/-- Magnus Lie-ness: for every smooth path x, every homogeneous degree k ≥ 1 of
    tLog (lcoord x s · t) lies in LieSpan n k. -/
theorem tLog_lcoord_mem_LieSpan {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    ∀ k, 1 ≤ k → ∀ t, degPart k (tLog (fun w => lcoord x s w t)) ∈ LieSpan n k := by
  let S : ℝ → TAlg n := fun t w => lcoord x s w t
  let L : ℝ → TAlg n := fun t => tLog (S t)
  have hS0 : ∀ t, S t [] = 1 := fun _ => rfl
  have hL0 : ∀ t, L t [] = 0 := fun t => by simp [L, tLog]
  have hS_deriv : ∀ t w, HasDerivAt (fun τ => S τ w) (tMul (S t) (tVec (fun i => deriv (x i) t)) w) t := by
    intro t w
    cases w using List.reverseRecOn with
    | nil =>
      have h0 : tMul (S t) (tVec (fun i => deriv (x i) t)) [] = 0 := by simp [tMul, tVec]
      rw [h0]
      exact hasDerivAt_const t 1
    | append_singleton w a =>
      have hmul : tMul (S t) (tVec (fun i => deriv (x i) t)) (w ++ [a]) = S t w * deriv (x a) t := by
        simp only [tMul]
        rw [Finset.sum_eq_single w.length]
        · simp [tVec]
        · intro i hi hne
          have hi' : i ≤ w.length + 1 := by have := Finset.mem_range.mp hi; simp at this; omega
          have hlen : ((w ++ [a]).drop i).length ≠ 1 := by simp; omega
          cases h : (w ++ [a]).drop i with
          | nil => simp [tVec]
          | cons b l =>
            cases l with
            | nil => exfalso; apply hlen; simp [h]
            | cons c l' => simp [tVec]
        · simp
      rw [hmul]
      exact lcoord_hasDerivAt hx s w a t
  have hPow_diff : ∀ (m : ℕ) (w : List (Fin n)),
      ∃ d : ℝ → ℝ, Continuous d ∧ ∀ t, HasDerivAt (fun τ => tPow (S τ - tOne) m w) (d t) t := by
    intro m
    induction m with
    | zero =>
      intro w; exact ⟨fun _ => 0, continuous_const, fun t => hasDerivAt_const t (tOne w)⟩
    | succ m ih =>
      intro w
      have hS_cont : ∀ v, Continuous (fun τ => S τ v - tOne v) := fun v =>
        (lcoord_continuous hx s v).sub continuous_const
      have hSd_cont : ∀ v, Continuous (fun τ => tMul (S τ) (tVec (fun i => deriv (x i) τ)) v) := by
        intro v; simp only [tMul]
        refine continuous_finsetSum _ fun i _ => (lcoord_continuous hx s _).mul ?_
        cases v.drop i with
        | nil => exact continuous_const
        | cons a l =>
          cases l with
          | nil => exact (hx a).continuous_deriv (by simp)
          | cons _ _ => exact continuous_const
      have hPow_cont : ∀ v, Continuous (fun τ => tPow (S τ - tOne) m v) := by
        intro v; obtain ⟨d, _, hd⟩ := ih v
        exact continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
      choose dm hdm_cont hdm_deriv using ih
      refine ⟨fun τ => ∑ i ∈ Finset.range (w.length + 1),
          (dm (w.take i) τ * (S τ (w.drop i) - tOne (w.drop i)) +
           tPow (S τ - tOne) m (w.take i) * tMul (S τ) (tVec (fun j => deriv (x j) τ)) (w.drop i)), ?_, ?_⟩
      · refine continuous_finsetSum _ fun i _ =>
          ((hdm_cont _).mul (hS_cont _)).add ((hPow_cont _).mul (hSd_cont _))
      · intro t
        simp only [tPow, tMul]
        refine HasDerivAt.fun_sum fun i _ => ?_
        have h1 := hdm_deriv (w.take i) t
        have h2 : HasDerivAt (fun τ => S τ (w.drop i) - tOne (w.drop i))
            (tMul (S t) (tVec (fun j => deriv (x j) t)) (w.drop i)) t :=
          (hS_deriv t (w.drop i)).sub_const _
        exact h1.mul h2
  choose dPow hdPow_cont hdPow_deriv using hPow_diff
  let L' : ℝ → TAlg n := fun t w =>
    ∑ m ∈ Finset.range (w.length + 1),
      if m = 0 then 0 else ((-1 : ℝ) ^ (m + 1) / (m : ℝ)) * dPow m w t
  have hL'_cont : ∀ w, Continuous (fun t => L' t w) := by
    intro w; refine continuous_finsetSum _ fun m _ => ?_
    split_ifs
    · exact continuous_const
    · exact continuous_const.mul (hdPow_cont m w)
  have hL_deriv : ∀ t w, HasDerivAt (fun τ => L τ w) (L' t w) t := by
    intro t w
    refine HasDerivAt.fun_sum fun m _ => ?_
    split_ifs
    · exact hasDerivAt_const t 0
    · exact (hdPow_deriv m w t).const_mul _
  have hL'0 : ∀ t, L' t [] = 0 := fun t => by simp [L']
  have hMagnus : ∀ t w, tVec (fun i => deriv (x i) t) w =
      ∑ m ∈ Finset.range (w.length + 1),
        ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * adPow (L t) m (L' t) w := by
    intro t w
    have hform := tExp_logDeriv_formula hL0 (hL_deriv t) w
    have hExpL : ∀ τ, tExp (L τ) = S τ := fun τ => tExp_tLog (hS0 τ)
    have hExpNeg : tExp (-(L t)) = tInv (S t) := by
      have h1 := tExp_neg_mul (a := L t) (hL0 t)
      rw [hExpL t] at h1
      calc tExp (-(L t)) = tMul (tExp (-(L t))) tOne := (tMul_one _).symm
        _ = tMul (tExp (-(L t))) (tMul (S t) (tInv (S t))) := by rw [tMul_tInv (hS0 t)]
        _ = tMul (tMul (tExp (-(L t))) (S t)) (tInv (S t)) := (tMul_assoc _ _ _).symm
        _ = tInv (S t) := by rw [h1, tOne_mul]
    have hLHS : tMul (tExp (-(L t))) (fun v => deriv (fun τ => tExp (L τ) v) t) w =
        tVec (fun i => deriv (x i) t) w := by
      have hderiv_eq : (fun v => deriv (fun τ => tExp (L τ) v) t) =
          tMul (S t) (tVec (fun i => deriv (x i) t)) := by
        funext v
        have : (fun τ => tExp (L τ) v) = fun τ => S τ v := funext fun τ => congr_fun (hExpL τ) v
        rw [this]
        exact (hS_deriv t v).deriv
      rw [hExpNeg, hderiv_eq, ← tMul_assoc, tInv_tMul (hS0 t), tOne_mul]
    rw [← hLHS, hform]
  have hboth : ∀ k, 1 ≤ k → ∀ t, degPart k (L t) ∈ LieSpan n k ∧ degPart k (L' t) ∈ LieSpan n k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hL'_mem : ∀ t, degPart k (L' t) ∈ LieSpan n k := by
        intro t
        have hsplit : degPart k (L' t) = degPart k (tVec (fun i => deriv (x i) t)) -
            ∑ m ∈ Finset.Ico 1 (k + 1),
              ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) • degPart k (adPow (L t) m (L' t)) := by
          funext w
          simp only [degPart, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hwk : w.length = k
          · rw [if_pos hwk, if_pos hwk]
            have hM := hMagnus t w
            rw [hwk, Finset.sum_range_succ'] at hM
            simp only [pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul, adPow] at hM
            have hsum_eq : ∑ m ∈ Finset.Ico 1 (k + 1),
                ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * (if w.length = k then adPow (L t) m (L' t) w else 0) =
                ∑ m ∈ Finset.range k,
                  ((-1 : ℝ) ^ (m + 1) / ((m + 1 + 1).factorial : ℝ)) * adPow (L t) (m + 1) (L' t) w := by
              refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
              · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
              · intro j hj; refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
              · intro m hm
                have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
                have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
                rw [if_pos hwk, hsub]
            rw [hsum_eq]
            simp only [adPow] at hM ⊢
            linarith
          · rw [if_neg hwk, if_neg hwk]
            simp [hwk]
        rw [hsplit]
        have hvec_mem : degPart k (tVec (fun i => deriv (x i) t)) ∈ LieSpan n k := by
          by_cases hk1 : k = 1
          · subst hk1
            have heq : degPart 1 (tVec (fun i => deriv (x i) t)) =
                ∑ i : Fin n, deriv (x i) t • tSingle i := by
              funext w
              simp only [degPart, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tSingle]
              cases w with
              | nil => simp
              | cons a l =>
                cases l with
                | nil =>
                  simp only [List.length_singleton, ite_true, tVec]
                  rw [Finset.sum_eq_single a]
                  · simp
                  · intro b _ hba; simp [hba.symm]
                  · simp
                | cons _ _ => simp
            rw [heq]
            refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
            simpa [bracketWord] using bracketWord_mem_LieSpan [i]
          · have hz : degPart k (tVec (fun i => deriv (x i) t)) = 0 := by
              funext w; simp only [degPart, Pi.zero_apply]
              split_ifs with h
              · cases w with
                | nil => simp at h; omega
                | cons a l =>
                  cases l with
                  | nil => simp at h; omega
                  | cons _ _ => rfl
              · rfl
            rw [hz]; exact Submodule.zero_mem _
        exact Submodule.sub_mem _ hvec_mem (Submodule.sum_mem _ fun m hm =>
          Submodule.smul_mem _ _ (degPart_adPow_mem_LieSpan (hL0 t) (hL'0 t) k
            (fun j hj1 hjk => (ih j hjk hj1 t).1)
            (fun j hj1 hjk => (ih j hjk hj1 t).2) m (Finset.mem_Ico.mp hm).1 k le_rfl))
      intro t
      refine ⟨?_, hL'_mem t⟩
      have hint : ∀ w, L t w = ∫ τ in s..t, L' τ w := by
        intro w
        have h0 : L s w = 0 := by
          simp only [L, tLog]
          refine Finset.sum_eq_zero fun m _ => ?_
          split_ifs with hm
          · rfl
          · have hSs : S s - tOne = 0 := by funext v; simp [S, lcoord_self]
            rw [hSs]
            cases m with
            | zero => exact (hm rfl).elim
            | succ m' => simp [tPow, tMul_zero]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ => hL_deriv τ w) ((hL'_cont w).intervalIntegrable s t)
        linarith
      have heq : degPart k (L t) = degPart k (fun w => ∫ τ in s..t, L' τ w) := by
        funext w; simp [degPart, hint w]
      rw [heq]
      exact integral_degPart_mem_LieSpan s t hL'_cont hL'_mem
  intro k hk t
  exact (hboth k hk t).1

end BuildPath

section SmoothBuild

structure IsFlatPath (x : Fin n → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (x i)
  zero_left : ∀ i t, t ≤ 0 → x i t = 0
  const_right : ∀ i t, 1 ≤ t → x i t = x i 1

lemma lcoord_deriv_congr {x y : Fin n → ℝ → ℝ}
    (_hx : ∀ i, ContDiff ℝ ∞ (x i)) (_hy : ∀ i, ContDiff ℝ ∞ (y i))
    {a b : ℝ} (_hab : a ≤ b)
    (heq : ∀ i t, t ∈ Set.Icc a b → deriv (x i) t = deriv (y i) t) :
    ∀ (w : List (Fin n)) (s t : ℝ), s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      lcoord x s w t = lcoord y s w t := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro s t _ _; rfl
  | append_singleton w c ih =>
    intro s t hs ht
    rw [lcoord_append_singleton, lcoord_append_singleton]
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' : u ∈ Set.Icc a b := Set.uIcc_subset_Icc hs ht hu
    rw [ih s u hs hu', heq c u hu']

lemma lcoord_add_const {x : Fin n → ℝ → ℝ} (_hx : ∀ i, ContDiff ℝ ∞ (x i)) (c : Fin n → ℝ)
    (s : ℝ) (w : List (Fin n)) (t : ℝ) :
    lcoord (fun i τ => x i τ + c i) s w t = lcoord x s w t := by
  induction w using List.reverseRecOn generalizing t with
  | nil => rfl
  | append_singleton w a ih =>
    rw [lcoord_append_singleton, lcoord_append_singleton]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [ih u]
    have hd : deriv (fun τ => x a τ + c a) u = deriv (x a) u := by
      simp
    rw [hd]

lemma lcoord_zero (s : ℝ) (w : List (Fin n)) (t : ℝ) :
    lcoord (fun (_ : Fin n) (_ : ℝ) => (0 : ℝ)) s w t = tOne w := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a =>
    rw [lcoord_append_singleton]
    simp [deriv_const, tOne]

def zeroPath : Fin n → ℝ → ℝ := fun _ _ => 0

lemma isFlatPath_zero : IsFlatPath (zeroPath (n := n)) where
  smooth _ := contDiff_const
  zero_left _ _ _ := rfl
  const_right _ _ _ := rfl

def segPath (c : Fin n) (s : ℝ) : Fin n → ℝ → ℝ :=
  fun i t => if i = c then s * Real.smoothTransition t else 0

lemma isFlatPath_seg (c : Fin n) (s : ℝ) : IsFlatPath (segPath c s) where
  smooth i := by
    unfold segPath
    split_ifs
    · exact contDiff_const.mul Real.smoothTransition.contDiff
    · exact contDiff_const
  zero_left i t ht := by
    unfold segPath; split_ifs
    · rw [Real.smoothTransition.zero_of_nonpos ht, mul_zero]
    · rfl
  const_right i t ht := by
    unfold segPath; split_ifs
    · rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
    · rfl

lemma lcoord_segPath (c : Fin n) (s : ℝ) (w : List (Fin n)) :
    lcoord (segPath c s) 0 w 1 = tExp (s • tSingle c) w := by
  have heq : segPath c s = fun i τ => (if i = c then s else 0) * Real.smoothTransition τ := by
    funext i τ; unfold segPath; split_ifs <;> simp
  rw [heq, lcoord_straight _ Real.smoothTransition.contDiff]
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero, one_smul]
  congr 1
  funext z
  cases z with
  | nil => simp [tVec, tSingle]
  | cons a l =>
    cases l with
    | nil =>
      simp only [tVec, Pi.smul_apply, smul_eq_mul, tSingle, List.cons.injEq, and_true]
      split_ifs <;> simp
    | cons _ _ => simp [tVec, tSingle]

def revPath (x : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => x i (1 - t) - x i 1

lemma isFlatPath_rev {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) : IsFlatPath (revPath x) where
  smooth i := ((hx.smooth i).comp (contDiff_const.sub contDiff_id)).sub contDiff_const
  zero_left i t ht := by
    simp [revPath, hx.const_right i (1 - t) (by linarith)]
  const_right i t ht := by
    simp [revPath, hx.zero_left i (1 - t) (by linarith), hx.zero_left i 0 le_rfl]

lemma lcoord_revPath {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (w : List (Fin n)) :
    lcoord (revPath x) 0 w 1 = tInv (fun z => lcoord x 0 z 1) w := by
  have h1 : lcoord (revPath x) 0 w 1 = lcoord x 1 w 0 := by
    have hshift : revPath x = fun i τ => (fun j r => x j (1 - r)) i τ + (- x i 1) := by
      funext i τ; simp [revPath, sub_eq_add_neg]
    have hsm : ∀ j, ContDiff ℝ ∞ (fun r : ℝ => x j (1 - r)) :=
      fun j => (hx.smooth j).comp (contDiff_const.sub contDiff_id)
    rw [hshift, lcoord_add_const hsm]
    have hcomp := lcoord_comp hx.smooth (φ := fun r : ℝ => 1 - r) (contDiff_const.sub contDiff_id) 0 w 1
    simpa using hcomp
  have hmul : tMul (fun z => lcoord x 0 z 1) (fun z => lcoord x 1 z 0) = tOne := by
    funext z
    rw [← lcoord_chen hx.smooth 0 1 z 0, lcoord_self]
  have hinv : (fun z => lcoord x 1 z 0) = tInv (fun z => lcoord x 0 z 1) := by
    calc (fun z => lcoord x 1 z 0)
        = tMul tOne (fun z => lcoord x 1 z 0) := (tOne_mul _).symm
      _ = tMul (tMul (tInv (fun z => lcoord x 0 z 1)) (fun z => lcoord x 0 z 1)) (fun z => lcoord x 1 z 0) := by
          rw [tInv_tMul (lcoord_nil x 0 1)]
      _ = tMul (tInv (fun z => lcoord x 0 z 1)) (tMul (fun z => lcoord x 0 z 1) (fun z => lcoord x 1 z 0)) :=
          tMul_assoc _ _ _
      _ = tInv (fun z => lcoord x 0 z 1) := by rw [hmul, tMul_one]
  rw [h1, congr_fun hinv w]

def concatPath (x y : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => x i (2 * t) + y i (2 * t - 1)

lemma isFlatPath_concat {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) :
    IsFlatPath (concatPath x y) where
  smooth i :=
    ((hx.smooth i).comp (contDiff_const.mul contDiff_id)).add
      ((hy.smooth i).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  zero_left i t ht := by
    simp [concatPath, hx.zero_left i (2 * t) (by linarith), hy.zero_left i (2 * t - 1) (by linarith)]
  const_right i t ht := by
    simp only [concatPath]
    rw [hx.const_right i (2 * t) (by linarith), hx.const_right i (2 * 1) (by norm_num),
      hy.const_right i (2 * t - 1) (by linarith), show (2 : ℝ) * 1 - 1 = 1 by norm_num]

lemma deriv_eq_zero_of_const_on {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hab : a < b)
    (hc : ∀ t ∈ Set.Icc a b, f t = f a) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    deriv f t = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hopen : ∀ u ∈ Set.Ioo a b, deriv f u = 0 := by
    intro u hu
    have hev : f =ᶠ[nhds u] fun _ => f a := by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with r hr
      exact hc r ⟨hr.1.le, hr.2.le⟩
    rw [hev.deriv_eq, deriv_const]
  have hmem : t ∈ closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact ht
  have heq : Set.EqOn (deriv f) (fun _ => 0) (Set.Ioo a b) := hopen
  exact heq.closure hcont continuous_const hmem

lemma lcoord_concatPath {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) (w : List (Fin n)) :
    lcoord (concatPath x y) 0 w 1 = tMul (fun z => lcoord x 0 z 1) (fun z => lcoord y 0 z 1) w := by
  have hflat := isFlatPath_concat hx hy
  rw [lcoord_chen hflat.smooth 0 (1/2) w 1]
  simp only [tMul]
  have hxs : ∀ j, ContDiff ℝ ∞ (fun τ : ℝ => x j (2 * τ)) :=
    fun j => (hx.smooth j).comp (contDiff_const.mul contDiff_id)
  have hys : ∀ j, ContDiff ℝ ∞ (fun τ : ℝ => y j (2 * τ - 1)) :=
    fun j => (hy.smooth j).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · have h1 := lcoord_deriv_congr (y := fun j τ => x j (2 * τ)) hflat.smooth hxs
      (a := 0) (b := 1/2) (by norm_num) ?_ (w.take i) 0 (1/2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    · rw [h1, lcoord_comp hx.smooth (φ := fun τ : ℝ => 2 * τ) (contDiff_const.mul contDiff_id)]
      norm_num
    · intro j t ht
      have hy0 : deriv (fun τ => y j (2 * τ - 1)) t = 0 := by
        apply deriv_eq_zero_of_const_on (hys j) (a := 0) (b := 1/2) (by norm_num) _ t ht
        intro r hr
        rw [hy.zero_left j (2 * r - 1) (by linarith [hr.2]), hy.zero_left j (2 * 0 - 1) (by norm_num)]
      have hadd := ((hxs j).differentiable (by simp) t).hasDerivAt.fun_add ((hys j).differentiable (by simp) t).hasDerivAt
      change deriv (fun τ => x j (2 * τ) + y j (2 * τ - 1)) t = deriv (fun τ => x j (2 * τ)) t
      rw [hadd.deriv, hy0, add_zero]
  · have h2 := lcoord_deriv_congr (y := fun j τ => y j (2 * τ - 1)) hflat.smooth hys
      (a := 1/2) (b := 1) (by norm_num) ?_ (w.drop i) (1/2) 1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    · rw [h2, lcoord_comp hy.smooth (φ := fun τ : ℝ => 2 * τ - 1) ((contDiff_const.mul contDiff_id).sub contDiff_const)]
      norm_num
    · intro j t ht
      have hx0 : deriv (fun τ => x j (2 * τ)) t = 0 := by
        apply deriv_eq_zero_of_const_on (hxs j) (a := 1/2) (b := 1) (by norm_num) _ t ht
        intro r hr
        rw [hx.const_right j (2 * r) (by linarith [hr.1]), hx.const_right j (2 * (1/2)) (by norm_num)]
      have hadd := ((hxs j).differentiable (by simp) t).hasDerivAt.fun_add ((hys j).differentiable (by simp) t).hasDerivAt
      change deriv (fun τ => x j (2 * τ) + y j (2 * τ - 1)) t = deriv (fun τ => y j (2 * τ - 1)) t
      rw [hadd.deriv, hx0, zero_add]

lemma group_commutator_leading {g h A B : TAlg n} {k : ℕ} (hk : 1 ≤ k)
    (hg0 : ∀ z, z.length < k → g z = tOne z)
    (hgA : ∀ z, z.length = k → g z = A z)
    (hA0 : ∀ z, z.length ≠ k → A z = 0)
    (hh0 : h [] = 1)
    (hhB : ∀ z, z.length = 1 → h z = B z)
    (hB0 : ∀ z, z.length ≠ 1 → B z = 0) :
    let C := tMul (tMul g h) (tMul (tInv g) (tInv h))
    (∀ z, z.length < k + 1 → C z = tOne z) ∧
    (∀ z, z.length = k + 1 → C z = tBracket A B z) := by
  intro C
  have hg_nil : g [] = 1 := by simpa [tOne] using hg0 [] (by simp; omega)
  have hC_sub : C - tOne = tMul (tMul g h - tMul h g) (tMul (tInv g) (tInv h)) := by
    rw [sub_tMul]
    have h1 : tMul (tMul h g) (tMul (tInv g) (tInv h)) = tOne := by
      calc tMul (tMul h g) (tMul (tInv g) (tInv h))
          = tMul h (tMul (tMul g (tInv g)) (tInv h)) := by simp only [tMul_assoc]
        _ = tMul h (tInv h) := by rw [tMul_tInv hg_nil, tOne_mul]
        _ = tOne := tMul_tInv hh0
    rw [h1]
  have hD_lt : ∀ z, z.length ≤ k → (tMul g h - tMul h g) z = 0 := by
    intro z hz
    simp only [Pi.sub_apply, tMul]
    have h1 : ∑ i ∈ Finset.range (z.length + 1), g (z.take i) * h (z.drop i) =
        h z + if z.length = k then g z else 0 := by
      by_cases hzk : z.length = k
      · rw [if_pos hzk]
        cases hm : k with
        | zero => omega
        | succ m =>
          have hzm : z.length = m + 1 := by omega
          rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [List.take_zero, List.drop_zero, hg_nil, one_mul,
            List.take_of_length_le hzm.le, List.drop_eq_nil_iff.mpr hzm.le, hh0, mul_one]
          have hmid : ∑ i ∈ Finset.range m, g (z.take (i + 1)) * h (z.drop (i + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i < m := Finset.mem_range.mp hi
            have hlt : (z.take (i + 1)).length < k := by simp; omega
            have hne : z.take (i + 1) ≠ [] := by
              intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
            rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
          rw [hmid, zero_add, add_comm]
      · rw [if_neg hzk, add_zero]
        rw [Finset.sum_eq_single 0]
        · simp [hg_nil]
        · intro i hi hi0
          have hi' : i ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hlt : (z.take i).length < k := by simp; omega
          have hne : z.take i ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
        · simp
    have h2 : ∑ i ∈ Finset.range (z.length + 1), h (z.take i) * g (z.drop i) =
        h z + if z.length = k then g z else 0 := by
      by_cases hzk : z.length = k
      · rw [if_pos hzk]
        cases hm : k with
        | zero => omega
        | succ m =>
          have hzm : z.length = m + 1 := by omega
          rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [List.take_zero, List.drop_zero, hh0, one_mul,
            List.take_of_length_le hzm.le, List.drop_eq_nil_iff.mpr hzm.le, hg_nil, mul_one]
          have hmid : ∑ i ∈ Finset.range m, h (z.take (i + 1)) * g (z.drop (i + 1)) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i < m := Finset.mem_range.mp hi
            have hlt : (z.drop (i + 1)).length < k := by simp; omega
            have hne : z.drop (i + 1) ≠ [] := by
              intro he; have := congr_arg List.length he; simp only [List.length_drop, List.length_nil] at this; omega
            rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
          rw [hmid, zero_add]; ring
      · rw [if_neg hzk, add_zero]
        rw [Finset.sum_eq_single z.length]
        · simp [hg_nil]
        · intro i hi hik
          have hi' : i < z.length := by have := Finset.mem_range.mp hi; omega
          have hlt : (z.drop i).length < k := by simp; omega
          have hne : z.drop i ≠ [] := by intro he; have := congr_arg List.length he; simp at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
        · simp
    linarith
  have hD_eq : ∀ z, z.length = k + 1 → (tMul g h - tMul h g) z = tBracket A B z := by
    intro z hz
    simp only [Pi.sub_apply, tBracket, tMul]
    have h1 : ∑ i ∈ Finset.range (z.length + 1), g (z.take i) * h (z.drop i) =
        h z + A (z.take k) * B (z.drop k) + g z := by
      cases hm : k with
      | zero => omega
      | succ m =>
        have hzm : z.length = m + 1 + 1 := by omega
        rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [List.take_zero, List.drop_zero, hg_nil, one_mul]
        have htk : (z.take (m + 1)).length = m + 1 := by simp; omega
        have hdk : (z.drop (m + 1)).length = 1 := by simp; omega
        have hzl1 : z.take (m + 1 + 1) = z := List.take_of_length_le (by omega)
        have hzl2 : z.drop (m + 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hzl1, hzl2, hh0, mul_one, hgA _ (by omega), hhB _ hdk]
        have hmid : ∑ i ∈ Finset.range m, g (z.take (i + 1)) * h (z.drop (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have hlt : (z.take (i + 1)).length < k := by simp; omega
          have hne : z.take (i + 1) ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_take, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, zero_mul]
        rw [hmid, zero_add]
    have h2 : ∑ i ∈ Finset.range (z.length + 1), h (z.take i) * g (z.drop i) =
        h z + B (z.take 1) * A (z.drop 1) + g z := by
      cases hm : k with
      | zero => omega
      | succ m =>
        have hzm : z.length = m + 1 + 1 := by omega
        rw [hzm, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [List.take_zero, List.drop_zero, hh0, one_mul]
        have ht1 : (z.take 1).length = 1 := by simp; omega
        have hd1 : (z.drop 1).length = m + 1 := by simp; omega
        have hzl1 : z.take (m + 1 + 1) = z := List.take_of_length_le (by omega)
        have hzl2 : z.drop (m + 1 + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hzl1, hzl2, hg_nil, mul_one, hhB _ ht1, hgA _ (hd1.trans hm.symm)]
        have hmid : ∑ i ∈ Finset.range m, h (z.take (i + 1 + 1)) * g (z.drop (i + 1 + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < m := Finset.mem_range.mp hi
          have hlt : (z.drop (i + 2)).length < k := by simp; omega
          have hne : z.drop (i + 2) ≠ [] := by
            intro he; have := congr_arg List.length he; simp only [List.length_drop, List.length_nil] at this; omega
          rw [hg0 _ hlt, tOne, if_neg hne, mul_zero]
        rw [hmid, zero_add]
        ring
    have hAB : ∑ i ∈ Finset.range (z.length + 1), A (z.take i) * B (z.drop i) = A (z.take k) * B (z.drop k) := by
      rw [Finset.sum_eq_single k]
      · intro i hi hik
        have hi' : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≠ k := by simp; omega
        rw [hA0 _ hlen, zero_mul]
      · intro hk'; exfalso; apply hk'; exact Finset.mem_range.mpr (by omega)
    have hBA : ∑ i ∈ Finset.range (z.length + 1), B (z.take i) * A (z.drop i) = B (z.take 1) * A (z.drop 1) := by
      rw [Finset.sum_eq_single 1]
      · intro i hi hi1
        have hi' : i ≤ k + 1 := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≠ 1 := by simp; omega
        rw [hB0 _ hlen, zero_mul]
      · intro h1'; exfalso; apply h1'; exact Finset.mem_range.mpr (by omega)
    rw [h1, h2, hAB, hBA]; ring
  have hinv_nil : tMul (tInv g) (tInv h) [] = 1 := by simp [tMul, tInv, tPow, tOne]
  constructor
  · intro z hz
    have hsub : ((C - tOne : TAlg n) z) = 0 := by
      rw [hC_sub]; simp only [tMul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlen : (z.take i).length ≤ k := by simp; omega
      rw [hD_lt _ hlen, zero_mul]
    have : C z - tOne z = 0 := hsub
    linarith
  · intro z hz
    have hsub : ((C - tOne : TAlg n) z) = tBracket A B z := by
      rw [hC_sub]
      change ∑ i ∈ Finset.range (z.length + 1),
        (tMul g h - tMul h g) (z.take i) * tMul (tInv g) (tInv h) (z.drop i) = tBracket A B z
      rw [Finset.sum_eq_single z.length]
      · simp only [List.take_length, List.drop_length]
        rw [hD_eq z hz, hinv_nil, mul_one]
      · intro i hi hne
        have hi' : i < z.length := by have := Finset.mem_range.mp hi; omega
        have hlen : (z.take i).length ≤ k := by simp; omega
        rw [hD_lt _ hlen, zero_mul]
      · simp
    have h10 : tOne z = 0 := by
      simp only [tOne, if_neg (show z ≠ [] by intro h; subst h; simp at hz)]
    have : C z - tOne z = tBracket A B z := hsub
    linarith

def gammaWordRev : List (Fin n) → ℝ → (Fin n → ℝ → ℝ)
  | [], _ => zeroPath
  | [a], s => segPath a s
  | c :: a :: rest, s =>
    concatPath
      (concatPath (gammaWordRev (a :: rest) s) (segPath c s))
      (concatPath (revPath (gammaWordRev (a :: rest) s)) (segPath c (-s)))

def gammaPath (w : List (Fin n)) (s : ℝ) : Fin n → ℝ → ℝ :=
  gammaWordRev w.reverse s

lemma isFlatPath_gammaWordRev : ∀ (l : List (Fin n)) (s : ℝ), IsFlatPath (gammaWordRev l s)
  | [], _ => isFlatPath_zero
  | [a], s => isFlatPath_seg a s
  | c :: a :: rest, s =>
    isFlatPath_concat
      (isFlatPath_concat (isFlatPath_gammaWordRev (a :: rest) s) (isFlatPath_seg c s))
      (isFlatPath_concat (isFlatPath_rev (isFlatPath_gammaWordRev (a :: rest) s)) (isFlatPath_seg c (-s)))

lemma isFlatPath_gammaPath (w : List (Fin n)) (s : ℝ) : IsFlatPath (gammaPath w s) :=
  isFlatPath_gammaWordRev w.reverse s

lemma lcoord_gammaPath : ∀ (w : List (Fin n)) (_hw : w ≠ []) (s : ℝ),
    (∀ z, z.length < w.length → lcoord (gammaPath w s) 0 z 1 = tOne z) ∧
    (∀ z, z.length = w.length → lcoord (gammaPath w s) 0 z 1 = s ^ w.length * bracketWord w z) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro h; exact (h rfl).elim
  | append_singleton w c ih =>
    intro _ s
    by_cases hw : w = []
    · subst hw
      simp only [List.nil_append, List.length_singleton, pow_one, gammaPath, List.reverse_singleton,
        gammaWordRev, lcoord_segPath, bracketWord, List.foldl_nil]
      constructor
      · intro z hz
        have hzn : z = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hzn; simp [tExp, tPow, tOne]
      · intro z hz
        simp only [tExp, hz]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, tPow, tOne,
          if_neg (show z ≠ [] by intro h; subst h; simp at hz), zero_add,
          Nat.factorial_one, tOne_mul, Pi.smul_apply, smul_eq_mul]
    · have hrev : (w ++ [c]).reverse = c :: w.reverse := by simp
      have hwrev : ∃ a rest, w.reverse = a :: rest := by
        cases h : w.reverse with
        | nil => exfalso; exact hw (List.reverse_eq_nil_iff.mp h)
        | cons a rest => exact ⟨a, rest, rfl⟩
      rcases hwrev with ⟨a, rest, hare⟩
      have hgp : gammaPath (w ++ [c]) s =
          concatPath (concatPath (gammaPath w s) (segPath c s))
            (concatPath (revPath (gammaPath w s)) (segPath c (-s))) := by
        simp [gammaPath, hrev, hare, gammaWordRev]
      have hflat_w : IsFlatPath (gammaPath w s) := isFlatPath_gammaPath w s
      have hsig : ∀ z, lcoord (gammaPath (w ++ [c]) s) 0 z 1 =
          tMul (tMul (fun u => lcoord (gammaPath w s) 0 u 1) (tExp (s • tSingle c)))
            (tMul (tInv (fun u => lcoord (gammaPath w s) 0 u 1)) (tInv (tExp (s • tSingle c)))) z := by
        intro z
        rw [hgp, lcoord_concatPath (isFlatPath_concat hflat_w (isFlatPath_seg c s))
          (isFlatPath_concat (isFlatPath_rev hflat_w) (isFlatPath_seg c (-s)))]
        have h1 : (fun u => lcoord (concatPath (gammaPath w s) (segPath c s)) 0 u 1) =
            tMul (fun u => lcoord (gammaPath w s) 0 u 1) (tExp (s • tSingle c)) := by
          funext u
          rw [lcoord_concatPath hflat_w (isFlatPath_seg c s)]
          simp only [tMul]
          refine Finset.sum_congr rfl fun i _ => by rw [lcoord_segPath]
        have hinv_exp : tExp ((-s) • tSingle c) = tInv (tExp (s • tSingle c)) := by
          have hneg : tMul (tExp ((-s) • tSingle c)) (tExp (s • tSingle c)) = tOne := by
            have := tExp_neg_mul (a := s • tSingle c) (by simp [tSingle])
            simpa [neg_smul] using this
          have hexp0 : tExp (s • tSingle c) [] = 1 := by simp [tExp, tPow, tOne]
          calc tExp ((-s) • tSingle c)
              = tMul (tExp ((-s) • tSingle c)) tOne := (tMul_one _).symm
            _ = tMul (tExp ((-s) • tSingle c)) (tMul (tExp (s • tSingle c)) (tInv (tExp (s • tSingle c)))) := by
                rw [tMul_tInv hexp0]
            _ = tMul (tMul (tExp ((-s) • tSingle c)) (tExp (s • tSingle c))) (tInv (tExp (s • tSingle c))) :=
                (tMul_assoc _ _ _).symm
            _ = tInv (tExp (s • tSingle c)) := by rw [hneg, tOne_mul]
        have h2 : (fun u => lcoord (concatPath (revPath (gammaPath w s)) (segPath c (-s))) 0 u 1) =
            tMul (tInv (fun u => lcoord (gammaPath w s) 0 u 1)) (tInv (tExp (s • tSingle c))) := by
          funext u
          rw [lcoord_concatPath (isFlatPath_rev hflat_w) (isFlatPath_seg c (-s))]
          simp only [tMul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [lcoord_revPath hflat_w, lcoord_segPath, hinv_exp]
        rw [h1, h2]
      have hcomm := group_commutator_leading
        (g := fun u => lcoord (gammaPath w s) 0 u 1)
        (h := tExp (s • tSingle c))
        (A := s ^ w.length • bracketWord w) (B := s • tSingle c)
        (k := w.length) (List.length_pos_iff.mpr hw)
        (ih hw s).1 (ih hw s).2
        (fun z hz => by simp only [Pi.smul_apply, smul_eq_mul, bracketWord_homog w z hz, mul_zero])
        (by simp [tExp, tPow, tOne])
        (fun z hz => by
          have hzn : z ≠ [] := by intro h; subst h; simp at hz
          unfold tExp
          rw [hz, Finset.sum_range_succ, Finset.sum_range_one]
          simp [tPow, tOne, hzn, tOne_mul])
        (fun z hz => by
          change s * tSingle c z = 0
          rw [tSingle_homog c z hz, mul_zero])
      constructor
      · intro z hz
        rw [hsig z]
        exact hcomm.1 z (by simpa using hz)
      · intro z hz
        rw [hsig z, hcomm.2 z (by simpa using hz), bracketWord_append_singleton w hw c,
          tBracket_smul_left, tBracket_smul_right, smul_smul]
        simp only [List.length_append, List.length_singleton, pow_succ, Pi.smul_apply, smul_eq_mul]

end SmoothBuild

section Reconstruct

def allWords (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => (List.finRange n).flatMap fun c => (allWords n k).map fun w => c :: w

lemma mem_allWords (n : ℕ) : ∀ (k : ℕ) (w : List (Fin n)), w ∈ allWords n k ↔ w.length = k
  | 0, w => by
    simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | k + 1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    constructor
    · rintro ⟨c, u, hu, rfl⟩
      rw [List.length_cons, (mem_allWords n k u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons c u =>
        exact ⟨c, u, (mem_allWords n k u).mpr (by simpa using hlen), rfl⟩

lemma nodup_allWords (n : ℕ) : ∀ k : ℕ, (allWords n k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
    simp only [allWords]
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => (nodup_allWords n k).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (List.nodup_finRange n).pairwise_of_forall_ne fun c₁ _ c₂ _ hne =>
      List.disjoint_left.mpr fun x h₁ h₂ => by
        rcases List.mem_map.mp h₁ with ⟨u₁, _, rfl⟩
        rcases List.mem_map.mp h₂ with ⟨u₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm

lemma sum_allWords_eq_sum_fin (n k : ℕ) (f : List (Fin n) → TAlg n) :
    ((allWords n k).map f).sum = ∑ w : Fin k → Fin n, f (List.ofFn w) := by
  have h1 : ((allWords n k).map f).sum = ∑ w ∈ (allWords n k).toFinset, f w := by
    rw [List.sum_toFinset _ (nodup_allWords n k)]
  rw [h1]
  symm
  refine Finset.sum_bij (fun (w : Fin k → Fin n) _ => List.ofFn w) ?_ ?_ ?_ ?_
  · intro w _; rw [List.mem_toFinset, mem_allWords]; simp
  · intro w₁ _ w₂ _ h
    exact List.ofFn_injective h
  · intro u hu
    rw [List.mem_toFinset, mem_allWords] at hu
    refine ⟨fun i => u.get (i.cast hu.symm), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hu])
    intro i h₁ h₂; simp [List.getElem_ofFn]
  · intro _ _; rfl

lemma gammaWordRev_eq_smul : ∀ (l : List (Fin n)) (s : ℝ) (i : Fin n) (t : ℝ),
    gammaWordRev l s i t = s * gammaWordRev l 1 i t
  | [], s, i, t => by simp [gammaWordRev, zeroPath]
  | [a], s, i, t => by
    simp only [gammaWordRev, segPath]; split_ifs <;> ring
  | c :: a :: rest, s, i, t => by
    simp only [gammaWordRev, concatPath, revPath, segPath]
    have ih1 := gammaWordRev_eq_smul (a :: rest) s i
    rw [ih1, ih1, ih1]
    split_ifs <;> ring

lemma gammaPath_eq_smul (w : List (Fin n)) (s : ℝ) (i : Fin n) (t : ℝ) :
    gammaPath w s i t = s * gammaPath w 1 i t :=
  gammaWordRev_eq_smul w.reverse s i t

lemma revPath_eq_smul (x : Fin n → ℝ → ℝ) (s : ℝ) (i : Fin n) (t : ℝ) :
    revPath (fun j τ => s * x j τ) i t = s * revPath x i t := by
  simp only [revPath]; ring

def signedGammaPath (w : List (Fin n)) (a : ℝ) : Fin n → ℝ → ℝ :=
  if 0 ≤ a then gammaPath w (a ^ ((w.length : ℝ)⁻¹))
  else revPath (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹)))

lemma isFlatPath_signedGammaPath (w : List (Fin n)) (a : ℝ) : IsFlatPath (signedGammaPath w a) := by
  unfold signedGammaPath
  split_ifs
  · exact isFlatPath_gammaPath w _
  · exact isFlatPath_rev (isFlatPath_gammaPath w _)

lemma lcoord_signedGammaPath (w : List (Fin n)) (hw : w ≠ []) (a : ℝ) :
    (∀ z, z.length < w.length → lcoord (signedGammaPath w a) 0 z 1 = tOne z) ∧
    (∀ z, z.length = w.length → lcoord (signedGammaPath w a) 0 z 1 = a * bracketWord w z) := by
  have hkpos : (0 : ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hw)
  have hpow : ∀ r : ℝ, 0 ≤ r → (r ^ ((w.length : ℝ)⁻¹)) ^ w.length = r := by
    intro r hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr, inv_mul_cancel₀ hkpos.ne', Real.rpow_one]
  unfold signedGammaPath
  split_ifs with ha
  · have hg := lcoord_gammaPath w hw (a ^ ((w.length : ℝ)⁻¹))
    refine ⟨hg.1, fun z hz => ?_⟩
    rw [hg.2 z hz, hpow a ha]
  · have hneg : 0 ≤ -a := by linarith
    have hg := lcoord_gammaPath w hw ((-a) ^ ((w.length : ℝ)⁻¹))
    set g : TAlg n := fun z => lcoord (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹))) 0 z 1
    have hg0 : g [] = 1 := lcoord_nil _ 0 1
    have hinv_eq : ∀ z, lcoord (revPath (gammaPath w ((-a) ^ ((w.length : ℝ)⁻¹)))) 0 z 1 = tInv g z :=
      fun z => lcoord_revPath (isFlatPath_gammaPath w _) z
    have hu_lt : ∀ z : List (Fin n), z.length < w.length → ((g - tOne : TAlg n) z) = 0 := fun z hz => by
      change g z - tOne z = 0; simp [g, hg.1 z hz]
    have hpow_lt : ∀ m, 1 ≤ m → ∀ z, z.length < m * w.length → tPow (g - tOne) m z = 0 := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ih =>
        intro _ z hz
        cases m with
        | zero => simpa [tPow, tOne_mul] using hu_lt z (by simpa using hz)
        | succ m' =>
          change ∑ i ∈ Finset.range (z.length + 1), tPow (g - tOne) (m' + 1) (z.take i) * ((g - tOne : TAlg n) (z.drop i)) = 0
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i ≤ z.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases h1 : i < (m' + 1) * w.length
          · have htk : (z.take i).length < (m' + 1) * w.length := by simp only [List.length_take]; omega
            rw [ih (by omega) (z.take i) htk, zero_mul]
          · have hmul_eq : (m' + 1) * w.length + w.length = (m' + 1 + 1) * w.length := by ring
            have hdk : (z.drop i).length < w.length := by simp only [List.length_drop]; omega
            rw [hu_lt (z.drop i) hdk, mul_zero]
    constructor
    · intro z hz
      rw [hinv_eq z]
      simp only [tInv]
      rw [Finset.sum_eq_single 0]
      · simp [tPow]
      · intro m _ hm
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hlt : z.length < m * w.length := lt_of_lt_of_le hz (Nat.le_mul_of_pos_left _ hm1)
        rw [hpow_lt m hm1 z hlt, mul_zero]
      · simp
    · intro z hz
      rw [hinv_eq z]
      simp only [tInv]
      cases hzl : z.length with
      | zero => exfalso; exact hw (List.eq_nil_of_length_eq_zero (by omega))
      | succ k' =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have htail : ∑ m ∈ Finset.range k', (-1 : ℝ) ^ (m + 1 + 1) * tPow (g - tOne) (m + 1 + 1) z = 0 := by
          refine Finset.sum_eq_zero fun m _ => ?_
          have hlt : z.length < (m + 2) * w.length := by
            have := List.length_pos_iff.mpr hw; nlinarith
          rw [hpow_lt (m + 2) (by omega) z hlt, mul_zero]
        rw [htail, zero_add]
        have hzn : z ≠ [] := by intro h; subst h; simp at hzl
        simp only [pow_zero, one_mul, tPow, tOne, if_neg hzn, zero_add, add_zero, pow_one, neg_mul,
          tOne_mul, Pi.sub_apply, sub_zero]
        rw [show g z = ((-a) ^ ((w.length : ℝ)⁻¹)) ^ w.length * bracketWord w z from hg.2 z hz, hpow (-a) hneg]
        ring

def concatList : List (Fin n → ℝ → ℝ) → (Fin n → ℝ → ℝ)
  | [] => zeroPath
  | x :: xs => concatPath x (concatList xs)

lemma isFlatPath_concatList : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, IsFlatPath x) → IsFlatPath (concatList xs)
  | [], _ => isFlatPath_zero
  | x :: xs, h =>
    isFlatPath_concat (h x (by simp)) (isFlatPath_concatList xs fun y hy => h y (by simp [hy]))

lemma lcoord_concatList_leading (k : ℕ) (hk : 1 ≤ k) :
    ∀ (xs : List (Fin n → ℝ → ℝ)),
      (∀ x ∈ xs, IsFlatPath x) →
      (∀ x ∈ xs, ∀ z, z.length < k → lcoord x 0 z 1 = tOne z) →
      (∀ z, z.length < k → lcoord (concatList xs) 0 z 1 = tOne z) ∧
      (∀ z, z.length = k → lcoord (concatList xs) 0 z 1 =
        (xs.map fun x => lcoord x 0 z 1).sum)
  | [], _, _ => ⟨fun z _ => lcoord_zero 0 z 1, fun z hz => by
      change lcoord (fun _ _ => 0) 0 z 1 = 0
      rw [lcoord_zero]
      simp [tOne, show z ≠ [] by intro h; subst h; simp at hz; omega]⟩
  | x :: xs, hflat, hlead => by
    have hx := hflat x (by simp)
    have hxs := isFlatPath_concatList xs fun y hy => hflat y (by simp [hy])
    have ih := lcoord_concatList_leading k hk xs (fun y hy => hflat y (by simp [hy]))
      (fun y hy => hlead y (by simp [hy]))
    have hmul := fun z => lcoord_concatPath hx hxs z
    constructor
    · intro z hz
      rw [concatList, hmul z]
      simp only [tMul]
      cases hzn : z with
      | nil => simp [lcoord_nil, tOne]
      | cons a l =>
        simp only [tOne, List.cons_ne_nil, ite_false]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ≤ (a :: l).length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlen : (a :: l).length < k := by simpa [hzn] using hz
        have ht : ((a :: l).take i).length < k := by simp only [List.length_take]; omega
        have hd : ((a :: l).drop i).length < k := by simp only [List.length_drop]; omega
        rw [hlead x (by simp) _ ht, ih.1 _ hd]
        by_cases hi0 : i = 0
        · subst hi0; simp [tOne]
        · have hne : (a :: l).take i ≠ [] := by
            intro h; have := congr_arg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          simp [tOne, hne]
    · intro z hz
      rw [concatList, hmul z]
      simp only [tMul, List.map_cons, List.sum_cons]
      cases hzl : z.length with
      | zero => omega
      | succ k' =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid : ∑ i ∈ Finset.range k',
            lcoord x 0 (z.take (i + 1)) 1 * lcoord (concatList xs) 0 (z.drop (i + 1)) 1 = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' : i < k' := Finset.mem_range.mp hi
          have ht : (z.take (i + 1)).length < k := by simp only [List.length_take]; omega
          have hne : z.take (i + 1) ≠ [] := by
            intro h; have := congr_arg List.length h; simp only [List.length_take, List.length_nil] at this; omega
          rw [hlead x (by simp) _ ht, tOne, if_neg hne, zero_mul]
        rw [hmid, zero_add]
        simp only [List.take_zero, List.drop_zero, lcoord_nil, one_mul,
          List.take_of_length_le hzl.le, List.drop_eq_nil_iff.mpr hzl.le, mul_one, ih.2 z hz]
        ring

def stepPath (k : ℕ) (R : TAlg n) : Fin n → ℝ → ℝ :=
  concatList ((allWords n k).map fun w => signedGammaPath w (R w / (k : ℝ)))

lemma isFlatPath_stepPath (k : ℕ) (R : TAlg n) : IsFlatPath (stepPath k R) := by
  apply isFlatPath_concatList
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
  exact isFlatPath_signedGammaPath w _

def buildStep : ℕ → TAlg n → (Fin n → ℝ → ℝ)
  | 0, _ => zeroPath
  | k + 1, g =>
    let prev := buildStep k g
    let R := tMul (tInv (fun z => lcoord prev 0 z 1)) g
    concatPath prev (stepPath (k + 1) R)

lemma isFlatPath_buildStep : ∀ (k : ℕ) (g : TAlg n), IsFlatPath (buildStep k g)
  | 0, _ => isFlatPath_zero
  | k + 1, g => isFlatPath_concat (isFlatPath_buildStep k g) (isFlatPath_stepPath (k + 1) _)

lemma tLog_eq_self_of_vanish_lt {g : TAlg n} {k : ℕ} (hk : 1 ≤ k)
    (hg0 : ∀ z, z.length < k → g z = tOne z) (z : List (Fin n)) (hz : z.length = k) :
    tLog g z = g z := by
  have hu_lt : ∀ v : List (Fin n), v.length < k → ((g - tOne : TAlg n) v) = 0 := fun v hv => by
    change g v - tOne v = 0; simp [hg0 v hv]
  have hpow_lt : ∀ m, 1 ≤ m → ∀ v : List (Fin n), v.length < m * k → tPow (g - tOne) m v = 0 := by
    intro m; induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ v hv
      cases m with
      | zero => simpa [tPow, tOne_mul] using hu_lt v (by simpa using hv)
      | succ m' =>
        change ∑ i ∈ Finset.range (v.length + 1), tPow (g - tOne) (m' + 1) (v.take i) * ((g - tOne : TAlg n) (v.drop i)) = 0
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases h1 : i < (m' + 1) * k
        · have htk : (v.take i).length < (m' + 1) * k := by simp only [List.length_take]; omega
          rw [ih (by omega) (v.take i) htk, zero_mul]
        · have hmul_eq : (m' + 1) * k + k = (m' + 1 + 1) * k := by ring
          have hdk : (v.drop i).length < k := by simp only [List.length_drop]; omega
          rw [hu_lt (v.drop i) hdk, mul_zero]
  simp only [tLog]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.one_ne_zero, ite_false, Nat.cast_one, div_one, pow_succ,
      tPow, tOne_mul, Pi.sub_apply]
    have hzn : z ≠ [] := by intro h; subst h; simp at hz; omega
    simp [tOne, hzn]
  · intro m _ hm1
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hm2 : 2 ≤ m := by omega
      have hlt : z.length < m * k := by nlinarith
      rw [if_neg hm0, hpow_lt m (by omega) z hlt, mul_zero]
  · intro h; exfalso; apply h; exact Finset.mem_range.mpr (by omega)

/-- Exact reconstruction theorem: if g = lcoord x s · t for a smooth path x,
    then buildStep k g matches g on every word of length ≤ k! -/
theorem lcoord_buildStep_exact {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    (s t : ℝ) :
    ∀ k : ℕ, ∀ z : List (Fin n), z.length ≤ k →
      lcoord (buildStep k (fun w => lcoord x s w t)) 0 z 1 = lcoord x s z t := by
  set g : TAlg n := fun w => lcoord x s w t
  have hg_flat : ∃ y : Fin n → ℝ → ℝ, IsFlatPath y ∧ ∀ w, lcoord y 0 w 1 = g w := by
    let φ : ℝ → ℝ := fun τ => s + (t - s) * Real.smoothTransition τ
    have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
    refine ⟨fun i τ => x i (φ τ) - x i s, ?_, ?_⟩
    · exact
      { smooth := fun i => ((hx i).comp hφ).sub contDiff_const
        zero_left := fun i τ hτ => by simp [φ, Real.smoothTransition.zero_of_nonpos hτ]
        const_right := fun i τ hτ => by simp [φ, Real.smoothTransition.one_of_one_le hτ] }
    · intro w
      have hsh : (fun i τ => x i (φ τ) - x i s) = fun i τ => (fun j r => x j (φ r)) i τ + (- x i s) := by
        funext i τ; ring
      have hsm : ∀ j, ContDiff ℝ ∞ (fun r : ℝ => x j (φ r)) := fun j => (hx j).comp hφ
      rw [hsh, lcoord_add_const hsm, lcoord_comp hx hφ]
      simp [φ, g]
  rcases hg_flat with ⟨y, hy_flat, hy_eq⟩
  intro k
  induction k with
  | zero =>
    intro z hz
    have hzn : z = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hz)
    subst hzn; simp [lcoord_nil, g]
  | succ k ih =>
    set prev := buildStep k g
    have hprev_flat : IsFlatPath prev := isFlatPath_buildStep k g
    set Sprev : TAlg n := fun w => lcoord prev 0 w 1
    set R : TAlg n := tMul (tInv Sprev) g
    have hR_lt : ∀ z, z.length ≤ k → R z = tOne z := by
      intro z hz
      have h1 : tMul (tInv Sprev) g z = tMul (tInv Sprev) Sprev z := by
        change ∑ i ∈ Finset.range (z.length + 1), tInv Sprev (z.take i) * g (z.drop i) =
          ∑ i ∈ Finset.range (z.length + 1), tInv Sprev (z.take i) * Sprev (z.drop i)
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : (z.drop i).length ≤ k := by simp; omega
        rw [show Sprev (z.drop i) = g (z.drop i) from ih (z.drop i) hd]
      change tMul (tInv Sprev) g z = tOne z
      rw [h1, tInv_tMul (lcoord_nil prev 0 1)]
    have hR_smooth : ∀ w, R w = lcoord (concatPath (revPath prev) y) 0 w 1 := by
      intro w
      rw [lcoord_concatPath (isFlatPath_rev hprev_flat) hy_flat w]
      simp only [R, tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lcoord_revPath hprev_flat, hy_eq]
    have hR_lie : degPart (k + 1) R ∈ LieSpan n (k + 1) := by
      have hflat_ry := isFlatPath_concat (isFlatPath_rev hprev_flat) hy_flat
      have hlog_mem := tLog_lcoord_mem_LieSpan hflat_ry.smooth 0 (k + 1) (by omega) 1
      have heq : degPart (k + 1) R = degPart (k + 1) (tLog (fun w => lcoord (concatPath (revPath prev) y) 0 w 1)) := by
        funext z; simp only [degPart]; split_ifs with hz
        · have hR_eq : R = fun w => lcoord (concatPath (revPath prev) y) 0 w 1 := funext hR_smooth
          rw [← hR_eq, tLog_eq_self_of_vanish_lt (k := k + 1) (by omega) (fun v hv => hR_lt v (by omega)) z hz]
        · rfl
      rw [heq]; exact hlog_mem
    have hstep_lead := lcoord_concatList_leading (k + 1) (by omega)
      ((allWords n (k + 1)).map fun w => signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ)))
      (fun p hp => by rcases List.mem_map.mp hp with ⟨w, _, rfl⟩; exact isFlatPath_signedGammaPath w _)
      (fun p hp z hz => by
        rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
        have hwlen : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
        have hwne : w ≠ [] := by intro h; subst h; simp at hwlen
        exact (lcoord_signedGammaPath w hwne _).1 z (by omega))
    have hstep_k : ∀ z, z.length = k + 1 → lcoord (stepPath (k + 1) R) 0 z 1 = R z := by
      intro z hz
      rw [stepPath, hstep_lead.2 z hz, List.map_map]
      simp only [Function.comp_def]
      have hmap : ((allWords n (k + 1)).map (fun w => lcoord (signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ))) 0 z 1)).sum =
          ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum := by
        congr 1
        refine List.map_congr_left fun w hw => ?_
        have hwlen : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
        have hwne : w ≠ [] := by intro h; subst h; simp at hwlen
        exact (lcoord_signedGammaPath w hwne _).2 z (by omega)
      rw [hmap]
      have hdyn := congr_fun (dynkin_eq_nsmul (k := k + 1) (by omega) hR_lie) z
      simp only [dynkin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, degPart, if_pos hz,
        List.length_ofFn, ite_true] at hdyn
      have hsum_fn : ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum =
          (((k + 1 : ℕ) : ℝ)⁻¹) * ∑ w : Fin (k + 1) → Fin n, R (List.ofFn w) * bracketWord (List.ofFn w) z := by
        have hS := congr_fun (sum_allWords_eq_sum_fin n (k + 1) (fun w => (R w / ((k + 1 : ℕ) : ℝ)) • bracketWord w)) z
        have hlist_apply : ∀ (L : List (TAlg n)), L.sum z = (L.map (fun f => f z)).sum := by
          intro L; induction L with | nil => rfl | cons f L ih => simp [ih]
        rw [hlist_apply, List.map_map] at hS
        have hS' : ((allWords n (k + 1)).map (fun w => (R w / ((k + 1 : ℕ) : ℝ)) * bracketWord w z)).sum =
            ∑ w : Fin (k + 1) → Fin n, (R (List.ofFn w) / ((k + 1 : ℕ) : ℝ)) * bracketWord (List.ofFn w) z := by
          simpa [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hS
        rw [hS', Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [hsum_fn, hdyn]
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    intro z hz
    change lcoord (concatPath prev (stepPath (k + 1) R)) 0 z 1 = g z
    rw [lcoord_concatPath hprev_flat (isFlatPath_stepPath (k + 1) R) z]
    have hmatch : tMul Sprev (fun w => lcoord (stepPath (k + 1) R) 0 w 1) z = tMul Sprev R z := by
      simp only [tMul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd : (z.drop i).length ≤ k + 1 := by simp only [List.length_drop]; omega
      by_cases hdk : (z.drop i).length = k + 1
      · rw [hstep_k _ hdk]
      · have hdlt : (z.drop i).length < k + 1 := by omega
        have hdle : (z.drop i).length ≤ k := by omega
        rw [stepPath, hstep_lead.1 _ hdlt, hR_lt _ hdle]
    rw [hmatch]
    have hg_eq : tMul Sprev R = g := by
      change tMul Sprev (tMul (tInv Sprev) g) = g
      rw [← tMul_assoc, tMul_tInv (a := Sprev) (lcoord_nil prev 0 1), tOne_mul]
    exact congr_fun hg_eq z

end Reconstruct

end
end RoughAlg

namespace RoughAlg

noncomputable section

variable {n : ℕ}

section AnalyticBuild

def pathVar1 (x : Fin n → ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ u in a..b, ∑ i : Fin n, |deriv (x i) u|

lemma pathVar1_nonneg {x : Fin n → ℝ → ℝ} (_hx : ∀ i, ContDiff ℝ ∞ (x i)) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ pathVar1 x a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma pathVar1_mono_right {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {a u b : ℝ} (_hau : a ≤ u) (hub : u ≤ b) :
    pathVar1 x a u ≤ pathVar1 x a b := by
  have hc : Continuous (fun r => ∑ i : Fin n, |deriv (x i) r|) :=
    continuous_finsetSum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) a u)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) u b)
  have hnn : 0 ≤ pathVar1 x u b := pathVar1_nonneg hx hub
  unfold pathVar1 at hnn ⊢
  linarith

lemma lcoord_abs_le_pathVar1 {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {a b : ℝ} (_hab : a ≤ b) :
    ∀ (w : List (Fin n)) (t : ℝ), a ≤ t → t ≤ b →
      |lcoord x a w t| ≤ (pathVar1 x a t) ^ w.length := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro t _ _; simp [lcoord_nil]
  | append_singleton w c ih =>
    intro t hat htb
    rw [lcoord_append_singleton]
    have hcont1 : Continuous (fun u => lcoord x a w u * deriv (x c) u) :=
      (lcoord_continuous hx a w).mul ((hx c).continuous_deriv (by simp))
    have hcont2 : Continuous (fun u => (pathVar1 x a t) ^ w.length * ∑ i : Fin n, |deriv (x i) u|) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs)
    calc |∫ u in a..t, lcoord x a w u * deriv (x c) u|
        ≤ ∫ u in a..t, |lcoord x a w u * deriv (x c) u| :=
          intervalIntegral.abs_integral_le_integral_abs hat
      _ ≤ ∫ u in a..t, (pathVar1 x a t) ^ w.length * ∑ i : Fin n, |deriv (x i) u| := by
          refine intervalIntegral.integral_mono_on hat (hcont1.abs.intervalIntegrable a t)
            (hcont2.intervalIntegrable a t) fun u hu => ?_
          rw [abs_mul]
          have h1 : |lcoord x a w u| ≤ (pathVar1 x a t) ^ w.length :=
            (ih u hu.1 (hu.2.trans htb)).trans
              (pow_le_pow_left₀ (pathVar1_nonneg hx hu.1) (pathVar1_mono_right hx hu.1 hu.2) _)
          have h2 : |deriv (x c) u| ≤ ∑ i : Fin n, |deriv (x i) u| :=
            Finset.single_le_sum (f := fun i => |deriv (x i) u|) (fun i _ => abs_nonneg _) (Finset.mem_univ c)
          exact mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (pathVar1_nonneg hx hat) _)
      _ = (pathVar1 x a t) ^ w.length * pathVar1 x a t := by
          rw [intervalIntegral.integral_const_mul]; rfl
      _ = (pathVar1 x a t) ^ (w ++ [c]).length := by
          simp [pow_succ]

lemma pathVar1_zero : pathVar1 (zeroPath (n := n)) 0 1 = 0 := by
  unfold pathVar1
  have h0 : ∀ i : Fin n, zeroPath i = fun _ => (0 : ℝ) := fun _ => rfl
  simp [h0, deriv_const]

lemma pathVar1_smul {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s : ℝ) :
    pathVar1 (fun i t => s * x i t) 0 1 = |s| * pathVar1 x 0 1 := by
  unfold pathVar1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : deriv (fun t => s * x i t) u = s * deriv (x i) u :=
    (((hx i).differentiable (by simp) u).hasDerivAt.const_mul s).deriv
  rw [hd, abs_mul]

lemma pathVar1_rev {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) :
    pathVar1 (revPath x) 0 1 = pathVar1 x 0 1 := by
  unfold pathVar1
  have h1 : ∫ u in (0 : ℝ)..1, ∑ i : Fin n, |deriv (revPath x i) u| =
      ∫ u in (0 : ℝ)..1, ∑ i : Fin n, |deriv (x i) (1 - u)| := by
    refine intervalIntegral.integral_congr fun u _ => Finset.sum_congr rfl fun i _ => ?_
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have hd : HasDerivAt (revPath x i) (deriv (x i) (1 - u) * (-1)) u :=
      ((((hx.smooth i).differentiable (by simp) (1 - u)).hasDerivAt.comp u hsub).sub_const (x i 1))
    rw [hd.deriv, abs_mul, abs_neg, abs_one, mul_one]
  rw [h1]
  simpa using intervalIntegral.integral_comp_sub_left (fun u => ∑ i : Fin n, |deriv (x i) u|) (1 : ℝ) (a := 0) (b := 1)

lemma pathVar1_concat {x y : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (hy : IsFlatPath y) :
    pathVar1 (concatPath x y) 0 1 = pathVar1 x 0 1 + pathVar1 y 0 1 := by
  have hflat := isFlatPath_concat hx hy
  have hc : Continuous (fun u => ∑ i : Fin n, |deriv (concatPath x y i) u|) :=
    continuous_finsetSum _ fun i _ => ((hflat.smooth i).continuous_deriv (by simp)).abs
  unfold pathVar1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1/2 : ℝ))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (1/2))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (1/2) 1)]
  congr 1
  · let gx : ℝ → ℝ := fun r => ∑ i : Fin n, |deriv (x i) r|
    have h1 : ∫ u in (0 : ℝ)..(1/2), ∑ i : Fin n, |deriv (concatPath x y i) u| =
        (2 : ℝ) • ∫ u in (0 : ℝ)..(1/2), gx (2 * u - 0) := by
      simp only [smul_eq_mul, sub_zero, gx]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1/2)] at hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy_sm : ContDiff ℝ ∞ (fun τ : ℝ => y i (2 * τ - 1)) :=
        (hy.smooth i).comp (((contDiff_const (c := (2 : ℝ))).mul contDiff_id).sub (contDiff_const (c := (1 : ℝ))))
      have hy0 : deriv (fun τ => y i (2 * τ - 1)) u = 0 := by
        apply deriv_eq_zero_of_const_on hy_sm (a := 0) (b := 1/2) (by norm_num) _ u hu
        intro r hr
        rw [hy.zero_left i (2 * r - 1) (by linarith [hr.2]), hy.zero_left i (2 * 0 - 1) (by norm_num)]
      have h2u : HasDerivAt (fun τ : ℝ => 2 * τ) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hxd : HasDerivAt (fun τ => x i (2 * τ)) (deriv (x i) (2 * u) * 2) u :=
        ((hx.smooth i).differentiable (by simp) (2 * u)).hasDerivAt.comp u h2u
      have hadd : HasDerivAt (concatPath x y i) (deriv (x i) (2 * u) * 2 + deriv (fun τ => y i (2 * τ - 1)) u) u :=
        hxd.add (hy_sm.differentiable (by simp) u).hasDerivAt
      change |deriv (concatPath x y i) u| = 2 * |deriv (x i) (2 * u)|
      rw [hadd.deriv, hy0, add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h1, intervalIntegral.smul_integral_comp_mul_sub gx 2 0]
    norm_num [gx]
  · let gy : ℝ → ℝ := fun r => ∑ i : Fin n, |deriv (y i) r|
    have h2 : ∫ u in (1/2 : ℝ)..1, ∑ i : Fin n, |deriv (concatPath x y i) u| =
        (2 : ℝ) • ∫ u in (1/2 : ℝ)..1, gy (2 * u - 1) := by
      simp only [smul_eq_mul, gy]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (1/2 : ℝ) ≤ 1)] at hu
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hx_sm : ContDiff ℝ ∞ (fun τ : ℝ => x i (2 * τ)) :=
        (hx.smooth i).comp ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)
      have hx0 : deriv (fun τ => x i (2 * τ)) u = 0 := by
        apply deriv_eq_zero_of_const_on hx_sm (a := 1/2) (b := 1) (by norm_num) _ u hu
        intro r hr
        rw [hx.const_right i (2 * r) (by linarith [hr.1]), hx.const_right i (2 * (1/2)) (by norm_num)]
      have h2u : HasDerivAt (fun τ : ℝ => 2 * τ - 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hyd : HasDerivAt (fun τ => y i (2 * τ - 1)) (deriv (y i) (2 * u - 1) * 2) u :=
        ((hy.smooth i).differentiable (by simp) (2 * u - 1)).hasDerivAt.comp u h2u
      have hadd : HasDerivAt (concatPath x y i) (deriv (fun τ => x i (2 * τ)) u + deriv (y i) (2 * u - 1) * 2) u :=
        (hx_sm.differentiable (by simp) u).hasDerivAt.add hyd
      change |deriv (concatPath x y i) u| = 2 * |deriv (y i) (2 * u - 1)|
      rw [hadd.deriv, hx0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2, intervalIntegral.smul_integral_comp_mul_sub gy 2 1]
    norm_num [gy]

end AnalyticBuild

end
end RoughAlg

namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section MetricHelpers

variable {n : ℕ} {p T : ℝ}

lemma lift_zero_eq (p T : ℝ) : lift (n := n) p T (fun _ _ => 0) = 0 := by
  funext j w I
  simp [lift, coord, deriv_const]

def zeroGeometric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) : Geometric n p T :=
  ⟨0, fun ε hε => ⟨fun _ _ => 0, fun _ => contDiff_const, (near_iff hp _ _).2 (by
    rw [lift_zero_eq, variationEDist_self hp]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top)⟩⟩

lemma geometric_edist_ne_top (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    variationEDist X.val Y.val ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨geometric_finite hp hT X, ?_⟩)
    (variationEDist_triangle hp X.val 0 Y.val)
  rw [variationEDist_comm hp]
  exact geometric_finite hp hT Y

abbrev geometricMetric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    MetricSpace (Geometric n p T) :=
  @EMetricSpace.toMetricSpace (Geometric n p T) (geometricEMetric n p T hp)
    (geometric_edist_ne_top hp hT)

lemma geometricMetric_dist (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    @dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y =
      (variationEDist X.val Y.val).toReal := rfl

lemma geometricMetric_ofReal_dist (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    ENNReal.ofReal (@dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y) =
      variationEDist X.val Y.val :=
  ENNReal.ofReal_toReal (geometric_edist_ne_top hp hT X Y)

lemma geometricMetric_top_eq (hp : 1 ≤ p) (hT : 0 < T) :
    (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace = variationTopology n p T :=
  (topology_eq n p T hp).symm

lemma continuous_smoothToGeometric_metric (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous (SmoothPaths n) (Geometric n p T) (smoothPathTopology n T)
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
      (smoothToGeometric hp) := by
  rw [geometricMetric_top_eq hp hT]
  exact continuous_smoothToGeometric n p T hp hT

lemma cont_comp_explicit {α β γ : Type*} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β}
    (hg : @Continuous β γ tβ tγ g) (hf : @Continuous α β tα tβ f) :
    @Continuous α γ tα tγ (fun x => g (f x)) :=
  @Continuous.comp α β γ tα tβ tγ f g hg hf

lemma cont_prodMap_explicit {α β γ δ : Type*}
    (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) (tδ : TopologicalSpace δ)
    {f : α → β} {g : γ → δ}
    (hf : @Continuous α β tα tβ f) (hg : @Continuous γ δ tγ tδ g) :
    @Continuous (α × γ) (β × δ) (@instTopologicalSpaceProd α γ tα tγ)
      (@instTopologicalSpaceProd β δ tβ tδ) (Prod.map f g) := by
  let : TopologicalSpace α := tα
  let : TopologicalSpace β := tβ
  let : TopologicalSpace γ := tγ
  let : TopologicalSpace δ := tδ
  exact Continuous.prodMap hf hg

lemma mul_div_cancel_factor (a b c : ℝ) (ha : a ≠ 0) : a * (b / (c * a)) = b / c := by
  field_simp [ha]

end MetricHelpers

section ChenAndLocal

variable {n : ℕ} {p T : ℝ}

lemma coord_eq_lcoord (x : Fin n → ℝ → ℝ) (s : ℝ) :
    ∀ (k : ℕ) (w : Fin k → Fin n) (t : ℝ),
      coord x s k w t = lcoord x s (List.ofFn w) t
  | 0, w, t => by simp [coord, lcoord_nil]
  | k + 1, w, t => by
    have hfn : List.ofFn w = List.ofFn (fun i : Fin k => w i.castSucc) ++ [w (Fin.last k)] := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hi : i < k
      · rw [List.getElem_append_left (by simpa using hi)]
        simp [Fin.castSucc]
      · have hik : i = k := by simp at h1; omega
        subst hik
        rw [List.getElem_append_right (by simp)]
        simp [Fin.last]
    rw [hfn, lcoord_append_singleton, coord]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [coord_eq_lcoord x s k (fun i => w i.castSucc) u]

def listToFin {k : ℕ} (w : List (Fin n)) (hw : w.length = k) : Fin k → Fin n :=
  fun i => w[i.val]'(by omega)

lemma ofFn_listToFin {k : ℕ} (w : List (Fin n)) (hw : w.length = k) :
    List.ofFn (listToFin w hw) = w := by
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2
  simp [listToFin]

lemma listToFin_ofFn {k : ℕ} (f : Fin k → Fin n) :
    listToFin (List.ofFn f) (List.length_ofFn) = f := by
  funext i
  simp [listToFin]

def incTAlg (X : Increments n p T) (a b : ℝ) : TAlg n := fun w =>
  if hw0 : w = [] then 1
  else if hseg : 0 ≤ a ∧ a < b ∧ b ≤ T then
    if hlen : w.length - 1 < ⌊p⌋₊ then
      have hk : w.length = (w.length - 1) + 1 := by
        have := List.length_pos_iff.mpr hw0; omega
      X ⟨w.length - 1, hlen⟩ (listToFin w hk) ⟨(a, b), hseg⟩
    else 0
  else 0

lemma incTAlg_nil (X : Increments n p T) (a b : ℝ) : incTAlg X a b [] = 1 := by
  simp [incTAlg]

lemma incTAlg_self (X : Increments n p T) (a : ℝ) (w : List (Fin n)) :
    incTAlg X a a w = tOne w := by
  by_cases hw : w = []
  · subst hw; simp [incTAlg, tOne]
  · have hns : ¬ (0 ≤ a ∧ a < a ∧ a ≤ T) := fun h => lt_irrefl a h.2.1
    simp [incTAlg, hw, tOne]

lemma incTAlg_ofFn (X : Increments n p T) (j : Fin ⌊p⌋₊) (f : Fin (j.val + 1) → Fin n)
    (I : Segment T) :
    incTAlg X I.val.1 I.val.2 (List.ofFn f) = X j f I := by
  have hw0 : List.ofFn f ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp at this
  have hlen : (List.ofFn f).length - 1 < ⌊p⌋₊ := by
    simp [j.isLt]
  simp only [incTAlg, dif_neg hw0, dif_pos I.property, dif_pos hlen]
  have hj : (⟨(List.ofFn f).length - 1, hlen⟩ : Fin ⌊p⌋₊) = j := by
    ext; simp
  have hcast : ∀ (j' : Fin ⌊p⌋₊) (hj' : j' = j) (hk : (List.ofFn f).length = j'.val + 1),
      X j' (listToFin (List.ofFn f) hk) ⟨(I.val.1, I.val.2), I.property⟩ = X j f I := by
    rintro _ rfl hk
    have hf : listToFin (List.ofFn f) hk = f := listToFin_ofFn f
    have hI : (⟨(I.val.1, I.val.2), I.property⟩ : Segment T) = I := by ext <;> rfl
    rw [hf, hI]
  exact hcast _ hj _

lemma incTAlg_lift {a b : ℝ} {x : Fin n → ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg (lift p T x) a b w = lcoord x a w b := by
  by_cases hw0 : w = []
  · subst hw0; simp [incTAlg, lcoord_nil]
  · rcases hab.eq_or_lt with rfl | hlt
    · rw [incTAlg_self, lcoord_self]
    · have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := ⟨ha, hlt, hb⟩
      have hpos : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
      have hlen : w.length - 1 < ⌊p⌋₊ := by omega
      have hk : w.length = (w.length - 1) + 1 := by omega
      simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen, lift]
      rw [coord_eq_lcoord, ofFn_listToFin w hk]

lemma continuous_incTAlg (hp : 1 ≤ p) (hT : 0 < T) (a b : ℝ) (w : List (Fin n)) :
    @Continuous (Geometric n p T) ℝ
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace inferInstance
      (fun X => incTAlg X.val a b w) := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  by_cases hw0 : w = []
  · subst hw0; simpa [incTAlg_nil] using continuous_const
  · by_cases hseg : 0 ≤ a ∧ a < b ∧ b ≤ T
    · by_cases hlen : w.length - 1 < ⌊p⌋₊
      · have hk : w.length = (w.length - 1) + 1 := by
          have := List.length_pos_iff.mpr hw0; omega
        let j : Fin ⌊p⌋₊ := ⟨w.length - 1, hlen⟩
        let f : Fin (j.val + 1) → Fin n := listToFin w hk
        let I : Segment T := ⟨(a, b), hseg⟩
        have heq : (fun X : Geometric n p T => incTAlg X.val a b w) =
            (fun X : Geometric n p T => X.val j f I) := by
          funext X; simp [incTAlg, hw0, hseg, hlen, j, f, I]
        rw [heq, Metric.continuous_iff]
        intro X ε hε
        refine ⟨ε ^ (1 / ((j.val : ℝ) + 1)), Real.rpow_pos_of_pos hε _, fun Y hYX => ?_⟩
        rw [Real.dist_eq]
        have hev := variationEDist_eval_le hp Y.val X.val j f I
        rw [← geometricMetric_ofReal_dist hp hT Y X] at hev
        have hpos : 0 < 1 / ((j.val : ℝ) + 1) := by positivity
        have hlt : ENNReal.ofReal |Y.val j f I - X.val j f I| ^ (1 / ((j.val : ℝ) + 1)) <
            ENNReal.ofReal ε ^ (1 / ((j.val : ℝ) + 1)) := by
          refine lt_of_le_of_lt hev ?_
          rw [ENNReal.ofReal_rpow_of_nonneg hε.le hpos.le]
          exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε _)).2 hYX
        exact (ENNReal.ofReal_lt_ofReal_iff hε).1 ((ENNReal.rpow_lt_rpow_iff hpos).1 hlt)
      · have heq : (fun X : Geometric n p T => incTAlg X.val a b w) = fun _ => 0 := by
          funext X; simp [incTAlg, hw0, hseg, hlen]
        rw [heq]; exact continuous_const
    · have heq : (fun X : Geometric n p T => incTAlg X.val a b w) = fun _ => 0 := by
        funext X; simp [incTAlg, hw0, hseg]
      rw [heq]; exact continuous_const

theorem geometric_chen (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {a u b : ℝ} (ha : 0 ≤ a) (hau : a ≤ u) (hub : u ≤ b) (hb : b ≤ T)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg X.val a b w = tMul (incTAlg X.val a u) (incTAlg X.val u b) w := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  let lhs : Geometric n p T → ℝ := fun Z => incTAlg Z.val a b w
  let rhs : Geometric n p T → ℝ := fun Z =>
    ∑ i ∈ Finset.range (w.length + 1), incTAlg Z.val a u (w.take i) * incTAlg Z.val u b (w.drop i)
  have hlhs : Continuous lhs := continuous_incTAlg hp hT a b w
  have hrhs : Continuous rhs :=
    continuous_finsetSum _ fun i _ =>
      (continuous_incTAlg hp hT a u (w.take i)).mul (continuous_incTAlg hp hT u b (w.drop i))
  have hd : DenseRange (smoothToGeometric (n := n) (T := T) hp) := by
    intro Z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := (geometric_approx hp Z.val).1 Z.property (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.2 hε)
    refine ⟨smoothToGeometric hp (⟨x, hx⟩ : SmoothPaths n), ⟨(⟨x, hx⟩ : SmoothPaths n), rfl⟩, ?_⟩
    rw [← (ENNReal.ofReal_lt_ofReal_iff hε), geometricMetric_ofReal_dist hp hT]
    exact hlt
  have hEq : lhs = rhs := by
    apply hd.equalizer hlhs hrhs
    funext (xs : SmoothPaths n)
    rcases xs with ⟨x, hx⟩
    change incTAlg (lift p T x) a b w =
      ∑ i ∈ Finset.range (w.length + 1), incTAlg (lift p T x) a u (w.take i) * incTAlg (lift p T x) u b (w.drop i)
    rw [incTAlg_lift ha (hau.trans hub) hb w hw, lcoord_chen hx a u w b]
    simp only [tMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htk : (w.take i).length ≤ ⌊p⌋₊ := by simp; omega
    have hdk : (w.drop i).length ≤ ⌊p⌋₊ := by simp; omega
    rw [incTAlg_lift ha hau (hub.trans hb) _ htk, incTAlg_lift (ha.trans hau) hub hb _ hdk]
  exact congr_fun hEq X

def TestOn (n : ℕ) (p T u v : ℝ) :=
  {a : Test n p T // ∀ i : Fin a.2.2.1, u ≤ (a.2.2.2.val i).val.1 ∧ (a.2.2.2.val i).val.2 ≤ v}

def localEDist (u v : ℝ) (X Y : Increments n p T) : ℝ≥0∞ :=
  ⨆ a : TestOn n p T u v, testDist a.1 X Y

lemma localEDist_le_variationEDist (u v : ℝ) (X Y : Increments n p T) :
    localEDist u v X Y ≤ variationEDist X Y :=
  iSup_le fun a => le_iSup (fun b => testDist b X Y) a.1

lemma localEDist_zero_T (X Y : Increments n p T) :
    localEDist 0 T X Y = variationEDist X Y := by
  refine le_antisymm (localEDist_le_variationEDist 0 T X Y) (iSup_le fun a => ?_)
  let a' : TestOn n p T 0 T := ⟨a, fun i => ⟨(a.2.2.2.val i).property.1, (a.2.2.2.val i).property.2.2⟩⟩
  exact le_iSup (fun b : TestOn n p T 0 T => testDist b.1 X Y) a'

lemma localEDist_mono {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂)
    (X Y : Increments n p T) :
    localEDist u₁ v₁ X Y ≤ localEDist u₂ v₂ X Y :=
  iSup_le fun a =>
    let a' : TestOn n p T u₂ v₂ := ⟨a.1, fun i => ⟨hu.trans (a.2 i).1, (a.2 i).2.trans hv⟩⟩
    le_iSup (fun b : TestOn n p T u₂ v₂ => testDist b.1 X Y) a'

lemma localEDist_self (hp : 1 ≤ p) (u v : ℝ) (X : Increments n p T) :
    localEDist u v X X = 0 :=
  le_antisymm ((localEDist_le_variationEDist u v X X).trans_eq (variationEDist_self hp X)) bot_le

lemma localEDist_comm (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) :
    localEDist u v X Y = localEDist u v Y X := by
  apply iSup_congr; intro a
  simp only [testDist_formula hp]
  simp_rw [abs_sub_comm (X a.1.1 a.1.2.1 _) (Y a.1.1 a.1.2.1 _)]

lemma localEDist_triangle (hp : 1 ≤ p) (u v : ℝ) (X Y Z : Increments n p T) :
    localEDist u v X Z ≤ localEDist u v X Y + localEDist u v Y Z :=
  iSup_le fun a =>
    (testDist_triangle hp a.1 X Y Z).trans
      (add_le_add (le_iSup (fun b : TestOn n p T u v => testDist b.1 X Y) a)
        (le_iSup (fun b : TestOn n p T u v => testDist b.1 Y Z) a))

lemma localEDist_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {b : ℝ} (hb : 0 ≤ b) :
    localEDist u v X Y ≤ ENNReal.ofReal b ^ (1 / p) ↔
      ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
        |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ b := by
  have hp' : 0 < 1 / p := by positivity
  simp only [localEDist, iSup_le_iff, testDist_formula hp, ENNReal.rpow_le_rpow_iff hp',
    ENNReal.ofReal_le_ofReal_iff hb]

lemma localEDist_eval_le (hp : 1 ≤ p) {u v : ℝ} (X Y : Increments n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) (I : Segment T)
    (hu : u ≤ I.val.1) (hv : I.val.2 ≤ v) :
    ENNReal.ofReal |X j w I - Y j w I| ^ (1 / ((j.val : ℝ) + 1)) ≤ localEDist u v X Y := by
  let a : TestOn n p T u v :=
    ⟨⟨j, w, 1, ⟨fun _ => I, fun b c h => (not_lt_of_ge (Subsingleton.elim b c).ge h).elim⟩⟩,
      fun _ => ⟨hu, hv⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup (fun b : TestOn n p T u v => testDist b.1 X Y) a)
  rw [testDist_formula hp]
  simp only [a, Fin.sum_univ_one]
  rw [← ENNReal.ofReal_rpow_of_nonneg (p := exponent j) (abs_nonneg _)
    (zero_le_one.trans (exponent_one_le hp j)), ← ENNReal.rpow_mul]
  congr 1
  unfold exponent
  have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
  have hn : p ≠ 0 := by linarith
  field_simp

def locDist (u v : ℝ) (X Y : Increments n p T) : ℝ :=
  (localEDist u v X Y).toReal

lemma locDist_nonneg (u v : ℝ) (X Y : Increments n p T) : 0 ≤ locDist u v X Y :=
  ENNReal.toReal_nonneg

lemma localEDist_ne_top_of_var {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (hp : 1 ≤ p) (u v : ℝ) :
    localEDist u v X Y ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (localEDist_le_variationEDist u v X Y)
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hX, ?_⟩) (variationEDist_triangle hp X 0 Y)
  rw [variationEDist_comm hp]; exact hY

lemma ofReal_locDist (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (u v : ℝ) :
    ENNReal.ofReal (locDist u v X Y) = localEDist u v X Y :=
  ENNReal.ofReal_toReal (localEDist_ne_top_of_var hX hY hp u v)

lemma locDist_zero_T_geometric (hp : 1 ≤ p) (hT : 0 < T) (X Y : Geometric n p T) :
    locDist 0 T X.val Y.val =
      @dist (Geometric n p T) (geometricMetric n p T hp hT).toDist X Y := by
  simp [locDist, localEDist_zero_T, geometricMetric_dist]

lemma locDist_self (hp : 1 ≤ p) (u v : ℝ) (X : Increments n p T) :
    locDist u v X X = 0 := by
  simp [locDist, localEDist_self hp]

lemma locDist_comm (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) :
    locDist u v X Y = locDist u v Y X := by
  simp [locDist, localEDist_comm hp]

lemma locDist_mono (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u₁ v₁ u₂ v₂ : ℝ} (hu : u₂ ≤ u₁) (hv : v₁ ≤ v₂) :
    locDist u₁ v₁ X Y ≤ locDist u₂ v₂ X Y :=
  ENNReal.toReal_mono (localEDist_ne_top_of_var hX hY hp u₂ v₂) (localEDist_mono hu hv X Y)

lemma locDist_triangle (hp : 1 ≤ p) {X Y Z : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤) (hZ : variationEDist Z 0 ≠ ⊤)
    (u v : ℝ) :
    locDist u v X Z ≤ locDist u v X Y + locDist u v Y Z := by
  have h1 := localEDist_ne_top_of_var hX hY hp u v
  have h2 := localEDist_ne_top_of_var hY hZ hp u v
  calc locDist u v X Z
      ≤ (localEDist u v X Y + localEDist u v Y Z).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (localEDist_triangle hp u v X Y Z)
    _ = locDist u v X Y + locDist u v Y Z := ENNReal.toReal_add h1 h2

lemma localEDist_le_of_sum_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ R ^ p) :
    localEDist u v X Y ≤ ENNReal.ofReal R := by
  have hle : localEDist u v X Y ≤ ENNReal.ofReal (R ^ p) ^ (1 / p) :=
    (localEDist_le hp u v X Y (Real.rpow_nonneg hR p)).2 h
  have hEq : ENNReal.ofReal (R ^ p) ^ (1 / p) = ENNReal.ofReal R := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR p) (by positivity),
      ← Real.rpow_mul hR, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one]
  exact hle.trans_eq hEq

lemma locDist_le_of_sum_le (hp : 1 ≤ p) (u v : ℝ) (X Y : Increments n p T) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a : TestOn n p T u v, (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤ R ^ p) :
    locDist u v X Y ≤ R :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (localEDist_le_of_sum_le hp u v X Y hR h)).trans_eq
    (ENNReal.toReal_ofReal hR)

lemma sum_le_locDist_rpow (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    (u v : ℝ) (a : TestOn n p T u v) :
    (∑ i : Fin a.1.2.2.1,
      |X a.1.1 a.1.2.1 (a.1.2.2.2.val i) - Y a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1) ≤
      (locDist u v X Y) ^ p := by
  have hle : localEDist u v X Y ≤ ENNReal.ofReal ((locDist u v X Y) ^ p) ^ (1 / p) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (locDist_nonneg u v X Y) p) (by positivity),
      ← Real.rpow_mul (locDist_nonneg u v X Y), mul_one_div_cancel (by linarith : p ≠ 0),
      Real.rpow_one, ofReal_locDist hp hX hY]
  exact (localEDist_le hp u v X Y (Real.rpow_nonneg (locDist_nonneg u v X Y) p)).1 hle a

lemma incTAlg_sub_le_locDist (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u a b v : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv : v ≤ T)
    (w : List (Fin n)) (hw1 : 1 ≤ w.length) (hw2 : w.length ≤ ⌊p⌋₊) :
    |incTAlg X a b w - incTAlg Y a b w| ≤ (locDist u v X Y) ^ w.length := by
  have hw0 : w ≠ [] := by intro h; subst h; simp at hw1
  rcases hab.eq_or_lt with rfl | hlt
  · simp [incTAlg_self]
    exact pow_nonneg (locDist_nonneg u v X Y) _
  · have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := ⟨hu.trans hua, hlt, hbv.trans hv⟩
    have hlen : w.length - 1 < ⌊p⌋₊ := by omega
    have hk : w.length = (w.length - 1) + 1 := by omega
    simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen]
    let j : Fin ⌊p⌋₊ := ⟨w.length - 1, hlen⟩
    have hev := localEDist_eval_le hp X Y j (listToFin w hk) ⟨(a, b), hseg⟩ hua hbv
    rw [← ofReal_locDist hp hX hY u v] at hev
    have hpos : 0 < ((j.val : ℝ) + 1) := by positivity
    have hev' := ENNReal.rpow_le_rpow hev hpos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (locDist_nonneg u v X Y) hpos.le,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (locDist_nonneg u v X Y) _)] at hev'
    have hkeq : (j.val : ℝ) + 1 = (w.length : ℝ) := by
      simp [j]; exact_mod_cast hk.symm
    rw [hkeq, Real.rpow_natCast] at hev'
    exact hev'

lemma variationEDist_zero_self (hp : 1 ≤ p) :
    variationEDist (0 : Increments n p T) 0 ≠ ⊤ := by
  rw [variationEDist_self hp]; exact ENNReal.zero_ne_top

lemma incTAlg_abs_le_of_bound (hp : 1 ≤ p) {X : Increments n p T} (hX : variationEDist X 0 ≠ ⊤)
    {u a b v M : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v) (hv : v ≤ T)
    (_hM1 : 1 ≤ M) (hXM : locDist u v X 0 ≤ M)
    (w : List (Fin n)) (hw2 : w.length ≤ ⌊p⌋₊) :
    |incTAlg X a b w| ≤ M ^ w.length := by
  by_cases hw0 : w = []
  · subst hw0; simp [incTAlg_nil]
  · have hw1 : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
    have h0 : incTAlg (0 : Increments n p T) a b w = 0 := by
      simp only [incTAlg, dif_neg hw0]
      split_ifs <;> rfl
    have hsub := incTAlg_sub_le_locDist hp hX (variationEDist_zero_self hp) hu hua hab hbv hv w hw1 hw2
    rw [h0, sub_zero] at hsub
    exact hsub.trans (pow_le_pow_left₀ (locDist_nonneg u v X 0) hXM _)

lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  set S := ∑ i ∈ s, f i
  have hS : 0 ≤ S := Finset.sum_nonneg hf
  rcases hS.eq_or_lt with hS0 | hSpos
  · have hall : ∀ i ∈ s, f i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    rw [← hS0, Real.zero_rpow (by linarith)]
    refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
    rw [hall i hi, Real.zero_rpow (by linarith)]
  · calc ∑ i ∈ s, (f i) ^ q
        = ∑ i ∈ s, S ^ q * (f i / S) ^ q := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [← Real.mul_rpow hS (div_nonneg (hf i hi) hS), mul_div_cancel₀ _ hSpos.ne']
      _ ≤ ∑ i ∈ s, S ^ q * (f i / S) := by
          refine Finset.sum_le_sum fun i hi => ?_
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hS q)
          rcases (hf i hi).eq_or_lt with h0 | hpos
          · rw [← h0, zero_div, Real.zero_rpow (by linarith)]
          · have hle1 : f i / S ≤ 1 := (div_le_one hSpos).mpr
              (Finset.single_le_sum hf hi)
            simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hSpos) hle1 hq
      _ = S ^ q := by
          rw [← Finset.mul_sum, ← Finset.sum_div, div_self hSpos.ne', mul_one]

lemma sum_pathVar1_disjoint {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v : ℝ} (m : ℕ) (I : Fin m → Segment T)
    (hdisj : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1)
    (hu : ∀ i, u ≤ (I i).val.1) (hv : ∀ i, (I i).val.2 ≤ v) (huv : u ≤ v) :
    ∑ i : Fin m, pathVar1 x (I i).val.1 (I i).val.2 ≤ pathVar1 x u v := by
  have hc : Continuous (fun r => ∑ j : Fin n, |deriv (x j) r|) :=
    continuous_finsetSum _ fun j _ => ((hx j).continuous_deriv (by simp)).abs
  have hnn : ∀ a b : ℝ, a ≤ b → 0 ≤ pathVar1 x a b := fun a b h => pathVar1_nonneg hx h
  have hadd : ∀ a b c : ℝ, a ≤ b → b ≤ c → pathVar1 x a b + pathVar1 x b c = pathVar1 x a c := by
    intro a b c hab hbc
    unfold pathVar1
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)
  induction m generalizing u with
  | zero => simp [hnn u v huv]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h01 : u ≤ (I 0).val.1 := hu 0
    have h12 : (I 0).val.1 ≤ (I 0).val.2 := (I 0).property.2.1.le
    have h2v : (I 0).val.2 ≤ v := hv 0
    have htail := ih (u := (I 0).val.2) (fun i => I i.succ)
      (fun a b h => hdisj _ _ (Fin.succ_lt_succ_iff.2 h))
      (fun i => hdisj 0 i.succ (Fin.succ_pos i))
      (fun i => hv i.succ) h2v
    have hsplit1 := hadd u (I 0).val.1 (I 0).val.2 h01 h12
    have hsplit2 := hadd u (I 0).val.2 v (h01.trans h12) h2v
    have hpos0 := hnn u (I 0).val.1 h01
    linarith

lemma locDist_lift_le_pathVar1 (hp : 1 ≤ p) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v : ℝ} (huv : u ≤ v) :
    locDist u v (lift p T x) 0 ≤ pathVar1 x u v := by
  refine locDist_le_of_sum_le hp u v (lift p T x) 0 (pathVar1_nonneg hx huv) fun a => ?_
  let j := a.1.1
  let w := a.1.2.1
  let m := a.1.2.2.1
  let I := a.1.2.2.2.val
  calc ∑ i : Fin m, |lift p T x j w (I i) - (0 : Increments n p T) j w (I i)| ^ exponent j
      ≤ ∑ i : Fin m, (pathVar1 x (I i).val.1 (I i).val.2) ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.zero_apply, sub_zero, lift]
        rw [coord_eq_lcoord]
        have hlen := (I i).property.2.1.le
        have habs := lcoord_abs_le_pathVar1 hx hlen (List.ofFn w) (I i).val.2 hlen le_rfl
        simp only [List.length_ofFn] at habs
        have hq0 : 0 ≤ exponent j := zero_le_one.trans (exponent_one_le hp j)
        calc |lcoord x (I i).val.1 (List.ofFn w) (I i).val.2| ^ exponent j
            ≤ ((pathVar1 x (I i).val.1 (I i).val.2) ^ (j.val + 1)) ^ exponent j :=
              Real.rpow_le_rpow (abs_nonneg _) habs hq0
          _ = (pathVar1 x (I i).val.1 (I i).val.2) ^ p := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (pathVar1_nonneg hx hlen)]
              congr 1
              unfold exponent
              have hk : (j.val : ℝ) + 1 ≠ 0 := by positivity
              push_cast; field_simp
    _ ≤ (∑ i : Fin m, pathVar1 x (I i).val.1 (I i).val.2) ^ p :=
        sum_rpow_le_rpow_sum Finset.univ _ hp fun i _ => pathVar1_nonneg hx (I i).property.2.1.le
    _ ≤ (pathVar1 x u v) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => pathVar1_nonneg hx (I i).property.2.1.le)
          (sum_pathVar1_disjoint hx m I a.1.2.2.2.property (fun i => (a.2 i).1) (fun i => (a.2 i).2) huv)
          (by linarith)

lemma pathVar1_le_bound {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i))
    {u v C : ℝ} (huv : u ≤ v) (_hC : 0 ≤ C)
    (hder : ∀ i t, t ∈ Set.Icc u v → |deriv (x i) t| ≤ C) :
    pathVar1 x u v ≤ (n : ℝ) * C * (v - u) := by
  unfold pathVar1
  have hc : Continuous (fun r => ∑ i : Fin n, |deriv (x i) r|) :=
    continuous_finsetSum _ fun i _ => ((hx i).continuous_deriv (by simp)).abs
  have h1 : ∫ r in u..v, ∑ i : Fin n, |deriv (x i) r| ≤ ∫ _ in u..v, (n : ℝ) * C := by
    refine intervalIntegral.integral_mono_on huv (hc.intervalIntegrable u v) intervalIntegrable_const
      fun r hr => ?_
    calc ∑ i : Fin n, |deriv (x i) r|
        ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => hder i r hr
      _ = (n : ℝ) * C := by simp
  calc ∫ r in u..v, ∑ i : Fin n, |deriv (x i) r|
      ≤ ∫ _ in u..v, (n : ℝ) * C := h1
    _ = (n : ℝ) * C * (v - u) := by simp; ring

lemma geometric_local_small (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ T → v - u < η →
      locDist u v X.val 0 < ε := by
  obtain ⟨_, ⟨x, hx, rfl⟩, happrox⟩ := (geometric_approx hp X.val).1 X.property
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (by linarith))
  have hcont : Continuous (fun t : ℝ => fun i : Fin n => deriv (x i) t) :=
    continuous_pi fun i => (hx i).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  let C' : ℝ := max 1 ((n : ℝ) * max 0 C)
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(ε / 2) / C', div_pos (by linarith) hC', fun u v hu huv hv hlen => ?_⟩
  have hX0 := geometric_finite hp hT X
  have hL0 := smooth_finite hp hT (lift p T x) ⟨x, hx, rfl⟩
  have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
  calc locDist u v X.val 0
      ≤ locDist u v X.val (lift p T x) + locDist u v (lift p T x) 0 :=
        locDist_triangle hp hX0 hL0 hZ0 u v
    _ < ε / 2 + ε / 2 := by
        apply add_lt_add_of_lt_of_le
        · have hle := (localEDist_le_variationEDist u v X.val (lift p T x)).trans_lt happrox
          exact (ENNReal.toReal_lt_toReal (localEDist_ne_top_of_var hX0 hL0 hp u v) ENNReal.ofReal_ne_top).2 hle
            |>.trans_le (le_of_eq (ENNReal.toReal_ofReal (by linarith)))
        · refine (locDist_lift_le_pathVar1 hp hx huv).trans ?_
          have hder : ∀ i t, t ∈ Set.Icc u v → |deriv (x i) t| ≤ max 0 C := by
            intro i t ht
            refine le_max_of_le_right ?_
            simpa [Real.norm_eq_abs] using
              (norm_le_pi_norm (fun j => deriv (x j) t) i).trans (hC t ⟨hu.trans ht.1, ht.2.trans hv⟩)
          calc pathVar1 x u v
              ≤ (n : ℝ) * max 0 C * (v - u) := pathVar1_le_bound hx huv (le_max_left 0 C) hder
            _ ≤ C' * (v - u) := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 huv)
            _ ≤ C' * ((ε / 2) / C') := mul_le_mul_of_nonneg_left hlen.le hC'.le
            _ = ε / 2 := mul_div_cancel₀ _ hC'.ne'
    _ = ε := by ring

end ChenAndLocal

section CutSpliceAndPulses

variable {n : ℕ} {p T : ℝ}

def cutSpliceInc (X Y : Increments n p T) (c : ℝ) : Increments n p T :=
  fun j w I =>
    if I.val.2 ≤ c then Y j w I
    else if c ≤ I.val.1 then X j w I
    else tMul (incTAlg Y I.val.1 c) (incTAlg X c I.val.2) (List.ofFn w)

lemma cutSpliceInc_zero (X Y : Increments n p T) : cutSpliceInc X Y 0 = X := by
  funext j w I
  have h1 : ¬ (I.val.2 ≤ 0) := not_le.mpr (lt_of_le_of_lt I.property.1 I.property.2.1)
  simp [cutSpliceInc, h1, I.property.1]

lemma cutSpliceInc_T (X Y : Increments n p T) : cutSpliceInc X Y T = Y := by
  funext j w I
  simp [cutSpliceInc, I.property.2.2]

lemma cutSpliceInc_self (hp : 1 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {c : ℝ} (_hc0 : 0 ≤ c) (_hcT : c ≤ T) :
    cutSpliceInc X.val X.val c = X.val := by
  funext j w I
  unfold cutSpliceInc
  split_ifs with h1 h2
  · rfl
  · rfl
  · push Not at h1 h2
    have hlen : (List.ofFn w).length ≤ ⌊p⌋₊ := by simp [Nat.succ_le_of_lt j.isLt]
    rw [← geometric_chen hp hT X I.property.1 h2.le h1.le I.property.2.2 (List.ofFn w) hlen,
      incTAlg_ofFn]

lemma sum_subpartition_le (hp : 1 ≤ p) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    {u v : ℝ} (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    {m : ℕ} (I : Fin m → Segment T)
    (hdisj : ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1)
    (S : Finset (Fin m))
    (hS : ∀ r ∈ S, u ≤ (I r).val.1 ∧ (I r).val.2 ≤ v) :
    ∑ r ∈ S, |X j w (I r) - Y j w (I r)| ^ exponent j ≤ (locDist u v X Y) ^ p := by
  let e := S.orderEmbOfFin rfl
  let a : TestOn n p T u v :=
    ⟨⟨j, w, S.card, ⟨fun s => I (e s), fun s₁ s₂ h => hdisj _ _ (e.strictMono h)⟩⟩,
      fun s => hS (e s) (S.orderEmbOfFin_mem rfl s)⟩
  have hbound := sum_le_locDist_rpow hp hX hY u v a
  have hsum_eq : ∑ r ∈ S, |X j w (I r) - Y j w (I r)| ^ exponent j =
      ∑ s : Fin S.card, |X j w (I (e s)) - Y j w (I (e s))| ^ exponent j := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
    have hx_eq : e ((S.orderIsoOfFin rfl).symm x) = x.1 :=
      congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply x)
    change |X j w (I x.1) - Y j w (I x.1)| ^ exponent j =
      |X j w (I (e ((S.orderIsoOfFin rfl).symm x))) - Y j w (I (e ((S.orderIsoOfFin rfl).symm x)))| ^ exponent j
    rw [hx_eq]
  rw [hsum_eq]
  exact hbound

theorem cutSplice_localEDist_le (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let dY := locDist u₀ c Y₁ Y₂
    let dX := locDist c v₀ X₁ X₂
    let δ := dX + dY
    let M := 1 + locDist c v₀ X₁ 0 + locDist 0 T X₂ 0 + locDist u₀ c Y₁ 0 + locDist 0 T Y₂ 0
    localEDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      ENNReal.ofReal ((3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * (δ / (M + δ)) ^ (1 / (⌊p⌋₊ : ℝ))) := by
  have hp : 1 ≤ p := by linarith
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  intro dY dX δ M
  have hdY : 0 ≤ dY := locDist_nonneg u₀ c Y₁ Y₂
  have hdX : 0 ≤ dX := locDist_nonneg c v₀ X₁ X₂
  have hδ : 0 ≤ δ := add_nonneg hdX hdY
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [locDist_nonneg c v₀ X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg u₀ c Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hMδ_pos : 0 < M + δ := by linarith
  set u := δ / (M + δ)
  have hu_nn : 0 ≤ u := div_nonneg hδ hMδ_pos.le
  have hu_le1 : u ≤ 1 := (div_le_one hMδ_pos).mpr (by linarith)
  set R := (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ))
  have hR_nn : 0 ≤ R := mul_nonneg hMδ_pos.le (Real.rpow_nonneg hu_nn _)
  set K := 3 * ((⌊p⌋₊ : ℝ) + 1)
  have hN1_r : (1 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊p⌋₊ by omega)
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hδ_le_R : δ ≤ R := by
    rcases hδ.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hR_nn
    · have hu_pos : 0 < u := div_pos hpos hMδ_pos
      have hexp : 1 / (⌊p⌋₊ : ℝ) ≤ 1 := div_le_one_of_le₀ hN1_r hNpos.le
      calc δ = (M + δ) * u ^ (1 : ℝ) := by rw [Real.rpow_one]; dsimp [u]; field_simp
        _ ≤ (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp) hMδ_pos.le
  refine localEDist_le_of_sum_le hp u₀ v₀ _ _ (by positivity) fun a => ?_
  let j := a.1.1
  let w := a.1.2.1
  let m := a.1.2.2.1
  let I := a.1.2.2.2.val
  let q := exponent j
  have hq1 : 1 ≤ q := exponent_one_le hp j
  have hq_le_p : q ≤ p := by
    dsimp [q, exponent]
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    exact div_le_self (by linarith) (by linarith)
  let SL : Finset (Fin m) := Finset.univ.filter (fun r => (I r).val.2 ≤ c)
  let SR : Finset (Fin m) := Finset.univ.filter (fun r => c ≤ (I r).val.1)
  let SM : Finset (Fin m) := Finset.univ.filter (fun r => (I r).val.1 < c ∧ c < (I r).val.2)
  let f : Fin m → ℝ := fun r =>
    |cutSpliceInc X₁ Y₁ c j w (I r) - cutSpliceInc X₂ Y₂ c j w (I r)| ^ q
  have hf_nn : ∀ r, 0 ≤ f r := fun r => Real.rpow_nonneg (abs_nonneg _) _
  have hsplit_sum : ∑ r : Fin m, f r ≤ ∑ r ∈ SL, f r + ∑ r ∈ SR, f r + ∑ r ∈ SM, f r := by
    have hunion : ∀ (s₁ s₂ : Finset (Fin m)), ∑ r ∈ s₁ ∪ s₂, f r ≤ ∑ r ∈ s₁, f r + ∑ r ∈ s₂, f r := by
      intro s₁ s₂
      rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := s₁) (s₂ := s₂))]
      have hsub : (s₁ ∪ s₂) \ s₁ ⊆ s₂ := fun x hx => by
        simp only [Finset.mem_sdiff, Finset.mem_union] at hx
        exact hx.1.resolve_left hx.2
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hf_nn r)]
    have hcov : Finset.univ ⊆ SL ∪ SR ∪ SM := by
      intro r _
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SL, SR, SM]
      by_cases h1 : (I r).val.2 ≤ c
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : c ≤ (I r).val.1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨not_le.mp h2, not_le.mp h1⟩
    calc ∑ r ∈ Finset.univ, f r
        ≤ ∑ r ∈ SL ∪ SR ∪ SM, f r := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun r _ _ => hf_nn r)
      _ ≤ ∑ r ∈ SL ∪ SR, f r + ∑ r ∈ SM, f r := hunion _ _
      _ ≤ ∑ r ∈ SL, f r + ∑ r ∈ SR, f r + ∑ r ∈ SM, f r :=
          add_le_add (hunion _ _) le_rfl
  have hSL : ∑ r ∈ SL, f r ≤ R ^ p := by
    have heq : ∑ r ∈ SL, f r = ∑ r ∈ SL, |Y₁ j w (I r) - Y₂ j w (I r)| ^ q := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : (I r).val.2 ≤ c := (Finset.mem_filter.mp hr).2
      simp [f, cutSpliceInc, hrc, q]
    rw [heq]
    refine (sum_subpartition_le hp hY₁ hY₂ j w I a.1.2.2.2.property SL
      (fun r hr => ⟨(a.2 r).1, (Finset.mem_filter.mp hr).2⟩)).trans ?_
    exact Real.rpow_le_rpow hdY ((le_add_of_nonneg_left hdX).trans hδ_le_R) (by linarith)
  have hSR : ∑ r ∈ SR, f r ≤ R ^ p := by
    have heq : ∑ r ∈ SR, f r = ∑ r ∈ SR, |X₁ j w (I r) - X₂ j w (I r)| ^ q := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrc : c ≤ (I r).val.1 := (Finset.mem_filter.mp hr).2
      have hn1 : ¬ ((I r).val.2 ≤ c) := not_le.mpr (lt_of_le_of_lt hrc (I r).property.2.1)
      simp [f, cutSpliceInc, hn1, hrc, q]
    rw [heq]
    refine (sum_subpartition_le hp hX₁ hX₂ j w I a.1.2.2.2.property SR
      (fun r hr => ⟨(Finset.mem_filter.mp hr).2, (a.2 r).2⟩)).trans ?_
    exact Real.rpow_le_rpow hdX ((le_add_of_nonneg_right hdY).trans hδ_le_R) (by linarith)
  have hSM_card : SM.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂).2
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · linarith [a.1.2.2.2.property r₁ r₂ hlt]
    · rfl
    · linarith [a.1.2.2.2.property r₂ r₁ hgt]
  have hSM_term : ∀ r ∈ SM, f r ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
    intro r hr
    have hrc := (Finset.mem_filter.mp hr).2
    have hn1 : ¬ ((I r).val.2 ≤ c) := not_le.mpr hrc.2
    have hn2 : ¬ (c ≤ (I r).val.1) := not_le.mpr hrc.1
    let wl := List.ofFn w
    let k := j.val + 1
    have hwl : wl.length = k := List.length_ofFn
    have hk_le_N : k ≤ ⌊p⌋₊ := j.isLt
    have hZ0 := variationEDist_zero_self (n := n) (T := T) hp
    have hX1M : locDist c v₀ X₁ 0 ≤ M := by dsimp [M]; linarith [locDist_nonneg 0 T X₂ 0, locDist_nonneg u₀ c Y₁ 0, locDist_nonneg 0 T Y₂ 0]
    have hY2M : locDist 0 T Y₂ 0 ≤ M := by dsimp [M]; linarith [locDist_nonneg c v₀ X₁ 0, locDist_nonneg 0 T X₂ 0, locDist_nonneg u₀ c Y₁ 0]
    have hterm_diff : |cutSpliceInc X₁ Y₁ c j w (I r) - cutSpliceInc X₂ Y₂ c j w (I r)| ≤
        (2 * ((⌊p⌋₊ : ℝ) + 1)) * (δ * (M + δ) ^ (k - 1)) := by
      simp only [cutSpliceInc, if_neg hn1, if_neg hn2, tMul]
      have hrewrite :
          (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₁ (I r).val.1 c (wl.take i) * incTAlg X₁ c (I r).val.2 (wl.drop i)) -
          (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₂ (I r).val.1 c (wl.take i) * incTAlg X₂ c (I r).val.2 (wl.drop i)) =
          ∑ i ∈ Finset.range (k + 1),
            ((incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) * incTAlg X₁ c (I r).val.2 (wl.drop i) +
             incTAlg Y₂ (I r).val.1 c (wl.take i) * (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))) := by
        rw [hwl, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      change |(∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₁ (I r).val.1 c (wl.take i) * incTAlg X₁ c (I r).val.2 (wl.drop i)) -
              (∑ i ∈ Finset.range (wl.length + 1), incTAlg Y₂ (I r).val.1 c (wl.take i) * incTAlg X₂ c (I r).val.2 (wl.drop i))| ≤ _
      rw [hrewrite]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range (k + 1),
            |(incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) * incTAlg X₁ c (I r).val.2 (wl.drop i) +
             incTAlg Y₂ (I r).val.1 c (wl.take i) * (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))|
          ≤ ∑ _ ∈ Finset.range (k + 1), 2 * (δ * (M + δ) ^ (k - 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have htk_len : (wl.take i).length = i := by simp [hwl, hi_le]
            have hdk_len : (wl.drop i).length = k - i := by simp [hwl]
            have hp1 : |(incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)) *
                incTAlg X₁ c (I r).val.2 (wl.drop i)| ≤ δ * (M + δ) ^ (k - 1) := by
              rw [abs_mul]
              by_cases hi0 : i = 0
              · subst hi0; simp [incTAlg_nil]; positivity
              · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
                have hY_sub := incTAlg_sub_le_locDist hp hY₁ hY₂ hu₀ (a.2 r).1 hrc.1.le le_rfl (hcv.trans hv₀)
                  (wl.take i) (by omega) (by omega)
                have hX_bd := incTAlg_abs_le_of_bound hp hX₁ (hu₀.trans huc) le_rfl
                  hrc.2.le (a.2 r).2 hv₀ hM1 hX1M (wl.drop i) (by omega)
                rw [htk_len] at hY_sub
                rw [hdk_len] at hX_bd
                calc |incTAlg Y₁ (I r).val.1 c (wl.take i) - incTAlg Y₂ (I r).val.1 c (wl.take i)| *
                      |incTAlg X₁ c (I r).val.2 (wl.drop i)|
                    ≤ dY ^ i * M ^ (k - i) :=
                      mul_le_mul hY_sub hX_bd (abs_nonneg _) (pow_nonneg hdY _)
                  _ ≤ δ ^ i * (M + δ) ^ (k - i) :=
                      mul_le_mul (pow_le_pow_left₀ hdY (le_add_of_nonneg_left hdX) _)
                        (pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hδ) _)
                        (pow_nonneg (by linarith) _) (pow_nonneg hδ _)
                  _ = δ * (δ ^ (i - 1) * (M + δ) ^ (k - i)) := by
                      have hpow : δ ^ i = δ * δ ^ (i - 1) := by
                        cases i with | zero => omega | succ i' => simp [pow_succ']
                      rw [hpow, mul_assoc]
                  _ ≤ δ * ((M + δ) ^ (i - 1) * (M + δ) ^ (k - i)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (le_add_of_nonneg_left (by linarith)) _)
                          (pow_nonneg hMδ_pos.le _)) hδ
                  _ = δ * (M + δ) ^ (k - 1) := by
                      rw [← pow_add]; congr 2; omega
            have hp2' : |incTAlg Y₂ (I r).val.1 c (wl.take i) *
                (incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i))| ≤
                δ * (M + δ) ^ (k - 1) := by
              rw [abs_mul]
              by_cases hik : i = k
              · have hdnil : wl.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
                rw [hdnil]; simp [incTAlg_nil]; positivity
              · have hdk1 : 1 ≤ k - i := by omega
                have hY_bd := incTAlg_abs_le_of_bound hp hY₂ (le_refl (0 : ℝ)) (I r).property.1
                  hrc.1.le (hcv.trans hv₀) le_rfl hM1 hY2M (wl.take i) (by omega)
                have hX_sub := incTAlg_sub_le_locDist hp hX₁ hX₂ (hu₀.trans huc) le_rfl hrc.2.le (a.2 r).2 hv₀
                  (wl.drop i) (by omega) (by omega)
                rw [htk_len] at hY_bd
                rw [hdk_len] at hX_sub
                calc |incTAlg Y₂ (I r).val.1 c (wl.take i)| *
                      |incTAlg X₁ c (I r).val.2 (wl.drop i) - incTAlg X₂ c (I r).val.2 (wl.drop i)|
                    ≤ M ^ i * dX ^ (k - i) :=
                      mul_le_mul hY_bd hX_sub (abs_nonneg _) (pow_nonneg (by linarith) _)
                  _ ≤ (M + δ) ^ i * δ ^ (k - i) :=
                      mul_le_mul (pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hδ) _)
                        (pow_le_pow_left₀ hdX (le_add_of_nonneg_right hdY) _)
                        (pow_nonneg hdX _) (pow_nonneg hMδ_pos.le _)
                  _ = δ * ((M + δ) ^ i * δ ^ (k - i - 1)) := by
                      have hpow : δ ^ (k - i) = δ * δ ^ (k - i - 1) := by
                        rcases Nat.exists_eq_succ_of_ne_zero (show k - i ≠ 0 by omega) with ⟨l, hl⟩
                        rw [hl]; simp [pow_succ']
                      rw [hpow]; ring
                  _ ≤ δ * ((M + δ) ^ i * (M + δ) ^ (k - i - 1)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ (le_add_of_nonneg_left (by linarith)) _)
                          (pow_nonneg hMδ_pos.le _)) hδ
                  _ = δ * (M + δ) ^ (k - 1) := by
                      rw [← pow_add]; congr 2; omega
            exact (abs_add_le _ _).trans (by linarith)
        _ = ((k : ℝ) + 1) * (2 * (δ * (M + δ) ^ (k - 1))) := by simp
        _ ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) * (δ * (M + δ) ^ (k - 1)) := by
            have hkN : (k : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hk_le_N
            have hfac_nn : 0 ≤ δ * (M + δ) ^ (k - 1) := mul_nonneg hδ (pow_nonneg hMδ_pos.le _)
            nlinarith
    have hRk : δ * (M + δ) ^ (k - 1) ≤ R ^ k := by
      rcases hδ.eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]; exact pow_nonneg hR_nn k
      · have hu_pos : 0 < u := div_pos hpos hMδ_pos
        have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
        have hexp : (k : ℝ) / (⌊p⌋₊ : ℝ) ≤ 1 :=
          (div_le_one hNpos).mpr (by exact_mod_cast hk_le_N)
        calc δ * (M + δ) ^ (k - 1)
            = (M + δ) ^ k * u ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              have hpow : (M + δ) ^ k = (M + δ) * (M + δ) ^ (k - 1) := by
                simp [k, pow_succ']
              rw [hpow]; dsimp [u]; field_simp
          _ ≤ (M + δ) ^ k * u ^ ((k : ℝ) / (⌊p⌋₊ : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le1 hexp)
                (pow_nonneg hMδ_pos.le k)
          _ = R ^ k := by
              dsimp [R]
              rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu_nn]
              congr 2; ring
    have hC1 : 1 ≤ 2 * ((⌊p⌋₊ : ℝ) + 1) := by linarith [hN1_r]
    calc f r
        ≤ ((2 * ((⌊p⌋₊ : ℝ) + 1)) * R ^ k) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _)
            (hterm_diff.trans (mul_le_mul_of_nonneg_left hRk (by positivity))) (by linarith)
      _ = (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ q * (R ^ k) ^ q :=
          Real.mul_rpow (by positivity) (pow_nonneg hR_nn k)
      _ ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
          apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC1 hq_le_p) _
            (Real.rpow_nonneg (pow_nonneg hR_nn k) _) (Real.rpow_nonneg (by positivity) _)
          rw [← Real.rpow_natCast R, ← Real.rpow_mul hR_nn]
          have hkq : (k : ℝ) * q = p := by
            dsimp [k, q, exponent]
            have hk0 : (j.val : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp
          rw [hkq]
  have hSM : ∑ r ∈ SM, f r ≤ (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := by
    calc ∑ r ∈ SM, f r
        ≤ ∑ _ ∈ SM, (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p := Finset.sum_le_sum hSM_term
      _ = (SM.card : ℝ) * ((2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p) := by simp
      _ ≤ 1 * ((2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSM_card) (by positivity)
      _ = _ := one_mul _
  calc ∑ r : Fin m, f r
      ≤ R ^ p + R ^ p + (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p * R ^ p :=
        hsplit_sum.trans (add_le_add (add_le_add hSL hSR) hSM)
    _ = (2 + (2 * ((⌊p⌋₊ : ℝ) + 1)) ^ p) * R ^ p := by ring
    _ ≤ K ^ p * R ^ p := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hR_nn p)
        let A : ℝ := 2 * ((⌊p⌋₊ : ℝ) + 1)
        have hA6 : 6 ≤ A := by
          have : (2 : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hN2
          dsimp [A]; linarith
        have h32 : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ p := by
          calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
        have hAp : (36 : ℝ) ≤ A ^ p := by
          calc (36 : ℝ) = (6 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ A ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hA6 (by norm_num)
            _ ≤ A ^ p := Real.rpow_le_rpow_of_exponent_le (by linarith) hp2
        have hKA : K ^ p = (3 / 2 : ℝ) ^ p * A ^ p := by
          have hK_eq : K = (3 / 2 : ℝ) * A := by dsimp [K, A]; ring
          rw [hK_eq, Real.mul_rpow (by norm_num) (by linarith)]
        change 2 + A ^ p ≤ K ^ p
        rw [hKA]
        nlinarith
    _ = (K * R) ^ p := (Real.mul_rpow (by positivity) hR_nn).symm
    _ = (K * (M + δ) * u ^ (1 / (⌊p⌋₊ : ℝ))) ^ p := by dsimp [R]; rw [mul_assoc K (M + δ)]

lemma real_rpow_add_le {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (u + v) ^ q ≤ u ^ q + v ^ q := by
  have h := ENNReal.rpow_add_le_add_rpow (ENNReal.ofReal u) (ENNReal.ofReal v) hq0 hq1
  rw [← ENNReal.ofReal_add hu hv, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hu hv) hq0,
    ENNReal.ofReal_rpow_of_nonneg hu hq0, ENNReal.ofReal_rpow_of_nonneg hv hq0,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hu q) (Real.rpow_nonneg hv q)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Real.rpow_nonneg hu q) (Real.rpow_nonneg hv q))).1 h

lemma cutSplice_edist_simplified (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let δ := locDist c v₀ X₁ X₂ + locDist u₀ c Y₁ Y₂
    let M := 1 + locDist c v₀ X₁ 0 + locDist 0 T X₂ 0 + locDist u₀ c Y₁ 0 + locDist 0 T Y₂ 0
    localEDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      ENNReal.ofReal ((3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ))) := by
  intro δ M
  have hδ : 0 ≤ δ := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
  have hM1 : 1 ≤ M := by
    dsimp [M]; linarith [locDist_nonneg c v₀ X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg u₀ c Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hMδ1 : 1 ≤ M + δ := by linarith
  refine (cutSplice_localEDist_le hp2 hX₁ hX₂ hY₁ hY₂ hu₀ huc hcv hv₀).trans
    (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (div_nonneg hδ (by linarith)) (div_le_self hδ hMδ1) (by positivity)

lemma cutSplice_bound_simplified (hp2 : 2 ≤ p) {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX₁ : variationEDist X₁ 0 ≠ ⊤) (hX₂ : variationEDist X₂ 0 ≠ ⊤)
    (hY₁ : variationEDist Y₁ 0 ≠ ⊤) (hY₂ : variationEDist Y₂ 0 ≠ ⊤)
    {u₀ c v₀ : ℝ} (hu₀ : 0 ≤ u₀) (huc : u₀ ≤ c) (hcv : c ≤ v₀) (hv₀ : v₀ ≤ T) :
    let δ := locDist c v₀ X₁ X₂ + locDist u₀ c Y₁ Y₂
    let M := 1 + locDist c v₀ X₁ 0 + locDist 0 T X₂ 0 + locDist u₀ c Y₁ 0 + locDist 0 T Y₂ 0
    locDist u₀ v₀ (cutSpliceInc X₁ Y₁ c) (cutSpliceInc X₂ Y₂ c) ≤
      (3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by
  intro δ M
  have hδ : 0 ≤ δ := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
  have hM0 : 0 ≤ M := by
    dsimp [M]; linarith [locDist_nonneg c v₀ X₁ 0, locDist_nonneg 0 T X₂ 0,
      locDist_nonneg u₀ c Y₁ 0, locDist_nonneg 0 T Y₂ 0]
  have hB0 : 0 ≤ (3 * ((⌊p⌋₊ : ℝ) + 1)) * (M + δ) * δ ^ (1 / (⌊p⌋₊ : ℝ)) := by positivity
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (cutSplice_edist_simplified hp2 hX₁ hX₂ hY₁ hY₂ hu₀ huc hcv hv₀)).trans_eq
    (ENNReal.toReal_ofReal hB0)

end CutSpliceAndPulses

end
end AnalyticCore

namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section SmoothCutAndSplicing

variable {n : ℕ} {p T : ℝ}

lemma smoothTransition_smooth : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))

lemma localEDist_congr_on {u v : ℝ} {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → X₁ j w I = X₂ j w I)
    (hY : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → Y₁ j w I = Y₂ j w I) :
    localEDist u v X₁ Y₁ = localEDist u v X₂ Y₂ := by
  apply iSup_congr
  intro a
  have hp_eq : sample a.1 X₁ - sample a.1 Y₁ = sample a.1 X₂ - sample a.1 Y₂ := by
    ext i
    simp only [PiLp.sub_apply, sample]
    rw [hX _ _ _ (a.2 i).1 (a.2 i).2, hY _ _ _ (a.2 i).1 (a.2 i).2]
  simp only [testDist, hp_eq]

lemma locDist_congr_on {u v : ℝ} {X₁ X₂ Y₁ Y₂ : Increments n p T}
    (hX : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → X₁ j w I = X₂ j w I)
    (hY : ∀ j w (I : Segment T), u ≤ I.val.1 → I.val.2 ≤ v → Y₁ j w I = Y₂ j w I) :
    locDist u v X₁ Y₁ = locDist u v X₂ Y₂ := by
  simp [locDist, localEDist_congr_on hX hY]

end SmoothCutAndSplicing

end
end AnalyticCore

namespace AnalyticCore

open OMA.S_mo_337031_c2
open OMA.P_mo_337031_c2
open RoughAlg
open Set Filter Function Metric Topology
open scoped ENNReal Topology ContDiff BigOperators Classical

noncomputable section

section BuildStepBoundsAndContinuity

variable {n : ℕ}

lemma pathVar1_concatList : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, IsFlatPath x) →
    pathVar1 (concatList xs) 0 1 = (xs.map fun x => pathVar1 x 0 1).sum
  | [], _ => by simp [concatList, pathVar1_zero]
  | x :: xs, h => by
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, IsFlatPath y := fun y hy => h y (by simp [hy])
    simp only [concatList, List.map_cons, List.sum_cons]
    rw [pathVar1_concat hx (isFlatPath_concatList xs hxs), pathVar1_concatList xs hxs]

lemma pathVar1_signedGammaPath (w : List (Fin n)) (a : ℝ) :
    pathVar1 (signedGammaPath w a) 0 1 =
      |a| ^ ((w.length : ℝ)⁻¹) * pathVar1 (gammaPath w 1) 0 1 := by
  have hsmul : ∀ s : ℝ, gammaPath w s = fun i t => s * gammaPath w 1 i t := by
    intro s; funext i t; exact gammaPath_eq_smul w s i t
  unfold signedGammaPath
  split_ifs with ha
  · rw [abs_of_nonneg ha, hsmul, pathVar1_smul (isFlatPath_gammaPath w 1).smooth,
      abs_of_nonneg (Real.rpow_nonneg ha _)]
  · have hneg : 0 ≤ -a := by linarith
    have habs : |a| = -a := abs_of_neg (not_le.mp ha)
    rw [habs, pathVar1_rev (isFlatPath_gammaPath w _), hsmul,
      pathVar1_smul (isFlatPath_gammaPath w 1).smooth,
      abs_of_nonneg (Real.rpow_nonneg hneg _)]

lemma tPow_abs_le {u : TAlg n} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ z : List (Fin n), |u z| ≤ B ^ z.length) :
    ∀ (m : ℕ) (v : List (Fin n)),
      |tPow u m v| ≤ ((v.length : ℝ) + 1) ^ m * B ^ v.length
  | 0, v => by
    by_cases hv : v = []
    · subst hv; simp [tPow, tOne]
    · simp [tPow, tOne, hv]; positivity
  | m + 1, v => by
    simp only [tPow, tMul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (v.length + 1), |tPow u m (v.take i) * u (v.drop i)|
        ≤ ∑ _ ∈ Finset.range (v.length + 1), ((v.length : ℝ) + 1) ^ m * B ^ v.length := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul]
          have hi_le : i ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := tPow_abs_le hB hu m (v.take i)
          have h2 := hu (v.drop i)
          have htk_le : ((v.take i).length : ℝ) + 1 ≤ (v.length : ℝ) + 1 := by
            have : (v.take i).length ≤ v.length := by simp
            exact_mod_cast Nat.succ_le_succ this
          have hlen_sum : (v.take i).length + (v.drop i).length = v.length := by
            simp [hi_le]
          calc |tPow u m (v.take i)| * |u (v.drop i)|
              ≤ (((v.take i).length : ℝ) + 1) ^ m * B ^ (v.take i).length * B ^ (v.drop i).length :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
            _ ≤ ((v.length : ℝ) + 1) ^ m * B ^ (v.take i).length * B ^ (v.drop i).length :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htk_le m) (pow_nonneg hB _))
                  (pow_nonneg hB _)
            _ = ((v.length : ℝ) + 1) ^ m * B ^ v.length := by
                rw [mul_assoc, ← pow_add, hlen_sum]
      _ = ((v.length : ℝ) + 1) ^ (m + 1) * B ^ v.length := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring

lemma tInv_abs_le {S : TAlg n} {B : ℝ} (hB : 0 ≤ B) (hS0 : S [] = 1)
    (hS : ∀ z : List (Fin n), |S z| ≤ B ^ z.length) (v : List (Fin n)) :
    |tInv S v| ≤ ((v.length : ℝ) + 1) ^ (v.length + 1) * B ^ v.length := by
  have hu : ∀ z : List (Fin n), |((S - tOne : TAlg n) z)| ≤ B ^ z.length := by
    intro z
    by_cases hz : z = []
    · subst hz; change |S [] - tOne []| ≤ B ^ ([] : List (Fin n)).length; simp [tOne, hS0]
    · change |S z - tOne z| ≤ B ^ z.length; simpa [tOne, hz] using hS z
  unfold tInv
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (v.length + 1), |(-1 : ℝ) ^ m * tPow (S - tOne) m v|
      ≤ ∑ _ ∈ Finset.range (v.length + 1), ((v.length : ℝ) + 1) ^ v.length * B ^ v.length := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm_le : m ≤ v.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (tPow_abs_le hB hu m v).trans ?_
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) v.length]) hm_le)
          (pow_nonneg hB _)
    _ = ((v.length : ℝ) + 1) ^ (v.length + 1) * B ^ v.length := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

lemma buildStep_congr : ∀ (k : ℕ) {g₁ g₂ : TAlg n},
    (∀ z : List (Fin n), z.length ≤ k → g₁ z = g₂ z) →
    buildStep k g₁ = buildStep k g₂
  | 0, _, _, _ => rfl
  | k + 1, g₁, g₂, h => by
    have hprev : buildStep k g₁ = buildStep k g₂ :=
      buildStep_congr k fun z hz => h z (hz.trans (Nat.le_succ k))
    dsimp [buildStep]
    rw [hprev]
    congr 1
    unfold stepPath
    congr 1
    refine List.map_congr_left fun w hw => ?_
    have hw_len : w.length = k + 1 := (mem_allWords n (k + 1) w).mp hw
    congr 1
    congr 1
    simp only [tMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact h (w.drop i) (by simp [hw_len])

theorem exists_buildStep_var_const (n : ℕ) : ∀ (k : ℕ),
    ∃ Ck : ℝ, 1 ≤ Ck ∧ ∀ (g : TAlg n) (H : ℝ), 0 ≤ H → g [] = 1 →
      (∀ z : List (Fin n), z.length ≤ k → |g z| ≤ H ^ z.length) →
      pathVar1 (buildStep k g) 0 1 ≤ Ck * H
  | 0 => ⟨1, le_rfl, fun _ H hH _ _ => by simp [buildStep, pathVar1_zero, hH]⟩
  | k + 1 => by
    obtain ⟨Ck, hCk1, ih⟩ := exists_buildStep_var_const n k
    let D : ℝ := (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 3) * Ck ^ (k + 1)
    have hD1 : 1 ≤ D := by
      dsimp [D]
      have h1 : (1 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 3) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
      have h2 : (1 : ℝ) ≤ Ck ^ (k + 1) := one_le_pow₀ hCk1
      nlinarith
    let Wsum : ℝ := (((allWords n (k + 1)).map fun w => pathVar1 (gammaPath w 1) 0 1)).sum
    have hWsum_nn : 0 ≤ Wsum :=
      List.sum_nonneg (by
        intro y hy
        rcases List.mem_map.mp hy with ⟨w, _, rfl⟩
        exact pathVar1_nonneg (isFlatPath_gammaPath w 1).smooth zero_le_one)
    let Cnext : ℝ := Ck + D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * Wsum
    refine ⟨Cnext, by dsimp [Cnext]; nlinarith [Real.rpow_nonneg ( zero_le_one.trans hD1 ) ((((k + 1 : ℕ) : ℝ))⁻¹)], ?_⟩
    intro g H hH hg0 hg
    set prev := buildStep k g
    have hprev_flat := isFlatPath_buildStep k g
    have hprev_var : pathVar1 prev 0 1 ≤ Ck * H :=
      ih g H hH hg0 fun z hz => hg z (hz.trans (Nat.le_succ k))
    set Sprev : TAlg n := fun z => lcoord prev 0 z 1
    have hSprev0 : Sprev [] = 1 := lcoord_nil prev 0 1
    have hSprev_bd : ∀ z : List (Fin n), |Sprev z| ≤ (Ck * H) ^ z.length := fun z =>
      (lcoord_abs_le_pathVar1 hprev_flat.smooth zero_le_one z 1 zero_le_one le_rfl).trans
        (pow_le_pow_left₀ (pathVar1_nonneg hprev_flat.smooth zero_le_one) hprev_var _)
    set R : TAlg n := tMul (tInv Sprev) g
    have hR_bd : ∀ w : List (Fin n), w.length = k + 1 → |R w| ≤ D * H ^ (k + 1) := by
      intro w hw
      simp only [R, tMul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hw]
      calc ∑ i ∈ Finset.range (k + 1 + 1), |tInv Sprev (w.take i) * g (w.drop i)|
          ≤ ∑ _ ∈ Finset.range (k + 1 + 1),
              (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) * Ck ^ (k + 1) * H ^ (k + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have htk_len : (w.take i).length = i := by simp [hw, hi_le]
            have hdk_len : (w.drop i).length = k + 1 - i := by simp [hw]
            rw [abs_mul]
            have hinv := tInv_abs_le (mul_nonneg (zero_le_one.trans hCk1) hH) hSprev0 hSprev_bd (w.take i)
            rw [htk_len] at hinv
            have hg_d := hg (w.drop i) (by omega)
            rw [hdk_len] at hg_d
            have h1 : ((i : ℝ) + 1) ^ (i + 1) ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) := by
              have hbase : (i : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi_le
              calc ((i : ℝ) + 1) ^ (i + 1)
                  ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (i + 1) :=
                    pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) hbase _
                _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) :=
                    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]) (by omega)
            have h2 : Ck ^ i ≤ Ck ^ (k + 1) := pow_le_pow_right₀ hCk1 hi_le
            calc |tInv Sprev (w.take i)| * |g (w.drop i)|
                ≤ (((i : ℝ) + 1) ^ (i + 1) * (Ck * H) ^ i) * H ^ (k + 1 - i) :=
                  mul_le_mul hinv hg_d (abs_nonneg _) (by positivity)
              _ = ((i : ℝ) + 1) ^ (i + 1) * Ck ^ i * (H ^ i * H ^ (k + 1 - i)) := by
                  rw [mul_pow]; ring
              _ = ((i : ℝ) + 1) ^ (i + 1) * Ck ^ i * H ^ (k + 1) := by
                  rw [← pow_add, show i + (k + 1 - i) = k + 1 by omega]
              _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (k + 2) * Ck ^ (k + 1) * H ^ (k + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 h2 (pow_nonneg (zero_le_one.trans hCk1) _) (by positivity))
                    (pow_nonneg hH _)
        _ = D * H ^ (k + 1) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, D]
            push_cast; ring
    change pathVar1 (concatPath prev (stepPath (k + 1) R)) 0 1 ≤ Cnext * H
    rw [pathVar1_concat hprev_flat (isFlatPath_stepPath (k + 1) R)]
    have hstep_var : pathVar1 (stepPath (k + 1) R) 0 1 ≤ D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * Wsum * H := by
      unfold stepPath
      rw [pathVar1_concatList _ (fun x hx => by
        rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
        exact isFlatPath_signedGammaPath w _), List.map_map]
      simp only [Function.comp_def]
      have hlist_le : ∀ (L : List (List (Fin n))),
          (∀ w ∈ L, w.length = k + 1) →
          (L.map (fun w => pathVar1 (signedGammaPath w (R w / ((k + 1 : ℕ) : ℝ))) 0 1)).sum ≤
          D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * (L.map (fun w => pathVar1 (gammaPath w 1) 0 1)).sum * H := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons w ws ihL =>
          intro hlen
          have hw : w.length = k + 1 := hlen w (by simp)
          simp only [List.map_cons, List.sum_cons]
          have hws := ihL fun u hu => hlen u (by simp [hu])
          rw [pathVar1_signedGammaPath, hw]
          have hdiv_le : |R w / ((k + 1 : ℕ) : ℝ)| ≤ D * H ^ (k + 1) := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
            exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ k + 1 by omega))).trans (hR_bd w hw)
          have hroot_le : |R w / ((k + 1 : ℕ) : ℝ)| ^ ((((k + 1 : ℕ) : ℝ))⁻¹) ≤
              D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * H := by
            calc _ ≤ (D * H ^ (k + 1)) ^ ((((k + 1 : ℕ) : ℝ))⁻¹) :=
                  Real.rpow_le_rpow (abs_nonneg _) hdiv_le (by positivity)
              _ = D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * H := by
                  rw [Real.mul_rpow (zero_le_one.trans hD1) (pow_nonneg hH _),
                    ← Real.rpow_natCast H, ← Real.rpow_mul hH,
                    mul_inv_cancel₀ (by positivity), Real.rpow_one]
          have hg_nn : 0 ≤ pathVar1 (gammaPath w 1) 0 1 :=
            pathVar1_nonneg (isFlatPath_gammaPath w 1).smooth zero_le_one
          have hterm : |R w / ((k + 1 : ℕ) : ℝ)| ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * pathVar1 (gammaPath w 1) 0 1 ≤
              D ^ ((((k + 1 : ℕ) : ℝ))⁻¹) * pathVar1 (gammaPath w 1) 0 1 * H := by
            have := mul_le_mul_of_nonneg_right hroot_le hg_nn
            linarith
          linarith
      exact hlist_le (allWords n (k + 1)) fun w hw => (mem_allWords n (k + 1) w).mp hw
    dsimp [Cnext]
    linarith

lemma continuous_derivativeData_of_joint {α : Type*} [TopologicalSpace α]
    (T : ℝ) (f : α → Fin n → ℝ → ℝ) (hsm : ∀ a i, ContDiff ℝ ∞ (f a i))
    (hjoint : ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2)) :
    letI : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    Continuous (fun a : α => derivativeData n T (⟨f a, hsm a⟩ : SmoothPaths n)) := by
  let : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hpoint : Continuous (fun p : α × Set.Icc (0 : ℝ) T =>
      dist (derivativeData n T (⟨f p.1, hsm p.1⟩ : SmoothPaths n) p.2)
        (derivativeData n T (⟨f a₀, hsm a₀⟩ : SmoothPaths n) p.2)) := by
    refine Continuous.dist ?_ ?_
    · exact continuous_pi fun i => (hjoint i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · exact continuous_pi fun i => (hjoint i).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hev := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a₀)
    (P := fun a t => dist (derivativeData n T (⟨f a, hsm a⟩ : SmoothPaths n) t)
      (derivativeData n T (⟨f a₀, hsm a₀⟩ : SmoothPaths n) t) < ε)
    fun t _ => hpoint.continuousAt.eventually (gt_mem_nhds (by simp [hε]))
  filter_upwards [hev] with a ha
  exact (ContinuousMap.dist_lt_iff hε).mpr fun t => ha t (Set.mem_univ t)

lemma continuous_lcoord_at_one_of_joint {α : Type*} [TopologicalSpace α]
    (f : α → Fin n → ℝ → ℝ) (hsm : ∀ a i, ContDiff ℝ ∞ (f a i))
    (hjoint : ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2))
    (w : List (Fin n)) :
    Continuous (fun a : α => lcoord (f a) 0 w 1) := by
  let p' : ℝ := max 1 (w.length : ℝ)
  have hp' : 1 ≤ p' := le_max_left _ _
  have hw' : w.length ≤ ⌊p'⌋₊ := Nat.le_floor (le_max_right _ _)
  let : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsm_map : @Continuous α (SmoothPaths n) inferInstance (smoothPathTopology n 1)
      (fun a : α => (⟨f a, hsm a⟩ : SmoothPaths n)) := by
    unfold smoothPathTopology
    exact continuous_induced_rng.mpr (continuous_derivativeData_of_joint 1 f hsm hjoint)
  have hgeom_map : @Continuous α (Geometric n p' 1) inferInstance
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace
      (fun a => smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)) :=
    cont_comp_explicit inferInstance (smoothPathTopology n 1)
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace
      (g := smoothToGeometric (T := 1) hp') (f := fun a => (⟨f a, hsm a⟩ : SmoothPaths n))
      (continuous_smoothToGeometric_metric (n := n) (p := p') (T := 1) hp' zero_lt_one) hsm_map
  have hinc : Continuous (fun a : α => incTAlg (smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)).val 0 1 w) :=
    cont_comp_explicit inferInstance
      (geometricMetric n p' 1 hp' zero_lt_one).toUniformSpace.toTopologicalSpace inferInstance
      (g := fun X : Geometric n p' 1 => incTAlg X.val 0 1 w)
      (f := fun a => smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n))
      (continuous_incTAlg (n := n) (p := p') (T := 1) hp' zero_lt_one 0 1 w) hgeom_map
  have heq : (fun a : α => incTAlg (smoothToGeometric (T := 1) hp' (⟨f a, hsm a⟩ : SmoothPaths n)).val 0 1 w) =
      (fun a : α => lcoord (f a) 0 w 1) := by
    funext a
    exact incTAlg_lift le_rfl zero_le_one le_rfl w hw'
  rwa [heq] at hinc

lemma deriv_flat_left {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (i : Fin n) {t : ℝ} (ht : t ≤ 0) :
    deriv (x i) t = 0 := by
  apply deriv_eq_zero_of_const_on (hx.smooth i) (a := t - 1) (b := 0) (by linarith)
  · intro r hr; rw [hx.zero_left i r hr.2, hx.zero_left i (t - 1) (by linarith)]
  · exact ⟨by linarith, ht⟩

lemma deriv_flat_right {x : Fin n → ℝ → ℝ} (hx : IsFlatPath x) (i : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    deriv (x i) t = 0 := by
  apply deriv_eq_zero_of_const_on (hx.smooth i) (a := 1) (b := t + 1) (by linarith)
  · intro r hr; rw [hx.const_right i r hr.1, hx.const_right i 1 le_rfl]
  · exact ⟨ht, by linarith⟩

lemma deriv_concatPath_all {x y : Fin n → ℝ → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i)) (i : Fin n) (t : ℝ) :
    deriv (concatPath x y i) t = 2 * deriv (x i) (2 * t) + 2 * deriv (y i) (2 * t - 1) := by
  have hd1 : HasDerivAt (fun τ : ℝ => x i (2 * τ)) (deriv (x i) (2 * t) * 2) t :=
    ((hx i).differentiable (by simp) (2 * t)).hasDerivAt.comp t
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
  have hd2 : HasDerivAt (fun τ : ℝ => y i (2 * τ - 1)) (deriv (y i) (2 * t - 1) * 2) t :=
    ((hy i).differentiable (by simp) (2 * t - 1)).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ))
  have hsum : HasDerivAt (concatPath x y i) (deriv (x i) (2 * t) * 2 + deriv (y i) (2 * t - 1) * 2) t :=
    hd1.add hd2
  rw [hsum.deriv]; ring

lemma deriv_signedGammaPath_all (w : List (Fin n)) (hw : w ≠ []) (c : ℝ) (i : Fin n) (t : ℝ) :
    deriv (signedGammaPath w c i) t =
      (max 0 c) ^ ((w.length : ℝ)⁻¹) * deriv (gammaPath w 1 i) t +
      (max 0 (-c)) ^ ((w.length : ℝ)⁻¹) * deriv (revPath (gammaPath w 1) i) t := by
  have hinv_ne : ((w.length : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hw).ne')
  have hsm1 := (isFlatPath_gammaPath w 1).smooth i
  have hsm2 := (isFlatPath_rev (isFlatPath_gammaPath w 1)).smooth i
  unfold signedGammaPath
  split_ifs with hc
  · have heq : gammaPath w (c ^ ((w.length : ℝ)⁻¹)) i =
        fun τ => (c ^ ((w.length : ℝ)⁻¹)) * gammaPath w 1 i τ := by
      funext τ; exact gammaPath_eq_smul w _ i τ
    rw [heq, ((hsm1.differentiable (by simp) t).hasDerivAt.const_mul _).deriv,
      max_eq_right hc, max_eq_left (by linarith : -c ≤ 0), Real.zero_rpow hinv_ne, zero_mul, add_zero]
  · have hneg : 0 ≤ -c := by linarith
    have heq : revPath (gammaPath w ((-c) ^ ((w.length : ℝ)⁻¹))) i =
        fun τ => ((-c) ^ ((w.length : ℝ)⁻¹)) * revPath (gammaPath w 1) i τ := by
      funext τ
      have hg : gammaPath w ((-c) ^ ((w.length : ℝ)⁻¹)) = fun j r => ((-c) ^ ((w.length : ℝ)⁻¹)) * gammaPath w 1 j r := by
        funext j r; exact gammaPath_eq_smul w _ j r
      rw [hg, revPath_eq_smul]
    rw [heq, ((hsm2.differentiable (by simp) t).hasDerivAt.const_mul _).deriv,
      max_eq_left (by linarith : c ≤ 0), max_eq_right hneg, Real.zero_rpow hinv_ne, zero_mul, zero_add]

lemma concatList_smooth : ∀ (xs : List (Fin n → ℝ → ℝ)),
    (∀ x ∈ xs, ∀ i, ContDiff ℝ ∞ (x i)) →
    ∀ i, ContDiff ℝ ∞ (concatList xs i)
  | [], _, _ => contDiff_const
  | x :: xs, h, i =>
    ((h x (by simp) i).comp (contDiff_const.mul contDiff_id)).add
      ((concatList_smooth xs (fun y hy => h y (by simp [hy])) i).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma joint_deriv_concatList {α : Type*} [TopologicalSpace α] :
    ∀ (fs : List (α → Fin n → ℝ → ℝ)),
      (∀ f ∈ fs, ∀ a i, ContDiff ℝ ∞ (f a i)) →
      (∀ f ∈ fs, ∀ i, Continuous (fun p : α × ℝ => deriv (f p.1 i) p.2)) →
      ∀ i, Continuous (fun p : α × ℝ => deriv (concatList (fs.map fun f => f p.1) i) p.2)
  | [], _, _, i => by
    simp only [List.map_nil]
    have heq : (fun p : α × ℝ => deriv (concatList ([] : List (Fin n → ℝ → ℝ)) i) p.2) = fun _ => 0 := by
      funext p
      change deriv (fun _ : ℝ => (0 : ℝ)) p.2 = 0
      simp
    rw [heq]; exact continuous_const
  | f :: fs, hsm, hj, i => by
    have hsm_tail : ∀ a j, ContDiff ℝ ∞ (concatList (fs.map fun g => g a) j) := fun a j =>
      concatList_smooth _ (fun y hy => by
        rcases List.mem_map.mp hy with ⟨g, hg, rfl⟩
        exact hsm g (by simp [hg]) a) j
    have hj_tail := joint_deriv_concatList fs (fun g hg => hsm g (by simp [hg]))
      (fun g hg => hj g (by simp [hg])) i
    have heq : (fun p : α × ℝ => deriv (concatList ((f :: fs).map fun g => g p.1) i) p.2) =
        fun p : α × ℝ =>
          2 * deriv (f p.1 i) (2 * p.2) +
          2 * deriv (concatList (fs.map fun g => g p.1) i) (2 * p.2 - 1) := by
      funext p
      simp only [List.map_cons, concatList]
      exact deriv_concatPath_all (hsm f (by simp) p.1) (hsm_tail p.1) i p.2
    rw [heq]
    exact (continuous_const.mul ((hj f (by simp) i).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
      (continuous_const.mul (hj_tail.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const))))

lemma joint_deriv_buildStep : ∀ (k : ℕ) (i : Fin n),
    Continuous (fun p : TAlg n × ℝ => deriv (buildStep k p.1 i) p.2)
  | 0, i => by
    have heq : (fun p : TAlg n × ℝ => deriv (buildStep 0 p.1 i) p.2) = fun _ => 0 := by
      funext p
      change deriv (fun _ : ℝ => (0 : ℝ)) p.2 = 0
      simp
    rw [heq]; exact continuous_const
  | k + 1, i => by
    have ih : ∀ j, Continuous (fun p : TAlg n × ℝ => deriv (buildStep k p.1 j) p.2) :=
      fun j => joint_deriv_buildStep k j
    have hSprev_cont : ∀ z : List (Fin n), Continuous (fun g : TAlg n => lcoord (buildStep k g) 0 z 1) :=
      fun z => continuous_lcoord_at_one_of_joint (buildStep k) (fun g => (isFlatPath_buildStep k g).smooth) ih z
    have htPow_cont : ∀ (m : ℕ) (v : List (Fin n)),
        Continuous (fun g : TAlg n => tPow ((fun z => lcoord (buildStep k g) 0 z 1) - tOne) m v) := by
      intro m
      induction m with
      | zero => intro v; exact continuous_const
      | succ m ihm =>
        intro v
        simp only [tPow, tMul, Pi.sub_apply]
        exact continuous_finsetSum _ fun idx _ =>
          (ihm (v.take idx)).mul ((hSprev_cont (v.drop idx)).sub continuous_const)
    have htInv_cont : ∀ v : List (Fin n),
        Continuous (fun g : TAlg n => tInv (fun z => lcoord (buildStep k g) 0 z 1) v) := by
      intro v
      simp only [tInv]
      exact continuous_finsetSum _ fun m _ => continuous_const.mul (htPow_cont m v)
    have hR_cont : ∀ w : List (Fin n),
        Continuous (fun g : TAlg n => tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g w) := by
      intro w
      simp only [tMul]
      exact continuous_finsetSum _ fun idx _ =>
        (htInv_cont (w.take idx)).mul (continuous_apply (w.drop idx))
    let fs : List (TAlg n → Fin n → ℝ → ℝ) :=
      (allWords n (k + 1)).map fun w => fun g =>
        signedGammaPath w (tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g w / ((k + 1 : ℕ) : ℝ))
    have hfs_eq : ∀ g : TAlg n,
        stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k g) 0 z 1)) g) =
        concatList (fs.map fun f => f g) := by
      intro g; simp [stepPath, fs, List.map_map, Function.comp_def]
    have hj_step : Continuous (fun p : TAlg n × ℝ =>
        deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) p.2) := by
      have heq : (fun p : TAlg n × ℝ =>
          deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) p.2) =
          (fun p : TAlg n × ℝ => deriv (concatList (fs.map fun f => f p.1) i) p.2) := by
        funext p; rw [hfs_eq]
      rw [heq]
      refine joint_deriv_concatList fs ?_ ?_ i
      · intro f hf g j
        rcases List.mem_map.mp hf with ⟨w, _, rfl⟩
        exact (isFlatPath_signedGammaPath w _).smooth j
      · intro f hf j
        rcases List.mem_map.mp hf with ⟨w, hw, rfl⟩
        have hw_ne : w ≠ [] := by
          intro h0; subst h0
          have := (mem_allWords n (k + 1) []).mp hw
          simp at this
        have hpos_exp : 0 ≤ ((w.length : ℝ)⁻¹) := by positivity
        have hc_fn : Continuous (fun p : TAlg n × ℝ =>
            tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)) :=
          ((hR_cont w).comp continuous_fst).div_const _
        have hsg : (fun p : TAlg n × ℝ =>
            deriv (signedGammaPath w (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)) j) p.2) =
            fun p : TAlg n × ℝ =>
              (max 0 (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ))) ^ ((w.length : ℝ)⁻¹) *
                deriv (gammaPath w 1 j) p.2 +
              (max 0 (- (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1 w / ((k + 1 : ℕ) : ℝ)))) ^ ((w.length : ℝ)⁻¹) *
                deriv (revPath (gammaPath w 1) j) p.2 := by
          funext p
          exact deriv_signedGammaPath_all w hw_ne _ j p.2
        rw [hsg]
        have hd1 : Continuous (fun p : TAlg n × ℝ => deriv (gammaPath w 1 j) p.2) :=
          (((isFlatPath_gammaPath w 1).smooth j).continuous_deriv (by simp)).comp continuous_snd
        have hd2 : Continuous (fun p : TAlg n × ℝ => deriv (revPath (gammaPath w 1) j) p.2) :=
          (((isFlatPath_rev (isFlatPath_gammaPath w 1)).smooth j).continuous_deriv (by simp)).comp continuous_snd
        exact (((continuous_const.max hc_fn).rpow_const fun _ => Or.inr hpos_exp).mul hd1).add
          (((continuous_const.max hc_fn.neg).rpow_const fun _ => Or.inr hpos_exp).mul hd2)
    have heq_main : (fun p : TAlg n × ℝ => deriv (buildStep (k + 1) p.1 i) p.2) =
        fun p : TAlg n × ℝ =>
          2 * deriv (buildStep k p.1 i) (2 * p.2) +
          2 * deriv (stepPath (k + 1) (tMul (tInv (fun z => lcoord (buildStep k p.1) 0 z 1)) p.1) i) (2 * p.2 - 1) := by
      funext p
      dsimp [buildStep]
      exact deriv_concatPath_all (isFlatPath_buildStep k p.1).smooth (isFlatPath_stepPath (k + 1) _).smooth i p.2
    rw [heq_main]
    exact (continuous_const.mul ((ih i).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)))).add
      (continuous_const.mul (hj_step.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const))))

end BuildStepBoundsAndContinuity

section SampledConstruction

variable {n : ℕ} {p T : ℝ}

def gridTime (T : ℝ) (m r : ℕ) : ℝ := (r : ℝ) * T / ((m : ℝ) + 1)

lemma gridTime_zero (T : ℝ) (m : ℕ) : gridTime T m 0 = 0 := by simp [gridTime]

lemma gridTime_last (T : ℝ) (m : ℕ) : gridTime T m (m + 1) = T := by
  unfold gridTime
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp

lemma gridTime_strictMono {T : ℝ} (hT : 0 < T) (m : ℕ) : StrictMono (gridTime T m) := by
  intro r₁ r₂ hlt
  unfold gridTime
  have h1 : (r₁ : ℝ) < (r₂ : ℝ) := by exact_mod_cast hlt
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hT) (by positivity)

lemma gridTime_mono {T : ℝ} (hT : 0 < T) (m : ℕ) : Monotone (gridTime T m) :=
  (gridTime_strictMono hT m).monotone

lemma gridTime_sub (T : ℝ) (m r : ℕ) :
    gridTime T m (r + 1) - gridTime T m r = T / ((m : ℝ) + 1) := by
  unfold gridTime
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp; ring

abbrev WordPair (n : ℕ) (p : ℝ) := Σ j : Fin ⌊p⌋₊, (Fin (j.val + 1) → Fin n)

abbrev GridIdx (n : ℕ) (p : ℝ) (m : ℕ) := Fin (m + 1) × WordPair n p

def gridEquiv (n : ℕ) (p : ℝ) (m : ℕ) : GridIdx n p m ≃ Fin (Fintype.card (GridIdx n p m)) :=
  Fintype.equivFin (GridIdx n p m)

def cellSeg {T : ℝ} (hT : 0 < T) (m : ℕ) (r : Fin (m + 1)) : Segment T :=
  ⟨(gridTime T m r.val, gridTime T m (r.val + 1)),
    ⟨(gridTime_zero T m).symm.le.trans (gridTime_mono hT m (Nat.zero_le _)),
     gridTime_strictMono hT m (Nat.lt_succ_self _),
     (gridTime_mono hT m r.isLt).trans (gridTime_last T m).le⟩⟩

def geomRead (hT : 0 < T) (m : ℕ) (X : Geometric n p T) (idx : ℕ) : ℝ :=
  if h : idx < Fintype.card (GridIdx n p m) then
    let q := (gridEquiv n p m).symm ⟨idx, h⟩
    X.val q.2.1 q.2.2 (cellSeg hT m q.1)
  else 0

lemma continuous_geomRead (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) :
    @Continuous (Geometric n p T) (ℕ → ℝ)
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace inferInstance
      (geomRead hT m) := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  refine continuous_pi fun idx => ?_
  by_cases h : idx < Fintype.card (GridIdx n p m)
  · let q := (gridEquiv n p m).symm ⟨idx, h⟩
    have heq : (fun X : Geometric n p T => geomRead hT m X idx) =
        fun X : Geometric n p T =>
          incTAlg X.val (cellSeg hT m q.1).val.1 (cellSeg hT m q.1).val.2 (List.ofFn q.2.2) := by
      funext X
      simp only [geomRead, dif_pos h, incTAlg_ofFn, q]
    rw [heq]
    exact continuous_incTAlg hp hT _ _ _
  · have heq : (fun X : Geometric n p T => geomRead hT m X idx) = fun _ => 0 := by
      funext X; simp only [geomRead, dif_neg h]
    rw [heq]; exact continuous_const

def decodeCell (n : ℕ) (p : ℝ) (m : ℕ) (r : Fin (m + 1)) (seq : ℕ → ℝ) : TAlg n := fun w =>
  if hw0 : w = [] then 1
  else if hlen : w.length - 1 < ⌊p⌋₊ then
    have hk : w.length = (w.length - 1) + 1 := by
      have := List.length_pos_iff.mpr hw0; omega
    seq ((gridEquiv n p m (r, ⟨⟨w.length - 1, hlen⟩, listToFin w hk⟩)).val)
  else 0

lemma continuous_decodeCell (n : ℕ) (p : ℝ) (m : ℕ) (r : Fin (m + 1)) :
    Continuous (decodeCell n p m r) := by
  refine continuous_pi fun w => ?_
  by_cases hw0 : w = []
  · subst hw0; simpa [decodeCell] using continuous_const
  · by_cases hlen : w.length - 1 < ⌊p⌋₊
    · simp only [decodeCell, dif_neg hw0, dif_pos hlen]
      exact continuous_apply _
    · simp only [decodeCell, dif_neg hw0, dif_neg hlen]
      exact continuous_const

lemma decodeCell_geomRead (hT : 0 < T) (m : ℕ) (r : Fin (m + 1))
    (X : Geometric n p T) (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    decodeCell n p m r (geomRead hT m X) w =
      incTAlg X.val (gridTime T m r.val) (gridTime T m (r.val + 1)) w := by
  by_cases hw0 : w = []
  · subst hw0; simp [decodeCell, incTAlg_nil]
  · have hpos : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
    have hlen : w.length - 1 < ⌊p⌋₊ := by omega
    have hk : w.length = (w.length - 1) + 1 := by omega
    have hseg : 0 ≤ gridTime T m r.val ∧ gridTime T m r.val < gridTime T m (r.val + 1) ∧
        gridTime T m (r.val + 1) ≤ T := (cellSeg hT m r).property
    let q0 : GridIdx n p m := (r, ⟨⟨w.length - 1, hlen⟩, listToFin w hk⟩)
    have hq : (gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩ = q0 := by
      simp
    simp only [decodeCell, dif_neg hw0, dif_pos hlen, geomRead, Fin.is_lt, dif_pos]
    change X.val ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).2.1
        ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).2.2
        (cellSeg hT m ((gridEquiv n p m).symm ⟨(gridEquiv n p m q0).val, (gridEquiv n p m q0).isLt⟩).1) =
      incTAlg X.val (gridTime T m r.val) (gridTime T m (r.val + 1)) w
    rw [hq]
    simp only [incTAlg, dif_neg hw0, dif_pos hseg, dif_pos hlen, q0]
    rfl

def gridSmoothPath (T : ℝ) (m : ℕ) (ps : Fin (m + 1) → Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i t => ∑ r : Fin (m + 1), ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ))

lemma gridSmoothPath_smooth (T : ℝ) (m : ℕ) {ps : Fin (m + 1) → Fin n → ℝ → ℝ}
    (hps : ∀ r i, ContDiff ℝ ∞ (ps r i)) (i : Fin n) :
    ContDiff ℝ ∞ (gridSmoothPath T m ps i) := by
  have hfin : ∀ (s : Finset (Fin (m + 1))),
      ContDiff ℝ ∞ (fun t : ℝ => ∑ r ∈ s, ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using (contDiff_const (c := (0 : ℝ)))
    | cons r s hr ih =>
      have hstep : (fun t : ℝ => ∑ q ∈ Finset.cons r s hr, ps q i (((m : ℝ) + 1) * t / T - (q.val : ℝ))) =
          (fun t : ℝ => ps r i (((m : ℝ) + 1) * t / T - (r.val : ℝ)) +
            ∑ q ∈ s, ps q i (((m : ℝ) + 1) * t / T - (q.val : ℝ))) := by
        funext t
        exact Finset.sum_cons hr
      rw [hstep]
      exact ((hps r i).comp ((((contDiff_const (c := ((m : ℝ) + 1))).mul contDiff_id).div_const T).sub
        (contDiff_const (c := (r.val : ℝ))))).add ih
  exact hfin Finset.univ

lemma deriv_gridSmoothPath_all {T : ℝ} (m : ℕ) {ps : Fin (m + 1) → Fin n → ℝ → ℝ}
    (hps : ∀ r i, ContDiff ℝ ∞ (ps r i)) (i : Fin n) (t : ℝ) :
    deriv (gridSmoothPath T m ps i) t =
      ∑ r : Fin (m + 1), (((m : ℝ) + 1) / T) *
        deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) := by
  have hd : HasDerivAt (gridSmoothPath T m ps i)
      (∑ r : Fin (m + 1), deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) * (((m : ℝ) + 1) / T)) t := by
    have hfin : ∀ (s : Finset (Fin (m + 1))),
        HasDerivAt (fun τ : ℝ => ∑ r ∈ s, ps r i (((m : ℝ) + 1) * τ / T - (r.val : ℝ)))
          (∑ r ∈ s, deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)) * (((m : ℝ) + 1) / T)) t := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simpa only [Finset.sum_empty] using (hasDerivAt_const t (0 : ℝ))
      | cons r s hr ih =>
        have hstep : (fun τ : ℝ => ∑ q ∈ Finset.cons r s hr, ps q i (((m : ℝ) + 1) * τ / T - (q.val : ℝ))) =
            (fun τ : ℝ => ps r i (((m : ℝ) + 1) * τ / T - (r.val : ℝ)) +
              ∑ q ∈ s, ps q i (((m : ℝ) + 1) * τ / T - (q.val : ℝ))) := by
          funext τ
          exact Finset.sum_cons hr
        rw [hstep, Finset.sum_cons hr]
        have haff : HasDerivAt (fun τ : ℝ => ((m : ℝ) + 1) * τ / T - (r.val : ℝ)) (((m : ℝ) + 1) / T) t := by
          have h1 : (fun τ : ℝ => ((m : ℝ) + 1) * τ / T - (r.val : ℝ)) =
              (fun τ : ℝ => (((m : ℝ) + 1) / T) * τ - (r.val : ℝ)) := by funext τ; ring
          rw [h1]
          simpa using ((hasDerivAt_id t).const_mul (((m : ℝ) + 1) / T)).sub_const (r.val : ℝ)
        have hdr : HasDerivAt (ps r i) (deriv (ps r i) (((m : ℝ) + 1) * t / T - (r.val : ℝ)))
            (((m : ℝ) + 1) * t / T - (r.val : ℝ)) :=
          ((hps r i).differentiable (by simp) _).hasDerivAt
        exact (HasDerivAt.comp t hdr haff).add ih
    exact hfin Finset.univ
  rw [hd.deriv]
  refine Finset.sum_congr rfl fun r _ => by ring

def geomDraw (hp : 1 ≤ p) (T : ℝ) (m : ℕ) (seq : ℕ → ℝ) : Geometric n p T :=
  smoothToGeometric hp
    ⟨gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)),
     gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ (decodeCell n p m r seq)).smooth⟩

def drawPath (n : ℕ) (p T : ℝ) (m : ℕ) (seq : ℕ → ℝ) : SmoothPaths n :=
  ⟨gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)),
     gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ (decodeCell n p m r seq)).smooth⟩

lemma continuous_drawPath (n : ℕ) (p T : ℝ) (m : ℕ) :
    Continuous (fun seq => derivativeData n T (drawPath n p T m seq)) := by
  refine continuous_derivativeData_of_joint T
    (fun seq => gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r seq)))
    (fun seq => gridSmoothPath_smooth T m fun r => (isFlatPath_buildStep ⌊p⌋₊ _).smooth)
    fun i => ?_
  have heq : (fun q : (ℕ → ℝ) × ℝ =>
      deriv (gridSmoothPath T m (fun r => buildStep ⌊p⌋₊ (decodeCell n p m r q.1)) i) q.2) =
      fun q : (ℕ → ℝ) × ℝ =>
        ∑ r : Fin (m + 1), (((m : ℝ) + 1) / T) *
          deriv (buildStep ⌊p⌋₊ (decodeCell n p m r q.1) i)
            (((m : ℝ) + 1) * q.2 / T - (r.val : ℝ)) := by
    funext q
    exact deriv_gridSmoothPath_all m (fun r => (isFlatPath_buildStep ⌊p⌋₊ _).smooth) i q.2
  rw [heq]
  refine continuous_finsetSum _ fun r _ => continuous_const.mul ?_
  exact (joint_deriv_buildStep ⌊p⌋₊ i).comp
    (((continuous_decodeCell n p m r).comp continuous_fst).prodMk
      ((((continuous_const.mul continuous_snd).div_const T).sub continuous_const)))

lemma continuous_geomDraw (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) :
    @Continuous (ℕ → ℝ) (Geometric n p T) inferInstance
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace
      (geomDraw hp T m) := by
  refine cont_comp_explicit _ (smoothPathTopology n T) _
    (g := smoothToGeometric hp) (f := drawPath n p T m)
    (continuous_smoothToGeometric_metric hp hT) ?_
  exact continuous_induced_rng.mpr (continuous_drawPath n p T m)

lemma deriv_gridSmoothPath_on_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) (i : Fin n) {t : ℝ}
    (ht : t ∈ Set.Icc (gridTime T m r₀.val) (gridTime T m (r₀.val + 1))) :
    deriv (gridSmoothPath T m ps i) t =
      (((m : ℝ) + 1) / T) * deriv (ps r₀ i) (((m : ℝ) + 1) * t / T - (r₀.val : ℝ)) := by
  rw [deriv_gridSmoothPath_all m (fun r => (hps r).smooth) i t]
  rw [Finset.sum_eq_single r₀]
  · intro r _ hne
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have ht_lo : (r₀.val : ℝ) ≤ ((m : ℝ) + 1) * t / T := by
      have h1 := ht.1
      unfold gridTime at h1
      have h2 : (r₀.val : ℝ) * T ≤ t * ((m : ℝ) + 1) := (div_le_iff₀ hm_pos).mp h1
      exact (le_div_iff₀ hT).mpr (by linarith)
    have ht_hi : ((m : ℝ) + 1) * t / T ≤ (r₀.val : ℝ) + 1 := by
      have h1 := ht.2
      unfold gridTime at h1
      have h2 : t * ((m : ℝ) + 1) ≤ ((r₀.val : ℝ) + 1) * T := by
        have := (le_div_iff₀ hm_pos).mp (by simpa [Nat.cast_add, Nat.cast_one] using h1)
        linarith
      exact (div_le_iff₀ hT).mpr (by linarith)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr_le : (r.val : ℝ) + 1 ≤ (r₀.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [deriv_flat_right (hps r) i (by linarith), mul_zero]
    · have hr_ge : (r₀.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [deriv_flat_left (hps r) i (by linarith), mul_zero]
  · simp

lemma lcoord_gridSmoothPath_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) (w : List (Fin n)) :
    lcoord (gridSmoothPath T m ps) (gridTime T m r₀.val) w (gridTime T m (r₀.val + 1)) =
      lcoord (ps r₀) 0 w 1 := by
  let φ : ℝ → ℝ := fun t => ((m : ℝ) + 1) * t / T - (r₀.val : ℝ)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)
  have hcomp_sm : ∀ i, ContDiff ℝ ∞ (fun t => ps r₀ i (φ t)) :=
    fun i => ((hps r₀).smooth i).comp hφ_sm
  have hle : gridTime T m r₀.val ≤ gridTime T m (r₀.val + 1) :=
    gridTime_mono hT m (Nat.le_succ _)
  have hcongr := lcoord_deriv_congr (gridSmoothPath_smooth T m fun r => (hps r).smooth) hcomp_sm hle
    (fun i t ht => by
      rw [deriv_gridSmoothPath_on_cell hT m hps r₀ i ht]
      have haff : HasDerivAt φ (((m : ℝ) + 1) / T) t := by
        have h1 : φ = fun τ : ℝ => (((m : ℝ) + 1) / T) * τ - (r₀.val : ℝ) := by funext τ; dsimp [φ]; ring
        rw [h1]
        simpa using ((hasDerivAt_id t).const_mul (((m : ℝ) + 1) / T)).sub_const (r₀.val : ℝ)
      have hd : HasDerivAt (fun τ => ps r₀ i (φ τ)) (deriv (ps r₀ i) (φ t) * (((m : ℝ) + 1) / T)) t :=
        (((hps r₀).smooth i).differentiable (by simp) (φ t)).hasDerivAt.comp t haff
      rw [hd.deriv]
      dsimp [φ]; ring)
    w (gridTime T m r₀.val) (gridTime T m (r₀.val + 1)) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [hcongr, lcoord_comp (hps r₀).smooth hφ_sm]
  have hφ0 : φ (gridTime T m r₀.val) = 0 := by
    dsimp [φ, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    field_simp; ring
  have hφ1 : φ (gridTime T m (r₀.val + 1)) = 1 := by
    dsimp [φ, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    push_cast; field_simp; ring
  rw [hφ0, hφ1]

lemma pathVar1_gridSmoothPath_cell {T : ℝ} (hT : 0 < T) (m : ℕ)
    {ps : Fin (m + 1) → Fin n → ℝ → ℝ} (hps : ∀ r, IsFlatPath (ps r))
    (r₀ : Fin (m + 1)) :
    pathVar1 (gridSmoothPath T m ps) (gridTime T m r₀.val) (gridTime T m (r₀.val + 1)) =
      pathVar1 (ps r₀) 0 1 := by
  let a := gridTime T m r₀.val
  let b := gridTime T m (r₀.val + 1)
  have hab : a ≤ b := gridTime_mono hT m (Nat.le_succ _)
  let c := ((m : ℝ) + 1) / T
  have hc_pos : 0 < c := by dsimp [c]; positivity
  unfold pathVar1
  have hint : ∫ t in a..b, ∑ i : Fin n, |deriv (gridSmoothPath T m ps i) t| =
      c * ∫ t in a..b, ∑ i : Fin n, |deriv (ps r₀ i) (c * t - (r₀.val : ℝ))| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_gridSmoothPath_on_cell hT m hps r₀ i ht', abs_mul, abs_of_pos hc_pos]
    have heq : ((m : ℝ) + 1) * t / T - (r₀.val : ℝ) = c * t - (r₀.val : ℝ) := by dsimp [c]; ring
    rw [heq]
  rw [hint]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub
    (f := fun u => ∑ i : Fin n, |deriv (ps r₀ i) u|) (a := a) (b := b) c (r₀.val : ℝ)
  simp only [smul_eq_mul] at hsub
  rw [hsub]
  have ha0 : c * a - (r₀.val : ℝ) = 0 := by
    dsimp [c, a, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    field_simp; ring
  have hb1 : c * b - (r₀.val : ℝ) = 1 := by
    dsimp [c, b, gridTime]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := hT.ne'
    push_cast; field_simp; ring
  rw [ha0, hb1]

lemma draw_read_grid_eq (hp : 1 ≤ p) (hT : 0 < T) (m : ℕ) (z : Geometric n p T)
    {r₁ r₂ : ℕ} (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ m + 1)
    (w : List (Fin n)) (hw : w.length ≤ ⌊p⌋₊) :
    incTAlg (geomDraw hp T m (geomRead hT m z)).val (gridTime T m r₁) (gridTime T m r₂) w =
      incTAlg z.val (gridTime T m r₁) (gridTime T m r₂) w := by
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hsingle : ∀ (r : Fin (m + 1)) (Z : Geometric n p T) (v : List (Fin n)), v.length ≤ ⌊p⌋₊ →
      incTAlg (geomDraw hp T m (geomRead hT m Z)).val (gridTime T m r.val) (gridTime T m (r.val + 1)) v =
        incTAlg Z.val (gridTime T m r.val) (gridTime T m (r.val + 1)) v := by
    intro r Z v hv
    let lhs : Geometric n p T → ℝ := fun Y =>
      incTAlg (geomDraw hp T m (geomRead hT m Y)).val (gridTime T m r.val) (gridTime T m (r.val + 1)) v
    let rhs : Geometric n p T → ℝ := fun Y =>
      incTAlg Y.val (gridTime T m r.val) (gridTime T m (r.val + 1)) v
    have hlhs : Continuous lhs :=
      (continuous_incTAlg (n := n) hp hT _ _ v).comp
        ((continuous_geomDraw (n := n) hp hT m).comp (continuous_geomRead (n := n) hp hT m))
    have hrhs : Continuous rhs := continuous_incTAlg (n := n) hp hT _ _ v
    have hd : DenseRange (smoothToGeometric (n := n) (T := T) hp) := by
      intro Y
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := (geometric_approx hp Y.val).1 Y.property (ENNReal.ofReal ε)
        (ENNReal.ofReal_pos.2 hε)
      refine ⟨smoothToGeometric hp (⟨x, hx⟩ : SmoothPaths n), ⟨(⟨x, hx⟩ : SmoothPaths n), rfl⟩, ?_⟩
      rw [← (ENNReal.ofReal_lt_ofReal_iff hε), geometricMetric_ofReal_dist hp hT]
      exact hlt
    have hEq : lhs = rhs := by
      apply hd.equalizer hlhs hrhs
      funext (xs : SmoothPaths n)
      have hseg : 0 ≤ gridTime T m r.val ∧ gridTime T m r.val < gridTime T m (r.val + 1) ∧
          gridTime T m (r.val + 1) ≤ T := (cellSeg hT m r).property
      change incTAlg (lift p T (gridSmoothPath T m (fun s => buildStep ⌊p⌋₊ (decodeCell n p m s (geomRead hT m (smoothToGeometric hp xs))))))
          (gridTime T m r.val) (gridTime T m (r.val + 1)) v =
        incTAlg (lift p T xs.val) (gridTime T m r.val) (gridTime T m (r.val + 1)) v
      rw [incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 v hv,
        incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 v hv,
        lcoord_gridSmoothPath_cell hT m (fun s => isFlatPath_buildStep ⌊p⌋₊ _) r v]
      have hb_congr : buildStep ⌊p⌋₊ (decodeCell n p m r (geomRead hT m (smoothToGeometric hp xs))) =
          buildStep ⌊p⌋₊ (fun u => lcoord xs.val (gridTime T m r.val) u (gridTime T m (r.val + 1))) := by
        refine buildStep_congr ⌊p⌋₊ fun u hu => ?_
        rw [decodeCell_geomRead hT m r _ u hu]
        exact incTAlg_lift hseg.1 hseg.2.1.le hseg.2.2 u hu
      rw [hb_congr]
      exact lcoord_buildStep_exact xs.property (gridTime T m r.val) (gridTime T m (r.val + 1)) ⌊p⌋₊ v hv
    exact congr_fun hEq Z
  suffices hgen : ∀ (d : ℕ), r₁ + d ≤ m + 1 → ∀ (v : List (Fin n)), v.length ≤ ⌊p⌋₊ →
      incTAlg (geomDraw hp T m (geomRead hT m z)).val (gridTime T m r₁) (gridTime T m (r₁ + d)) v =
        incTAlg z.val (gridTime T m r₁) (gridTime T m (r₁ + d)) v by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    exact hgen d h2 w hw
  intro d
  induction d with
  | zero =>
    intro _ v _
    simp [incTAlg_self]
  | succ d ih =>
    intro h2' v hv
    have hr1_lt : r₁ + d < m + 1 := by omega
    have h0_a : 0 ≤ gridTime T m r₁ :=
      (gridTime_zero T m).symm.le.trans (gridTime_mono hT m (Nat.zero_le _))
    have ha_u : gridTime T m r₁ ≤ gridTime T m (r₁ + d) := gridTime_mono hT m (by omega)
    have hu_b : gridTime T m (r₁ + d) ≤ gridTime T m (r₁ + (d + 1)) := gridTime_mono hT m (by omega)
    have hb_T : gridTime T m (r₁ + (d + 1)) ≤ T :=
      (gridTime_mono hT m h2').trans (gridTime_last T m).le
    rw [geometric_chen hp hT (geomDraw (n := n) hp T m (geomRead hT m z)) h0_a ha_u hu_b hb_T v hv,
      geometric_chen hp hT z h0_a ha_u hu_b hb_T v hv]
    simp only [tMul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have htk : (v.take idx).length ≤ ⌊p⌋₊ := by simp; omega
    have hdk : (v.drop idx).length ≤ ⌊p⌋₊ := by simp; omega
    rw [ih (by omega) (v.take idx) htk]
    have hstep := hsingle ⟨r₁ + d, hr1_lt⟩ z (v.drop idx) hdk
    have hadd : r₁ + (d + 1) = r₁ + d + 1 := by omega
    rw [hadd]
    simp only at hstep
    rw [hstep]

lemma draw_read_cell_locDist_le (hp : 1 ≤ p) (hT : 0 < T)
    {C_build : ℝ}
    (hCb : ∀ (g : TAlg n) (H : ℝ), 0 ≤ H → g [] = 1 →
      (∀ z : List (Fin n), z.length ≤ ⌊p⌋₊ → |g z| ≤ H ^ z.length) →
      pathVar1 (buildStep ⌊p⌋₊ g) 0 1 ≤ C_build * H)
    (m : ℕ) (r : Fin (m + 1)) (z : Geometric n p T) :
    locDist (gridTime T m r.val) (gridTime T m (r.val + 1))
      (geomDraw (n := n) hp T m (geomRead hT m z)).val (0 : Increments n p T) ≤
      C_build * locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val (0 : Increments n p T) := by
  let a := gridTime T m r.val
  let b := gridTime T m (r.val + 1)
  have hseg : 0 ≤ a ∧ a < b ∧ b ≤ T := (cellSeg hT m r).property
  let ps := fun s : Fin (m + 1) => buildStep ⌊p⌋₊ (decodeCell n p m s (geomRead hT m z))
  have hps_flat : ∀ s, IsFlatPath (ps s) := fun s => isFlatPath_buildStep ⌊p⌋₊ _
  calc locDist a b (geomDraw (n := n) hp T m (geomRead hT m z)).val (0 : Increments n p T)
      ≤ pathVar1 (gridSmoothPath T m ps) a b :=
        locDist_lift_le_pathVar1 hp (gridSmoothPath_smooth T m fun s => (hps_flat s).smooth) hseg.2.1.le
    _ = pathVar1 (ps r) 0 1 := pathVar1_gridSmoothPath_cell hT m hps_flat r
    _ ≤ C_build * locDist a b z.val (0 : Increments n p T) := by
        refine hCb (decodeCell n p m r (geomRead hT m z)) (locDist a b z.val 0)
          (locDist_nonneg a b z.val 0) (by simp [decodeCell]) fun w hw => ?_
        rw [decodeCell_geomRead hT m r z w hw]
        by_cases hw0 : w = []
        · subst hw0; simp [incTAlg_nil]
        · have hw1 : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hw0).ne'
          have hsub := incTAlg_sub_le_locDist hp (geometric_finite hp hT z)
            (variationEDist_zero_self (n := n) (T := T) hp) hseg.1 le_rfl hseg.2.1.le le_rfl hseg.2.2 w hw1 hw
          have h0 : incTAlg (0 : Increments n p T) a b w = 0 := by
            simp only [incTAlg, dif_neg hw0]; split_ifs <;> rfl
          simpa [h0] using hsub

lemma abs_sum_rpow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {q : ℝ} (hq : 0 < q) :
    |∑ i ∈ s, f i| ^ q ≤ ((s.card : ℝ) ^ q) * ∑ i ∈ s, |f i| ^ q := by
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i => |f i|) hs
    calc |∑ i ∈ s, f i| ^ q
        ≤ (∑ i ∈ s, |f i|) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) hq.le
      _ ≤ ((s.card : ℝ) * |f i₀|) ^ q :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => abs_nonneg _)
            (by simpa using Finset.sum_le_card_nsmul s (fun i => |f i|) |f i₀| hmax) hq.le
      _ = ((s.card : ℝ) ^ q) * |f i₀| ^ q :=
          Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)
      _ ≤ ((s.card : ℝ) ^ q) * ∑ i ∈ s, |f i| ^ q :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hi₀)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [Real.zero_rpow hq.ne']

lemma abs_add_rpow_le (a b : ℝ) {q : ℝ} (hq : 0 < q) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  have h := abs_sum_rpow_le (Finset.univ : Finset (Fin 2)) (![a, b]) hq
  simpa [Fin.sum_univ_two] using h

def appendSeg {T : ℝ} {m₁ m₂ : ℕ} (I₁ : Fin m₁ → Segment T) (I₂ : Fin m₂ → Segment T)
    (a : Fin (m₁ + m₂)) : Segment T :=
  if h : a.val < m₁ then I₁ ⟨a.val, h⟩
  else I₂ ⟨a.val - m₁, by omega⟩

lemma concat_two_tests {m₁ m₂ : ℕ} (I₁ : Fin m₁ → Segment T) (I₂ : Fin m₂ → Segment T)
    {c : ℝ}
    (hord₁ : ∀ a b, a < b → (I₁ a).val.2 ≤ (I₁ b).val.1)
    (hord₂ : ∀ a b, a < b → (I₂ a).val.2 ≤ (I₂ b).val.1)
    (hc₁ : ∀ a, (I₁ a).val.2 ≤ c)
    (hc₂ : ∀ b, c ≤ (I₂ b).val.1) :
    ∀ a b : Fin (m₁ + m₂), a < b →
      (appendSeg I₁ I₂ a).val.2 ≤ (appendSeg I₁ I₂ b).val.1 := by
  intro a b hab
  have hab_val : a.val < b.val := hab
  unfold appendSeg
  split_ifs with ha hb
  · exact hord₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab_val
  · exact (hc₁ ⟨a.val, ha⟩).trans (hc₂ ⟨b.val - m₁, by omega⟩)
  · omega
  · exact hord₂ ⟨a.val - m₁, by omega⟩ ⟨b.val - m₁, by omega⟩ (by simp [Fin.lt_def]; omega)

lemma join_all_cells_le (hp : 1 ≤ p) (hT : 0 < T) {X Y : Increments n p T}
    (hX : variationEDist X 0 ≠ ⊤) (hY : variationEDist Y 0 ≠ ⊤)
    (m : ℕ) (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (len : Fin (m + 1) → ℕ)
    (seg : ∀ r : Fin (m + 1), Fin (len r) → Segment T)
    (hord : ∀ r, ∀ a b, a < b → (seg r a).val.2 ≤ (seg r b).val.1)
    (hcell : ∀ r a, gridTime T m r.val ≤ (seg r a).val.1 ∧
      (seg r a).val.2 ≤ gridTime T m (r.val + 1)) :
    ∑ r : Fin (m + 1), ∑ a : Fin (len r), |X j w (seg r a) - Y j w (seg r a)| ^ exponent j ≤
      (locDist 0 T X Y) ^ p := by
  have hind : ∀ (K : ℕ) (hK : K ≤ m + 1),
      ∃ (M : ℕ) (I : Fin M → Segment T),
        (∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) ∧
        (∀ a, (I a).val.2 ≤ gridTime T m K) ∧
        ∑ r ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K),
          ∑ a : Fin (len r), |X j w (seg r a) - Y j w (seg r a)| ^ exponent j =
        ∑ i : Fin M, |X j w (I i) - Y j w (I i)| ^ exponent j := by
    intro K
    induction K with
    | zero =>
      intro _
      refine ⟨0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, ?_⟩
      have hemp : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < 0) = ∅ := by
        ext r; simp
      rw [hemp]; simp
    | succ K ih =>
      intro hK
      obtain ⟨M₁, I₁, hord₁, hright₁, hsum₁⟩ := ih (Nat.le_of_succ_le hK)
      let rK : Fin (m + 1) := ⟨K, hK⟩
      let I₂ := seg rK
      refine ⟨M₁ + len rK, appendSeg I₁ I₂,
        concat_two_tests I₁ I₂ hord₁ (hord rK) hright₁ (fun b => (hcell rK b).1),
        fun a => by
          unfold appendSeg
          split_ifs with ha
          · exact (hright₁ ⟨a.val, ha⟩).trans (gridTime_mono hT m (Nat.le_succ K))
          · exact (hcell rK ⟨a.val - M₁, by omega⟩).2, ?_⟩
      have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K + 1) =
          insert rK ((Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rK]
        omega
      have hnotmem : rK ∉ (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < K) := by
        simp [rK]
      rw [hfilt, Finset.sum_insert hnotmem, hsum₁, Fin.sum_univ_add]
      have hleft_sum : ∑ i : Fin M₁, |X j w (appendSeg I₁ I₂ (Fin.castAdd (len rK) i)) - Y j w (appendSeg I₁ I₂ (Fin.castAdd (len rK) i))| ^ exponent j =
          ∑ i : Fin M₁, |X j w (I₁ i) - Y j w (I₁ i)| ^ exponent j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [appendSeg, i.isLt]
      have hright_sum : ∑ i : Fin (len rK), |X j w (appendSeg I₁ I₂ (Fin.natAdd M₁ i)) - Y j w (appendSeg I₁ I₂ (Fin.natAdd M₁ i))| ^ exponent j =
          ∑ i : Fin (len rK), |X j w (I₂ i) - Y j w (I₂ i)| ^ exponent j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot : ¬ ((Fin.natAdd M₁ i).val < M₁) := by simp
        simp [appendSeg]
      rw [hleft_sum, hright_sum]; dsimp [I₂]; ring
  obtain ⟨M, I, hordM, _, hsumM⟩ := hind (m + 1) le_rfl
  have hfilt_all : (Finset.univ : Finset (Fin (m + 1))).filter (fun r => r.val < m + 1) = Finset.univ := by
    ext r; simp; omega
  rw [hfilt_all] at hsumM
  rw [hsumM]
  let test : TestOn n p T 0 T :=
    ⟨⟨j, w, M, ⟨I, hordM⟩⟩, fun i => ⟨(I i).property.1, (I i).property.2.2⟩⟩
  exact sum_le_locDist_rpow hp hX hY 0 T test

lemma cell_locDist_sum_small (hp2 : 2 ≤ p) (hT : 0 < T) (x : Geometric n p T)
    {σ : ℝ} (hσ : 0 < σ) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ z : Geometric n p T,
      @dist _ mInst.toDist z x < δ →
      ∑ r : Fin (m + 1), (locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0) ^ p < σ := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  let F : ℝ := (Fintype.card (WordPair n p) : ℝ) + 1
  have hF_pos : 0 < F := by dsimp [F]; positivity
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  let η : ℝ := ((σ / (6 * F * (2 : ℝ) ^ p)) ^ (1 / p)) / 2
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos (div_pos hσ (by positivity)) _) two_pos
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hxx₀⟩ := (geometric_approx hp x.val).1 x.property
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη_pos)
  have hx_x₀ : dist x (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) < η := by
    rw [← (ENNReal.ofReal_lt_ofReal_iff hη_pos), geometricMetric_ofReal_dist hp hT]
    exact hxx₀
  have hcont : Continuous (fun t : ℝ => fun i : Fin n => deriv (x₀ i) t) :=
    continuous_pi fun i => (hx₀ i).continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) T) hcont.continuousOn
  let C : ℝ := max 1 ((n : ℝ) * max 0 C₀ * T)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * F * (2 : ℝ) ^ p * C ^ p / σ)
  refine ⟨η, hη_pos, N, fun m hm z hzx => ?_⟩
  have hz_x₀ : locDist 0 T z.val (lift p T x₀) < 2 * η := by
    have hd : dist z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) < 2 * η := by
      have := dist_triangle z x (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n))
      linarith
    have heq_d : locDist 0 T z.val (lift p T x₀) = dist z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n)) :=
      locDist_zero_T_geometric hp hT z (smoothToGeometric hp (⟨x₀, hx₀⟩ : SmoothPaths n))
    rwa [heq_d]
  have hz0 := geometric_finite hp hT z
  have hx0_fin := smooth_finite (n := n) hp hT (lift p T x₀) ⟨x₀, hx₀, rfl⟩
  have h00 := variationEDist_zero_self (n := n) (T := T) hp
  have hsmooth_cell : ∀ r : Fin (m + 1),
      locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) (lift p T x₀) 0 ≤
        C / ((m : ℝ) + 1) := by
    intro r
    have hseg := (cellSeg hT m r).property
    refine (locDist_lift_le_pathVar1 hp hx₀ hseg.2.1.le).trans ?_
    have hder : ∀ i t, t ∈ Set.Icc (gridTime T m r.val) (gridTime T m (r.val + 1)) →
        |deriv (x₀ i) t| ≤ max 0 C₀ := by
      intro i t ht
      refine le_max_of_le_right ?_
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (fun j => deriv (x₀ j) t) i).trans
          (hC₀ t ⟨hseg.1.trans ht.1, ht.2.trans hseg.2.2⟩)
    calc pathVar1 x₀ (gridTime T m r.val) (gridTime T m (r.val + 1))
        ≤ (n : ℝ) * max 0 C₀ * (gridTime T m (r.val + 1) - gridTime T m r.val) :=
          pathVar1_le_bound hx₀ hseg.2.1.le (le_max_left _ _) hder
      _ = ((n : ℝ) * max 0 C₀ * T) / ((m : ℝ) + 1) := by
          rw [gridTime_sub]; ring
      _ ≤ C / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  let τ : ℝ := σ / (3 * ((m : ℝ) + 1))
  have hτ_pos : 0 < τ := div_pos hσ (by positivity)
  let d : Fin (m + 1) → ℝ := fun r =>
    locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0
  have hex_test : ∀ r : Fin (m + 1),
      (d r) ^ p ≤ τ ∨
      ∃ a : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)),
        (d r) ^ p - τ < ∑ i : Fin a.1.2.2.1,
          |z.val a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1 := by
    intro r
    by_cases hle : (d r) ^ p ≤ τ
    · exact Or.inl hle
    · right
      have hgt : τ < (d r) ^ p := not_le.mp hle
      have hsub_pos : 0 < (d r) ^ p - τ := by linarith
      by_contra! hall
      have hbound : localEDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0 ≤
          ENNReal.ofReal ((d r) ^ p - τ) ^ (1 / p) := by
        rw [localEDist_le hp _ _ _ _ hsub_pos.le]
        intro a
        simpa using hall a
      have hdr_nn : 0 ≤ d r := locDist_nonneg _ _ _ _
      rw [← ofReal_locDist hp hz0 h00 _ _,
        ENNReal.ofReal_rpow_of_nonneg hsub_pos.le (by positivity)] at hbound
      have hdr_le : d r ≤ ((d r) ^ p - τ) ^ (1 / p) :=
        (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsub_pos.le _)).mp hbound
      have hp_le : (d r) ^ p ≤ (d r) ^ p - τ := by
        calc (d r) ^ p ≤ (((d r) ^ p - τ) ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow hdr_nn hdr_le (by linarith)
          _ = (d r) ^ p - τ := by
              rw [← Real.rpow_mul hsub_pos.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
      linarith
  let S_act : Finset (Fin (m + 1)) := Finset.univ.filter (fun r => τ < (d r) ^ p)
  have hact_ex : ∀ r : Fin (m + 1), r ∈ S_act →
      ∃ a : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)),
        (d r) ^ p - τ < ∑ i : Fin a.1.2.2.1,
          |z.val a.1.1 a.1.2.1 (a.1.2.2.2.val i)| ^ exponent a.1.1 := by
    intro r hr
    have hgt := (Finset.mem_filter.mp hr).2
    rcases hex_test r with hle | hex
    · linarith
    · exact hex
  choose a_wit ha_wit using hact_ex
  let wpOf : ∀ r : Fin (m + 1), r ∈ S_act → WordPair n p :=
    fun r hr => ⟨(a_wit r hr).1.1, (a_wit r hr).1.2.1⟩
  have hbucket_bound : ∀ jw : WordPair n p,
      ∑ r ∈ S_act.attach.filter (fun r => wpOf r.1 r.2 = jw), ((d r.1) ^ p - τ) ≤
        (2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)) := by
    rintro ⟨j, w⟩
    let B : Finset {r // r ∈ S_act} := S_act.attach.filter (fun r => wpOf r.1 r.2 = ⟨j, w⟩)
    let inB : Fin (m + 1) → Prop := fun r => ∃ hr : r ∈ S_act, wpOf r hr = ⟨j, w⟩
    let lenB : Fin (m + 1) → ℕ := fun r =>
      if h : inB r then (a_wit r h.choose).1.2.2.1 else 0
    let segB : ∀ r : Fin (m + 1), Fin (lenB r) → Segment T := fun r i =>
      if h : inB r then
        (a_wit r h.choose).1.2.2.2.val (i.cast (dif_pos h))
      else Fin.elim0 (i.cast (dif_neg h))
    have hordB : ∀ r, ∀ a b, a < b → (segB r a).val.2 ≤ (segB r b).val.1 := by
      intro r a b hab
      by_cases h : inB r
      · simp only [segB, dif_pos h]
        exact (a_wit r h.choose).1.2.2.2.property _ _ (by simpa using hab)
      · exact Fin.elim0 (a.cast (dif_neg h))
    have hcellB : ∀ r a, gridTime T m r.val ≤ (segB r a).val.1 ∧
        (segB r a).val.2 ≤ gridTime T m (r.val + 1) := by
      intro r a
      by_cases h : inB r
      · simp only [segB, dif_pos h]
        exact (a_wit r h.choose).2 _
      · exact Fin.elim0 (a.cast (dif_neg h))
    have hB_le_all : ∑ r ∈ B, ((d r.1) ^ p - τ) ≤
        ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |z.val j w (segB r i)| ^ exponent j := by
      have hmap : ∑ r ∈ B, ((d r.1) ^ p - τ) =
          ∑ r ∈ B.map ⟨Subtype.val, Subtype.val_injective⟩, ((d r) ^ p - τ) := by
        rw [Finset.sum_map]; rfl
      rw [hmap]
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun r => Finset.sum_nonneg fun _ _ =>
          Real.rpow_nonneg (abs_nonneg _) _)
      rcases Finset.mem_map.mp hr with ⟨⟨r', hr_act⟩, hrB, rfl⟩
      have hwp : wpOf r' hr_act = ⟨j, w⟩ := (Finset.mem_filter.mp hrB).2
      have hin : inB r' := ⟨hr_act, hwp⟩
      have hlt := (ha_wit r' hin.choose).le
      refine hlt.trans (le_of_eq ?_)
      have hwp' : wpOf r' hin.choose = ⟨j, w⟩ := hin.choose_spec
      set aw := a_wit r' hin.choose
      have hjw_eq : (⟨aw.1.1, aw.1.2.1⟩ : WordPair n p) = ⟨j, w⟩ := hwp'
      have hsum_cast : ∑ i : Fin aw.1.2.2.1, |z.val aw.1.1 aw.1.2.1 (aw.1.2.2.2.val i)| ^ exponent aw.1.1 =
          ∑ i : Fin aw.1.2.2.1, |z.val j w (aw.1.2.2.2.val i)| ^ exponent j := by
        rcases aw with ⟨⟨j', w', m', I'⟩, prop'⟩
        dsimp at hjw_eq ⊢
        cases hjw_eq
        rfl
      rw [hsum_cast]
      refine Fintype.sum_equiv (finCongr (dif_pos hin).symm)
        (fun i : Fin aw.1.2.2.1 => |z.val j w (aw.1.2.2.2.val i)| ^ exponent j)
        (fun i : Fin (lenB r') => |z.val j w (segB r' i)| ^ exponent j)
        fun i => ?_
      simp only [finCongr_apply, segB, dif_pos hin]
      exact congr_arg (fun idx => |z.val j w (aw.1.2.2.2.val idx)| ^ exponent j) (Fin.ext rfl)
    refine hB_le_all.trans ?_
    have hq_pos : 0 < exponent j := lt_of_lt_of_le zero_lt_one (exponent_one_le hp j)
    have h2q_le_2p : (2 : ℝ) ^ exponent j ≤ (2 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        unfold exponent; exact div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j.val]))
    calc ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |z.val j w (segB r i)| ^ exponent j
        ≤ ∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            (2 : ℝ) ^ p * (|z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j +
              |lift p T x₀ j w (segB r i)| ^ exponent j) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ => ?_
          have hsplit : z.val j w (segB r i) =
              (z.val j w (segB r i) - lift p T x₀ j w (segB r i)) + lift p T x₀ j w (segB r i) := by ring
          calc |z.val j w (segB r i)| ^ exponent j
              = |(z.val j w (segB r i) - lift p T x₀ j w (segB r i)) + lift p T x₀ j w (segB r i)| ^ exponent j := by
                rw [← hsplit]
            _ ≤ (2 : ℝ) ^ exponent j * (|z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j +
                |lift p T x₀ j w (segB r i)| ^ exponent j) := abs_add_rpow_le _ _ hq_pos
            _ ≤ _ := mul_le_mul_of_nonneg_right h2q_le_2p
                (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ = (2 : ℝ) ^ p * (∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            |z.val j w (segB r i) - lift p T x₀ j w (segB r i)| ^ exponent j) +
          (2 : ℝ) ^ p * (∑ r : Fin (m + 1), ∑ i : Fin (lenB r),
            |lift p T x₀ j w (segB r i)| ^ exponent j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ h2p_pos.le
            exact (join_all_cells_le hp hT hz0 hx0_fin m j w lenB segB hordB hcellB).trans
              (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) hz_x₀.le (by linarith))
          · apply mul_le_mul_of_nonneg_left _ h2p_pos.le
            calc ∑ r : Fin (m + 1), ∑ i : Fin (lenB r), |lift p T x₀ j w (segB r i)| ^ exponent j
                ≤ ∑ _ : Fin (m + 1), (C / ((m : ℝ) + 1)) ^ p := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  let t_r : TestOn n p T (gridTime T m r.val) (gridTime T m (r.val + 1)) :=
                    ⟨⟨j, w, lenB r, ⟨segB r, hordB r⟩⟩, hcellB r⟩
                  have h1 := sum_le_locDist_rpow hp hx0_fin h00 _ _ t_r
                  simp only [Pi.zero_apply, sub_zero] at h1
                  exact h1.trans (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) (hsmooth_cell r) (by linarith))
              _ = ((m : ℝ) + 1) * (C ^ p / ((m : ℝ) + 1) ^ p) := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
                  rw [Real.div_rpow hC_pos.le (by positivity)]
              _ ≤ C ^ p / ((m : ℝ) + 1) := by
                  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
                  have hpow2 : ((m : ℝ) + 1) ^ (2 : ℝ) ≤ ((m : ℝ) + 1) ^ p :=
                    Real.rpow_le_rpow_of_exponent_le hm1 hp2
                  rw [Real.rpow_two] at hpow2
                  have hpos_mp : (0 : ℝ) < ((m : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
                  rw [mul_div_assoc', div_le_div_iff₀ hpos_mp (by positivity)]
                  nlinarith [Real.rpow_pos_of_pos hC_pos p]
  have hpart_act : ∑ r ∈ S_act, ((d r) ^ p - τ) ≤
      (Fintype.card (WordPair n p) : ℝ) *
        ((2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) := by
    have hattach : ∑ r ∈ S_act, ((d r) ^ p - τ) = ∑ r ∈ S_act.attach, ((d r.1) ^ p - τ) :=
      (Finset.sum_attach S_act (fun r => (d r) ^ p - τ)).symm
    rw [hattach, ← Finset.sum_fiberwise_of_maps_to (g := fun r => wpOf r.1 r.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    calc ∑ jw ∈ (Finset.univ : Finset (WordPair n p)),
          ∑ r ∈ S_act.attach.filter (fun r => wpOf r.1 r.2 = jw), ((d r.1) ^ p - τ)
        ≤ ∑ _ ∈ (Finset.univ : Finset (WordPair n p)),
          ((2 : ℝ) ^ p * (2 * η) ^ p + (2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) :=
          Finset.sum_le_sum fun jw _ => hbucket_bound jw
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htotal_le : ∑ r : Fin (m + 1), (d r) ^ p ≤
      ((m : ℝ) + 1) * τ + ∑ r ∈ S_act, ((d r) ^ p - τ) := by
    have hpt : ∀ r : Fin (m + 1), (d r) ^ p ≤ τ + if r ∈ S_act then ((d r) ^ p - τ) else 0 := by
      intro r
      split_ifs with hr
      · linarith
      · have hle : (d r) ^ p ≤ τ := not_lt.mp (by simpa [S_act] using hr)
        linarith
    calc ∑ r : Fin (m + 1), (d r) ^ p
        ≤ ∑ r : Fin (m + 1), (τ + if r ∈ S_act then ((d r) ^ p - τ) else 0) :=
          Finset.sum_le_sum fun r _ => hpt r
      _ = ((m : ℝ) + 1) * τ + ∑ r ∈ S_act, ((d r) ^ p - τ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter]
          simp
  have ht1 : ((m : ℝ) + 1) * τ = σ / 3 := by
    dsimp [τ]
    have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm_ne]
  have ht2 : (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (2 * η) ^ p) < σ / 3 := by
    have h2η : (2 * η) ^ p = σ / (6 * F * (2 : ℝ) ^ p) := by
      dsimp [η]
      rw [mul_div_cancel₀ _ two_ne_zero,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    rw [h2η]
    have hcard_lt : (Fintype.card (WordPair n p) : ℝ) < F := by dsimp [F]; linarith
    calc (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (σ / (6 * F * (2 : ℝ) ^ p)))
        ≤ F * ((2 : ℝ) ^ p * (σ / (6 * F * (2 : ℝ) ^ p))) :=
          mul_le_mul_of_nonneg_right hcard_lt.le (by positivity)
      _ = σ / 6 := by
          have hFn : F ≠ 0 := hF_pos.ne'
          have h2n : (2 : ℝ) ^ p ≠ 0 := h2p_pos.ne'
          field_simp [hFn, h2n]
      _ < σ / 3 := by linarith
  have ht3 : (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) < σ / 3 := by
    have hmN : (6 * F * (2 : ℝ) ^ p * C ^ p / σ) < (m : ℝ) + 1 := by
      have h1 : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hcard_le : (Fintype.card (WordPair n p) : ℝ) ≤ F := by dsimp [F]; linarith
    calc (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)))
        ≤ F * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (F * (2 : ℝ) ^ p * C ^ p) / ((m : ℝ) + 1) := by ring
      _ ≤ σ / 6 := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := (div_lt_iff₀ hσ).mp hmN
          nlinarith
      _ < σ / 3 := by linarith
  calc ∑ r : Fin (m + 1), (d r) ^ p
      ≤ ((m : ℝ) + 1) * τ +
        ((Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (2 * η) ^ p) +
         (Fintype.card (WordPair n p) : ℝ) * ((2 : ℝ) ^ p * (C ^ p / ((m : ℝ) + 1)))) := by
        linarith [htotal_le, hpart_act]
    _ < σ / 3 + (σ / 3 + σ / 3) := by linarith [ht1, ht2, ht3]
    _ = σ := by ring

lemma holder3_finset {ι : Type*} (s : Finset ι) (u₁ u₂ u₃ : ι → ℝ)
    {θ₁ θ₂ θ₃ K₁ K₂ K₃ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hθ₃ : 0 ≤ θ₃) (hθ : θ₁ + θ₂ + θ₃ = 1)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hK₃ : 0 < K₃)
    (hu₁ : ∀ l ∈ s, 0 ≤ u₁ l) (hu₂ : ∀ l ∈ s, 0 ≤ u₂ l) (hu₃ : ∀ l ∈ s, 0 ≤ u₃ l)
    (hS₁ : ∑ l ∈ s, u₁ l ≤ K₁) (hS₂ : ∑ l ∈ s, u₂ l ≤ K₂) (hS₃ : ∑ l ∈ s, u₃ l ≤ K₃) :
    ∑ l ∈ s, (u₁ l) ^ θ₁ * (u₂ l) ^ θ₂ * (u₃ l) ^ θ₃ ≤
      K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃ := by
  set P := K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃
  have hP_pos : 0 < P := by dsimp [P]; positivity
  calc ∑ l ∈ s, (u₁ l) ^ θ₁ * (u₂ l) ^ θ₂ * (u₃ l) ^ θ₃
      = ∑ l ∈ s, P * ((u₁ l / K₁) ^ θ₁ * (u₂ l / K₂) ^ θ₂ * (u₃ l / K₃) ^ θ₃) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Real.div_rpow (hu₁ l hl) hK₁.le, Real.div_rpow (hu₂ l hl) hK₂.le,
          Real.div_rpow (hu₃ l hl) hK₃.le]
        dsimp [P]
        have h1 : K₁ ^ θ₁ ≠ 0 := (Real.rpow_pos_of_pos hK₁ _).ne'
        have h2 : K₂ ^ θ₂ ≠ 0 := (Real.rpow_pos_of_pos hK₂ _).ne'
        have h3 : K₃ ^ θ₃ ≠ 0 := (Real.rpow_pos_of_pos hK₃ _).ne'
        field_simp
    _ ≤ ∑ l ∈ s, P * (θ₁ * (u₁ l / K₁) + θ₂ * (u₂ l / K₂) + θ₃ * (u₃ l / K₃)) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ hP_pos.le
        exact Real.geom_mean_le_arith_mean3_weighted hθ₁ hθ₂ hθ₃
          (div_nonneg (hu₁ l hl) hK₁.le) (div_nonneg (hu₂ l hl) hK₂.le) (div_nonneg (hu₃ l hl) hK₃.le) hθ
    _ = P * (θ₁ * ((∑ l ∈ s, u₁ l) / K₁) + θ₂ * ((∑ l ∈ s, u₂ l) / K₂) + θ₃ * ((∑ l ∈ s, u₃ l) / K₃)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ P * (θ₁ * 1 + θ₂ * 1 + θ₃ * 1) := by
        apply mul_le_mul_of_nonneg_left _ hP_pos.le
        apply add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((div_le_one hK₁).mpr hS₁) hθ₁)
          (mul_le_mul_of_nonneg_left ((div_le_one hK₂).mpr hS₂) hθ₂))
          (mul_le_mul_of_nonneg_left ((div_le_one hK₃).mpr hS₃) hθ₃)
    _ = P := by rw [mul_one, mul_one, mul_one, hθ, mul_one]

/-- Helper: every segment I = (a, b) with no grid point in [a, b] lies strictly inside some cell r. -/
lemma segment_in_cell_of_no_grid {T : ℝ} (_hT : 0 < T) (m : ℕ) (I : Segment T)
    (hno : ∀ r : Fin (m + 2), ¬ (I.val.1 ≤ gridTime T m r.val ∧ gridTime T m r.val ≤ I.val.2)) :
    ∃ r : Fin (m + 1), gridTime T m r.val ≤ I.val.1 ∧ I.val.2 ≤ gridTime T m (r.val + 1) := by
  let below : Finset (Fin (m + 1)) :=
    Finset.univ.filter (fun r : Fin (m + 1) => gridTime T m r.val ≤ I.val.1)
  have hne : below.Nonempty := ⟨⟨0, Nat.zero_lt_succ m⟩, by
    simp [below, gridTime_zero, I.property.1]⟩
  let r₀ := below.max' hne
  have hr₀_lo : gridTime T m r₀.val ≤ I.val.1 := (Finset.mem_filter.mp (below.max'_mem hne)).2
  refine ⟨r₀, hr₀_lo, ?_⟩
  have ha_lt_next : I.val.1 < gridTime T m (r₀.val + 1) := by
    by_cases hlast : r₀.val + 1 = m + 1
    · rw [hlast, gridTime_last]
      exact lt_of_lt_of_le I.property.2.1 I.property.2.2
    · have hlt : r₀.val + 1 < m + 1 := by omega
      by_contra! hge
      have hmem : (⟨r₀.val + 1, hlt⟩ : Fin (m + 1)) ∈ below := by
        simp [below, hge]
      have hle_max := below.le_max' ⟨r₀.val + 1, hlt⟩ hmem
      have hval : r₀.val + 1 ≤ r₀.val := Fin.le_iff_val_le_val.mp hle_max
      omega
  by_contra! hb_gt
  exact hno ⟨r₀.val + 1, Nat.succ_lt_succ r₀.isLt⟩ ⟨ha_lt_next.le, hb_gt.le⟩

theorem geometric_sampled_exists (hp2 : 2 ≤ p) (hT : 0 < T) :
    let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T (by linarith) hT
    let read := geomRead (n := n) (p := p) hT
    let draw := geomDraw (n := n) (by linarith : 1 ≤ p) T
    (∀ x : Geometric n p T, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
        ∀ m ≥ N, ∀ z, @dist _ mInst.toDist z x < δ →
          @dist _ mInst.toDist (draw m (read m z)) x < ε) := by
  have hp : 1 ≤ p := by linarith
  let mInst : MetricSpace (Geometric n p T) := geometricMetric n p T hp hT
  let : MetricSpace (Geometric n p T) := mInst
  let : UniformSpace (Geometric n p T) := mInst.toUniformSpace
  let : TopologicalSpace (Geometric n p T) := mInst.toUniformSpace.toTopologicalSpace
  have hN2 : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hNpos : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
  obtain ⟨Cb, hCb1, hCb⟩ := exists_buildStep_var_const n ⌊p⌋₊
  dsimp only
  intro x ε hε
  let Z0 : Geometric n p T := zeroGeometric n p T hp
  let B : ℝ := 2 + dist x Z0
  have hBp_pos : 0 < B ^ p := Real.rpow_pos_of_pos (by dsimp [B]; have := dist_nonneg (x := x) (y := Z0); positivity) p
  let C_intra : ℝ := (2 : ℝ) ^ p * (1 + Cb ^ p)
  let M_pairs : ℝ := (((⌊p⌋₊ + 1) * (⌊p⌋₊ + 1) : ℕ) : ℝ)
  have hMp_pos : 0 < M_pairs := by dsimp [M_pairs]; positivity
  let C_cross : ℝ := (2 : ℝ) ^ p * (M_pairs ^ (p + 1)) * (2 : ℝ) ^ p * (B ^ p)
  have hCc_pos : 0 < C_cross := by dsimp [C_cross]; positivity
  let target_p : ℝ := (ε / 2) ^ p
  have htp_pos : 0 < target_p := Real.rpow_pos_of_pos (by linarith) p
  let K_target : ℝ := min 1 ((target_p / (4 * C_cross)) ^ (⌊p⌋₊ : ℝ))
  have hKt_pos : 0 < K_target := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos htp_pos (by positivity)) _)
  have hCi_pos : 0 < C_intra := by
    have : 0 ≤ Cb ^ p := Real.rpow_nonneg (zero_le_one.trans hCb1) p
    dsimp [C_intra]; positivity
  let σ : ℝ := min (target_p / (4 * C_intra)) (K_target / ((1 + Cb) ^ p))
  have hσ_pos : 0 < σ := by
    have : 0 < (1 + Cb) ^ p := Real.rpow_pos_of_pos (by linarith) p
    exact lt_min (div_pos htp_pos (by positivity)) (div_pos hKt_pos this)
  obtain ⟨δ₀, hδ₀_pos, N, hcell_small⟩ := cell_locDist_sum_small hp2 hT x hσ_pos
  let δ : ℝ := min 1 (min (ε / 2) δ₀)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by linarith) hδ₀_pos)
  refine ⟨δ, hδ_pos, N, fun m hm z hzx => ?_⟩
  have hzx_1 : dist z x < 1 := lt_of_lt_of_le hzx (min_le_left _ _)
  have hzx_ε2 : dist z x < ε / 2 := lt_of_lt_of_le hzx ((min_le_right _ _).trans (min_le_left _ _))
  have hzx_δ₀ : dist z x < δ₀ := lt_of_lt_of_le hzx ((min_le_right _ _).trans (min_le_right _ _))
  let Z : Geometric n p T := geomDraw (n := n) hp T m (geomRead hT m z)
  suffices hZz : dist Z z ≤ ε / 2 by
    calc dist Z x ≤ dist Z z + dist z x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hZz hzx_ε2
      _ = ε := by ring
  rw [← locDist_zero_T_geometric hp hT Z z]
  refine locDist_le_of_sum_le hp 0 T Z.val z.val (by linarith) fun a => ?_
  let j := a.1.1
  let w := a.1.2.1
  let k := j.val + 1
  let q := exponent j
  have hq1 : 1 ≤ q := exponent_one_le hp j
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hq_le_p : q ≤ p := by
    dsimp [q, exponent]; exact div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j.val])
  have h2q_le_2p : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le_p
  let L := a.1.2.2.1
  let I := a.1.2.2.2.val
  have hI_ord := a.1.2.2.2.property
  have hz0 := geometric_finite hp hT z
  have hZ0_fin := geometric_finite hp hT Z
  have h00 := variationEDist_zero_self (n := n) (T := T) hp
  have hz_B : locDist 0 T z.val 0 ≤ B := by
    have hzZ0 : locDist 0 T z.val 0 = dist z Z0 := locDist_zero_T_geometric hp hT z Z0
    rw [hzZ0]
    have := dist_triangle z x Z0
    dsimp [B]; linarith [hzx_1.le]
  let dz : Fin (m + 1) → ℝ := fun r => locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) z.val 0
  let dZ : Fin (m + 1) → ℝ := fun r => locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) Z.val 0
  have hdZ_le : ∀ r, dZ r ≤ Cb * dz r := fun r => draw_read_cell_locDist_le hp hT hCb m r z
  have hSm_lt : ∑ r : Fin (m + 1), (dz r) ^ p < σ := hcell_small m hm z hzx_δ₀
  let gridPts : Fin L → Finset (Fin (m + 2)) := fun l =>
    Finset.univ.filter (fun r : Fin (m + 2) => (I l).val.1 ≤ gridTime T m r.val ∧ gridTime T m r.val ≤ (I l).val.2)
  let S_cross : Finset (Fin L) := Finset.univ.filter (fun l => (gridPts l).Nonempty)
  let S_intra : Finset (Fin L) := Finset.univ.filter (fun l => ¬ (gridPts l).Nonempty)
  let f_diff : Fin L → ℝ := fun l => |Z.val j w (I l) - z.val j w (I l)| ^ q
  have hsplit_L : ∑ l : Fin L, f_diff l = ∑ l ∈ S_intra, f_diff l + ∑ l ∈ S_cross, f_diff l := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => (gridPts l).Nonempty)]
    ring
  have hintra_le : ∑ l ∈ S_intra, f_diff l ≤ target_p / 2 := by
    have hex_cell : ∀ l : Fin L, l ∈ S_intra →
        ∃ r : Fin (m + 1), gridTime T m r.val ≤ (I l).val.1 ∧ (I l).val.2 ≤ gridTime T m (r.val + 1) := by
      intro l hl
      have hemp : ¬ (gridPts l).Nonempty := (Finset.mem_filter.mp hl).2
      refine segment_in_cell_of_no_grid hT m (I l) fun r hr => hemp ⟨r, ?_⟩
      simp [gridPts, hr]
    choose cellOf hcellOf using hex_cell
    have hattach : ∑ l ∈ S_intra, f_diff l = ∑ l ∈ S_intra.attach, f_diff l.1 :=
      (Finset.sum_attach S_intra f_diff).symm
    rw [hattach, ← Finset.sum_fiberwise_of_maps_to (g := fun l => cellOf l.1 l.2)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hper_cell : ∀ r : Fin (m + 1),
        ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1 ≤
          (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) := by
      intro r
      let Sr : Finset (Fin L) := (S_intra.attach.filter (fun l => cellOf l.1 l.2 = r)).map
        ⟨Subtype.val, Subtype.val_injective⟩
      have hmap : ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1 =
          ∑ l ∈ Sr, f_diff l := by rw [Finset.sum_map]; rfl
      rw [hmap]
      have hSr_cell : ∀ l ∈ Sr, gridTime T m r.val ≤ (I l).val.1 ∧ (I l).val.2 ≤ gridTime T m (r.val + 1) := by
        intro l hl
        rcases Finset.mem_map.mp hl with ⟨⟨l', hl_in⟩, hl_filt, rfl⟩
        have heq_r : cellOf l' hl_in = r := (Finset.mem_filter.mp hl_filt).2
        rw [← heq_r]; exact hcellOf l' hl_in
      calc ∑ l ∈ Sr, |Z.val j w (I l) - z.val j w (I l)| ^ q
          ≤ ∑ l ∈ Sr, (2 : ℝ) ^ p * (|Z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q +
              |z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q) := by
            refine Finset.sum_le_sum fun l _ => ?_
            simp only [Pi.zero_apply, sub_zero]
            have h1 : |Z.val j w (I l) - z.val j w (I l)| ^ q =
                |Z.val j w (I l) + (- z.val j w (I l))| ^ q := by ring_nf
            rw [h1]
            refine (abs_add_rpow_le _ _ hq_pos).trans ?_
            rw [abs_neg]
            exact mul_le_mul_of_nonneg_right h2q_le_2p
              (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
        _ = (2 : ℝ) ^ p * ((∑ l ∈ Sr, |Z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q) +
              (∑ l ∈ Sr, |z.val j w (I l) - (0 : Increments n p T) j w (I l)| ^ q)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (sum_subpartition_le hp hZ0_fin h00 j w I hI_ord Sr hSr_cell)
                (sum_subpartition_le hp hz0 h00 j w I hI_ord Sr hSr_cell))
              (by positivity)
    calc ∑ r : Fin (m + 1), ∑ l ∈ S_intra.attach.filter (fun l => cellOf l.1 l.2 = r), f_diff l.1
        ≤ ∑ r : Fin (m + 1), (2 : ℝ) ^ p * ((dZ r) ^ p + (dz r) ^ p) :=
          Finset.sum_le_sum fun r _ => hper_cell r
      _ ≤ ∑ r : Fin (m + 1), (2 : ℝ) ^ p * (Cb ^ p * (dz r) ^ p + (dz r) ^ p) := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
          rw [← Real.mul_rpow (zero_le_one.trans hCb1) (locDist_nonneg _ _ _ _)]
          exact Real.rpow_le_rpow (locDist_nonneg _ _ _ _) (hdZ_le r) (by linarith)
      _ = C_intra * ∑ r : Fin (m + 1), (dz r) ^ p := by
          dsimp [C_intra]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ C_intra * (target_p / (4 * C_intra)) :=
          mul_le_mul_of_nonneg_left (hSm_lt.le.trans (min_le_left _ _)) hCi_pos.le
      _ = target_p / 4 := mul_div_cancel_factor C_intra target_p 4 hCi_pos.ne'
      _ ≤ target_p / 2 := by linarith
  have hcross_le : ∑ l ∈ S_cross, f_diff l ≤ target_p / 2 := by
    let wl := List.ofFn w
    have hwl : wl.length = k := List.length_ofFn
    have hk_le_N : k ≤ ⌊p⌋₊ := j.isLt
    let uIdx : ∀ l ∈ S_cross, Fin (m + 2) := fun l hl =>
      (gridPts l).min' (Finset.mem_filter.mp hl).2
    let vIdx : ∀ l ∈ S_cross, Fin (m + 2) := fun l hl =>
      (gridPts l).max' (Finset.mem_filter.mp hl).2
    let uTime : ∀ l ∈ S_cross, ℝ := fun l hl => gridTime T m (uIdx l hl).val
    let vTime : ∀ l ∈ S_cross, ℝ := fun l hl => gridTime T m (vIdx l hl).val
    have huv_idx : ∀ l (hl : l ∈ S_cross), uIdx l hl ≤ vIdx l hl := fun l hl =>
      (gridPts l).min'_le _ ((gridPts l).max'_mem _)
    have huv_bounds : ∀ l (hl : l ∈ S_cross),
        (I l).val.1 ≤ uTime l hl ∧ uTime l hl ≤ vTime l hl ∧ vTime l hl ≤ (I l).val.2 := by
      intro l hl
      have hu := (Finset.mem_filter.mp ((gridPts l).min'_mem (Finset.mem_filter.mp hl).2)).2
      have hv := (Finset.mem_filter.mp ((gridPts l).max'_mem (Finset.mem_filter.mp hl).2)).2
      exact ⟨hu.1, gridTime_mono hT m (huv_idx l hl), hv.2⟩
    have hleft_cell : ∀ l (hl : l ∈ S_cross), (I l).val.1 < uTime l hl →
        0 < (uIdx l hl).val ∧
        gridTime T m ((uIdx l hl).val - 1) < (I l).val.1 ∧
        uTime l hl = gridTime T m (((uIdx l hl).val - 1) + 1) := by
      intro l hl hlt
      have hpos : 0 < (uIdx l hl).val := by
        by_contra! h0
        have heq0 : (uIdx l hl).val = 0 := by omega
        dsimp [uTime] at hlt
        rw [heq0, gridTime_zero] at hlt
        linarith [(I l).property.1]
      refine ⟨hpos, ?_, ?_⟩
      · let prev : Fin (m + 2) := ⟨(uIdx l hl).val - 1, by omega⟩
        have hnot : prev ∉ gridPts l := fun hmem => by
          have hle := (gridPts l).min'_le prev hmem
          have hval : (uIdx l hl).val ≤ (uIdx l hl).val - 1 := Fin.le_iff_val_le_val.mp hle
          omega
        have hprev_le_b : gridTime T m prev.val ≤ (I l).val.2 :=
          (gridTime_mono hT m (show prev.val ≤ (uIdx l hl).val by dsimp [prev]; omega)).trans
            ((huv_bounds l hl).2.1.trans (huv_bounds l hl).2.2)
        by_contra! hge
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge, hprev_le_b⟩)
      · dsimp [uTime]; congr 1; omega
    have hright_cell : ∀ l (hl : l ∈ S_cross), vTime l hl < (I l).val.2 →
        (vIdx l hl).val < m + 1 ∧
        (I l).val.2 < gridTime T m ((vIdx l hl).val + 1) := by
      intro l hl hlt
      have hlt_m : (vIdx l hl).val < m + 1 := by
        by_contra! hge
        have heqm : (vIdx l hl).val = m + 1 := by omega
        dsimp [vTime] at hlt
        rw [heqm, gridTime_last] at hlt
        linarith [(I l).property.2.2]
      refine ⟨hlt_m, ?_⟩
      let nxt : Fin (m + 2) := ⟨(vIdx l hl).val + 1, Nat.succ_lt_succ hlt_m⟩
      have hnot : nxt ∉ gridPts l := fun hmem => by
        have hle := (gridPts l).le_max' nxt hmem
        have hval : (vIdx l hl).val + 1 ≤ (vIdx l hl).val := Fin.le_iff_val_le_val.mp hle
        omega
      have ha_le_nxt : (I l).val.1 ≤ gridTime T m nxt.val :=
        (huv_bounds l hl).1.trans ((huv_bounds l hl).2.1.trans
          (gridTime_mono hT m (Nat.le_succ _)))
      by_contra! hge
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le_nxt, hge⟩)
    let Pairs : Finset (ℕ × ℕ) :=
      ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
        (fun ac => ac.1 + ac.2 ≤ k ∧ (0 < ac.1 ∨ 0 < ac.2)))
    have hPairs_card : (Pairs.card : ℝ) ≤ M_pairs := by
      have hle : Pairs.card ≤ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card :=
        Finset.card_filter_le _ _
      simp only [Finset.card_product, Finset.card_range] at hle
      have hk1 : k + 1 ≤ ⌊p⌋₊ + 1 := Nat.succ_le_succ hk_le_N
      have hmul : (k + 1) * (k + 1) ≤ (⌊p⌋₊ + 1) * (⌊p⌋₊ + 1) := Nat.mul_le_mul hk1 hk1
      dsimp [M_pairs]
      exact_mod_cast hle.trans hmul
    have hchen3_diff : ∀ l (hl : l ∈ S_cross),
        Z.val j w (I l) - z.val j w (I l) =
        ∑ ac ∈ Pairs,
          let i₁ := ac.1; let i₃ := ac.2; let i₂ := k - i₁ - i₃
          let w₁ := wl.take i₁
          let w₂ := (wl.drop i₁).take i₂
          let w₃ := (wl.drop i₁).drop i₂
          (incTAlg Z.val (I l).val.1 (uTime l hl) w₁ *
            incTAlg z.val (uTime l hl) (vTime l hl) w₂ *
            incTAlg Z.val (vTime l hl) (I l).val.2 w₃ -
           incTAlg z.val (I l).val.1 (uTime l hl) w₁ *
            incTAlg z.val (uTime l hl) (vTime l hl) w₂ *
            incTAlg z.val (vTime l hl) (I l).val.2 w₃) := by
      intro l hl
      have hb := huv_bounds l hl
      have ha0 := (I l).property.1
      have hbT := (I l).property.2.2
      have expand3 : ∀ W : Geometric n p T,
          W.val j w (I l) =
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            incTAlg W.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
            incTAlg W.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
            incTAlg W.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) := by
        intro W
        rw [← incTAlg_ofFn W.val j w (I l)]
        change incTAlg W.val (I l).val.1 (I l).val.2 wl = _
        rw [geometric_chen hp hT W ha0 hb.1 (hb.2.1.trans hb.2.2) hbT wl (by rw [hwl]; exact hk_le_N)]
        simp only [tMul, hwl]
        have hinner : ∀ i₁ ∈ Finset.range (k + 1),
            incTAlg W.val (I l).val.1 (uTime l hl) (wl.take i₁) *
              incTAlg W.val (uTime l hl) (I l).val.2 (wl.drop i₁) =
            ∑ i₃ ∈ (Finset.range (k + 1)).filter (fun i₃ => i₁ + i₃ ≤ k),
              incTAlg W.val (I l).val.1 (uTime l hl) (wl.take i₁) *
              incTAlg W.val (uTime l hl) (vTime l hl) ((wl.drop i₁).take (k - i₁ - i₃)) *
              incTAlg W.val (vTime l hl) (I l).val.2 ((wl.drop i₁).drop (k - i₁ - i₃)) := by
          intro i₁ hi₁
          have hi₁_le : i₁ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
          have hdl : (wl.drop i₁).length = k - i₁ := by simp [hwl]
          rw [geometric_chen hp hT W (ha0.trans hb.1) hb.2.1 hb.2.2 hbT (wl.drop i₁) (by omega)]
          simp only [tMul, hdl, Finset.mul_sum]
          refine Finset.sum_bij (fun i₂ _ => k - i₁ - i₂) ?_ ?_ ?_ ?_
          · intro i₂ hi₂
            have := Finset.mem_range.mp hi₂
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ heq
            have := Finset.mem_range.mp ha₁; have := Finset.mem_range.mp ha₂; omega
          · intro i₃ hi₃
            simp only [Finset.mem_filter, Finset.mem_range] at hi₃
            exact ⟨k - i₁ - i₃, Finset.mem_range.mpr (by omega), by omega⟩
          · intro i₂ hi₂
            have hi₂_le : i₂ ≤ k - i₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
            have hsub_eq : k - i₁ - (k - i₁ - i₂) = i₂ := by omega
            rw [hsub_eq]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_filter]
      rw [expand3 Z, expand3 z, ← Finset.sum_sub_distrib]
      have hmid_eq : ∀ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
          incTAlg Z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) =
          incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) := by
        intro ac _
        exact draw_read_grid_eq hp hT m z (huv_idx l hl)
          (Nat.le_of_lt_succ (vIdx l hl).isLt) _ (by simp [hwl]; omega)
      have hcongr_all :
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            (incTAlg Z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg Z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))) =
          ∑ ac ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun ac => ac.1 + ac.2 ≤ k),
            (incTAlg Z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l).val.1 (uTime l hl) (wl.take ac.1) *
              incTAlg z.val (uTime l hl) (vTime l hl) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l hl) (I l).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))) := by
        refine Finset.sum_congr rfl fun ac hac => by rw [hmid_eq ac hac]
      rw [hcongr_all]
      symm
      refine Finset.sum_subset (fun ac hac => by
        simp only [Finset.mem_filter, Pairs] at hac ⊢
        exact ⟨hac.1, hac.2.1⟩) fun ac hac hnot => ?_
      simp only [Finset.mem_filter, Pairs] at hac hnot
      have hno_pos : ¬ (0 < ac.1 ∨ 0 < ac.2) := fun h => hnot ⟨hac.1, hac.2, h⟩
      have h00_ac : ac.1 = 0 ∧ ac.2 = 0 := by omega
      rcases ac with ⟨i₁, i₃⟩
      rcases h00_ac with ⟨rfl, rfl⟩
      have hdrop_nil : wl.drop k = [] := by simp [hwl]
      simp [hdrop_nil, incTAlg_nil]
    have hattach_c : ∑ l ∈ S_cross, f_diff l = ∑ l ∈ S_cross.attach, f_diff l.1 :=
      (Finset.sum_attach S_cross f_diff).symm
    rw [hattach_c]
    have hMp_rpow : (Pairs.card : ℝ) ^ q ≤ M_pairs ^ p := by
      calc (Pairs.card : ℝ) ^ q
          ≤ M_pairs ^ q := Real.rpow_le_rpow (Nat.cast_nonneg _) hPairs_card hq_pos.le
        _ ≤ M_pairs ^ p := Real.rpow_le_rpow_of_exponent_le
            (by dsimp [M_pairs]; exact_mod_cast (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _) : 1 ≤ (⌊p⌋₊ + 1) * (⌊p⌋₊ + 1)))
            hq_le_p
    let K_bnd : ℝ := ((1 + Cb) ^ p) * σ
    have hKbnd_pos : 0 < K_bnd := mul_pos (Real.rpow_pos_of_pos (by linarith) p) hσ_pos
    have hKbnd_le_Kt : K_bnd ≤ K_target := by
      dsimp [K_bnd]
      have h1 : σ ≤ K_target / ((1 + Cb) ^ p) := min_le_right _ _
      have hpos1 : 0 < (1 + Cb) ^ p := Real.rpow_pos_of_pos (by linarith) p
      calc ((1 + Cb) ^ p) * σ ≤ ((1 + Cb) ^ p) * (K_target / ((1 + Cb) ^ p)) :=
            mul_le_mul_of_nonneg_left h1 hpos1.le
        _ = K_target := mul_div_cancel₀ _ hpos1.ne'
    have hKbnd_le1 : K_bnd ≤ 1 := hKbnd_le_Kt.trans (min_le_left _ _)
    let μ : Fin (m + 1) → ℝ := fun r => dZ r + dz r
    have hμ_sum : ∑ r : Fin (m + 1), (μ r) ^ p ≤ K_bnd := by
      calc ∑ r : Fin (m + 1), (dZ r + dz r) ^ p
          ≤ ∑ r : Fin (m + 1), ((1 + Cb) * dz r) ^ p := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine Real.rpow_le_rpow (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) ?_ (by linarith)
            linarith [hdZ_le r]
        _ = ((1 + Cb) ^ p) * ∑ r : Fin (m + 1), (dz r) ^ p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ =>
              Real.mul_rpow (by linarith) (locDist_nonneg _ _ _ _)
        _ ≤ K_bnd := mul_le_mul_of_nonneg_left hSm_lt.le (Real.rpow_nonneg (by linarith) p)
    have hsingle_pair : ∀ (W : Geometric n p T) (hW_fin : variationEDist W.val 0 ≠ ⊤)
        (hW_μ : ∀ r : Fin (m + 1), locDist (gridTime T m r.val) (gridTime T m (r.val + 1)) W.val 0 ≤ μ r)
        (ac : ℕ × ℕ) (hac : ac ∈ Pairs),
        let i₁ := ac.1; let i₃ := ac.2; let i₂ := k - i₁ - i₃
        let w₁ := wl.take i₁
        let w₂ := (wl.drop i₁).take i₂
        let w₃ := (wl.drop i₁).drop i₂
        ∑ l ∈ S_cross.attach,
          |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁ *
            incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂ *
            incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ q ≤
          K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p) := by
      intro W hW_fin hW_μ ⟨i₁, i₃⟩ hac
      dsimp only
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Pairs] at hac
      have hi_sum : i₁ + (k - i₁ - i₃) + i₃ = k := by omega
      let i₂ := k - i₁ - i₃
      let w₁ := wl.take i₁
      let w₂ := (wl.drop i₁).take i₂
      let w₃ := (wl.drop i₁).drop i₂
      have hw1_len : w₁.length = i₁ := by simp [w₁, hwl]; omega
      have hw2_len : w₂.length = i₂ := by simp [w₂, hwl, i₂]
      have hw3_len : w₃.length = i₃ := by simp [w₃, hwl, i₂]; omega
      let θ₁ : ℝ := (i₁ : ℝ) / (k : ℝ)
      let θ₂ : ℝ := (i₂ : ℝ) / (k : ℝ)
      let θ₃ : ℝ := (i₃ : ℝ) / (k : ℝ)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
      have hθ₁ : 0 ≤ θ₁ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ₂ : 0 ≤ θ₂ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ₃ : 0 ≤ θ₃ := div_nonneg (Nat.cast_nonneg _) hk_pos.le
      have hθ_sum : θ₁ + θ₂ + θ₃ = 1 := by
        dsimp [θ₁, θ₂, θ₃]
        rw [← add_div, ← add_div, div_eq_one_iff_eq hk_pos.ne']
        exact_mod_cast hi_sum
      let U₁ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₁ = 0 then 0 else |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
      let U₂ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₂ = 0 then 0 else |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ))
      let U₃ : {l // l ∈ S_cross} → ℝ := fun l =>
        if i₃ = 0 then 0 else |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
      let K₁ : ℝ := if i₁ = 0 then 1 else K_bnd
      let K₂ : ℝ := if i₂ = 0 then 1 else B ^ p
      let K₃ : ℝ := if i₃ = 0 then 1 else K_bnd
      have hterm_eq : ∀ l : {l // l ∈ S_cross},
          |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁ *
            incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂ *
            incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ q =
          (U₁ l) ^ θ₁ * (U₂ l) ^ θ₂ * (U₃ l) ^ θ₃ := by
        intro l
        rw [abs_mul, abs_mul, Real.mul_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
          Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
        congr 1; congr 1
        · by_cases h1 : i₁ = 0
          · have hnil : w₁ = [] := List.eq_nil_of_length_eq_zero (hw1_len.trans h1)
            subst h1; simp [U₁, θ₁, hnil, incTAlg_nil]
          · have hi1_pos : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
            simp only [U₁, if_neg h1, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₁, q, exponent, k]; push_cast; field_simp
        · by_cases h2 : i₂ = 0
          · have hnil : w₂ = [] := List.eq_nil_of_length_eq_zero (hw2_len.trans h2)
            simp [U₂, θ₂, h2, hnil, incTAlg_nil]
          · have hi2_pos : (0 : ℝ) < (i₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
            simp only [U₂, if_neg h2, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₂, q, exponent, k]; push_cast; field_simp
        · by_cases h3 : i₃ = 0
          · have hnil : w₃ = [] := List.eq_nil_of_length_eq_zero (hw3_len.trans h3)
            subst h3; simp [U₃, θ₃, hnil, incTAlg_nil]
          · have hi3_pos : (0 : ℝ) < (i₃ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
            simp only [U₃, if_neg h3, ← Real.rpow_mul (abs_nonneg _)]
            congr 1; dsimp [θ₃, q, exponent, k]; push_cast; field_simp
      refine (le_of_eq (Finset.sum_congr rfl fun l _ => hterm_eq l)).trans ?_
      have hSU₁ : ∑ l ∈ S_cross.attach, U₁ l ≤ K₁ := by
        by_cases h1 : i₁ = 0
        · simp [U₁, K₁, h1]
        · simp only [U₁, K₁, if_neg h1]
          have hi1_1 : 1 ≤ i₁ := Nat.one_le_iff_ne_zero.mpr h1
          have hi1_pos_r : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h1)
          let S₁ := S_cross.attach.filter (fun l => (I l.1).val.1 < uTime l.1 l.2)
          have hfilter1 : ∑ l ∈ S_cross.attach, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) =
              ∑ l ∈ S₁, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hge : uTime l.1 l.2 ≤ (I l.1).val.1 := not_lt.mp (by simpa [S₁] using hnot)
            have heq_t : (I l.1).val.1 = uTime l.1 l.2 := le_antisymm (huv_bounds l.1 l.2).1 hge
            have hwn : w₁ ≠ [] := by intro h; rw [h] at hw1_len; simp at hw1_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi1_pos_r).ne']
          rw [hfilter1]
          let cL : ∀ l ∈ S₁, Fin (m + 1) := fun l hl =>
            have hlt := (Finset.mem_filter.mp hl).2
            have hpos := (hleft_cell l.1 l.2 hlt).1
            ⟨(uIdx l.1 l.2).val - 1, by have := (uIdx l.1 l.2).isLt; omega⟩
          have hcL_inj : ∀ a (ha : a ∈ S₁) b (hb : b ∈ S₁), cL a ha = cL b hb → a = b := by
            intro a ha b hb heq
            have ha_lt := (Finset.mem_filter.mp ha).2
            have hb_lt := (Finset.mem_filter.mp hb).2
            have ha_c := hleft_cell a.1 a.2 ha_lt
            have hb_c := hleft_cell b.1 b.2 hb_lt
            rcases lt_trichotomy a.1 b.1 with hlt | heq_v | hgt
            · have hord_ab := hI_ord a.1 b.1 hlt
              have hu_le_b : uTime a.1 a.2 ≤ (I a.1).val.2 :=
                (huv_bounds a.1 a.2).2.1.trans (huv_bounds a.1 a.2).2.2
              have heq_idx : (uIdx a.1 a.2).val - 1 = (uIdx b.1 b.2).val - 1 := congr_arg Fin.val heq
              have hu_eq : uTime a.1 a.2 = uTime b.1 b.2 := by
                rw [ha_c.2.2, hb_c.2.2, heq_idx]
              have hbad : uTime b.1 b.2 ≤ (I b.1).val.1 := by linarith
              linarith
            · exact Subtype.ext heq_v
            · have hord_ba := hI_ord b.1 a.1 hgt
              have hu_le_b : uTime b.1 b.2 ≤ (I b.1).val.2 :=
                (huv_bounds b.1 b.2).2.1.trans (huv_bounds b.1 b.2).2.2
              have heq_idx : (uIdx a.1 a.2).val - 1 = (uIdx b.1 b.2).val - 1 := congr_arg Fin.val heq
              have hu_eq : uTime a.1 a.2 = uTime b.1 b.2 := by
                rw [ha_c.2.2, hb_c.2.2, heq_idx]
              linarith
          have hterm1 : ∀ l (hl : l ∈ S₁),
              |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ)) ≤ (μ (cL l hl)) ^ p := by
            intro l hl
            have hlt := (Finset.mem_filter.mp hl).2
            have hc := hleft_cell l.1 l.2 hlt
            let r := cL l hl
            have hr_lo : gridTime T m r.val ≤ (I l.1).val.1 := hc.2.1.le
            have hr_hi : uTime l.1 l.2 ≤ gridTime T m (r.val + 1) := le_of_eq hc.2.2
            have hseg_r := (cellSeg hT m r).property
            have hsub := incTAlg_sub_le_locDist hp hW_fin h00 hseg_r.1 hr_lo hlt.le hr_hi hseg_r.2.2
              w₁ (by rw [hw1_len]; exact hi1_1) (by rw [hw1_len]; omega)
            have hwn : w₁ ≠ [] := by intro h; rw [h] at hw1_len; simp at hw1_len; omega
            have h0 : incTAlg (0 : Increments n p T) (I l.1).val.1 (uTime l.1 l.2) w₁ = 0 := by
              simp only [incTAlg, dif_neg hwn]; split_ifs <;> rfl
            rw [h0, sub_zero, hw1_len] at hsub
            calc |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
                ≤ ((μ r) ^ i₁) ^ (p / (i₁ : ℝ)) :=
                  Real.rpow_le_rpow (abs_nonneg _)
                    (hsub.trans (pow_le_pow_left₀ (locDist_nonneg _ _ _ _) (hW_μ r) i₁)) (by positivity)
              _ = (μ r) ^ p := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)),
                    mul_div_cancel₀ _ hi1_pos_r.ne']
          calc ∑ l ∈ S₁, |incTAlg W.val (I l.1).val.1 (uTime l.1 l.2) w₁| ^ (p / (i₁ : ℝ))
              = ∑ l ∈ S₁.attach, |incTAlg W.val (I l.1.1).val.1 (uTime l.1.1 l.1.2) w₁| ^ (p / (i₁ : ℝ)) :=
                (Finset.sum_attach S₁ _).symm
            _ ≤ ∑ l ∈ S₁.attach, (μ (cL l.1 l.2)) ^ p :=
                Finset.sum_le_sum fun l _ => hterm1 l.1 l.2
            _ ≤ ∑ r : Fin (m + 1), (μ r) ^ p := by
                let g1 : {l // l ∈ S₁} → Fin (m + 1) := fun l => cL l.1 l.2
                have hg1_inj : Set.InjOn g1 (S₁.attach : Set {l // l ∈ S₁}) := by
                  intro x _ y _ heq
                  exact Subtype.ext (hcL_inj x.1 x.2 y.1 y.2 heq)
                exact (le_of_eq (Finset.sum_image (f := fun r => (μ r) ^ p) hg1_inj).symm).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun r =>
                    Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) p)
            _ ≤ K_bnd := hμ_sum
      have hSU₂ : ∑ l ∈ S_cross.attach, U₂ l ≤ K₂ := by
        by_cases h2 : i₂ = 0
        · simp [U₂, K₂, h2]
        · simp only [U₂, K₂, if_neg h2]
          have hi2_1 : 1 ≤ i₂ := Nat.one_le_iff_ne_zero.mpr h2
          have hi2_pos_r : (0 : ℝ) < (i₂ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h2)
          have hi2_lt : i₂ - 1 < ⌊p⌋₊ := by omega
          let j₂ : Fin ⌊p⌋₊ := ⟨i₂ - 1, hi2_lt⟩
          have hw2_eq : w₂.length = j₂.val + 1 := by dsimp [j₂]; omega
          let f₂ : Fin (j₂.val + 1) → Fin n := listToFin w₂ hw2_eq
          let S₂ := S_cross.attach.filter (fun l => uTime l.1 l.2 < vTime l.1 l.2)
          have hfilter2 : ∑ l ∈ S_cross.attach, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) =
              ∑ l ∈ S₂, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hge : vTime l.1 l.2 ≤ uTime l.1 l.2 := not_lt.mp (by simpa [S₂] using hnot)
            have heq_t : uTime l.1 l.2 = vTime l.1 l.2 := le_antisymm (huv_bounds l.1 l.2).2.1 hge
            have hwn : w₂ ≠ [] := by intro h; rw [h] at hw2_len; simp at hw2_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi2_pos_r).ne']
          rw [hfilter2]
          let e₂ := S₂.orderEmbOfFin rfl
          let midSeg : Fin S₂.card → Segment T := fun s =>
            let l := e₂ s
            have hlt : uTime l.1 l.2 < vTime l.1 l.2 := (Finset.mem_filter.mp (S₂.orderEmbOfFin_mem rfl s)).2
            have hb := huv_bounds l.1 l.2
            ⟨(uTime l.1 l.2, vTime l.1 l.2), ⟨(I l.1).property.1.trans hb.1, hlt, hb.2.2.trans (I l.1).property.2.2⟩⟩
          have hmid_ord : ∀ s₁ s₂ : Fin S₂.card, s₁ < s₂ → (midSeg s₁).val.2 ≤ (midSeg s₂).val.1 := by
            intro s₁ s₂ hlt
            have hl_lt : (e₂ s₁).1 < (e₂ s₂).1 := e₂.strictMono hlt
            exact ((huv_bounds (e₂ s₁).1 (e₂ s₁).2).2.2).trans
              ((hI_ord (e₂ s₁).1 (e₂ s₂).1 hl_lt).trans (huv_bounds (e₂ s₂).1 (e₂ s₂).2).1)
          let midTest : TestOn n p T 0 T :=
            ⟨⟨j₂, f₂, S₂.card, ⟨midSeg, hmid_ord⟩⟩, fun s => ⟨(midSeg s).property.1, (midSeg s).property.2.2⟩⟩
          have htest_bd := sum_le_locDist_rpow hp hz0 h00 0 T midTest
          simp only [Pi.zero_apply, sub_zero] at htest_bd
          have hsum_eq : ∑ l ∈ S₂, |incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) w₂| ^ (p / (i₂ : ℝ)) =
              ∑ s : Fin S₂.card, |z.val j₂ f₂ (midSeg s)| ^ exponent j₂ := by
            rw [← Finset.sum_coe_sort S₂]
            refine Fintype.sum_equiv (S₂.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
            let s : Fin S₂.card := (S₂.orderIsoOfFin rfl).symm x
            have hs_eq : e₂ s = x.1 := congr_arg Subtype.val ((S₂.orderIsoOfFin rfl).apply_symm_apply x)
            have hof := incTAlg_ofFn z.val j₂ f₂ (midSeg s)
            have hfn_eq : List.ofFn f₂ = w₂ := ofFn_listToFin w₂ hw2_eq
            have hexp_eq : exponent j₂ = p / (i₂ : ℝ) := by
              unfold exponent; congr 1
              have : j₂.val + 1 = i₂ := by dsimp [j₂]; omega
              exact_mod_cast this
            rw [hfn_eq] at hof
            have hmid_val : (midSeg s).val = (uTime x.1.1 x.1.2, vTime x.1.1 x.1.2) := by
              dsimp [midSeg]; rw [hs_eq]
            change |incTAlg z.val (uTime x.1.1 x.1.2) (vTime x.1.1 x.1.2) w₂| ^ (p / (i₂ : ℝ)) =
              |z.val j₂ f₂ (midSeg s)| ^ exponent j₂
            rw [← hof, hexp_eq, hmid_val]
          rw [hsum_eq]
          exact htest_bd.trans (Real.rpow_le_rpow (locDist_nonneg _ _ _ _) hz_B (by linarith))
      have hSU₃ : ∑ l ∈ S_cross.attach, U₃ l ≤ K₃ := by
        by_cases h3 : i₃ = 0
        · simp [U₃, K₃, h3]
        · simp only [U₃, K₃, if_neg h3]
          have hi3_1 : 1 ≤ i₃ := Nat.one_le_iff_ne_zero.mpr h3
          have hi3_pos_r : (0 : ℝ) < (i₃ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h3)
          let S₃ := S_cross.attach.filter (fun l => vTime l.1 l.2 < (I l.1).val.2)
          have hfilter3 : ∑ l ∈ S_cross.attach, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) =
              ∑ l ∈ S₃, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hnot => ?_
            have hle : (I l.1).val.2 ≤ vTime l.1 l.2 := not_lt.mp (by simpa [S₃] using hnot)
            have heq_t : vTime l.1 l.2 = (I l.1).val.2 := le_antisymm (huv_bounds l.1 l.2).2.2 hle
            have hwn : w₃ ≠ [] := by intro h; rw [h] at hw3_len; simp at hw3_len; omega
            rw [heq_t, incTAlg_self, tOne, if_neg hwn, abs_zero,
              Real.zero_rpow (div_pos (by linarith) hi3_pos_r).ne']
          rw [hfilter3]
          let cR : ∀ l ∈ S₃, Fin (m + 1) := fun l hl =>
            have hlt := (Finset.mem_filter.mp hl).2
            ⟨(vIdx l.1 l.2).val, (hright_cell l.1 l.2 hlt).1⟩
          have hcR_inj : ∀ a (ha : a ∈ S₃) b (hb : b ∈ S₃), cR a ha = cR b hb → a = b := by
            intro a ha b hb heq
            have ha_lt := (Finset.mem_filter.mp ha).2
            have hb_lt := (Finset.mem_filter.mp hb).2
            have heq_idx : (vIdx a.1 a.2).val = (vIdx b.1 b.2).val := by
              simpa only [cR] using congr_arg (@Fin.val (m + 1)) heq
            have hv_eq : vTime a.1 a.2 = vTime b.1 b.2 := by dsimp [vTime]; rw [heq_idx]
            rcases lt_trichotomy a.1 b.1 with hlt | heq_v | hgt
            · have hord_ab := hI_ord a.1 b.1 hlt
              have ha_le_v : (I b.1).val.1 ≤ vTime b.1 b.2 :=
                (huv_bounds b.1 b.2).1.trans (huv_bounds b.1 b.2).2.1
              linarith
            · exact Subtype.ext heq_v
            · have hord_ba := hI_ord b.1 a.1 hgt
              have hb_le_v : (I a.1).val.1 ≤ vTime a.1 a.2 :=
                (huv_bounds a.1 a.2).1.trans (huv_bounds a.1 a.2).2.1
              linarith
          have hterm3 : ∀ l (hl : l ∈ S₃),
              |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ)) ≤ (μ (cR l hl)) ^ p := by
            intro l hl
            have hlt := (Finset.mem_filter.mp hl).2
            have hc := hright_cell l.1 l.2 hlt
            let r := cR l hl
            have hr_lo : gridTime T m r.val ≤ vTime l.1 l.2 := le_rfl
            have hr_hi : (I l.1).val.2 ≤ gridTime T m (r.val + 1) := hc.2.le
            have hseg_r := (cellSeg hT m r).property
            have hsub := incTAlg_sub_le_locDist hp hW_fin h00 hseg_r.1 hr_lo hlt.le hr_hi hseg_r.2.2
              w₃ (by rw [hw3_len]; exact hi3_1) (by rw [hw3_len]; omega)
            have hwn : w₃ ≠ [] := by intro h; rw [h] at hw3_len; simp at hw3_len; omega
            have h0 : incTAlg (0 : Increments n p T) (vTime l.1 l.2) (I l.1).val.2 w₃ = 0 := by
              simp only [incTAlg, dif_neg hwn]; split_ifs <;> rfl
            rw [h0, sub_zero, hw3_len] at hsub
            calc |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
                ≤ ((μ r) ^ i₃) ^ (p / (i₃ : ℝ)) :=
                  Real.rpow_le_rpow (abs_nonneg _)
                    (hsub.trans (pow_le_pow_left₀ (locDist_nonneg _ _ _ _) (hW_μ r) i₃)) (by positivity)
              _ = (μ r) ^ p := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)),
                    mul_div_cancel₀ _ hi3_pos_r.ne']
          calc ∑ l ∈ S₃, |incTAlg W.val (vTime l.1 l.2) (I l.1).val.2 w₃| ^ (p / (i₃ : ℝ))
              = ∑ l ∈ S₃.attach, |incTAlg W.val (vTime l.1.1 l.1.2) (I l.1.1).val.2 w₃| ^ (p / (i₃ : ℝ)) :=
                (Finset.sum_attach S₃ _).symm
            _ ≤ ∑ l ∈ S₃.attach, (μ (cR l.1 l.2)) ^ p :=
                Finset.sum_le_sum fun l _ => hterm3 l.1 l.2
            _ ≤ ∑ r : Fin (m + 1), (μ r) ^ p := by
                let g3 : {l // l ∈ S₃} → Fin (m + 1) := fun l => cR l.1 l.2
                have hg3_inj : Set.InjOn g3 (S₃.attach : Set {l // l ∈ S₃}) := by
                  intro x _ y _ heq
                  exact Subtype.ext (hcR_inj x.1 x.2 y.1 y.2 heq)
                exact (le_of_eq (Finset.sum_image (f := fun r => (μ r) ^ p) hg3_inj).symm).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun r =>
                    Real.rpow_nonneg (add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)) p)
            _ ≤ K_bnd := hμ_sum
      have hK1_pos : 0 < K₁ := by dsimp [K₁]; split_ifs <;> positivity
      have hK2_pos : 0 < K₂ := by dsimp [K₂]; split_ifs <;> positivity
      have hK3_pos : 0 < K₃ := by dsimp [K₃]; split_ifs <;> positivity
      have hU1_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₁ l := fun l _ => by
        dsimp [U₁]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      have hU2_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₂ l := fun l _ => by
        dsimp [U₂]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      have hU3_nn : ∀ l ∈ S_cross.attach, 0 ≤ U₃ l := fun l _ => by
        dsimp [U₃]
        split_ifs
        · exact le_rfl
        · exact Real.rpow_nonneg (abs_nonneg _) _
      refine (holder3_finset S_cross.attach U₁ U₂ U₃ hθ₁ hθ₂ hθ₃ hθ_sum
        hK1_pos hK2_pos hK3_pos hU1_nn hU2_nn hU3_nn hSU₁ hSU₂ hSU₃).trans ?_
      have hK2_le : K₂ ^ θ₂ ≤ B ^ p := by
        have hBp1 : 1 ≤ B ^ p :=
          Real.one_le_rpow (by dsimp [B]; have := dist_nonneg (x := x) (y := Z0); linarith) (by linarith)
        dsimp [K₂]
        split_ifs with h2
        · rw [Real.one_rpow]; exact hBp1
        · have hθ2_le1 : θ₂ ≤ 1 := by linarith
          calc (B ^ p) ^ θ₂ ≤ (B ^ p) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hBp1 hθ2_le1
            _ = B ^ p := Real.rpow_one _
      have hK13_eq : K₁ ^ θ₁ * K₃ ^ θ₃ = K_bnd ^ (θ₁ + θ₃) := by
        dsimp [K₁, K₃]
        by_cases h1 : i₁ = 0 <;> by_cases h3 : i₃ = 0
        · exfalso; rcases hac.2.2 with h | h <;> omega
        · simp [θ₁, h1, h3]
        · simp [θ₃, h1, h3]
        · simp only [if_neg h1, if_neg h3, Real.rpow_add hKbnd_pos]
      have hθ13_ge : 1 / (⌊p⌋₊ : ℝ) ≤ θ₁ + θ₃ := by
        have h13 : (1 : ℝ) ≤ (i₁ : ℝ) + (i₃ : ℝ) := by
          have : 1 ≤ i₁ + i₃ := by rcases hac.2.2 with h | h <;> omega
          exact_mod_cast this
        have hkN : (k : ℝ) ≤ (⌊p⌋₊ : ℝ) := by exact_mod_cast hk_le_N
        calc 1 / (⌊p⌋₊ : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk_pos hkN
          _ ≤ ((i₁ : ℝ) + (i₃ : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right h13 hk_pos.le
          _ = θ₁ + θ₃ := by dsimp [θ₁, θ₃]; ring
      have hK13_le : K₁ ^ θ₁ * K₃ ^ θ₃ ≤ K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by
        rw [hK13_eq]
        exact Real.rpow_le_rpow_of_exponent_ge hKbnd_pos hKbnd_le1 hθ13_ge
      calc K₁ ^ θ₁ * K₂ ^ θ₂ * K₃ ^ θ₃
          = (K₁ ^ θ₁ * K₃ ^ θ₃) * K₂ ^ θ₂ := by ring
        _ ≤ K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p) :=
            mul_le_mul hK13_le hK2_le (Real.rpow_nonneg hK2_pos.le _) (Real.rpow_nonneg hKbnd_pos.le _)
    calc ∑ l ∈ S_cross.attach, f_diff l.1
        ≤ ∑ l ∈ S_cross.attach,
            (M_pairs ^ p) *
              ∑ ac ∈ Pairs,
                |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                  incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                  incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
                 incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                  incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                  incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q := by
          refine Finset.sum_le_sum fun l _ => ?_
          dsimp [f_diff]
          rw [hchen3_diff l.1 l.2]
          exact (abs_sum_rpow_le Pairs _ hq_pos).trans
            (mul_le_mul_of_nonneg_right hMp_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      _ = (M_pairs ^ p) * ∑ ac ∈ Pairs, ∑ l ∈ S_cross.attach,
            |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
              incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2)) -
             incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
              incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
              incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (M_pairs ^ p) * ∑ ac ∈ Pairs,
            (2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun ac hac => ?_
          calc ∑ l ∈ S_cross.attach, _
              ≤ ∑ l ∈ S_cross.attach, (2 : ℝ) ^ p *
                  (|incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q +
                   |incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q) := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hsub_add : ∀ u v : ℝ, |u - v| ^ q = |u + (-v)| ^ q := fun u v => by ring_nf
                rw [hsub_add]
                refine (abs_add_rpow_le _ _ hq_pos).trans ?_
                rw [abs_neg]
                exact mul_le_mul_of_nonneg_right h2q_le_2p
                  (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
            _ = (2 : ℝ) ^ p *
                  ((∑ l ∈ S_cross.attach, |incTAlg Z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg Z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q) +
                   (∑ l ∈ S_cross.attach, |incTAlg z.val (I l.1).val.1 (uTime l.1 l.2) (wl.take ac.1) *
                      incTAlg z.val (uTime l.1 l.2) (vTime l.1 l.2) ((wl.drop ac.1).take (k - ac.1 - ac.2)) *
                      incTAlg z.val (vTime l.1 l.2) (I l.1).val.2 ((wl.drop ac.1).drop (k - ac.1 - ac.2))| ^ q)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ (2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have h1 := hsingle_pair Z hZ0_fin (fun r => le_add_of_nonneg_right (locDist_nonneg _ _ _ _)) ac hac
                have h2 := hsingle_pair z hz0 (fun r => le_add_of_nonneg_left (locDist_nonneg _ _ _ _)) ac hac
                linarith
      _ ≤ C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have h2_le_2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
          have hMp_mul : (M_pairs ^ p) * (Pairs.card : ℝ) ≤ M_pairs ^ (p + 1) := by
            rw [Real.rpow_add hMp_pos, Real.rpow_one]
            exact mul_le_mul_of_nonneg_left hPairs_card (by positivity)
          have h1 : (M_pairs ^ p) * ((Pairs.card : ℝ) * ((2 : ℝ) ^ p * (2 * (K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) * (B ^ p))))) =
              ((M_pairs ^ p) * (Pairs.card : ℝ)) * ((2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))) := by ring
          rw [h1]
          have h2 : (2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) ≤
              (2 : ℝ) ^ p * (2 : ℝ) ^ p * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2_le_2p (Real.rpow_nonneg zero_le_two p))
                hBp_pos.le)
              (Real.rpow_nonneg hKbnd_pos.le _)
          calc ((M_pairs ^ p) * (Pairs.card : ℝ)) * ((2 : ℝ) ^ p * 2 * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)))
              ≤ (M_pairs ^ (p + 1)) * ((2 : ℝ) ^ p * (2 : ℝ) ^ p * (B ^ p) * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))) :=
                mul_le_mul hMp_mul h2 (by positivity) (by positivity)
            _ = C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) := by dsimp [C_cross]; ring
      _ ≤ target_p / 2 := by
          have hK_pow : K_bnd ^ (1 / (⌊p⌋₊ : ℝ)) ≤ target_p / (4 * C_cross) := by
            calc K_bnd ^ (1 / (⌊p⌋₊ : ℝ))
                ≤ ((target_p / (4 * C_cross)) ^ (⌊p⌋₊ : ℝ)) ^ (1 / (⌊p⌋₊ : ℝ)) :=
                  Real.rpow_le_rpow hKbnd_pos.le (hKbnd_le_Kt.trans (min_le_right _ _)) (by positivity)
              _ = target_p / (4 * C_cross) := by
                  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hNpos.ne', Real.rpow_one]
          calc C_cross * K_bnd ^ (1 / (⌊p⌋₊ : ℝ))
              ≤ C_cross * (target_p / (4 * C_cross)) := mul_le_mul_of_nonneg_left hK_pow hCc_pos.le
            _ = target_p / 4 := mul_div_cancel_factor C_cross target_p 4 hCc_pos.ne'
            _ ≤ target_p / 2 := by linarith
  calc ∑ l : Fin L, f_diff l
      = ∑ l ∈ S_intra, f_diff l + ∑ l ∈ S_cross, f_diff l := hsplit_L
    _ ≤ target_p / 2 + target_p / 2 := add_le_add hintra_le hcross_le
    _ = (ε / 2) ^ p := by dsimp [target_p]; ring

end SampledConstruction
end
end AnalyticCore

open OMA.S_mo_337031_c2 OMA.P_mo_337031_c2 RoughAlg AnalyticCore
open scoped ContDiff Topology
open Filter Set

namespace SmoothApprox
noncomputable section

variable {n : ℕ} {p T : ℝ}

def velocities (n : ℕ) (T : ℝ) : Submodule ℝ C(Icc (0 : ℝ) T, Fin n → ℝ) where
  carrier := Set.range (derivativeData n T)
  zero_mem' := by
    refine ⟨⟨fun _ _ => 0, fun _ => contDiff_const⟩, ?_⟩
    ext t i
    change deriv (fun _ : ℝ => (0 : ℝ)) t.val = 0
    exact deriv_const _ _
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    refine ⟨⟨fun i => x.val i + y.val i, fun i => (x.property i).add (y.property i)⟩, ?_⟩
    ext t i
    exact deriv_add ((x.property i).differentiable (by simp) t.val)
      ((y.property i).differentiable (by simp) t.val)
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    refine ⟨⟨fun i => a • x.val i, fun i => (x.property i).const_smul a⟩, ?_⟩
    ext t i
    exact deriv_const_smul a ((x.property i).differentiable (by simp) t.val)

abbrev V (n : ℕ) (T : ℝ) := ↥(velocities n T)

def path (a : V n T) : SmoothPaths n := Classical.choose a.property

lemma path_deriv (a : V n T) (i : Fin n) (t : Icc (0 : ℝ) T) :
    deriv ((path a).val i) t.val = a.val t i := by
  have h : derivativeData n T (path a) = a.val := Classical.choose_spec a.property
  exact congrArg (fun f : C(Icc (0 : ℝ) T, Fin n → ℝ) => f t i) h

def realize (hp : 1 ≤ p) (a : V n T) : Geometric n p T :=
  smoothToGeometric hp (path a)

lemma realize_cont (hp : 1 ≤ p) (hT : 0 < T) :
    @Continuous (V n T) (Geometric n p T) inferInstance
      (geometricMetric n p T hp hT).toUniformSpace.toTopologicalSpace (realize hp) := by
  refine cont_comp_explicit _ (smoothPathTopology n T) _ (f := path)
    (continuous_smoothToGeometric_metric hp hT) ?_
  apply continuous_induced_rng.mpr
  have eq : derivativeData n T ∘ path = fun a : V n T => a.val :=
    funext fun a => Classical.choose_spec a.property
  rw [eq]
  exact continuous_subtype_val

lemma same_lift (x y : SmoothPaths n) (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n)
    (I : Segment T) (h : ∀ i t, t ∈ Icc I.val.1 I.val.2 →
      deriv (x.val i) t = deriv (y.val i) t) :
    lift p T x.val j w I = lift p T y.val j w I := by
  simp only [lift, coord_eq_lcoord]
  exact lcoord_deriv_congr x.property y.property I.property.2.1.le h _
    _ _ (left_mem_Icc.mpr I.property.2.1.le) (right_mem_Icc.mpr I.property.2.1.le)

def speed (x : SmoothPaths n) (T : ℝ) : V n T := ⟨derivativeData n T x, x, rfl⟩

lemma realize_speed (hp : 1 ≤ p) (x : SmoothPaths n) :
    realize hp (speed x T) = (smoothToGeometric hp x : Geometric n p T) := by
  apply Subtype.ext
  funext j w I
  apply same_lift (path (speed x T)) x
  intro i t ht
  exact path_deriv (speed x T) i ⟨t,I.property.1.trans ht.1,ht.2.trans I.property.2.2⟩

def anti (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0 : ℝ)..t, f u

lemma primitive (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (anti f) ∧ deriv (anti f) = f := by
  have hd (t : ℝ) : HasDerivAt (anti f) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have he : deriv (anti f) = f := funext fun t => (hd t).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, he.symm ▸ hf⟩, he⟩

def weight (c d r : ℝ) := Real.smoothTransition ((r-c)/d)

def mixed (a b : V n T) (c d : ℝ) (i : Fin n) (r : ℝ) := weight c d r * deriv ((path a).val i) r +
    (1 - weight c d r) * deriv ((path b).val i) r

lemma mixed_smooth (a b : V n T) (c d : ℝ) (i : Fin n) : ContDiff ℝ ∞ (mixed a b c d i) := by
  have hw : ContDiff ℝ ∞ (weight c d) :=
    smoothTransition_smooth.comp ((contDiff_id.sub contDiff_const).div_const d)
  exact (hw.mul (contDiff_infty_iff_deriv.mp ((path a).property i)).2).add
      ((contDiff_const.sub hw).mul (contDiff_infty_iff_deriv.mp ((path b).property i)).2)

def mix (a b : V n T) (c d : ℝ) : V n T :=
  speed ⟨fun i => anti (mixed a b c d i), fun i => (primitive _ (mixed_smooth a b c d i)).1⟩ T

lemma mix_apply (a b : V n T) (c d : ℝ) (r : Icc (0 : ℝ) T) (i : Fin n) :
    (mix a b c d).val r i = weight c d r.val * a.val r i +
      (1 - weight c d r.val) * b.val r i := by
  change deriv (anti (mixed a b c d i)) r.val = _
  rw [(primitive _ (mixed_smooth a b c d i)).2, mixed, path_deriv, path_deriv]

def width (a b : V n T) (m : ℕ) : ℝ :=
  (1 / ((m : ℝ) + 1)) / ((n : ℝ) * (‖a‖ + ‖b‖) + 1)

lemma width_pos (a b : V n T) (m : ℕ) : 0 < width a b m := by
  unfold width
  positivity

def switch (a b : V n T) (m : ℕ) (s : ℝ) : V n T :=
  mix a b (s * (T + width a b m) - width a b m) (width a b m)

lemma switch_zero (a b : V n T) (m : ℕ) : switch a b m 0 = a := by
  ext r i
  unfold switch
  rw [mix_apply, weight, Real.smoothTransition.one_of_one_le
    ((one_le_div (width_pos a b m)).mpr (by linarith [r.property.1]))]
  ring

lemma switch_one (a b : V n T) (m : ℕ) : switch a b m 1 = b := by
  ext r i
  unfold switch
  rw [mix_apply, weight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith [r.property.2]) (width_pos a b m).le)]
  ring

lemma switch_cont {X : Type} [TopologicalSpace X] {a b : X → V n T} {s : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) (m : ℕ) :
    Continuous (fun x => switch (a x) (b x) m (s x)) := by
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous fun z : X × Icc (0 : ℝ) T =>
    (switch (a z.1) (b z.1) m (s z.1)).val z.2 i
  unfold switch
  simp_rw [mix_apply]
  have hd : Continuous fun z : X × Icc (0 : ℝ) T => width (a z.1) (b z.1) m := by
    unfold width
    refine continuous_const.div ?_ (fun _ => by positivity)
    fun_prop
  have hw : Continuous fun z : X × Icc (0 : ℝ) T =>
      weight (s z.1 * (T + width (a z.1) (b z.1) m) - width (a z.1) (b z.1) m)
        (width (a z.1) (b z.1) m) z.2.val :=
    smoothTransition_smooth.continuous.comp
      (((continuous_subtype_val.comp continuous_snd).sub
        (((hs.comp continuous_fst).mul (continuous_const.add hd)).sub hd)).div hd
        (fun _ => (width_pos _ _ _).ne'))
  exact (hw.mul ((continuous_apply i).comp
    ((continuous_subtype_val.comp (ha.comp continuous_fst)).eval continuous_snd))).add
      ((continuous_const.sub hw).mul ((continuous_apply i).comp
        ((continuous_subtype_val.comp (hb.comp continuous_fst)).eval continuous_snd)))

lemma patch_small (hp2 : 2 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Z : Geometric n p T) (u c v : ℝ), 0 ≤ u → u ≤ c → c ≤ v → v ≤ T →
      locDist u c Z.val X.val < δ → locDist c v Z.val X.val < δ →
      locDist u v Z.val X.val < ε := by
  have hp : 1 ≤ p := by linarith
  let B := locDist 0 T X.val 0
  let q := 1 / (⌊p⌋₊ : ℝ)
  have hn : 2 ≤ ⌊p⌋₊ := Nat.le_floor hp2
  have hq : 0 < q := by
    have ht : (0 : ℝ) < ⌊p⌋₊ := by exact_mod_cast (show 0 < ⌊p⌋₊ by omega)
    unfold q
    positivity
  let K := 3 * ((⌊p⌋₊ : ℝ) + 1)
  let F (r : ℝ) := K * (1 + 4 * B + 2 * r) * r ^ q
  have cf : Continuous F := by
    unfold F
    fun_prop (disch := positivity)
  have hf : F 0 < ε := by simp [F, Real.zero_rpow hq.ne', hε]
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (cf.continuousAt.eventually (gt_mem_nhds hf))
  refine ⟨d/2,half_pos hd,?_⟩
  intro Z u c v hu huc hcv hv hl hr
  have hZ := geometric_finite hp hT Z
  have hX := geometric_finite hp hT X
  have h0 := variationEDist_zero_self (n := n) (T := T) hp
  have h := cutSplice_bound_simplified hp2 hZ hX hZ hX hu huc hcv hv
  dsimp only at h
  rw [cutSpliceInc_self hp hT Z (hu.trans huc) (hcv.trans hv),
      cutSpliceInc_self hp hT X (hu.trans huc) (hcv.trans hv)] at h
  let r := locDist c v Z.val X.val + locDist u c Z.val X.val
  have hr0 : 0 ≤ r := add_nonneg (locDist_nonneg _ _ _ _) (locDist_nonneg _ _ _ _)
  have hrd : r < d := by unfold r; linarith
  have hF : F r < ε := hd' (show r ∈ Metric.ball (0 : ℝ) d by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact hrd)
  refine lt_of_le_of_lt (h.trans ?_) hF
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0 q)
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ K by unfold K; positivity)
  unfold r B
  linarith only [locDist_triangle hp hZ hX h0 u c, locDist_triangle hp hZ hX h0 c v,
    locDist_mono hp hX h0 hu (hcv.trans hv), locDist_mono hp hX h0 (hu.trans huc) hv]

lemma speed_bound (a : V n T) (i : Fin n) (r : Icc (0 : ℝ) T) :
    |a.val r i| ≤ ‖a‖ :=
  (norm_le_pi_norm (a.val r) i).trans (a.val.norm_coe_le_norm r)

lemma local_zero (hp : 1 ≤ p) (a : V n T) {u v C : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ T) (hC : 0 ≤ C) (h : ∀ i r, |a.val r i| ≤ C) :
    locDist u v (realize hp a).val 0 ≤ (n : ℝ) * C * (v-u) := by
  refine (locDist_lift_le_pathVar1 hp (path a).property huv).trans
    (pathVar1_le_bound (path a).property huv hC ?_)
  intro i t ht
  let r : Icc (0 : ℝ) T := ⟨t, hu.trans ht.1, ht.2.trans hv⟩
  change |deriv ((path a).val i) r.val| ≤ C
  rw [path_deriv]
  exact h i r

lemma same_local (hp : 1 ≤ p) (a b : V n T) (X : Geometric n p T) (u v : ℝ)
    (h : u < v → ∀ r : Icc (0 : ℝ) T, u ≤ r.val → r.val ≤ v → ∀ i, a.val r i = b.val r i) :
    locDist u v (realize hp a).val X.val = locDist u v (realize hp b).val X.val := by
  refine locDist_congr_on ?_ (by intros; rfl)
  intro j w I hu hv
  apply same_lift (path a) (path b)
  intro i t ht
  let r : Icc (0 : ℝ) T := ⟨t,I.property.1.trans ht.1,ht.2.trans I.property.2.2⟩
  exact (path_deriv a i r).trans ((h (hu.trans_lt (I.property.2.1.trans_le hv)) r
    (hu.trans ht.1) (ht.2.trans hv) i).trans (path_deriv b i r).symm)

lemma switch_small (hp2 : 2 ≤ p) (hT : 0 < T) (X : Geometric n p T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a b : V n T) (m : ℕ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      1 / ((m : ℝ) + 1) < δ →
      locDist 0 T (realize (by linarith : 1 ≤ p) a).val X.val < δ →
      locDist 0 T (realize (by linarith : 1 ≤ p) b).val X.val < δ →
      locDist 0 T (realize (by linarith : 1 ≤ p) (switch a b m s)).val X.val < ε := by
  have hp : 1 ≤ p := by linarith
  obtain ⟨d,hd,h⟩ := patch_small hp2 hT X hε
  obtain ⟨e,he,k⟩ := patch_small hp2 hT X hd
  refine ⟨min d (e/3),lt_min hd (by positivity),?_⟩
  intro a b m s hs hm ha hb
  let w := width a b m
  let c := s * (T+w) - w
  let u := max 0 c
  let v := min T (c+w)
  let z := mix a b c w
  have hw : 0 < w := width_pos a b m
  have hc : c ≤ T := by unfold c; nlinarith [hs.2]
  have hu : 0 ≤ u := le_max_left _ _
  have hv : v ≤ T := min_le_left _ _
  have huv : u ≤ v := by
    have hc' : 0 ≤ c+w := by unfold c; nlinarith [hs.1]
    exact max_le (le_min hT.le hc') (le_min hc (le_add_of_nonneg_right hw.le))
  have hX := geometric_finite hp hT X
  have hA := geometric_finite hp hT (realize hp a)
  have hB := geometric_finite hp hT (realize hp b)
  have hZ := geometric_finite hp hT (realize hp z)
  apply h (realize hp z) 0 u T le_rfl hu (huv.trans hv) le_rfl
  · rw [same_local hp z b X 0 u (by
      intro h0 r _ hr i
      have hu' : u = c := max_eq_right (le_of_not_ge fun h' =>
        h0.ne (max_eq_left h').symm)
      rw [hu'] at hr
      unfold z
      rw [mix_apply, weight, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hw.le)]
      ring)]
    exact (locDist_mono hp hB hX le_rfl (huv.trans hv)).trans_lt (hb.trans_le (min_le_left _ _))
  apply k (realize hp z) u v T hu huv hv le_rfl
  · let C := ‖a‖ + ‖b‖
    have hC : 0 ≤ C := by unfold C; positivity
    have hcst : (n : ℝ) * C * (v-u) < e/3 := by
      have hlen : v-u ≤ w := by
        linarith only [show v ≤ c+w from min_le_right _ _, show c ≤ u from le_max_right _ _]
      calc
        _ ≤ (n : ℝ) * C * w := mul_le_mul_of_nonneg_left hlen (by positivity)
        _ ≤ ((n : ℝ) * C + 1) * w := by linarith
        _ = 1 / ((m : ℝ) + 1) := mul_div_cancel₀ _ (by positivity : (n : ℝ) * C + 1 ≠ 0)
        _ < e/3 := hm.trans_le (min_le_right _ _)
    have hz : locDist u v (realize hp z).val 0 < e/3 := by
      refine lt_of_le_of_lt (local_zero hp z hu huv hv hC ?_) hcst
      intro i r
      unfold z
      rw [mix_apply]
      have hn : 0 ≤ weight c w r.val := Real.smoothTransition.nonneg _
      have hl : weight c w r.val ≤ 1 := Real.smoothTransition.le_one _
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (sub_nonneg.mpr hl)]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hl).trans (speed_bound a i r))
        ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hn)).trans (speed_bound b i r))
    have ha0 := lt_of_le_of_lt (local_zero hp a hu huv hv hC
      (fun i r => (speed_bound a i r).trans (le_add_of_nonneg_right (norm_nonneg b)))) hcst
    have ha' := (locDist_mono hp hA hX hu hv).trans_lt (ha.trans_le (min_le_right _ _))
    have h0 := variationEDist_zero_self (n := n) (T := T) hp
    have hza := locDist_triangle hp hZ h0 hA u v
    rw [locDist_comm hp u v 0 (realize hp a).val] at hza
    linarith only [locDist_triangle hp hZ hA hX u v, hza, hz, ha0, ha']
  · rw [same_local hp z a X v T (by
      intro h0 r hr _ i
      have hv' : v = c+w := min_eq_right (le_of_not_ge fun h' =>
        h0.ne (min_eq_left h'))
      rw [hv'] at hr
      unfold z
      rw [mix_apply, weight, Real.smoothTransition.one_of_one_le
        ((one_le_div hw).mpr (by linarith))]
      ring)]
    exact (locDist_mono hp hA hX (hu.trans huv) le_rfl).trans_lt
      (ha.trans_le ((min_le_right d (e/3)).trans (by linarith)))

lemma glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (r : X → ℝ) (hr : Continuous r) (hr0 : ∀ x, 0 ≤ r x)
    (P : ℕ → X → ℝ → Y)
    (hc : ∀ m, Continuous (fun x => P m x (r x - m)))
    (he : ∀ m x, P m x 1 = P (m+1) x 0) :
    Continuous (fun x => P ⌊r x⌋₊ x (r x - ↑⌊r x⌋₊)) := by
  let f (x : X) := P ⌊r x⌋₊ x (r x - ↑⌊r x⌋₊)
  have on (m : ℕ) : ContinuousOn f {x | (m : ℝ) ≤ r x ∧ r x ≤ (m : ℝ) + 1} := by
    apply (hc m).continuousOn.congr
    intro x hx
    change (m : ℝ) ≤ r x ∧ r x ≤ (m : ℝ) + 1 at hx
    change P ⌊r x⌋₊ x (r x - ↑⌊r x⌋₊) = P m x (r x - m)
    rcases hx.2.eq_or_lt with e|e
    · rw [e, ← Nat.cast_add_one, Nat.floor_natCast, sub_self, Nat.cast_add_one,
        add_sub_cancel_left, he]
    · rw [(Nat.floor_eq_iff (hr0 x)).mpr ⟨hx.1,e⟩]
  have seg (m : ℕ) : ContinuousOn f {x | r x ≤ (m : ℝ)} := by
    induction m with
    | zero =>
      apply (on 0).mono
      intro x hx
      simp only [mem_ofPred_eq,Nat.cast_zero] at hx ⊢
      exact ⟨hr0 x,by linarith⟩
    | succ m ih =>
      have H := ih.union_of_isClosed (on m) (isClosed_le hr continuous_const)
        ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))
      apply H.mono
      intro x hx
      simp only [mem_ofPred_eq,Nat.cast_succ,mem_union] at hx ⊢
      exact (le_total (r x) (m : ℝ)).imp_right fun h => ⟨h,hx⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨m,hm⟩ := exists_nat_gt (r x)
  exact (seg m).continuousAt (hr.continuousAt.eventually (gt_mem_nhds hm) |>.mono
    fun _ h => le_of_lt h)

abbrev Ray := Set.Ioi (0 : ℝ)

lemma fill {X : Type} [MetricSpace X] (A : X × Ray → X) (hc : Continuous A)
    (h : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ z : X × Ray, dist z.1 x < δ → N ≤ ⌊z.2.val⁻¹⌋₊ → dist (A z) x < ε) :
    ∃ H : C(X × ℝ,X), (∀ x, H (x,0) = x) ∧
      ∀ x t (ht : 0 < t), H (x,t) = A (x,⟨t,ht⟩) := by
  let H (z : X × ℝ) := if ht : 0 < z.2 then A (z.1,⟨z.2,ht⟩) else z.1
  have cH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,t⟩
    by_cases ht : 0 < t
    · let U : Set (X × ℝ) := {z | 0 < z.2}
      have hu : IsOpen U := isOpen_lt continuous_const continuous_snd
      have hh : ContinuousOn H U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have he : U.domRestrict H = fun z : U => A (z.val.1,⟨z.val.2,z.property⟩) := by
          funext z
          exact dif_pos z.property
        rw [he]
        exact hc.comp ((continuous_subtype_val.fst).prodMk
          ((continuous_subtype_val.snd).subtype_mk _))
      exact hh.continuousAt (hu.mem_nhds (show (x,t) ∈ U from ht))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,N,hN⟩ := h x ε hε
    have ht' : t < 1 / ((N : ℝ)+1) := (not_lt.mp ht).trans_lt (by positivity)
    have hfst : ∀ᶠ z : X × ℝ in 𝓝 (x,t), dist z.1 x < min δ ε :=
      (continuous_fst.dist (continuous_const (y := x))).continuousAt
        (x := (x,t)) |>.eventually (gt_mem_nhds (by simpa using lt_min hδ hε :
          dist (x,t).1 x < min δ ε))
    have hsnd : ∀ᶠ z : X × ℝ in 𝓝 (x,t), z.2 < 1 / ((N : ℝ)+1) :=
      continuous_snd.continuousAt.eventually (gt_mem_nhds ht')
    filter_upwards [hfst,hsnd] with z hz hz'
    have hx : H (x,t) = x := dif_neg ht
    rw [hx]
    unfold H
    split_ifs with hpos
    · apply hN (z.1,⟨z.2,hpos⟩) (lt_min_iff.mp hz).1
      apply Nat.le_floor
      change (N : ℝ) ≤ z.2⁻¹
      rw [← one_div, le_div_iff₀ hpos]
      nlinarith [(lt_div_iff₀ (show 0 < (N : ℝ)+1 by positivity)).mp hz']
    · exact (lt_min_iff.mp hz).2
  exact ⟨⟨H,cH⟩,fun _ => dif_neg (lt_irrefl _),fun _ _ ht => dif_pos ht⟩

lemma result (n : ℕ) (p T : ℝ) (hp2 : 2 ≤ p) (hT : 0 < T) :
    let G := Geometric n p T
    let _top : TopologicalSpace G := variationTopology n p T
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
      (f : C(W,G)) (g : C(G × Ray,W)) (h : C(G × ℝ,G)),
        (∀ v, ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ (f v).val = lift p T x) ∧
        (∀ x, h (x,0) = x) ∧ ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩)) := by
  have hp : 1 ≤ p := by linarith
  rw [← geometricMetric_top_eq hp hT]
  let G := Geometric n p T
  let ms : MetricSpace G := geometricMetric n p T hp hT
  let : UniformSpace G := ms.toUniformSpace
  let : TopologicalSpace G := ms.toUniformSpace.toTopologicalSpace
  let D (m : ℕ) (x : G) := speed (drawPath n p T m (geomRead hT m x)) T
  have cD (m) : Continuous (D m) := by
    apply continuous_induced_rng.mpr
    exact (continuous_drawPath n p T m).comp (continuous_geomRead hp hT m)
  have eq (m : ℕ) (x : G) : realize hp (D m x) = geomDraw hp T m (geomRead hT m x) :=
    realize_speed hp _
  let r (z : G × Ray) := z.2.val⁻¹
  have cr : Continuous r :=
    (continuous_subtype_val.comp continuous_snd).inv₀ fun z => z.2.property.ne'
  let P (m : ℕ) (z : G × Ray) (s : ℝ) := switch (D m z.1) (D (m+1) z.1) m s
  let g (z : G × Ray) := P ⌊r z⌋₊ z (r z - ↑⌊r z⌋₊)
  have cg : Continuous g := by
    apply glue r cr (fun z => (inv_pos.mpr z.2.property).le) P
    · intro m
      exact switch_cont ((cD m).comp continuous_fst) ((cD (m+1)).comp continuous_fst)
        (cr.sub continuous_const) m
    · intro m z
      unfold P
      rw [switch_one, switch_zero]
  let f : C(V n T,G) := ⟨realize hp,realize_cont hp hT⟩
  have small (x : G) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ z : G × Ray, dist z.1 x < δ → N ≤ ⌊z.2.val⁻¹⌋₊ → dist (f (g z)) x < ε := by
    obtain ⟨d,hd,hs⟩ := switch_small hp2 hT x hε
    obtain ⟨δ,hδ,N,hN⟩ := geometric_sampled_exists hp2 hT x d hd
    obtain ⟨M,hM⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually (gt_mem_nhds hd))
    refine ⟨δ,hδ,max N M,?_⟩
    intro z hz hm
    let m := ⌊r z⌋₊
    have hnm : N ≤ m := le_trans (le_max_left _ _) hm
    have hmm : M ≤ m := le_trans (le_max_right _ _) hm
    have close (k : ℕ) (hk : N ≤ k) : locDist 0 T (realize hp (D k z.1)).val x.val < d := by
      rw [locDist_zero_T_geometric hp hT, eq]
      exact hN k hk z.1 hz
    have hfrac : r z - (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le (inv_pos.mpr z.2.property).le),
        sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Nat.lt_floor_add_one _).le)⟩
    exact (locDist_zero_T_geometric hp hT (f (g z)) x).symm.trans_lt
      (hs (D m z.1) (D (m+1) z.1) m _ hfrac (hM m hmm) (close m hnm)
        (close (m+1) (Nat.le_succ_of_le hnm)))
  obtain ⟨H,h0,hpos⟩ := fill (fun z => f (g z)) (f.continuous.comp cg) small
  exact ⟨V n T,inferInstance,inferInstance,f,⟨g,cg⟩,H,
    fun v => ⟨(path v).val,(path v).property,rfl⟩,h0,hpos⟩

end
end SmoothApprox

end SmoothingPart

section MainPart
open Filter Topology Set OMA.S_mo_337031_c2
open scoped ZeroAtInfty NNReal ContDiff
noncomputable section
namespace RoughC0
/-- The domination premise (as in R2.H1 and R2.H2). -/
def Dominated (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V)) (h : C(X × ℝ, X)),
      (∀ x, h (x,0) = x) ∧ ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))

/-- A second copy can be hidden in an arbitrarily small move, with parameters. -/
def Compress (G : Type) [MetricSpace G] : Prop :=
  ∀ (Z : Type) [MetricSpace Z] (U : Set (Z × G × G)), IsOpen U → (∀ z x, (z,x,x) ∈ U) →
    ∃ e : Z × G × G ≃ₜ Z × G, ∀ z x y, (e (z,x,y)).1 = z ∧ (z,x,(e (z,x,y)).2) ∈ U

/-- What is used about rough paths; cuts are normalized to (0,1). -/
structure PathData (G : Type) [MetricSpace G] where
  o : G
  L : ℝ≥0 → G → G
  L_cont : Continuous fun z : ℝ≥0 × G => L z.1 z.2
  L_one : ∀ x, L 1 x = x
  L_mul : ∀ a b x, L a (L b x) = L (a*b) x
  L_zero : ∀ x, L 0 x = o
  L_o : ∀ a, L a o = o
  L_big : ∀ (a : ℝ≥0) x, 1 ≤ a → a * dist x o ≤ dist (L a x) o
  M : ℝ
  M_one : 1 ≤ M
  L_move : ∀ (a : ℝ≥0) x, a ≤ 1 → dist x (L a x) ≤ M * (dist x o - dist (L a x) o)
  pre : Icc (0:ℝ) 1 → G → G
  pre_cont : Continuous fun z : Icc (0:ℝ) 1 × G => pre z.1 z.2
  pre_zero : ∀ x, pre ⟨0, by simp⟩ x = o
  pre_mono : ∀ c d x, c ≤ d → dist (pre c x) o ≤ dist (pre d x) o
  split : Ioo (0:ℝ) 1 × G ≃ₜ Ioo (0:ℝ) 1 × G × G
  split_fst : ∀ c x, (split (c,x)).1 = c
  split_pre : ∀ c x, (split (c,x)).2.1 = pre ⟨c.1, c.2.1.le, c.2.2.le⟩ x
  tail_le : ∀ c x, dist (split (c,x)).2.2 o ≤ dist x o
  split_L : ∀ c x a, (split (c, L a x)).2 = (L a (split (c,x)).2.1, L a (split (c,x)).2.2)
  K : ℝ
  K_one : 1 ≤ K
  join_near : ∀ c a a' b, dist (split.symm (c,a,b)).2 (split.symm (c,a',b)).2
    ≤ K * (1 + dist b o) * dist a a'

section
variable {B : Type} [NormedAddCommGroup B]

theorem c0_tendsto (f : C₀(ℕ,B)) : Tendsto f atTop (𝓝 0) := by
  have := f.zero_at_infty'
  rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this

def mkC0 (v : ℕ → B) (h : Tendsto v atTop (𝓝 0)) : C₀(ℕ,B) :=
  ⟨⟨v, continuous_of_discreteTopology⟩, by rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]; exact h⟩

@[simp] theorem mkC0_apply (v : ℕ → B) (h) (i : ℕ) : mkC0 v h i = v i := rfl

theorem c0_dist_le {f g : C₀(ℕ,B)} {c : ℝ} (hc : 0 ≤ c) :
    dist f g ≤ c ↔ ∀ i, dist (f i) (g i) ≤ c :=
  BoundedContinuousFunction.dist_le (f := f.toBCF) (g := g.toBCF) hc

theorem c0_dist_coord (f g : C₀(ℕ,B)) (i : ℕ) : dist (f i) (g i) ≤ dist f g :=
  (c0_dist_le dist_nonneg).1 le_rfl i

theorem c0_norm_coord (f : C₀(ℕ,B)) (i : ℕ) : ‖f i‖ ≤ ‖f‖ := by
  simpa [dist_zero_right] using c0_dist_coord f 0 i

theorem c0_norm_le {f : C₀(ℕ,B)} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [← dist_zero_right, c0_dist_le hc]
  intro i; simpa [dist_zero_right] using h i

theorem c0_coord_cont (i : ℕ) : Continuous (fun f : C₀(ℕ,B) => f i) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    simpa using c0_dist_coord f g i).continuous

theorem c0_tail (f : C₀(ℕ,B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ᶠ g in 𝓝 f, ∀ i ≥ N, ‖g i‖ < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((c0_tendsto f).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨N, ?_⟩
  filter_upwards [Metric.ball_mem_nhds f (half_pos hε)] with g hg i hi
  have h1 := hN i hi
  have h2 := (c0_dist_coord g f i).trans_lt hg
  change dist (f i) 0 < ε/2 at h1
  rw [← dist_zero_right]
  linarith [dist_triangle (g i) (f i) 0]

/-- Continuity into null sequences: coordinates continuous and tails locally uniformly small. -/
theorem c0_continuous {Z : Type} [TopologicalSpace Z] (V : Z → C₀(ℕ,B))
    (h : ∀ i, Continuous fun z => V z i)
    (t : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 z, ∀ i ≥ N, ‖V y i‖ < ε) : Continuous V := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := t z (ε/4) (by linarith)
  have fin : ∀ᶠ y in 𝓝 z, ∀ i ∈ Finset.range N, dist (V y i) (V z i) < ε/2 := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact (h i).continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hN, fin] with y h1 h2
  refine lt_of_le_of_lt ((c0_dist_le (by linarith : 0 ≤ ε/2)).2 fun i => ?_) (half_lt_self hε)
  by_cases hi : i < N
  · exact (h2 i (Finset.mem_range.2 hi)).le
  · have a := h1 i (not_lt.1 hi)
    have b := hN.self_of_nhds i (not_lt.1 hi)
    rw [← dist_zero_right] at a b
    linarith [dist_triangle_right (V y i) (V z i) 0]

theorem tendsto_of_tail {Z : Type} [TopologicalSpace Z] {v : Z → ℕ → B}
    (t : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 z, ∀ i ≥ N, ‖v y i‖ < ε) (z : Z) :
    Tendsto (v z) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := t z ε hε
  filter_upwards [eventually_ge_atTop N] with i hi
  simpa [dist_zero_right] using hN.self_of_nhds i hi

/-- Passing to successive errors: a retraction with a linear bound against points of the image gives
c₀(B) ≅ A × c₀(B). -/
theorem successive [NormedSpace ℝ B] [CompleteSpace B] {A : Type} [TopologicalSpace A] (e : A → B) (r : B → A)
    (ce : Continuous e) (cr : Continuous r) (re : ∀ a, r (e a) = a) (K : ℝ) (hK : 1 ≤ K)
    (near : ∀ b a, ‖e (r b) - e a‖ ≤ K * ‖b - e a‖) :
    Nonempty (C₀(ℕ,B) ≃ₜ A × C₀(ℕ,B)) := by
  let b : C₀(ℕ,B) → ℕ → B := fun u i =>
    Nat.rec (u 0) (fun i bi => e (r bi) + (1/2:ℝ)^(i+1) • u (i+1)) i
  have b0 (u) : b u 0 = u 0 := rfl
  have bs (u i) : b u (i+1) = e (r (b u i)) + (1/2:ℝ)^(i+1) • u (i+1) := rfl
  have cb (i : ℕ) : Continuous fun u => b u i := by
    induction i with
    | zero => exact c0_coord_cont 0
    | succ i ih =>
      simp only [bs]
      exact ((ce.comp cr).comp ih).add ((c0_coord_cont (i+1)).const_smul _)
  let q : C₀(ℕ,B) → ℕ → B := fun u i => e (r (b u i))
  have cq (i : ℕ) : Continuous fun u => q u i := (ce.comp cr).comp (cb i)
  have step (u i) : dist (q u i) (q u (i+1)) ≤ K * ((1/2:ℝ)^(i+1) * ‖u (i+1)‖) := by
    rw [dist_comm, dist_eq_norm]
    refine (near _ _).trans (le_of_eq ?_)
    rw [bs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  have K0 : 0 ≤ K := by linarith
  have est (u : C₀(ℕ,B)) (N : ℕ) (d : ℝ) (hd : ∀ i ≥ N, ‖u i‖ ≤ d) (k : ℕ) :
      dist (q u (N+k)) (q u (N+(k+1))) ≤ (K * d * (1/2)^(N+1)) * (1/2:ℝ)^k := by
    refine (step u (N+k)).trans ?_
    have := hd (N+k+1) (by omega)
    calc K * ((1/2:ℝ)^(N+k+1) * ‖u (N+k+1)‖) ≤ K * ((1/2:ℝ)^(N+k+1) * d) := by gcongr
      _ = _ := by ring
  have cau (u) : CauchySeq (q u) := by
    have := cauchySeq_of_le_geometric (f := fun k => q u (0+k)) (1/2) _ (by norm_num)
      (est u 0 ‖u‖ fun i _ => c0_norm_coord u i)
    simpa using this
  choose l hl using fun u => cauchySeq_tendsto_of_complete (cau u)
  have err (u : C₀(ℕ,B)) (N : ℕ) (d : ℝ) (hd : ∀ i ≥ N, ‖u i‖ ≤ d) (i : ℕ) (hi : N ≤ i) :
      dist (q u i) (l u) ≤ K * d * (1/2:ℝ)^i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := dist_le_of_le_geometric_of_tendsto (f := fun k => q u (N+k)) (1/2) _ (by norm_num)
      (est u N d hd) ((hl u).comp (tendsto_add_atTop_nat N |>.congr fun k => add_comm _ _)) k
    refine this.trans (le_of_eq ?_)
    rw [pow_add, pow_succ]; ring
  have fix (u) : e (r (l u)) = l u := by
    have h1 : Tendsto (fun i => e (r (q u i))) atTop (𝓝 (e (r (l u)))) :=
      ((ce.comp cr).tendsto (l u)).comp (hl u)
    refine tendsto_nhds_unique h1 ((hl u).congr fun i => ?_)
    simp only [q, re]
  have half : Tendsto (fun i : ℕ => (1/2:ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cl : Continuous l := by
    have : TendstoLocallyUniformly (fun i u => q u i) l atTop := by
      rw [Metric.tendstoLocallyUniformly_iff]
      intro ε hε u
      refine ⟨Metric.ball u 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
      have lim := half.const_mul (K * (‖u‖+1))
      rw [mul_zero] at lim
      filter_upwards [lim.eventually (gt_mem_nhds hε)] with i hi v hv
      rw [dist_comm]
      refine (err v 0 (‖u‖+1) (fun j _ => ?_) i (Nat.zero_le _)).trans_lt hi
      have := norm_le_norm_add_norm_sub' v u
      rw [Metric.mem_ball, dist_eq_norm] at hv
      linarith [c0_norm_coord v j]
    exact this.continuous (Frequently.of_forall cq)
  let v : C₀(ℕ,B) → ℕ → B := fun u i => (2:ℝ)^i • (b u i - l u)
  have tv : ∀ u, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 u, ∀ i ≥ N, ‖v y i‖ < ε := by
    intro u ε hε
    obtain ⟨N, hN⟩ := c0_tail u (show 0 < ε / (2*(1+2*K)) by positivity)
    refine ⟨N+1, ?_⟩
    filter_upwards [hN] with y hy i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    have h1 := err y N _ (fun i hi => (hy i hi).le) k (by omega)
    have h2 := (hy (k+1) (by omega)).le
    set d := ε / (2*(1+2*K)) with hd
    have e1 : v y (k+1) = (2:ℝ)^(k+1) • (q y k - l y) + y (k+1) := by
      simp only [v, bs, q]
      rw [add_sub_right_comm, smul_add, smul_smul, ← mul_pow]
      norm_num
    rw [e1]
    have p2 : (2:ℝ)^(k+1) * (1/2:ℝ)^k = 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    calc _ ≤ (2:ℝ)^(k+1) * ‖q y k - l y‖ + ‖y (k+1)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (2:ℝ)^(k+1) * (K * d * (1/2:ℝ)^k) + d := by
            rw [← dist_eq_norm]; gcongr
      _ = (1+2*K) * d := by linear_combination K * d * p2
      _ = ε / 2 := by rw [hd]; field_simp
      _ < ε := half_lt_self hε
  let w : A × C₀(ℕ,B) → ℕ → B := fun z i => e z.1 + (1/2:ℝ)^i • z.2 i
  let u : A × C₀(ℕ,B) → ℕ → B := fun z i =>
    Nat.casesOn i (w z 0) (fun i => (2:ℝ)^(i+1) • (w z (i+1) - e (r (w z i))))
  have cw (i : ℕ) : Continuous fun z => w z i :=
    (ce.comp continuous_fst).add (((c0_coord_cont i).comp continuous_snd).const_smul _)
  have tu : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 z, ∀ i ≥ N, ‖u y i‖ < ε := by
    intro z ε hε
    obtain ⟨N, hN⟩ := c0_tail z.2 (show 0 < ε / (2*(1+2*K)) by positivity)
    refine ⟨N+1, ?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually hN] with y hy i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    have h1 := (hy k (by omega)).le
    have h2 := (hy (k+1) (by omega)).le
    set d := ε / (2*(1+2*K)) with hd
    have e1 : u y (k+1) = y.2 (k+1) - (2:ℝ)^(k+1) • (e (r (w y k)) - e y.1) := by
      change (2:ℝ)^(k+1) • (e y.1 + (1/2:ℝ)^(k+1) • y.2 (k+1) - e (r (w y k))) = _
      have p1 : (2:ℝ)^(k+1) * (1/2:ℝ)^(k+1) = 1 := by rw [← mul_pow]; norm_num
      rw [smul_sub, smul_add, smul_smul, p1, one_smul, smul_sub]; abel
    have h3 : ‖e (r (w y k)) - e y.1‖ ≤ K * ((1/2:ℝ)^k * d) := by
      refine (near _ _).trans ?_
      have : w y k - e y.1 = (1/2:ℝ)^k • y.2 k := add_sub_cancel_left _ _
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
    have p2 : (2:ℝ)^(k+1) * (1/2:ℝ)^k = 2 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
    rw [e1]
    calc _ ≤ ‖y.2 (k+1)‖ + (2:ℝ)^(k+1) * ‖e (r (w y k)) - e y.1‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ d + (2:ℝ)^(k+1) * (K * ((1/2:ℝ)^k * d)) := by gcongr
      _ = (1+2*K) * d := by linear_combination K * d * p2
      _ = ε / 2 := by rw [hd]; field_simp
      _ < ε := half_lt_self hε
  let Φ : C₀(ℕ,B) → A × C₀(ℕ,B) := fun x => (r (l x), mkC0 (v x) (tendsto_of_tail tv x))
  let Ψ : A × C₀(ℕ,B) → C₀(ℕ,B) := fun z => mkC0 (u z) (tendsto_of_tail tu z)
  have p1 (i : ℕ) : (1/2:ℝ)^i * (2:ℝ)^i = 1 := by rw [← mul_pow]; norm_num
  have p2 (i : ℕ) : (2:ℝ)^i * (1/2:ℝ)^i = 1 := by rw [← mul_pow]; norm_num
  have wΦ (x i) : w (Φ x) i = b x i := by
    change e (r (l x)) + (1/2:ℝ)^i • ((2:ℝ)^i • (b x i - l x)) = _
    rw [fix, smul_smul, p1, one_smul, add_sub_cancel]
  have bΨ (z i) : b (Ψ z) i = w z i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [bs, ih]
      change _ + (1/2:ℝ)^(i+1) • ((2:ℝ)^(i+1) • (w z (i+1) - e (r (w z i)))) = _
      rw [smul_smul, p1, one_smul, add_sub_cancel]
  have lΨ (z) : l (Ψ z) = e z.1 := by
    have h1 : Tendsto (fun i => w z i) atTop (𝓝 (e z.1)) := by
      have := (half.smul (c0_tendsto z.2)).const_add (e z.1)
      rw [zero_smul, add_zero] at this
      exact this
    have h2 : Tendsto (fun i => e (r (w z i))) atTop (𝓝 (e (r (e z.1)))) :=
      ((ce.comp cr).tendsto _).comp h1
    rw [re] at h2
    refine tendsto_nhds_unique (hl _) (h2.congr fun i => ?_)
    simp only [q, bΨ]
  refine ⟨⟨⟨Φ, Ψ, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro x
    ext i
    cases i with
    | zero => exact wΦ x 0
    | succ i =>
      change (2:ℝ)^(i+1) • (w (Φ x) (i+1) - e (r (w (Φ x) i))) = _
      rw [wΦ, wΦ, bs, add_sub_cancel_left, smul_smul, p2, one_smul]
  · intro z
    refine Prod.ext ?_ ?_
    · change r (l (Ψ z)) = _
      rw [lΨ, re]
    · ext i
      change (2:ℝ)^i • (b (Ψ z) i - l (Ψ z)) = _
      rw [lΨ, bΨ]
      change (2:ℝ)^i • (e z.1 + (1/2:ℝ)^i • z.2 i - e z.1) = _
      rw [add_sub_cancel_left, smul_smul, p2, one_smul]
  · exact (cr.comp cl).prodMk (c0_continuous _
      (fun i => ((cb i).sub cl).const_smul _) tv)
  · refine c0_continuous _ (fun i => ?_) tu
    cases i with
    | zero => exact cw 0
    | succ i => exact ((cw (i+1)).sub ((ce.comp cr).comp (cw i))).const_smul _
end

/-- Null sequences of null sequences. -/
theorem c0_flat (B : Type) [NormedAddCommGroup B] : Nonempty (C₀(ℕ, C₀(ℕ,B)) ≃ₜ C₀(ℕ,B)) := by
  have h1 (w : C₀(ℕ, C₀(ℕ,B))) :
      Tendsto (fun n : ℕ => w n.unpair.1 n.unpair.2) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((c0_tendsto w).eventually (Metric.ball_mem_nhds 0 hε))
    have := fun i => eventually_atTop.1
      ((c0_tendsto (w i)).eventually (Metric.ball_mem_nhds 0 hε))
    choose m hm using this
    let k := max N ((Finset.range N).sup m)
    filter_upwards [eventually_ge_atTop ((k+1)^2)] with n hn
    by_cases hi : N ≤ n.unpair.1
    · have a := hN _ hi
      change dist _ 0 < ε at a
      rw [dist_zero_right] at a
      rw [dist_zero_right]
      exact (c0_norm_coord _ _).trans_lt a
    · refine hm _ _ ?_
      have a : m n.unpair.1 ≤ k :=
        (Finset.le_sup (f := m) (Finset.mem_range.2 (not_le.1 hi))).trans (le_max_right _ _)
      by_contra hj
      have b := Nat.pair_lt_max_add_one_sq n.unpair.1 n.unpair.2
      rw [Nat.pair_unpair] at b
      have c : max n.unpair.1 n.unpair.2 ≤ k :=
        max_le ((not_le.1 hi).le.trans (le_max_left _ _)) ((not_le.1 hj).le.trans a)
      have := Nat.pow_le_pow_left (Nat.add_le_add_right c 1) 2
      omega
  have h2 (z : C₀(ℕ,B)) (i : ℕ) : Tendsto (fun j => z (Nat.pair i j)) atTop (𝓝 0) :=
    (c0_tendsto z).comp (tendsto_atTop_mono (fun j => Nat.right_le_pair i j) tendsto_id)
  have h3 (z : C₀(ℕ,B)) : Tendsto (fun i => mkC0 _ (h2 z i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((c0_tendsto z).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    filter_upwards [eventually_ge_atTop N] with i hi
    refine lt_of_le_of_lt ((c0_dist_le (half_pos hε).le).2 fun j => ?_) (half_lt_self hε)
    exact (Metric.mem_ball.1 (hN _ (hi.trans (Nat.left_le_pair i j)))).le
  let F : C₀(ℕ, C₀(ℕ,B)) → C₀(ℕ,B) := fun w => mkC0 _ (h1 w)
  let H : C₀(ℕ,B) → C₀(ℕ, C₀(ℕ,B)) := fun z => mkC0 _ (h3 z)
  refine ⟨⟨⟨F, H, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro w
    ext i j
    change w (Nat.pair i j).unpair.1 (Nat.pair i j).unpair.2 = _
    rw [Nat.unpair_pair]
  · intro z
    ext n
    change z (Nat.pair n.unpair.1 n.unpair.2) = _
    rw [Nat.pair_unpair]
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [NNReal.coe_one, one_mul, c0_dist_le dist_nonneg]
    exact fun n => (c0_dist_coord (f n.unpair.1) (g n.unpair.1) n.unpair.2).trans
      (c0_dist_coord f g n.unpair.1)
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [NNReal.coe_one, one_mul, c0_dist_le dist_nonneg]
    intro i
    rw [c0_dist_le dist_nonneg]
    exact fun j => c0_dist_coord f g (Nat.pair i j)

def lowT (k : ℕ) (x : C₀(ℕ,ℝ)) (i : ℕ) : ℝ :=
  max 0 (if k ≤ i then ((i:ℝ)+1) * (|x i| - 1/((k:ℝ)+1)) else 0)

def low (k : ℕ) (x : C₀(ℕ,ℝ)) : ℝ := ⨆ i, lowT k x i

theorem low_local (k : ℕ) (x : C₀(ℕ,ℝ)) : ∃ N, ∀ᶠ y in 𝓝 x, (∀ i ≥ N, lowT k y i = 0) ∧
    low k y = (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (lowT k y) := by
  obtain ⟨N, hN⟩ := c0_tail x (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
  refine ⟨N, ?_⟩
  filter_upwards [hN] with y hy
  have z : ∀ i ≥ N, lowT k y i = 0 := by
    intro i hi
    refine max_eq_left ?_
    split_ifs
    · have := hy i hi
      rw [Real.norm_eq_abs] at this
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    · exact le_rfl
  refine ⟨z, ?_⟩
  have b : ∀ i, lowT k y i ≤ (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (lowT k y) := by
    intro i
    by_cases hi : i < N+1
    · exact Finset.le_sup' _ (Finset.mem_range.2 hi)
    · rw [z i (by omega), ← z N le_rfl]
      exact Finset.le_sup' _ (by simp)
  refine le_antisymm (ciSup_le b) (Finset.sup'_le _ _ fun i _ => ?_)
  exact le_ciSup (f := lowT k y) ⟨_, by rintro _ ⟨i, rfl⟩; exact b i⟩ i

theorem low_cont (k : ℕ) : Continuous (low k) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨N, hN⟩ := low_local k x
  have : Continuous fun y => (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (lowT k y) := by
    refine Continuous.finset_sup'_apply _ fun i _ => ?_
    have := c0_coord_cont (B := ℝ) i
    unfold lowT
    split_ifs
    · exact continuous_const.max (continuous_const.mul (this.abs.sub continuous_const))
    · exact continuous_const
  exact this.continuousAt.congr (hN.mono fun y hy => hy.2.symm)

theorem low_lt (k : ℕ) (x : C₀(ℕ,ℝ)) {b : ℝ} (hb : 0 < b) :
    low k x < b ↔ ∀ i, k ≤ i → |x i| < 1/((k:ℝ)+1) + b/((i:ℝ)+1) := by
  obtain ⟨N, hN⟩ := low_local k x
  obtain ⟨z, e⟩ := hN.self_of_nhds
  have t (i : ℕ) : lowT k x i < b ↔ (k ≤ i → |x i| < 1/((k:ℝ)+1) + b/((i:ℝ)+1)) := by
    unfold lowT
    split_ifs with h
    · have p : (0:ℝ) < (i:ℝ)+1 := by positivity
      simp only [max_lt_iff, hb, true_and, h, forall_const]
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ p, mul_comm]
    · simp [hb, h]
  rw [e, Finset.sup'_lt_iff]
  constructor
  · intro h i hi
    by_cases hj : i < N+1
    · exact (t i).1 (h i (Finset.mem_range.2 hj)) hi
    · exact (t i).1 (by rw [z i (by omega)]; exact hb) hi
  · exact fun h i _ => (t i).2 (h i)

def up (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  (Finset.range (i+1)).inf' Finset.nonempty_range_add_one fun k => 1/((k:ℝ)+1) + Real.exp (b k)/((i:ℝ)+1)

theorem lt_up (b : ℕ → ℝ) (i : ℕ) (c : ℝ) :
    c < up b i ↔ ∀ k ≤ i, c < 1/((k:ℝ)+1) + Real.exp (b k)/((i:ℝ)+1) := by
  unfold up
  rw [Finset.lt_inf'_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem up_pos (b : ℕ → ℝ) (i : ℕ) : 0 < up b i := (lt_up b i 0).2 fun k _ => by positivity

theorem up_cont (i : ℕ) : Continuous fun b => up b i := by
  unfold up
  exact Continuous.finset_inf'_apply _ fun k _ => by fun_prop

theorem up_tail (b : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ᶠ c in 𝓝 b, ∀ i ≥ N, up c i < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.exp (b k) + 1) / (ε/2))
  refine ⟨max k m, ?_⟩
  have c : Continuous fun c : ℕ → ℝ => Real.exp (c k) := by fun_prop
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds (lt_add_one (Real.exp (b k))))]
    with c hc i hi
  have h1 : up c i ≤ 1/((k:ℝ)+1) + Real.exp (c k)/((i:ℝ)+1) :=
    Finset.inf'_le _ (Finset.mem_range.2 (by have := le_max_left k m; omega))
  have h2 : (m:ℝ) ≤ i := by exact_mod_cast (le_max_right k m).trans hi
  have h3 : Real.exp (c k)/((i:ℝ)+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (half_pos hε)] at hm
    nlinarith
  linarith

theorem real_absorb : Nonempty ((ℕ → ℝ) × C₀(ℕ,ℝ) ≃ₜ (ℕ → ℝ) × (ℕ → ℝ)) := by
  let β : (ℕ → ℝ) × C₀(ℕ,ℝ) → ℕ → ℝ := fun z k => Real.log (low k z.2 + Real.exp (z.1 k))
  have nn (k x) : 0 ≤ low k x := by
    obtain ⟨N, hN⟩ := low_local k x
    rw [hN.self_of_nhds.2]
    exact (le_max_left _ _).trans (Finset.le_sup' (lowT k x) (Finset.mem_range.2 (Nat.succ_pos N)))
  have pos (z : (ℕ → ℝ) × C₀(ℕ,ℝ)) (k) : 0 < low k z.2 + Real.exp (z.1 k) :=
    add_pos_of_nonneg_of_pos (nn _ _) (Real.exp_pos _)
  have eβ (z k) : Real.exp (β z k) = low k z.2 + Real.exp (z.1 k) := Real.exp_log (pos z k)
  have key (b : ℕ → ℝ) (x : C₀(ℕ,ℝ)) : (∀ i, |x i| < up b i) ↔ ∀ k, low k x < Real.exp (b k) := by
    simp only [lt_up, low_lt _ _ (Real.exp_pos _)]
    exact ⟨fun h k i hi => h i k hi, fun h i k hk => h k i hk⟩
  have lt1 (z i) : |z.2 i| < up (β z) i :=
    (key _ _).2 (fun k => by rw [eβ]; exact lt_add_of_pos_right _ (Real.exp_pos _)) i
  let ξ : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ := fun z i => up z.1 i * (z.2 i / (1 + |z.2 i|))
  have lt2 (z i) : |ξ z i| < up z.1 i := by
    have a : |z.2 i| / (1 + |z.2 i|) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    simp only [ξ]
    rw [abs_mul, abs_div, abs_of_pos (up_pos _ _), abs_of_pos (by positivity : 0 < 1 + |z.2 i|)]
    nlinarith [up_pos z.1 i]
  have tξ : ∀ z, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 z, ∀ i ≥ N, ‖ξ y i‖ < ε := by
    intro z ε hε
    obtain ⟨N, hN⟩ := up_tail z.1 ε hε
    refine ⟨N, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually hN] with y hy i hi
    exact (lt2 y i).trans (hy i hi)
  let X : (ℕ → ℝ) × (ℕ → ℝ) → C₀(ℕ,ℝ) := fun z => mkC0 (ξ z) (tendsto_of_tail tξ z)
  have cX : Continuous X := by
    refine c0_continuous _ (fun i => ?_) tξ
    refine ((up_cont i).comp continuous_fst).mul (Continuous.div (by fun_prop) (by fun_prop) ?_)
    intro z; positivity
  have lX (z k) : low k (X z) < Real.exp (z.1 k) := (key _ _).1 (lt2 z) k
  have cβ : Continuous β := continuous_pi fun k =>
    Continuous.log (((low_cont k).comp continuous_snd).add (by fun_prop)) fun z => (pos z k).ne'
  let F : (ℕ → ℝ) × C₀(ℕ,ℝ) → (ℕ → ℝ) × (ℕ → ℝ) := fun z =>
    (β z, fun i => z.2 i / (up (β z) i - |z.2 i|))
  let H : (ℕ → ℝ) × (ℕ → ℝ) → (ℕ → ℝ) × C₀(ℕ,ℝ) := fun z =>
    (fun k => Real.log (Real.exp (z.1 k) - low k (X z)), X z)
  have scal (U x : ℝ) (h : |x| < U) : U * ((x/(U-|x|)) / (1 + |x/(U-|x|)|)) = x := by
    have a : 0 < U - |x| := by linarith
    have b : 0 < U := (abs_nonneg x).trans_lt h
    rw [abs_div, abs_of_pos a]
    have c : 1 + |x|/(U-|x|) = U/(U-|x|) := by field_simp; ring
    rw [c]; field_simp
  have scal' (U y : ℝ) (h : 0 < U) :
      (U * (y/(1+|y|))) / (U - |U * (y/(1+|y|))|) = y := by
    have a : 0 < 1 + |y| := by positivity
    rw [abs_mul, abs_div, abs_of_pos h, abs_of_pos a]
    have c : U - U * (|y|/(1+|y|)) = U/(1+|y|) := by field_simp; ring
    rw [c]; field_simp
  have XF (z) : X (F z) = z.2 := by
    ext i
    exact scal _ _ (lt1 z i)
  have βH (z) : β (H z) = z.1 := by
    funext k
    change Real.log (low k (X z) + Real.exp (Real.log (Real.exp (z.1 k) - low k (X z)))) = _
    rw [Real.exp_log (sub_pos.2 (lX z k)), add_sub_cancel, Real.log_exp]
  refine ⟨⟨⟨F, H, ?_, ?_⟩, ?_, ?_⟩⟩
  · intro z
    refine Prod.ext ?_ (XF z)
    funext k
    change Real.log (Real.exp (β z k) - low k (X (F z))) = _
    rw [XF, eβ, add_sub_cancel_left, Real.log_exp]
  · intro z
    refine Prod.ext (βH z) ?_
    funext i
    change ξ z i / (up (β (H z)) i - |ξ z i|) = _
    rw [βH]
    exact scal' _ _ (up_pos _ _)
  · refine cβ.prodMk (continuous_pi fun i => ?_)
    have c := (c0_coord_cont (B := ℝ) i).comp (continuous_snd (X := ℕ → ℝ))
    refine Continuous.div c (((up_cont i).comp cβ).sub c.abs) fun z => ?_
    exact (sub_pos.2 (lt1 z i)).ne'
  · refine Continuous.prodMk (continuous_pi fun k => ?_) cX
    exact Continuous.log ((by fun_prop : Continuous fun z : (ℕ → ℝ) × (ℕ → ℝ) =>
      Real.exp (z.1 k)).sub ((low_cont k).comp cX)) fun z => (sub_pos.2 (lX z k)).ne'

/-- One block of bump functions. -/
theorem block {X : Type} [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    (U : X → Set X) (oU : ∀ x, IsOpen (U x)) (mU : ∀ x, x ∈ U x) :
    ∃ b : X → C₀(ℕ,ℝ), Continuous b ∧ (∀ x i, 0 ≤ b x i ∧ b x i ≤ 1) ∧
      ∀ x, ∃ z, ∀ y, dist (b y) (b x) < 1 → y ∈ U z := by
  obtain ⟨s, hs⟩ := (isLindelof_univ (X := X)).indexed_countable_subcover U oU
    (fun x _ => mem_iUnion.2 ⟨x, mU x⟩)
  obtain ⟨f, hf⟩ := BumpCovering.exists_isSubordinate isClosed_univ (fun n => U (s n))
    (fun n => oU _) hs
  have t : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 x, ∀ i ≥ N, ‖f i y‖ < ε := by
    intro x ε hε
    obtain ⟨V, hV, fin⟩ := f.locallyFinite x
    obtain ⟨N, hN⟩ := fin.bddAbove
    refine ⟨N+1, ?_⟩
    filter_upwards [hV] with y hy i hi
    have : f i y = 0 := by
      by_contra h
      have := hN (show i ∈ {i | (Function.support (f i) ∩ V).Nonempty} from ⟨y, h, hy⟩)
      omega
    rw [this, norm_zero]; exact hε
  refine ⟨fun x => mkC0 (fun i => f i x) (tendsto_of_tail t x), c0_continuous _
    (fun i => (f i).continuous) t, fun x i => ⟨f.nonneg i x, f.le_one i x⟩, fun x => ?_⟩
  refine ⟨s (f.ind x (mem_univ x)), fun y hy => ?_⟩
  have h1 := (c0_dist_coord _ _ (f.ind x (mem_univ x))).trans_lt hy
  simp only [mkC0_apply] at h1
  rw [f.ind_apply, Real.dist_eq] at h1
  refine hf _ (subset_tsupport _ ?_)
  intro h0
  rw [h0] at h1
  norm_num at h1

def wt (m : ℕ) : ℝ := 1/((m:ℝ)+1)
theorem wt_pos (m : ℕ) : 0 < wt m := by unfold wt; positivity
theorem wt_anti {m k : ℕ} (h : m ≤ k) : wt k ≤ wt m := by
  unfold wt
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

abbrev BB := C₀(ℕ, C₀(ℕ,ℝ))

/-- A finite stage: the blocks so far and a time which moves them little. -/
structure Stage {X : Type} [MetricSpace X] (h : C(X × ℝ, X)) (m : ℕ) where
  E : X → BB
  cE : Continuous E
  a : X → ℝ
  ca : Continuous a
  pos : ∀ x, 0 < a x
  move : ∀ x t, 0 ≤ t → t ≤ a x → dist (E (h (x,t))) (E x) < wt m / 3

section
variable {X : Type} [MetricSpace X] {h : C(X × ℝ, X)}

theorem time_exists (h0 : ∀ x, h (x,0) = x) (E : X → BB) (cE : Continuous E) (m : ℕ)
    (a : X → ℝ) (ca : Continuous a) (pa : ∀ x, 0 < a x) :
    ∃ S : Stage h m, S.E = E ∧ ∀ x, S.a x ≤ a x := by
  let t : X → Set ℝ := fun x => {c | 0 < c ∧ c ≤ a x ∧
    ∀ s, 0 ≤ s → s ≤ c → dist (E (h (x,s))) (E x) < wt m / 3}
  have ct (x) : Convex ℝ (t x) := by
    refine Set.OrdConnected.convex ⟨?_⟩
    rintro c ⟨c1, c2, c3⟩ d ⟨d1, d2, d3⟩ e ⟨e1, e2⟩
    exact ⟨c1.trans_le e1, e2.trans d2, fun s s0 s1 => d3 s s0 (s1.trans e2)⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (t := t) ct (fun x => by
    have c1 : Continuous fun z : X × ℝ => dist (E (h z)) (E z.1) := by fun_prop
    have e1 : ∀ᶠ z in 𝓝 (x,(0:ℝ)), dist (E (h z)) (E z.1) < wt m / 3 := by
      refine c1.continuousAt.eventually (gt_mem_nhds ?_)
      simp only [h0, dist_self]
      have := wt_pos m; positivity
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at e1
    obtain ⟨p, hp, q, hq, pq⟩ := e1
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hq
    refine ⟨min (δ/2) (a x/2), ?_⟩
    filter_upwards [hp, ca.continuousAt.eventually (lt_mem_nhds (half_lt_self (pa x)))] with y y1 y2
    refine ⟨lt_min (half_pos hδ) (half_pos (pa x)), (min_le_right _ _).trans y2.le, ?_⟩
    intro s s0 s1
    refine pq y1 (hb ?_)
    rw [dist_zero_right, Real.norm_of_nonneg s0]
    exact (s1.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  exact ⟨⟨E, cE, g, g.continuous, fun x => (hg x).1, fun x => (hg x).2.2⟩, rfl, fun x => (hg x).2.1⟩

theorem extend [SecondCountableTopology X] [Nonempty X] (h0 : ∀ x, h (x,0) = x) {m : ℕ}
    (S : Stage h m)
    (U : X → Set X) (oU : ∀ x, IsOpen (U x)) (mU : ∀ x, x ∈ U x) :
    ∃ S' : Stage h (m+1), (∀ x, S'.a x ≤ S.a x) ∧ (∀ x j, j ≠ m+1 → S'.E x j = S.E x j) ∧
      (∀ x y, dist (S'.E x (m+1)) (S'.E y (m+1)) ≤ wt (m+1)) ∧
      (∀ x, ‖S'.E x (m+1)‖ ≤ wt (m+1)) ∧
      ∀ x, ∃ z, ∀ y, dist (S'.E y (m+1)) (S'.E x (m+1)) < wt (m+1) → y ∈ U z := by
  obtain ⟨b, cb, b1, b2⟩ := block U oU mU
  let v : X → ℕ → C₀(ℕ,ℝ) := fun x j => if j = m+1 then wt (m+1) • b x else S.E x j
  have t : ∀ x, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 x, ∀ i ≥ N, ‖v y i‖ < ε := by
    intro x ε hε
    obtain ⟨N, hN⟩ := c0_tail (S.E x) hε
    refine ⟨max N (m+2), ?_⟩
    filter_upwards [S.cE.continuousAt.eventually hN] with y hy i hi
    have i1 := (le_max_left N (m+2)).trans hi
    have i2 := (le_max_right N (m+2)).trans hi
    simp only [v]
    rw [if_neg (by omega)]
    exact hy i i1
  have cv : Continuous fun x => mkC0 (v x) (tendsto_of_tail t x) := by
    refine c0_continuous _ (fun i => ?_) t
    simp only [mkC0_apply, v]
    split_ifs
    · exact cb.const_smul (wt (m+1))
    · exact (c0_coord_cont i).comp S.cE
  obtain ⟨S', e, le⟩ := time_exists h0 _ cv (m+1) S.a S.ca S.pos
  have val (x) : S'.E x (m+1) = wt (m+1) • b x := by
    rw [e]; simp [v]
  have db (x y) : dist (S'.E x (m+1)) (S'.E y (m+1)) = wt (m+1) * dist (b x) (b y) := by
    have e2 : ‖wt (m+1) • b x - wt (m+1) • b y‖ = ‖wt (m+1)‖ * ‖b x - b y‖ :=
      (congrArg norm (smul_sub (wt (m+1)) (b x) (b y)).symm).trans (norm_smul _ _)
    rw [val, val, dist_eq_norm, dist_eq_norm, e2, Real.norm_of_nonneg (wt_pos _).le]
  refine ⟨S', le, ?_, ?_, ?_, ?_⟩
  · intro x j hj
    rw [e]; simp [v, hj]
  · intro x y
    rw [db]
    refine mul_le_of_le_one_right (wt_pos _).le ((c0_dist_le zero_le_one).2 fun i => ?_)
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [(b1 x i).1, (b1 x i).2, (b1 y i).1, (b1 y i).2]
  · intro x
    rw [val, norm_smul, Real.norm_of_nonneg (wt_pos _).le]
    refine mul_le_of_le_one_right (wt_pos _).le (c0_norm_le zero_le_one fun i => ?_)
    rw [Real.norm_of_nonneg (b1 x i).1]; exact (b1 x i).2
  · intro x
    obtain ⟨z, hz⟩ := b2 x
    refine ⟨z, fun y hy => hz y ?_⟩
    rw [db] at hy
    exact lt_of_mul_lt_mul_left (by simpa using hy) (wt_pos (m+1)).le

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- interpolated time -/
def tm (a a' : X → ℝ) (y : X) (u : ℝ) : ℝ := (1-u) * a y + u * a' y

theorem tm_pos {a a' : X → ℝ} (pa : ∀ x, 0 < a x) (pa' : ∀ x, 0 < a' x) (y : X) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : 0 < tm a a' y u := by
  unfold tm
  rcases eq_or_lt_of_le hu.1 with e | l
  · rw [← e]; simpa using pa y
  · have := mul_pos l (pa' y)
    have := mul_nonneg (sub_nonneg.2 hu.2) (pa y).le
    linarith

theorem tube (vm : X × Icc (0:ℝ) 1 → V) (cvm : Continuous vm) (O : Set (V × X)) (oO : IsOpen O)
    (z : X) (KO : ∀ u, (vm (z,u), z) ∈ O) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, ∀ u,
      ∀ v ∈ convexHull ℝ ((fun y => vm (y,u)) '' U), (v,x) ∈ O := by
  have cK : IsCompact (range fun u : Icc (0:ℝ) 1 => (vm (z,u), z)) := isCompact_range
    ((cvm.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  obtain ⟨r, hr, sub⟩ := cK.exists_thickening_subset_open oO (by rintro _ ⟨u, rfl⟩; exact KO u)
  have ev : ∀ᶠ y in 𝓝 z, ∀ u ∈ (univ : Set (Icc (0:ℝ) 1)), dist (vm (y,u)) (vm (z,u)) < r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have c : Continuous fun q : X × Icc (0:ℝ) 1 => dist (vm q) (vm (z,q.2)) :=
      cvm.dist (cvm.comp (continuous_const.prodMk continuous_snd))
    refine c.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using hr
  obtain ⟨W, hW, oW, zW⟩ := eventually_nhds_iff.1 ev
  refine ⟨W ∩ Metric.ball z r, oW.inter Metric.isOpen_ball, ⟨zW, Metric.mem_ball_self hr⟩, ?_⟩
  intro x hx u v hv
  have hb : v ∈ Metric.ball (vm (z,u)) r := by
    refine convexHull_min ?_ (convex_ball _ _) hv
    rintro _ ⟨y, hy, rfl⟩
    exact hW y hy.1 u (mem_univ _)
  exact sub (Metric.mem_thickening_iff.2 ⟨_, ⟨u, rfl⟩, max_lt hb hx.2⟩)

def vmap (g : C(X × Set.Ioi (0 : ℝ), V)) (a a' : X → ℝ) (pa : ∀ x, 0 < a x)
    (pa' : ∀ x, 0 < a' x) (q : X × Icc (0:ℝ) 1) : V :=
  g (q.1, ⟨tm a a' q.1 q.2, tm_pos pa pa' q.1 q.2.2⟩)

theorem vmap_cont (g : C(X × Set.Ioi (0 : ℝ), V)) (a a' : X → ℝ) (pa : ∀ x, 0 < a x)
    (pa' : ∀ x, 0 < a' x) (ca : Continuous a) (ca' : Continuous a') :
    Continuous (vmap g a a' pa pa') := by
  refine g.continuous.comp (continuous_fst.prodMk (Continuous.subtype_mk ?_ _))
  unfold tm
  fun_prop

/-- the controlled neighbourhoods -/
theorem nbhd (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V))
    (hh : ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))) {m : ℕ} (S : Stage h m)
    (a' : X → ℝ) (ca' : Continuous a') (pa' : ∀ x, 0 < a' x) (le : ∀ x, a' x ≤ S.a x) (z : X) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, ∀ u,
      ∀ v ∈ convexHull ℝ ((fun y => vmap g S.a a' S.pos pa' (y,u)) '' U),
        dist (S.E (f v)) (S.E x) < wt m := by
  have cE := S.cE
  refine tube _ (vmap_cont g S.a a' S.pos pa' S.ca ca')
    {q | dist (S.E (f q.1)) (S.E q.2) < wt m} (isOpen_lt (by fun_prop) continuous_const) z ?_
  intro u
  change dist (S.E (f (g (z, ⟨tm S.a a' z u, tm_pos S.pos pa' z u.2⟩)))) (S.E z) < wt m
  have p := tm_pos S.pos pa' z u.2
  have := S.move z (tm S.a a' z u) p.le (by
    unfold tm; nlinarith [le z, u.2.1, u.2.2])
  rw [hh _ _ p] at this
  exact this.trans (by linarith [wt_pos m])

/-- Relations between consecutive stages. -/
def Rel {m : ℕ} (S : Stage h m) (S' : Stage h (m+1)) : Prop :=
  (∀ x, S'.a x ≤ S.a x) ∧ (∀ x j, j ≠ m+1 → S'.E x j = S.E x j) ∧
  (∀ x y, dist (S'.E x (m+1)) (S'.E y (m+1)) ≤ wt (m+1)) ∧ (∀ x, ‖S'.E x (m+1)‖ ≤ wt (m+1)) ∧
  ∀ x y, dist (S'.E y (m+1)) (S'.E x (m+1)) < wt (m+1) → dist y x < 2 * wt (m+1)

def Rel2 (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V)) {m : ℕ} (S : Stage h m)
    (S' : Stage h (m+1)) (S'' : Stage h (m+2)) : Prop :=
  ∀ x (A : Set X), (∀ y ∈ A, dist (S''.E y (m+2)) (S''.E x (m+2)) < wt (m+2)) → ∀ u,
    ∀ v ∈ convexHull ℝ ((fun y => vmap g S.a S'.a S.pos S'.pos (y,u)) '' A),
      dist (S.E (f v)) (S.E x) < wt m

theorem rel_step [SecondCountableTopology X] [Nonempty X] (h0 : ∀ x, h (x,0) = x) {m : ℕ}
    (S : Stage h m) (U : X → Set X) (oU : ∀ x, IsOpen (U x)) (mU : ∀ x, x ∈ U x) :
    ∃ S' : Stage h (m+1), Rel S S' ∧
      ∀ x, ∃ z, ∀ y, dist (S'.E y (m+1)) (S'.E x (m+1)) < wt (m+1) → y ∈ U z := by
  obtain ⟨S', a, b, c, d, e⟩ := extend h0 S (fun x => U x ∩ Metric.ball x (wt (m+1)))
    (fun x => (oU x).inter Metric.isOpen_ball) (fun x => ⟨mU x, Metric.mem_ball_self (wt_pos _)⟩)
  refine ⟨S', ⟨a, b, c, d, fun x y hy => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := e x
    have h1 := (hz y hy).2
    have h2 := (hz x (by rw [dist_self]; exact wt_pos _)).2
    rw [Metric.mem_ball] at h1 h2
    linarith [dist_triangle_right y x z]
  · obtain ⟨z, hz⟩ := e x
    exact ⟨z, fun y hy => (hz y hy).1⟩

theorem rel2_step [SecondCountableTopology X] [Nonempty X] (h0 : ∀ x, h (x,0) = x)
    (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V))
    (hh : ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))) {m : ℕ} (S : Stage h m)
    (S' : Stage h (m+1)) (r : Rel S S') :
    ∃ S'' : Stage h (m+2), Rel S' S'' ∧ Rel2 f g S S' S'' := by
  choose U oU mU cU using nbhd f g hh S S'.a S'.ca S'.pos r.1
  obtain ⟨S'', r', e⟩ := rel_step h0 S' U oU mU
  refine ⟨S'', r', fun x A hA u v hv => ?_⟩
  obtain ⟨z, hz⟩ := e x
  refine cU z x (hz x (by rw [dist_self]; exact wt_pos _)) u v (convexHull_mono (image_mono ?_) hv)
  exact fun y hy => hz y (hA y hy)

theorem stages [SecondCountableTopology X] [Nonempty X] (h0 : ∀ x, h (x,0) = x)
    (f : C(V,X)) (g : C(X × Set.Ioi (0 : ℝ), V))
    (hh : ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))) :
    ∃ S : ∀ m, Stage h m, (∀ x, (S 0).E x = 0) ∧ (∀ m, Rel (S m) (S (m+1))) ∧
      ∀ m, Rel2 f g (S m) (S (m+1)) (S (m+2)) := by
  obtain ⟨S0, e0, _⟩ := time_exists h0 (fun _ => (0:BB)) continuous_const 0 (fun _ => 1)
    continuous_const (fun _ => one_pos)
  obtain ⟨S1, r0, _⟩ := rel_step h0 S0 (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  choose nx n1 n2 using fun (m : ℕ) (S : Stage h m) (S' : Stage h (m+1)) (r : Rel S S') =>
    rel2_step h0 f g hh S S' r
  let T : ∀ m, {p : Stage h m × Stage h (m+1) // Rel p.1 p.2} := fun m =>
    Nat.rec ⟨(S0,S1), r0⟩ (fun m p => ⟨(p.1.2, nx m p.1.1 p.1.2 p.2), n1 m p.1.1 p.1.2 p.2⟩) m
  have c (m) : (T (m+1)).1.1 = (T m).1.2 := rfl
  refine ⟨fun m => (T m).1.1, fun x => ?_, fun m => (T m).2, fun m => n2 m _ _ (T m).2⟩
  change S0.E x = 0
  rw [e0]
end

/-- An embedding which controls interpolated points. Its image is closed when X is complete. -/
structure Emb (X V B : Type) [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] (f : C(V,X))
    (g : C(X × Set.Ioi (0 : ℝ), V)) where
  e : X → B
  a : ℕ → X → ℝ
  pos : ∀ m x, 0 < a m x
  ce : Continuous e
  diam : ∀ x y, dist (e x) (e y) ≤ 1
  sep : ∀ m x y, dist (e y) (e x) < wt (m+1) → dist y x < 2 * wt (m+1)
  ctl : ∀ m x (A : Set X), (∀ y ∈ A, dist (e y) (e x) < wt (m+2)) → ∀ u,
    ∀ v ∈ convexHull ℝ ((fun y => vmap g (a m) (a (m+1)) (pos m) (pos (m+1)) (y,u)) '' A),
      dist (e (f v)) (e x) ≤ wt m

theorem emb_exists {X V : Type} [MetricSpace X] [SecondCountableTopology X] [Nonempty X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : C(V,X))
    (g : C(X × Set.Ioi (0 : ℝ), V)) (h : C(X × ℝ, X)) (h0 : ∀ x, h (x,0) = x)
    (hh : ∀ x t (ht : 0 < t), h (x,t) = f (g (x,⟨t,ht⟩))) : Nonempty (Emb X V BB f g) := by
  obtain ⟨S, s0, r, r2⟩ := stages h0 f g hh
  have stab (j k : ℕ) (x : X) : (S (j+k)).E x j = (S j).E x j := by
    induction k with
    | zero => rfl
    | succ k ih => exact ((r (j+k)).2.1 x j (by omega)).trans ih
  have st (j m : ℕ) (hj : j ≤ m) (x : X) : (S m).E x j = (S j).E x j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact stab j k x
  have z0 (x : X) : (S 0).E x 0 = 0 := by rw [s0]; rfl
  have nb (j : ℕ) (x : X) : ‖(S j).E x j‖ ≤ wt j := by
    cases j with
    | zero => rw [z0, norm_zero]; exact (wt_pos _).le
    | succ j => exact (r j).2.2.2.1 x
  have db (j : ℕ) (x y : X) : dist ((S j).E x j) ((S j).E y j) ≤ wt j := by
    cases j with
    | zero => rw [z0, z0, dist_self]; exact (wt_pos _).le
    | succ j => exact (r j).2.2.1 x y
  have t : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ y in 𝓝 x, ∀ i ≥ N, ‖(S i).E y i‖ < ε := by
    intro x ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, Eventually.of_forall fun y i hi => (nb i y).trans_lt ((wt_anti hi).trans_lt hN)⟩
  let e : X → BB := fun x => mkC0 (fun i => (S i).E x i) (tendsto_of_tail t x)
  refine ⟨⟨e, fun m => (S m).a, fun m => (S m).pos, ?_, ?_, ?_, ?_⟩⟩
  · exact c0_continuous _ (fun i => show Continuous fun x => (S i).E x i from
      (c0_coord_cont i).comp (S i).cE) t
  · intro x y
    rw [c0_dist_le zero_le_one]
    exact fun i => (db i x y).trans (by simpa [wt] using wt_anti (Nat.zero_le i))
  · intro m x y hy
    exact (r m).2.2.2.2 x y ((c0_dist_coord (e y) (e x) (m+1)).trans_lt hy)
  · intro m x A hA u v hv
    have := r2 m x A (fun y hy => (c0_dist_coord (e y) (e x) (m+2)).trans_lt (hA y hy)) u v hv
    rw [c0_dist_le (wt_pos _).le]
    intro j
    change dist ((S j).E (f v) j) ((S j).E x j) ≤ wt m
    by_cases hj : j ≤ m
    · rw [← st j m hj, ← st j m hj]
      exact (c0_dist_coord _ _ j).trans this.le
    · exact (db j _ _).trans (wt_anti (by omega))

def th (c : ℕ → ℝ) (s : ℝ) : ℝ := (1-(s-⌊s⌋₊)) * c ⌊s⌋₊ + (s-⌊s⌋₊) * c (⌊s⌋₊+1)

theorem th_cont (c : ℕ → ℝ) : ContinuousOn (th c) (Ici 0) := by
  have key (s : ℝ) (hs : 0 ≤ s) (N : ℕ) (hN : ⌊s⌋₊ + 1 ≤ N) :
      th c s = c 0 + ∑ j ∈ Finset.range N, (c (j+1) - c j) * max 0 (min 1 (s-j)) := by
    have f1 := Nat.floor_le hs
    have f2 := Nat.lt_floor_add_one s
    induction N, hN using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ]
      have : ∑ j ∈ Finset.range ⌊s⌋₊, (c (j+1) - c j) * max 0 (min 1 (s-j)) =
          ∑ j ∈ Finset.range ⌊s⌋₊, (c (j+1) - c j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have : (j:ℝ)+1 ≤ ⌊s⌋₊ := by exact_mod_cast Finset.mem_range.1 hj
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
      rw [this, Finset.sum_range_sub, min_eq_right (by linarith), max_eq_right (by linarith)]
      unfold th; ring
    | succ N hN ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have : (⌊s⌋₊:ℝ)+1 ≤ N := by exact_mod_cast hN
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, add_zero]
  intro s hs
  let N := ⌊s+1⌋₊ + 1
  have c1 : Continuous fun s : ℝ => c 0 + ∑ j ∈ Finset.range N,
      (c (j+1) - c j) * max 0 (min 1 (s-j)) := by fun_prop
  refine (c1.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s))] with t ht ht'
    exact key t ht N (Nat.add_le_add_right (Nat.floor_le_floor ht'.le) 1)
  · exact key s hs N (Nat.add_le_add_right (Nat.floor_le_floor (by linarith)) 1)

/-- The retraction onto the embedded space. -/
theorem retract {X V : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Type} [NormedAddCommGroup B] (f : C(V,X))
    (g : C(X × Set.Ioi (0 : ℝ), V)) (D : Emb X V B f g) :
    ∃ r : B → X, Continuous r ∧ (∀ x, r (D.e x) = x) ∧
      ∀ z x, ‖D.e (r z) - D.e x‖ ≤ 23 * ‖z - D.e x‖ := by
  have inj : Function.Injective D.e := by
    intro x y hxy
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    have := D.sep m y x (by rw [hxy, dist_self]; exact wt_pos _)
    have h2 := wt_anti (Nat.le_succ m)
    have h3 : wt m < ε/2 := hm
    change wt (m+1) ≤ wt m at h2
    linarith
  have small (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ x y, dist (D.e y) (D.e x) < δ → dist y x < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨wt (m+1), wt_pos _, fun x y h => ?_⟩
    have h2 : wt (m+1) ≤ wt m := wt_anti (Nat.le_succ m)
    have h3 : wt m < ε/2 := hm
    linarith [D.sep m x y h]
  have ind : IsInducing D.e := by
    rw [isInducing_iff_nhds]
    intro x
    refine le_antisymm (D.ce.tendsto x).le_comap ?_
    intro s hs
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨δ, hδ, h⟩ := small ε hε
    exact ⟨_, Metric.ball_mem_nhds _ hδ, fun y hy => hb (h x y hy)⟩
  let A : Set B := range D.e
  have neA : A.Nonempty := range_nonempty _
  have clA : IsClosed A := by
    refine IsSeqClosed.isClosed fun w z hw hz => ?_
    choose x hx using hw
    have cau : CauchySeq x := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := small ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hz.cauchySeq δ hδ
      exact ⟨N, fun n hn => h _ _ (by rw [hx, hx]; exact hN n hn)⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cau
    refine ⟨y, tendsto_nhds_unique ((D.ce.tendsto y).comp hy) (hz.congr fun n => (hx n).symm)⟩
  let d : B → ℝ := fun z => Metric.infDist z A
  have cd : Continuous d := Metric.continuous_infDist_pt A
  have pd (z : B) (hz : z ∉ A) : 0 < d z := (clA.notMem_iff_infDist_pos neA).1 hz
  let Y := {z : B // z ∉ A}
  have cY : Continuous fun z : Y => z.1 := continuous_subtype_val
  let s : Y → ℝ := fun z => 1/(20 * d z)
  have ps (z : Y) : 0 < s z := by have := pd z z.2; simp only [s]; positivity
  have cs : Continuous s := by
    refine continuous_const.div (continuous_const.mul (cd.comp (continuous_subtype_val (p := fun z : B => z ∉ A)))) fun z => ?_
    have := pd z z.2; positivity
  let m : Y → ℕ := fun z => ⌊s z⌋₊
  let u : Y → Icc (0:ℝ) 1 := fun z => ⟨s z - m z, sub_nonneg.2 (Nat.floor_le (ps z).le),
    by have := Nat.lt_floor_add_one (s z); simp only [m]; linarith⟩
  let pt : Y → X → V := fun z y =>
    vmap g (D.a (m z)) (D.a (m z+1)) (D.pos (m z)) (D.pos (m z+1)) (y, u z)
  let S : Y → Set X := fun z => {y | dist z.1 (D.e y) < 2 * d z}
  let W : Y → Set V := fun z => convexHull ℝ (pt z '' S z)
  obtain ⟨v, hv⟩ := exists_continuous_forall_mem_convex_of_local (t := W)
    (fun z => convex_convexHull ℝ _) (fun z => by
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (Metric.infDist_lt_iff neA).1
        (show Metric.infDist z.1 A < 2 * d z by have := pd z z.2; change d z < _; linarith)
      have o : ∀ᶠ z' : Y in 𝓝 z, dist z'.1 (D.e y) < 2 * d z' :=
        (isOpen_lt (f := fun z' : Y => dist z'.1 (D.e y)) (g := fun z' : Y => 2 * d z')
          (cY.dist continuous_const) (continuous_const.mul (cd.comp cY))).mem_nhds hy
      refine ⟨_, o, fun z' => pt z' y, Continuous.continuousOn ?_, fun z' hz' =>
        subset_convexHull ℝ _ ⟨y, hz', rfl⟩⟩
      have c : Continuous fun z' : Y => th (fun j => D.a j y) (s z') :=
        (th_cont _).comp_continuous cs fun z' => (ps z').le
      exact g.continuous.comp (continuous_const.prodMk (Continuous.subtype_mk c
        fun z' => tm_pos (D.pos (m z')) (D.pos (m z'+1)) y (u z').2)))
  classical
  let r : B → X := fun z => if hz : z ∈ A then hz.choose else f (v ⟨z,hz⟩)
  have r1 (x) : r (D.e x) = x := by
    have hz : D.e x ∈ A := ⟨x, rfl⟩
    simp only [r, dif_pos hz]
    exact inj hz.choose_spec
  have r2 (z : B) (hz : z ∉ A) : r z = f (v ⟨z,hz⟩) := by simp only [r, dif_neg hz]
  have near (z : B) (hz : z ∉ A) (x : X) (hx : dist z (D.e x) < 2 * d z) :
      dist (D.e (r z)) (D.e x) ≤ 20 * d z := by
    have p := pd z hz
    have sd : s ⟨z,hz⟩ * (20 * d z) = 1 := by simp only [s]; field_simp
    have f1 := Nat.floor_le (ps ⟨z,hz⟩).le
    have f2 := Nat.lt_floor_add_one (s ⟨z,hz⟩)
    change ((m ⟨z,hz⟩:ℕ):ℝ) ≤ _ at f1
    change _ < ((m ⟨z,hz⟩:ℕ):ℝ) + 1 at f2
    have w0 : wt (m ⟨z,hz⟩) ≤ 20 * d z := by
      unfold wt
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rcases Nat.eq_zero_or_pos (m ⟨z,hz⟩) with m0 | m1
    · rw [m0] at w0
      exact (D.diam _ _).trans (by simpa [wt] using w0)
    · refine (?_ : _ ≤ wt (m ⟨z,hz⟩)).trans w0
      rw [r2 z hz]
      refine D.ctl (m ⟨z,hz⟩) x (S ⟨z,hz⟩) (fun y hy => ?_) (u ⟨z,hz⟩) _ (hv ⟨z,hz⟩)
      have hy' : dist z (D.e y) < 2 * d z := hy
      have : dist (D.e y) (D.e x) < 4 * d z := by
        linarith [dist_triangle_left (D.e y) (D.e x) z]
      refine this.trans_le ?_
      have m1' : (1:ℝ) ≤ m ⟨z,hz⟩ := by exact_mod_cast m1
      unfold wt
      rw [le_div_iff₀ (by positivity)]
      push_cast
      nlinarith
  have bound (z x) : ‖D.e (r z) - D.e x‖ ≤ 23 * ‖z - D.e x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    by_cases hz : z ∈ A
    · obtain ⟨y, rfl⟩ := hz
      rw [r1]
      linarith [dist_nonneg (x := D.e y) (y := D.e x)]
    · have p := pd z hz
      have le : d z ≤ dist z (D.e x) := Metric.infDist_le_dist_of_mem ⟨x, rfl⟩
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (Metric.infDist_lt_iff neA).1
        (show Metric.infDist z A < 2 * d z by change d z < _; linarith)
      have n := near z hz y hy
      have t1 := dist_triangle (D.e (r z)) (D.e y) (D.e x)
      have t2 := dist_triangle_left (D.e y) (D.e x) z
      linarith
  refine ⟨r, ?_, r1, bound⟩
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ A
  · obtain ⟨x, rfl⟩ := hz
    rw [ind.continuousAt_iff, ContinuousAt, tendsto_iff_dist_tendsto_zero]
    simp only [Function.comp_apply, r1]
    refine squeeze_zero (g := fun z => 23 * ‖z - D.e x‖) (fun _ => dist_nonneg)
      (fun z => by rw [dist_eq_norm]; exact bound z x) ?_
    have : Continuous fun z => 23 * ‖z - D.e x‖ := by fun_prop
    simpa using this.tendsto (D.e x)
  · refine ContinuousOn.continuousAt (s := Aᶜ) ?_ (clA.isOpen_compl.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.continuous.comp v.continuous).congr fun y => (r2 y.1 y.2).symm

/-- X × c₀ ≅ c₀ for a Polish space X dominated by a normed space. -/
theorem factor (X : Type) [TopologicalSpace X] [PolishSpace X] (H : Dominated X) :
    Nonempty (X × C₀(ℕ,ℝ) ≃ₜ C₀(ℕ,ℝ)) := by
  obtain ⟨V, _, _, f, g, h, h0, hh⟩ := H
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have : Nonempty X := ⟨f 0⟩
  obtain ⟨D⟩ := emb_exists f g h h0 hh
  obtain ⟨r, cr, r1, b⟩ := retract f g D
  obtain ⟨a⟩ := successive D.e r D.ce cr r1 23 (by norm_num) b
  obtain ⟨c⟩ := c0_flat ℝ
  obtain ⟨c'⟩ := c0_flat C₀(ℕ,ℝ)
  let w := c'.trans c
  exact ⟨(((Homeomorph.refl X).prodCongr w.symm).trans a.symm).trans w⟩

theorem limit_cont {X G : Type} [TopologicalSpace X] [MetricSpace G] [CompleteSpace G]
    (f : ℕ → X → G) (hf : ∀ j, Continuous (f j))
    (h : ∀ j x, dist (f j x) (f (j+1) x) ≤ (1/2:ℝ)^j) :
    ∃ F : X → G, Continuous F ∧ ∀ j x, dist (f j x) (F x) ≤ 2 * (1/2:ℝ)^j := by
  have hc (x : X) : CauchySeq (fun j => f j x) :=
    cauchySeq_of_le_geometric (1/2) 1 (by norm_num) (fun j => by simpa using h j x)
  choose F hF using fun x => cauchySeq_tendsto_of_complete (hc x)
  have b (j : ℕ) (x : X) : dist (f j x) (F x) ≤ 2 * (1/2:ℝ)^j := by
    have := dist_le_of_le_geometric_of_tendsto (1/2) 1 (by norm_num)
      (fun j => by simpa using h j x) (hF x) j
    refine this.trans (le_of_eq ?_)
    ring
  refine ⟨F, ?_, b⟩
  have lim : Tendsto (fun j : ℕ => 2 * (1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
  have u : TendstoUniformly f F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with j hj x
    rw [dist_comm]
    exact (b j x).trans_lt hj
  exact u.continuous (Frequently.of_forall hf)

def lastSplit (G : Type) [TopologicalSpace G] (j : ℕ) :
    (Fin (j+1) → G) × G ≃ₜ (Fin j → G) × G × G where
  toFun a := (fun i => a.1 i.castSucc, a.2, a.1 (Fin.last j))
  invFun b := (Fin.snoc (α := fun _ => G) b.1 b.2.2, b.2.1)
  left_inv a := by
    refine Prod.ext ?_ rfl
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  right_inv b := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    refine continuous_pi fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]; fun_prop
    · simp only [Fin.snoc_castSucc]; fun_prop

theorem power_step {G : Type} [MetricSpace G] (h : Compress G) (j : ℕ)
    (E : (Fin j → G) × G ≃ₜ G) :
    ∃ E' : (Fin (j+1) → G) × G ≃ₜ G,
      (∀ u x, dist (E ((fun i => u i.castSucc), x)) (E' (u,x)) ≤ (1/2:ℝ)^j) ∧
      (∀ v i, (E'.symm v).1 (Fin.castSucc i) = (E.symm v).1 i) ∧
      (∀ v, dist (E.symm v).2 (E'.symm v).2 ≤ (1/2:ℝ)^j) := by
  have hε : (0:ℝ) < (1/2)^j := by positivity
  have op : IsOpen {a : (Fin j → G) × G × G |
      dist a.2.1 a.2.2 < (1/2:ℝ)^j ∧ dist (E (a.1,a.2.1)) (E (a.1,a.2.2)) < (1/2:ℝ)^j} :=
    (isOpen_lt (f := fun a : (Fin j → G) × G × G => dist a.2.1 a.2.2)
      (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun a : (Fin j → G) × G × G => dist (E (a.1,a.2.1)) (E (a.1,a.2.2)))
        (by fun_prop) continuous_const)
  obtain ⟨e, he⟩ := h (Fin j → G) _ op (fun z x => by simp)
  refine ⟨((lastSplit G j).trans e).trans E, ?_, ?_, ?_⟩
  · intro u x
    have k := he (fun i => u i.castSucc) x (u (Fin.last j))
    have q : e (fun i => u i.castSucc, x, u (Fin.last j)) =
      (fun i => u i.castSucc, (e (fun i => u i.castSucc, x, u (Fin.last j))).2) :=
      Prod.ext k.1 rfl
    have := k.2.2.le
    simp only at this
    rw [← q] at this
    exact this
  all_goals
    intro v
    obtain ⟨⟨z,x,y⟩, hw⟩ := e.surjective (E.symm v)
    have hs : e.symm (E.symm v) = (z,x,y) := by rw [← hw, e.symm_apply_apply]
    have k := he z x y
  · intro i
    change (Fin.snoc (α := fun _ => G) (e.symm (E.symm v)).1 _ : Fin (j+1) → G) i.castSucc = _
    rw [Fin.snoc_castSucc, hs, ← hw, k.1]
  · change dist _ (e.symm (E.symm v)).2.1 ≤ _
    rw [hs, ← hw, dist_comm]
    exact k.2.1.le

theorem power {G : Type} [MetricSpace G] [CompleteSpace G] [Nonempty G] (h : Compress G) :
    Nonempty (G ≃ₜ (ℕ → G)) := by
  choose next n1 n2 n3 using fun (j : ℕ) (E : (Fin j → G) × G ≃ₜ G) => power_step h j E
  let E : (j : ℕ) → (Fin j → G) × G ≃ₜ G := fun j =>
    Nat.rec (Homeomorph.uniqueProd (Fin 0 → G) G) (fun j e => next j e) j
  have Es (j : ℕ) : E (j+1) = next j (E j) := rfl
  let o : G := Classical.arbitrary G
  let f : ℕ → (ℕ → G) → G := fun j u => E j (fun i => u (i.val+1), u 0)
  obtain ⟨F, cF, hF⟩ := limit_cont f (fun j => by fun_prop) (fun j u => by
    have := n1 j (E j) (fun i => u (i.val+1)) (u 0)
    rw [← Es] at this
    exact this)
  obtain ⟨D, cD, hD⟩ := limit_cont (fun j v => ((E j).symm v).2) (fun j => by fun_prop)
    (fun j v => by
      have := n3 j (E j) v
      rw [← Es] at this
      exact this)
  have stab (i j : ℕ) (v : G) : ((E (i+1+j)).symm v).1 ⟨i, by omega⟩ =
      ((E (i+1)).symm v).1 (Fin.last i) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := n2 (i+1+j) (E (i+1+j)) v ⟨i, by omega⟩
      rw [← Es] at this
      exact this.trans ih
  let I : G → ℕ → G := fun v i => Nat.casesOn i (D v) (fun i => ((E (i+1)).symm v).1 (Fin.last i))
  have cI : Continuous I := continuous_pi fun i => by
    cases i with
    | zero => exact cD
    | succ i => exact (continuous_apply (Fin.last i)).comp (continuous_fst.comp (E (i+1)).symm.continuous)
  have lim : Tendsto (fun j : ℕ => 2 * (1/2:ℝ)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul 2
  let W : ℕ → G → ℕ → G := fun j v i => Nat.casesOn i ((E j).symm v).2
    (fun i => if hi : i < j then ((E j).symm v).1 ⟨i,hi⟩ else o)
  have fW (j : ℕ) (v : G) : f j (W j v) = v := by
    have : ((fun i : Fin j => W j v (i.val+1)), W j v 0) = (E j).symm v := by
      refine Prod.ext ?_ rfl
      funext i
      change (if hi : i.val < j then ((E j).symm v).1 ⟨i.val,hi⟩ else o) = _
      rw [dif_pos i.isLt]
    change E j ((fun i : Fin j => W j v (i.val+1)), W j v 0) = v
    rw [this, Homeomorph.apply_symm_apply]
  have tW (v : G) : Tendsto (fun j => W j v) atTop (𝓝 (I v)) := by
    rw [tendsto_pi_nhds]
    intro i
    cases i with
    | zero =>
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun j => hD j v) lim
    | succ i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i+1)] with j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      change ((E (i+1)).symm v).1 (Fin.last i) =
        if hi : i < i+1+k then ((E (i+1+k)).symm v).1 ⟨i,hi⟩ else o
      rw [dif_pos (by omega)]
      exact (stab i k v).symm
  refine ⟨⟨⟨I, F, ?_, ?_⟩, cI, cF⟩⟩
  · intro v
    refine tendsto_nhds_unique ((cF.tendsto (I v)).comp (tW v)) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) lim
    have := hF j (W j v)
    rw [fW, dist_comm] at this
    exact this
  · intro u
    have tf : Tendsto (fun j => f j u) atTop (𝓝 (F u)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun j => hF j u) lim
    funext i
    refine tendsto_nhds_unique (((continuous_apply i).comp cI).tendsto (F u) |>.comp tf) ?_
    cases i with
    | zero =>
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) lim
      have := hD j (f j u)
      simp only [f, Homeomorph.symm_apply_apply] at this
      rw [dist_comm] at this
      exact this
    | succ i =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i+1)] with j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      change u (i+1) = ((E (i+1)).symm (f (i+1+k) u)).1 (Fin.last i)
      rw [← stab i k]
      simp only [f, Homeomorph.symm_apply_apply]

namespace PathData

/-- Only the slice at the parameter under consideration needs strict monotonicity. -/
lemma continuousAt_root {X I : Type} [TopologicalSpace X] [LinearOrder I]
    [TopologicalSpace I] [OrderTopology I] {p : X}
    (F : X → I → ℝ) (g : X → ℝ) (r : X → I)
    (hF : ∀ s, Continuous fun x => F x s) (hg : Continuous g)
    (hm : ∀ x, Monotone (F x)) (hs : StrictMono (F p))
    (hr : ∀ x, F x (r x) = g x) : ContinuousAt r p := by
  apply tendsto_order.2
  constructor
  · intro s h
    have he : ∀ᶠ x in 𝓝 p, F x s < g x :=
      (hF s).continuousAt.eventually_lt hg.continuousAt ((hs h).trans_eq (hr p))
    exact he.mono fun x hx => lt_of_not_ge fun hn => hx.not_ge ((hr x).symm.le.trans (hm x hn))
  · intro s h
    have he : ∀ᶠ x in 𝓝 p, g x < F x s :=
      hg.continuousAt.eventually_lt (hF s).continuousAt ((hr p).symm.trans_lt (hs h))
    exact he.mono fun x hx => lt_of_not_ge fun hn => hx.not_ge ((hm x hn).trans (hr x).le)

abbrev Cut := Ioo (0:ℝ) 1
abbrev ClosedCut := Icc (0:ℝ) 1
def mid : Cut := ⟨1/2, by constructor <;> norm_num⟩
def closedCut (c : Cut) : ClosedCut := ⟨c.1, c.2.1.le, c.2.2.le⟩

variable {G : Type} [MetricSpace G] (D : PathData G)

def join (c : Cut) (a b : G) : G := (D.split.symm (c,a,b)).2
def parts (c : Cut) (x : G) : G × G := (D.split (c,x)).2

@[simp] lemma parts_join (c : Cut) (a b : G) :
    D.parts c (D.join c a b) = (a,b) := by
  have h : (D.split.symm (c,a,b)).1 = c := by
    have e := D.split_fst (D.split.symm (c,a,b)).1 (D.split.symm (c,a,b)).2
    rw [Prod.mk.eta, Homeomorph.apply_symm_apply] at e
    exact e.symm
  have he : (c, D.join c a b) = D.split.symm (c,a,b) := Prod.ext h.symm rfl
  unfold parts
  rw [he, Homeomorph.apply_symm_apply]

@[simp] lemma join_parts (c : Cut) (x : G) :
    D.join c (D.parts c x).1 (D.parts c x).2 = x := by
  have h : (c, D.parts c x) = D.split (c,x) :=
    Prod.ext (D.split_fst c x).symm rfl
  unfold join
  rw [Prod.mk.eta, h, Homeomorph.symm_apply_apply]

lemma parts_o (c : Cut) : D.parts c D.o = (D.o, D.o) := by
  simpa [parts, D.L_zero] using D.split_L c D.o 0

lemma join_o (c : Cut) : D.join c D.o D.o = D.o := by
  simpa [D.parts_o] using D.join_parts c D.o

lemma parts_L (c : Cut) (x : G) (s : ℝ≥0) :
    D.parts c (D.L s x) = (D.L s (D.parts c x).1, D.L s (D.parts c x).2) :=
  D.split_L c x s

lemma tail_join (c : Cut) (a b : G) : dist b D.o ≤ dist (D.join c a b) D.o := by
  have h : dist (D.parts c (D.join c a b)).2 D.o ≤ _ := D.tail_le c (D.join c a b)
  rwa [D.parts_join] at h

variable {X : Type} [TopologicalSpace X]

lemma cont_join {c : X → Cut} {a b : X → G} (hc : Continuous c)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => D.join (c p) (a p) (b p) :=
  (D.split.symm.continuous.comp (hc.prodMk (ha.prodMk hb))).snd

lemma cont_parts {c : X → Cut} {x : X → G}
    (hc : Continuous c) (hx : Continuous x) :
    Continuous fun p => D.parts (c p) (x p) :=
  (D.split.continuous.comp (hc.prodMk hx)).snd

lemma cont_L {a : X → ℝ≥0} {x : X → G}
    (ha : Continuous a) (hx : Continuous x) :
    Continuous fun p => D.L (a p) (x p) :=
  D.L_cont.comp (ha.prodMk hx)

lemma L_ne {x : G} (hx : x ≠ D.o) {s : ℝ≥0} (hs : 0 < s) : D.L s x ≠ D.o := by
  intro h
  apply hx
  simpa [D.L_mul, inv_mul_cancel₀ hs.ne', D.L_one, D.L_o] using congrArg (D.L s⁻¹) h

lemma dist_strict {x : G} (hx : x ≠ D.o) :
    StrictMono fun s : ℝ≥0 => dist (D.L s x) D.o := by
  intro a b hab
  have hb := lt_of_le_of_lt (show 0 ≤ a from bot_le) hab
  rcases (show 0 ≤ a from bot_le).eq_or_lt with h|ha
  · subst a
    simpa [D.L_zero] using (dist_pos.mpr (D.L_ne hx hb))
  have h := D.L_big (b/a) (D.L a x) ((one_le_div ha).2 hab.le)
  rw [D.L_mul, div_mul_cancel₀ b ha.ne'] at h
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (dist_pos.mpr (D.L_ne hx ha))
    (NNReal.coe_lt_coe.mpr ((one_lt_div ha).2 hab) : (1:ℝ) < ↑(b/a))) h

lemma dist_mono (x : G) : Monotone fun s : ℝ≥0 => dist (D.L s x) D.o := by
  by_cases hx : x = D.o
  · simp [hx, D.L_o, monotone_const]
  exact (D.dist_strict hx).monotone

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z]

structure Tube (U : Set (Z × G × G)) where
  β : Z → G → ℝ
  cont : Continuous fun p : Z × G => β p.1 p.2
  pos : ∀ z x, 0 < β z x
  bound : ∀ z x, β z x ≤ 1
  lip : ∀ z x y, β z x - β z y ≤ dist x y
  outside : ∀ z x y, (z,x,y) ∉ U → β z x ≤ dist x y ∧ β z y ≤ dist x y

/-- Both diagonal points can be compared with the same ordered triple. -/
lemma tube_exists (U : Set (Z × G × G)) (hu : IsOpen U)
    (hd : ∀ z x, (z,x,x) ∈ U) : Nonempty (Tube U) := by
  by_cases h : Uᶜ.Nonempty
  · let f := fun z x => Metric.infDist (z,x,x) Uᶜ
    have hc := (Metric.lipschitz_infDist_pt Uᶜ).continuous
    refine ⟨⟨fun z x => min 1 (f z x), ?_, ?_, fun _ _ => min_le_left _ _, ?_, ?_⟩⟩
    · exact continuous_const.min (hc.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_snd)))
    · intro z x
      exact lt_min one_pos ((hu.isClosed_compl.notMem_iff_infDist_pos h).1
        (not_not.mpr (hd z x)))
    · intro z x y
      have hl : f z x - f z y ≤ dist x y := by
        have he := (Metric.lipschitz_infDist_pt Uᶜ).dist_le_mul (z,x,x) (z,y,y)
        simp only [Real.dist_eq, Prod.dist_eq, dist_self, max_self, max_eq_right dist_nonneg,
          NNReal.coe_one, one_mul] at he
        exact (le_abs_self _).trans he
      apply sub_le_iff_le_add.mpr
      rcases le_total 1 (f z y) with hy|hy
      · rw [min_eq_left hy]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left dist_nonneg)
      rw [min_eq_right hy]
      exact (min_le_right _ _).trans (sub_le_iff_le_add.mp hl)
    · intro z x y hn
      have hm : (z,x,y) ∈ Uᶜ := hn
      constructor
      · apply (min_le_right _ _).trans
        simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using
          (Metric.infDist_le_dist_of_mem (x := (z,x,x)) hm)
      · apply (min_le_right _ _).trans
        simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, max_eq_right dist_nonneg,
          dist_comm y x] using (Metric.infDist_le_dist_of_mem (x := (z,y,y)) hm)
  · exact ⟨⟨fun _ _ => 1, continuous_const, fun _ _ => one_pos, fun _ _ => le_rfl,
      fun _ x y => by rw [sub_self]; exact dist_nonneg,
      fun z x y hn => (h ⟨(z,x,y), hn⟩).elim⟩⟩

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

lemma K_pos : 0 < D.K := lt_of_lt_of_le one_pos D.K_one
lemma M_pos : 0 < D.M := lt_of_lt_of_le one_pos D.M_one

def γ : ℝ := 1 / (8 * D.K * D.M)

lemma γ_pos : 0 < D.γ :=
  one_div_pos.mpr (mul_pos (mul_pos (by norm_num) D.K_pos) D.M_pos)

lemma γ_eq : D.γ * D.K * D.M = 1/8 := by
  have hk := D.K_pos
  have hm := D.M_pos
  unfold γ
  field_simp

lemma γ_K : D.γ * D.K ≤ 1/8 := by
  rw [← D.γ_eq]
  exact le_mul_of_one_le_right (mul_pos D.γ_pos D.K_pos).le D.M_one

lemma γ_lt : D.γ < 1 := by
  have h := (le_mul_of_one_le_right D.γ_pos.le D.K_one).trans D.γ_K
  exact h.trans_lt (by norm_num)

def δ (z : Z) (x : G) : ℝ := D.γ * T.β z x / (1 + dist x D.o)

lemma cont_δ {X : Type} [TopologicalSpace X] {z : X → Z} {x : X → G}
    (hz : Continuous z) (hx : Continuous x) :
    Continuous fun p => D.δ T (z p) (x p) :=
  (continuous_const.mul (T.cont.comp (hz.prodMk hx))).div
    (continuous_const.add (hx.dist continuous_const)) (fun _ => (by positivity : (1:ℝ) + dist _ _ ≠ 0))

lemma δ_pos (z : Z) (x : G) : 0 < D.δ T z x :=
  div_pos (mul_pos D.γ_pos (T.pos z x)) (by positivity)

lemma δ_mul (z : Z) (x : G) : D.δ T z x * (1 + dist x D.o) = D.γ * T.β z x :=
  div_mul_cancel₀ _ (by positivity)

lemma δ_le (z : Z) (x : G) : D.δ T z x ≤ D.γ := by
  apply (le_mul_of_one_le_right (D.δ_pos T z x).le
    (le_add_of_nonneg_right (dist_nonneg (x := x) (y := D.o)))).trans
  rw [D.δ_mul]
  exact mul_le_of_le_one_right D.γ_pos.le (T.bound z x)

lemma δ_lt (z : Z) (x : G) : D.δ T z x < 1 := (D.δ_le T z x).trans_lt D.γ_lt

lemma δ_tail (z : Z) (c : Cut) (a b : G) :
    D.δ T z (D.join c a b) * (1 + dist b D.o) ≤ D.γ * T.β z (D.join c a b) := by
  rw [← D.δ_mul T z (D.join c a b)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (D.tail_join c a b) _) (D.δ_pos T _ _).le

lemma near (z : Z) (c : Cut) (a a' b : G)
    (ha : dist a D.o ≤ D.δ T z (D.join c a b))
    (ha' : dist a' D.o ≤ D.δ T z (D.join c a' b)) :
    (z, D.join c a b, D.join c a' b) ∈ U := by
  let x := D.join c a b
  let y := D.join c a' b
  by_contra hn
  obtain ⟨hx,hy⟩ := T.outside z x y hn
  have hd := (T.pos z x).trans_le hx
  have hw : 0 ≤ 1 + dist b D.o := by positivity
  have h₁ := (mul_le_mul_of_nonneg_right ha hw).trans
    ((D.δ_tail T z c a b).trans (mul_le_mul_of_nonneg_left hx D.γ_pos.le))
  have h₂ := (mul_le_mul_of_nonneg_right ha' hw).trans
    ((D.δ_tail T z c a' b).trans (mul_le_mul_of_nonneg_left hy D.γ_pos.le))
  have h : dist x y ≤ (D.γ * D.K) * (2 * dist x y) := by
    calc
      _ ≤ D.K * (1 + dist b D.o) * dist a a' := D.join_near c a a' b
      _ ≤ D.K * (1 + dist b D.o) * (dist a D.o + dist a' D.o) :=
        mul_le_mul_of_nonneg_left (dist_triangle_right _ _ _) (mul_nonneg D.K_pos.le hw)
      _ = D.K * (dist a D.o * (1 + dist b D.o) + dist a' D.o * (1 + dist b D.o)) := by ring
      _ ≤ D.K * (D.γ * dist x y + D.γ * dist x y) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) D.K_pos.le
      _ = _ := by ring
  have := h.trans (mul_le_mul_of_nonneg_right D.γ_K (by positivity))
  linarith only [this, hd]

/-- Subtract the defining products, retaining the weight of the first point. -/
lemma δ_diff (z : Z) (x y : G) :
    (D.δ T z x - D.δ T z y) * (1 + dist x D.o) ≤ 2 * D.γ * dist x y := by
  have h₁ := mul_le_mul_of_nonneg_left (T.lip z x y) D.γ_pos.le
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_dist_sub_le y x D.o)) (D.δ_pos T z y).le
  rw [dist_comm y x] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (D.δ_le T z y) (dist_nonneg (x := x) (y := y))
  linarith only [D.δ_mul T z x, D.δ_mul T z y, h₁, h₂, h₃]

lemma δ_join_diff (z : Z) (c : Cut) (a a' b : G) :
    D.δ T z (D.join c a b) - D.δ T z (D.join c a' b) ≤ 2 * D.γ * D.K * dist a a' := by
  have hp := D.γ_pos
  have hk := D.K_pos
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + dist (D.join c a b) D.o)
  calc
    _ ≤ _ := D.δ_diff T z _ _
    _ ≤ 2 * D.γ * (D.K * (1 + dist b D.o) * dist a a') :=
      mul_le_mul_of_nonneg_left (D.join_near c a a' b) (by positivity)
    _ = 2 * D.γ * D.K * dist a a' * (1 + dist b D.o) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (D.tail_join c a b) _) (by positivity)

lemma δ_move (z : Z) (c : Cut) (a b : G) (s : ℝ≥0) (hs : s ≤ 1) :
    |D.δ T z (D.join c a b) - D.δ T z (D.join c (D.L s a) b)| ≤
      (dist a D.o - dist (D.L s a) D.o) / 2 := by
  have hp := D.γ_pos
  have hk := D.K_pos
  have hm : dist (D.L s a) D.o ≤ dist a D.o := by
    simpa [D.L_one] using D.dist_mono a hs
  have h := mul_le_mul_of_nonneg_left (D.L_move s a hs) (by positivity : 0 ≤ 2 * D.γ * D.K)
  have h' : 2 * D.γ * D.K * dist a (D.L s a) ≤ (dist a D.o - dist (D.L s a) D.o) / 2 := by
    refine h.trans ?_
    rw [← mul_assoc, mul_assoc 2 D.γ, mul_assoc 2, D.γ_eq]
    linarith only [hm]
  exact abs_sub_le_iff.mpr ⟨(D.δ_join_diff T z c a _ b).trans h',
    (D.δ_join_diff T z c _ a b).trans (by rw [dist_comm]; exact h')⟩

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

/-- The backward cut is the special case with the extra input equal to the origin. -/
def test (x y : G) (t : ClosedCut) : ℝ :=
  t.val + dist (D.pre t x) D.o + t.val * dist y D.o

lemma test_strict (x y : G) : StrictMono (D.test x y) := by
  intro c d h
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (show c.val < d.val from h)
    (D.pre_mono c d x h.le)) (mul_le_mul_of_nonneg_right h.le dist_nonneg)

lemma cut_exists (z : Z) (x y : G) :
    ∃ c : Cut, D.test x y (closedCut c) = D.δ T z x := by
  let l : ClosedCut := ⟨0, by simp⟩
  let r : ClosedCut := ⟨1, by simp⟩
  have hl : D.test x y l < D.δ T z x := by
    have he : D.pre l x = D.o := D.pre_zero x
    simpa only [test, he, dist_self, l, zero_mul, add_zero] using D.δ_pos T z x
  have hr : D.δ T z x < D.test x y r := by
    apply (D.δ_lt T z x).trans_le
    unfold test
    exact le_trans (le_add_of_nonneg_right dist_nonneg : r.val ≤ _)
      (le_add_of_nonneg_right (mul_nonneg r.property.1 dist_nonneg))
  have hc : Continuous (D.test x y) := by
    have hp : Continuous fun t : ClosedCut => D.pre t x :=
      D.pre_cont.comp (continuous_id.prodMk continuous_const)
    exact (continuous_subtype_val.add (hp.dist continuous_const)).add
      (continuous_subtype_val.mul continuous_const)
  obtain ⟨t, ht⟩ := intermediate_value_univ l r hc (show D.δ T z x ∈
    Icc (D.test x y l) (D.test x y r) from ⟨hl.le,hr.le⟩)
  rw [← ht] at hl hr
  exact ⟨⟨t.val, (D.test_strict x y).lt_iff_lt.mp hl, (D.test_strict x y).lt_iff_lt.mp hr⟩, ht⟩

def cut (z : Z) (x y : G) : Cut := (D.cut_exists T z x y).choose

lemma cut_spec (z : Z) (x y : G) :
    D.test x y (closedCut (D.cut T z x y)) = D.δ T z x :=
  (D.cut_exists T z x y).choose_spec

lemma cont_cut_all : Continuous fun p : Z × G × G => D.cut T p.1 p.2.1 p.2.2 := by
  let f := fun p : Z × G × G => closedCut (D.cut T p.1 p.2.1 p.2.2)
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    refine continuousAt_root (fun q : Z × G × G => D.test q.2.1 q.2.2)
      (fun q => D.δ T q.1 q.2.1) f ?_ (D.cont_δ T continuous_fst continuous_snd.fst)
      (fun q => (D.test_strict _ _).monotone) (D.test_strict _ _) (fun q => D.cut_spec T _ _ _)
    intro t
    have hp : Continuous fun q : Z × G × G => D.pre t q.2.1 :=
      D.pre_cont.comp (continuous_const.prodMk continuous_snd.fst)
    exact (continuous_const.add (hp.dist continuous_const)).add
      (continuous_const.mul (continuous_snd.snd.dist continuous_const))
  exact (continuous_subtype_val.comp hc).subtype_mk (fun q => (D.cut T q.1 q.2.1 q.2.2).property)

lemma cont_cut {X : Type} [TopologicalSpace X] {z : X → Z} {x y : X → G}
    (hz : Continuous z) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => D.cut T (z p) (x p) (y p) :=
  (D.cont_cut_all T).comp (hz.prodMk (hx.prodMk hy))

lemma cut_iff (z : Z) (x y : G) (c : Cut) :
    D.cut T z x y = c ↔
    c.val + dist (D.parts c x).1 D.o + c.val * dist y D.o = D.δ T z x := by
  have he : (D.parts c x).1 = D.pre (closedCut c) x := D.split_pre c x
  rw [he]
  change _ ↔ D.test x y (closedCut c) = _
  constructor
  · rintro rfl
    exact D.cut_spec T _ _ _
  · intro h
    have ht := (D.test_strict x y).injective ((D.cut_spec T z x y).trans h.symm)
    exact Subtype.ext (congrArg (fun t : ClosedCut => t.val) ht)

lemma cut_bound (z : Z) (x y : G) (c : Cut) (hc : D.cut T z x y = c) :
    dist (D.parts c x).1 D.o ≤ D.δ T z x := by
  rw [← (D.cut_iff T z x y c).mp hc]
  exact (le_add_of_nonneg_left c.property.1.le).trans
    (le_add_of_nonneg_right (mul_nonneg c.property.1.le dist_nonneg))

end PathData

namespace PathData

variable {G W : Type} [MetricSpace G] [TopologicalSpace W] (D : PathData G)

/-- A continuous size function on paths. If the parameters converge in `W` and the sizes tend
to zero, then the paths converge to the origin. -/
structure Energy (W : Type) [TopologicalSpace W] where
  val : W → G → ℝ
  cont : Continuous fun p : W × G => val p.1 p.2
  zero : ∀ w, val w D.o = 0
  strict : ∀ w x, x ≠ D.o → StrictMono fun s : ℝ≥0 => val w (D.L s x)
  large : ∀ w x, x ≠ D.o → ∀ t : ℝ, ∃ s : ℝ≥0, t ≤ val w (D.L s x)
  small : ∀ {X : Type} {l : Filter X} {p : X → W} {x : X → G} {w : W},
    Tendsto p l (𝓝 w) → Tendsto (fun i => val (p i) (x i)) l (𝓝 0) → Tendsto x l (𝓝 D.o)

namespace Energy

variable {D} (A B : D.Energy W)

lemma pos (w : W) {x : G} (hx : x ≠ D.o) : 0 < A.val w x := by
  have h := A.strict w x hx zero_lt_one
  simpa only [D.L_zero, D.L_one, A.zero] using h

lemma nonneg (w : W) (x : G) : 0 ≤ A.val w x := by
  by_cases hx : x = D.o
  · rw [hx, A.zero]
  exact (A.pos w hx).le

lemma mono (w : W) (x : G) : Monotone fun s : ℝ≥0 => A.val w (D.L s x) := by
  by_cases hx : x = D.o
  · simp [hx, D.L_o, monotone_const]
  exact (A.strict w x hx).monotone

/-- Change from the size A to the size B by dilation. -/
lemma scalar_exists (w : W) (x : G) :
    ∃ s : ℝ≥0, B.val w (D.L s x) = A.val w x := by
  by_cases hx : x = D.o
  · exact ⟨1, by rw [D.L_one, hx, B.zero, A.zero]⟩
  obtain ⟨s, hs⟩ := B.large w x hx (A.val w x)
  have hc : Continuous fun t : ℝ≥0 => B.val w (D.L t x) :=
    B.cont.comp (continuous_const.prodMk (D.cont_L continuous_id continuous_const))
  exact intermediate_value_univ 0 s hc (show A.val w x ∈
    Icc (B.val w (D.L 0 x)) (B.val w (D.L s x)) from
      ⟨by rw [D.L_zero, B.zero]; exact A.nonneg w x, hs⟩)

def scalar (w : W) (x : G) : ℝ≥0 := (A.scalar_exists B w x).choose
def changeSize (w : W) (x : G) : G := D.L (A.scalar B w x) x

lemma size_eq (w : W) (x : G) : B.val w (A.changeSize B w x) = A.val w x :=
  (A.scalar_exists B w x).choose_spec

lemma scalar_pos (w : W) {x : G} (hx : x ≠ D.o) : 0 < A.scalar B w x := by
  by_contra! h
  have he := A.size_eq B w x
  rw [changeSize, le_antisymm h bot_le, D.L_zero, B.zero] at he
  exact (A.pos w hx).ne he

lemma undo (w : W) (x : G) : B.changeSize A w (A.changeSize B w x) = x := by
  by_cases hx : x = D.o
  · simp [hx, changeSize, D.L_o]
  have he : A.val w (B.changeSize A w (A.changeSize B w x)) = A.val w (D.L 1 x) := by
    rw [B.size_eq, A.size_eq, D.L_one]
  let r := B.scalar A w (A.changeSize B w x)
  let s := A.scalar B w x
  change A.val w (D.L r (D.L s x)) = _ at he
  rw [D.L_mul] at he
  have hm : r * s = 1 := (A.strict w x hx).injective he
  change D.L r (D.L s x) = x
  rw [D.L_mul, hm, D.L_one]

lemma scalar_cont_at (w : W) (x : G) (hx : x ≠ D.o) :
    ContinuousAt (fun p : W × G => A.scalar B p.1 p.2) (w,x) := by
  refine continuousAt_root (fun p : W × G => fun s => B.val p.1 (D.L s p.2))
    (fun p => A.val p.1 p.2) _ ?_ A.cont (fun p => B.mono p.1 p.2)
    (B.strict w x hx) (fun p => A.size_eq B p.1 p.2)
  intro s
  exact B.cont.comp (continuous_fst.prodMk (D.cont_L continuous_const continuous_snd))

lemma change_cont : Continuous fun p : W × G => A.changeSize B p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨w,x⟩
  by_cases hx : x = D.o
  · subst x
    change Tendsto (fun p : W × G => A.changeSize B p.1 p.2) (𝓝 (w, D.o))
      (𝓝 (D.L (A.scalar B w D.o) D.o))
    rw [D.L_o]
    refine B.small (p := Prod.fst) (w := w) (continuous_fst.tendsto (w,D.o)) ?_
    simp only [A.size_eq]
    have hc := A.cont.tendsto (w,D.o)
    rw [A.zero] at hc
    exact hc
  exact D.L_cont.continuousAt.comp ((A.scalar_cont_at B w x hx).prodMk continuous_snd.continuousAt)

end Energy
end PathData

namespace PathData

abbrev Params (Z G : Type) := Z × Cut × G

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

lemma radius_large (x : G) (hx : x ≠ D.o) (t : ℝ) :
    ∃ s : ℝ≥0, t ≤ dist (D.L s x) D.o := by
  let s : ℝ≥0 := ⟨max 1 (t / dist x D.o), le_max_of_le_left zero_le_one⟩
  have hs : 1 ≤ s := NNReal.coe_le_coe.mp (le_max_left (1:ℝ) _)
  have ht : t / dist x D.o ≤ (s : ℝ) := le_max_right _ _
  exact ⟨s, ((div_le_iff₀ (dist_pos.mpr hx)).mp ht).trans (D.L_big s x hs)⟩

/-- Adjust the prefix size by the variation of the gauge along the common tail. -/
def B (p : Params Z G) (a : G) : ℝ :=
  dist a D.o + D.δ T p.1 (D.join p.2.1 D.o p.2.2) - D.δ T p.1 (D.join p.2.1 a p.2.2)

lemma B_zero (p : Params Z G) : D.B T p D.o = 0 := by
  simp [B]

lemma B_cont : Continuous fun q : Params Z G × G => D.B T q.1 q.2 := by
  unfold B
  have cz : Continuous fun q : Params Z G × G => q.1.1 := continuous_fst.fst
  have cc : Continuous fun q : Params Z G × G => q.1.2.1 := continuous_fst.snd.fst
  have cb : Continuous fun q : Params Z G × G => q.1.2.2 := continuous_fst.snd.snd
  exact ((continuous_snd.dist continuous_const).add
    (D.cont_δ T cz (D.cont_join cc continuous_const cb))).sub
    (D.cont_δ T cz (D.cont_join cc continuous_snd cb))

lemma B_bounds (p : Params Z G) (a : G) :
    dist a D.o / 2 ≤ D.B T p a ∧ D.B T p a ≤ 3 * dist a D.o / 2 := by
  have h := D.δ_move T p.1 p.2.1 a p.2.2 0 (by simp)
  rw [D.L_zero, dist_self, abs_le] at h
  unfold B
  constructor <;> linarith only [h.1, h.2]

lemma B_strict (p : Params Z G) (x : G) (hx : x ≠ D.o) :
    StrictMono fun s : ℝ≥0 => D.B T p (D.L s x) := by
  intro a b hab
  have hb : 0 < b := lt_of_le_of_lt bot_le hab
  have hs : a / b ≤ 1 := (div_le_one hb).mpr hab.le
  have h := D.δ_move T p.1 p.2.1 (D.L b x) p.2.2 (a/b) hs
  rw [D.L_mul, div_mul_cancel₀ a hb.ne', abs_le] at h
  have hd : dist (D.L a x) D.o < dist (D.L b x) D.o := D.dist_strict hx hab
  change D.B T p (D.L a x) < D.B T p (D.L b x)
  unfold B
  linarith only [hd, h.2]

lemma B_large (p : Params Z G) (x : G) (hx : x ≠ D.o) (t : ℝ) :
    ∃ s : ℝ≥0, t ≤ D.B T p (D.L s x) := by
  obtain ⟨s, hs⟩ := D.radius_large x hx (2*t)
  exact ⟨s, (show t ≤ dist (D.L s x) D.o / 2 by linarith only [hs]).trans
    (D.B_bounds T p _).1⟩

lemma B_small {X : Type} {l : Filter X} {p : X → Params Z G} {x : X → G}
    (h : Tendsto (fun i => D.B T (p i) (x i)) l (𝓝 0)) : Tendsto x l (𝓝 D.o) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun i => 2 * D.B T (p i) (x i)) l (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => dist_nonneg) ?_
  intro i
  change dist (x i) D.o ≤ 2 * D.B T (p i) (x i)
  linarith only [(D.B_bounds T (p i) (x i)).1]

def prefixEnergy : D.Energy (Params Z G) where
  val := D.B T
  cont := D.B_cont T
  zero := D.B_zero T
  strict := D.B_strict T
  large := D.B_large T
  small := fun _ h => D.B_small T h

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

/-- Read a path at the fixed midpoint and charge the second component at rate t. -/
def pairSize (p : Params Z G) (x : G) : ℝ :=
  D.B T p (D.parts mid x).1 + p.2.1.val * dist (D.parts mid x).2 D.o

lemma pairSize_join (p : Params Z G) (a y : G) :
    D.pairSize T p (D.join mid a y) = D.B T p a + p.2.1.val * dist y D.o := by
  simp only [pairSize, D.parts_join]

lemma pairSize_zero (p : Params Z G) : D.pairSize T p D.o = 0 := by
  simp only [pairSize, D.parts_o, D.B_zero, dist_self, mul_zero, add_zero]

lemma pairSize_cont : Continuous fun q : Params Z G × G => D.pairSize T q.1 q.2 := by
  unfold pairSize
  exact (D.B_cont T |>.comp (continuous_fst.prodMk
    (D.cont_parts continuous_const continuous_snd).fst)).add
    ((continuous_subtype_val.comp continuous_fst.snd.fst).mul
      ((D.cont_parts continuous_const continuous_snd).snd.dist continuous_const))

lemma parts_ne (x : G) (hx : x ≠ D.o) :
    (D.parts mid x).1 ≠ D.o ∨ (D.parts mid x).2 ≠ D.o := by
  by_contra! h
  apply hx
  rw [← D.join_parts mid x, h.1, h.2, D.join_o]

lemma pairSize_strict (p : Params Z G) (x : G) (hx : x ≠ D.o) :
    StrictMono fun s : ℝ≥0 => D.pairSize T p (D.L s x) := by
  intro a b hab
  simp only [pairSize, D.parts_L]
  rcases D.parts_ne x hx with h|h
  · exact add_lt_add_of_lt_of_le (D.B_strict T p _ h hab)
      (mul_le_mul_of_nonneg_left (D.dist_mono _ hab.le) p.2.1.property.1.le)
  · exact add_lt_add_of_le_of_lt ((D.prefixEnergy T).mono p _ hab.le)
      (mul_lt_mul_of_pos_left (D.dist_strict h hab) p.2.1.property.1)

lemma pairSize_large (p : Params Z G) (x : G) (hx : x ≠ D.o) (t : ℝ) :
    ∃ s : ℝ≥0, t ≤ D.pairSize T p (D.L s x) := by
  rcases D.parts_ne x hx with h|h
  · obtain ⟨s, hs⟩ := D.B_large T p _ h t
    refine ⟨s, ?_⟩
    rw [pairSize, D.parts_L]
    exact hs.trans (le_add_of_nonneg_right (mul_nonneg p.2.1.property.1.le dist_nonneg))
  · obtain ⟨s, hs⟩ := D.radius_large _ h (t / p.2.1.val)
    refine ⟨s, ?_⟩
    rw [pairSize, D.parts_L]
    exact ((div_le_iff₀' p.2.1.property.1).mp hs).trans
      (le_add_of_nonneg_left ((D.prefixEnergy T).nonneg p _))

lemma pairSize_small {X : Type} {l : Filter X} {p : X → Params Z G} {x : X → G}
    {w : Params Z G} (hp : Tendsto p l (𝓝 w))
    (h : Tendsto (fun i => D.pairSize T (p i) (x i)) l (𝓝 0)) : Tendsto x l (𝓝 D.o) := by
  have h₁ : Tendsto (fun i => (D.parts mid (x i)).1) l (𝓝 D.o) := by
    apply D.B_small T (p := p)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => (D.prefixEnergy T).nonneg (p i) _)
      (fun i => le_add_of_nonneg_right (mul_nonneg (p i).2.1.property.1.le dist_nonneg))
  have h₂ : Tendsto (fun i => (D.parts mid (x i)).2) l (𝓝 D.o) := by
    have ht : Tendsto (fun i => (p i).2.1.val) l (𝓝 w.2.1.val) :=
      ((continuous_subtype_val.comp continuous_snd.fst).tendsto w).comp hp
    have hd : Tendsto (fun i => D.pairSize T (p i) (x i) / (p i).2.1.val) l (𝓝 0) := by
      have hd' := h.div ht w.2.1.property.1.ne'
      rw [zero_div] at hd'
      exact hd'
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun i => dist_nonneg) ?_
    intro i
    exact (le_div_iff₀' (p i).2.1.property.1).mpr
      (le_add_of_nonneg_left ((D.prefixEnergy T).nonneg (p i) _))
  have hc : Continuous fun q : G × G => D.join mid q.1 q.2 :=
    D.cont_join continuous_const continuous_fst continuous_snd
  simpa only [Function.comp_def, D.join_parts, D.join_o] using
    (hc.tendsto (D.o, D.o)).comp (h₁.prodMk_nhds h₂)

def pairEnergy : D.Energy (Params Z G) where
  val := D.pairSize T
  cont := D.pairSize_cont T
  zero := D.pairSize_zero T
  strict := D.pairSize_strict T
  large := D.pairSize_large T
  small := fun hp h => D.pairSize_small T hp h

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

/-- With cut and tail held fixed, the forward and backward changes of size
use the same two energies in reverse order. -/
def pack (p : Params Z G) (a y : G) : G :=
  (D.pairEnergy T).changeSize (D.prefixEnergy T) p (D.join mid a y)

def unpack (p : Params Z G) (a' : G) : G × G :=
  D.parts mid ((D.prefixEnergy T).changeSize (D.pairEnergy T) p a')

lemma unpack_pack (p : Params Z G) (a y : G) :
    D.unpack T p (D.pack T p a y) = (a,y) := by
  rw [unpack, pack, Energy.undo, D.parts_join]

lemma pack_unpack (p : Params Z G) (a' : G) :
    D.pack T p (D.unpack T p a').1 (D.unpack T p a').2 = a' := by
  unfold pack unpack
  rw [D.join_parts, Energy.undo]

lemma B_pack (p : Params Z G) (a y : G) :
    D.B T p (D.pack T p a y) = D.B T p a + p.2.1.val * dist y D.o :=
  ((D.pairEnergy T).size_eq (D.prefixEnergy T) p (D.join mid a y)).trans
    (D.pairSize_join T p a y)

variable {X : Type} [TopologicalSpace X]

lemma cont_pack {p : X → Params Z G} {a y : X → G}
    (hp : Continuous p) (ha : Continuous a) (hy : Continuous y) :
    Continuous fun q => D.pack T (p q) (a q) (y q) :=
  ((D.pairEnergy T).change_cont (D.prefixEnergy T)).comp
    (hp.prodMk (D.cont_join continuous_const ha hy))

lemma cont_unpack {p : X → Params Z G} {a : X → G}
    (hp : Continuous p) (ha : Continuous a) :
    Continuous fun q => D.unpack T (p q) (a q) :=
  D.cont_parts continuous_const
    (((D.prefixEnergy T).change_cont (D.pairEnergy T)).comp (hp.prodMk ha))

lemma cut_join (z : Z) (c : Cut) (a b y : G) :
    D.cut T z (D.join c a b) y = c ↔
      c.val + dist a D.o + c.val * dist y D.o = D.δ T z (D.join c a b) := by
  rw [D.cut_iff, D.parts_join]

/-- The cut computed from the packed path equals c exactly when the cut computed from the two old
paths does: the tail and the reference gauge cancel. -/
lemma cut_pack (z : Z) (c : Cut) (a b y : G) :
    D.cut T z (D.join c (D.pack T (z,c,b) a y) b) D.o = c ↔
    D.cut T z (D.join c a b) y = c := by
  have h := D.B_pack T (z,c,b) a y
  simp only [B] at h
  rw [D.cut_join, D.cut_join, dist_self, mul_zero, add_zero]
  constructor <;> intro h' <;> linarith only [h, h']

lemma cut_unpack (z : Z) (c : Cut) (a' b : G) :
    D.cut T z (D.join c (D.unpack T (z,c,b) a').1 b) (D.unpack T (z,c,b) a').2 = c ↔
    D.cut T z (D.join c a' b) D.o = c := by
  rw [← D.cut_pack, D.pack_unpack]

lemma small_join (z : Z) (c : Cut) (a b y : G) (h : D.cut T z (D.join c a b) y = c) :
    dist a D.o ≤ D.δ T z (D.join c a b) := by
  simpa only [D.parts_join] using D.cut_bound T z (D.join c a b) y c h

end PathData

namespace PathData

variable {G Z : Type} [MetricSpace G] [MetricSpace Z] (D : PathData G)
    {U : Set (Z × G × G)} (T : Tube U)

def forward (z : Z) (x y : G) : G :=
  let c := D.cut T z x y
  let q := D.parts c x
  D.join c (D.pack T (z,c,q.2) q.1 y) q.2

def backward (z : Z) (x' : G) : G × G :=
  let c := D.cut T z x' D.o
  let q := D.parts c x'
  let u := D.unpack T (z,c,q.2) q.1
  (D.join c u.1 q.2, u.2)

lemma cont_forward : Continuous fun p : Z × G × G => D.forward T p.1 p.2.1 p.2.2 := by
  unfold forward
  have hc := D.cont_cut T (continuous_fst (X := Z) (Y := G × G)) continuous_snd.fst continuous_snd.snd
  have hq := D.cont_parts hc continuous_snd.fst
  exact D.cont_join hc (D.cont_pack T (continuous_fst.prodMk (hc.prodMk hq.snd)) hq.fst
    continuous_snd.snd) hq.snd

lemma cont_backward : Continuous fun p : Z × G => D.backward T p.1 p.2 := by
  unfold backward
  have hc := D.cont_cut T (continuous_fst (X := Z) (Y := G)) continuous_snd
    (continuous_const (y := D.o))
  have hq := D.cont_parts hc continuous_snd
  have hu := D.cont_unpack T (continuous_fst.prodMk (hc.prodMk hq.snd)) hq.fst
  exact (D.cont_join hc hu.fst hq.snd).prodMk hu.snd

lemma forward_join (z : Z) (c : Cut) (a b y : G) (h : D.cut T z (D.join c a b) y = c) :
    D.forward T z (D.join c a b) y = D.join c (D.pack T (z,c,b) a y) b := by
  simp only [forward, h, D.parts_join]

lemma backward_join (z : Z) (c : Cut) (a' b : G) (h : D.cut T z (D.join c a' b) D.o = c) :
    D.backward T z (D.join c a' b) =
      (D.join c (D.unpack T (z,c,b) a').1 b, (D.unpack T (z,c,b) a').2) := by
  simp only [backward, h, D.parts_join]

lemma as_join (c : Cut) (x : G) : ∃ a b, x = D.join c a b :=
  ⟨_, _, (D.join_parts c x).symm⟩

lemma backward_forward (z : Z) (x y : G) :
    D.backward T z (D.forward T z x y) = (x,y) := by
  obtain ⟨c,hc⟩ : ∃ c, D.cut T z x y = c := ⟨_,rfl⟩
  obtain ⟨a,b,rfl⟩ := D.as_join c x
  have hc' := (D.cut_pack T z c a b y).mpr hc
  rw [D.forward_join T z c a b y hc, D.backward_join T z c _ b hc', D.unpack_pack]

lemma forward_backward (z : Z) (x' : G) :
    D.forward T z (D.backward T z x').1 (D.backward T z x').2 = x' := by
  obtain ⟨c,hc⟩ : ∃ c, D.cut T z x' D.o = c := ⟨_,rfl⟩
  obtain ⟨a',b,rfl⟩ := D.as_join c x'
  have hc' := (D.cut_unpack T z c a' b).mpr hc
  rw [D.backward_join T z c a' b hc]
  exact (D.forward_join T z c _ b _ hc').trans
    (congrArg (fun a => D.join c a b) (D.pack_unpack T (z,c,b) a'))

lemma forward_mem (z : Z) (x y : G) : (z, x, D.forward T z x y) ∈ U := by
  obtain ⟨c,hc⟩ : ∃ c, D.cut T z x y = c := ⟨_,rfl⟩
  obtain ⟨a,b,rfl⟩ := D.as_join c x
  have hc' := (D.cut_pack T z c a b y).mpr hc
  rw [D.forward_join T z c a b y hc]
  exact D.near T z c a _ b (D.small_join T z c a b y hc) (D.small_join T z c _ b D.o hc')

def compression : Z × G × G ≃ₜ Z × G where
  toFun p := (p.1, D.forward T p.1 p.2.1 p.2.2)
  invFun p := (p.1, D.backward T p.1 p.2)
  left_inv p := Prod.ext rfl (D.backward_forward T p.1 p.2.1 p.2.2)
  right_inv p := Prod.ext rfl (D.forward_backward T p.1 p.2)
  continuous_toFun := continuous_fst.prodMk (D.cont_forward T)
  continuous_invFun := continuous_fst.prodMk (D.cont_backward T)

end PathData

theorem compress {G : Type} [MetricSpace G] (D : PathData G) : Compress G := by
  intro Z _ U hu hd
  obtain ⟨T⟩ := PathData.tube_exists U hu hd
  exact ⟨D.compression T, fun z x y => ⟨rfl, D.forward_mem T z x y⟩⟩

def pairPi (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    (ℕ → X × Y) ≃ₜ (ℕ → X) × (ℕ → Y) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun g i := (g.1 i, g.2 i)
  left_inv f := rfl
  right_inv g := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def twoP : (ℕ → ℝ) × (ℕ → ℝ) ≃ₜ (ℕ → ℝ) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (X := ℝ) (ι := ℕ) (ι' := ℕ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) Equiv.natSumNatEquivNat)

/- The homeomorphism with c₀ from the three properties. -/
theorem assemble (G Z : Type) [TopologicalSpace G] [PolishSpace G] [TopologicalSpace Z]
    (dom : Dominated G) (pow : Nonempty (G ≃ₜ (ℕ → G))) (line : Nonempty (G ≃ₜ Z × ℝ)) :
    Nonempty (G ≃ₜ C₀(ℕ,ℝ)) := by
  obtain ⟨a⟩ := pow
  obtain ⟨b⟩ := line
  obtain ⟨c⟩ := real_absorb
  obtain ⟨d⟩ := factor G dom
  let e : G ≃ₜ (ℕ → Z) × (ℕ → ℝ) := (a.trans (Homeomorph.piCongrRight fun _ => b)).trans (pairPi Z ℝ)
  let w : G × (ℕ → ℝ) ≃ₜ G := (((e.prodCongr (Homeomorph.refl (ℕ → ℝ))).trans (Homeomorph.prodAssoc _ _ _)).trans
    ((Homeomorph.refl _).prodCongr twoP)).trans e.symm
  exact ⟨(((w.symm.trans ((Homeomorph.refl G).prodCongr (c.trans twoP).symm)).trans
    (Homeomorph.prodAssoc _ _ _).symm).trans (w.prodCongr (Homeomorph.refl C₀(ℕ,ℝ)))).trans d⟩

def Ordered {T : ℝ} {m : ℕ} (I : Fin m → Segment T) : Prop :=
  ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1

/-- test norm at level j+1, exponent q = p/(j+1) -/
def tnorm (p : ℝ) (j : ℕ) {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  (∑ a, |v a| ^ (p/((j:ℝ)+1))) ^ (p/((j:ℝ)+1))⁻¹

def LinBd {n : ℕ} {p T : ℝ} (X Y : Increments n p T) (B : ℝ) : Prop :=
  ∀ (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n) (m : ℕ) (I : Fin m → Segment T), Ordered I →
    tnorm p j (fun a => X j w (I a) - Y j w (I a)) ≤ B

section
variable {n : ℕ} {p T : ℝ}

theorem expo_one_le (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) : 1 ≤ p / ((j.val:ℝ)+1) := by
  rw [one_le_div (by positivity)]
  have := Nat.floor_le (zero_le_one.trans hp)
  have h2 : ((j.val+1 : ℕ):ℝ) ≤ ⌊p⌋₊ := by exact_mod_cast j.isLt
  push_cast at h2; linarith

/-- all ordered tests -/
def Tst (n : ℕ) (p T : ℝ) := Σ j : Fin ⌊p⌋₊, (Fin (j.val+1) → Fin n) ×
    (Σ m : ℕ, {I : Fin m → Segment T // Ordered I})

def FF (i : Tst n p T) (x : Increments n p T) : ℝ :=
  tnorm p i.1 (fun a => x i.1 i.2.1 (i.2.2.2.val a))

theorem linBd_iff (X Y : Increments n p T) (B : ℝ) :
    LinBd X Y B ↔ ∀ i : Tst n p T, FF i (X - Y) ≤ B :=
  ⟨fun h i => h i.1 i.2.1 i.2.2.1 i.2.2.2.val i.2.2.2.property,
    fun h j w m I hI => h ⟨j, w, m, I, hI⟩⟩

theorem lin_metric (n : ℕ) (p T : ℝ) (hp : 1 ≤ p) (hT : 0 < T) :
    ∃ M : MetricSpace (Geometric n p T),
      M.toUniformSpace.toTopologicalSpace = variationTopology n p T ∧
      @CompleteSpace _ M.toUniformSpace ∧
      (∀ (X Y : Geometric n p T) (B : ℝ), 0 ≤ B → (M.dist X Y ≤ B ↔ LinBd X.val Y.val B)) ∧
      ∀ (X : Geometric n p T) (ε : ℝ), 0 < ε → ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧
        LinBd X.val (lift p T x) ε := by
  let q : Fin ⌊p⌋₊ → ℝ := fun j => p / ((j.val:ℝ)+1)
  have hq (j) : 1 ≤ q j := expo_one_le hp j
  have hpos (j) : 0 < q j := one_pos.trans_le (hq j)
  have add (i : Tst n p T) (x y) : FF i (x+y) ≤ FF i x + FF i y := by
    obtain ⟨j, w, m, I, hI⟩ := i
    simpa only [one_div, FF, tnorm, Pi.add_apply] using Real.Lp_add_le Finset.univ
      (fun a => x j w (I a)) (fun a => y j w (I a)) (hq j)
  have smul (i : Tst n p T) (c : ℝ) (x) : FF i (c • x) = |c| * FF i x := by
    obtain ⟨j, w, m, I, hI⟩ := i
    change (∑ a, |c * x j w (I a)| ^ q j) ^ (q j)⁻¹ =
      |c| * (∑ a, |x j w (I a)| ^ q j) ^ (q j)⁻¹
    simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_rpow_inv (abs_nonneg c) (hpos j).ne']
  have cont (i : Tst n p T) : Continuous (FF i) := by
    obtain ⟨j, w, m, I, hI⟩ := i
    change Continuous fun x : Increments n p T => (∑ a, |x j w (I a)| ^ q j) ^ (q j)⁻¹
    have := hpos j
    fun_prop (disch := positivity)
  have single (j w I) : ∃ i : Tst n p T, ∀ x, FF i x = |x j w I| := by
    refine ⟨⟨j, w, 1, fun _ => I, by intro a b h; omega⟩, fun x => ?_⟩
    change (∑ _a : Fin 1, |x j w I| ^ q j) ^ (q j)⁻¹ = _
    rw [Fin.sum_univ_one, Real.rpow_rpow_inv (abs_nonneg _) (hpos j).ne']
  have criterion (x y : Increments n p T) (ε : ℝ) : near x y ε ↔ ∃ b : ℝ, 0 ≤ b ∧ b < ε ∧
      ∀ i : Tst n p T, FF i (x-y) ≤ b ^ (q i.1)⁻¹ := by
    unfold near
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h ⟨j, w, m, I, hI⟩
      exact Real.rpow_le_rpow (by positivity) (h j w m I hI) (inv_pos.mpr (hpos j)).le
    · intro h j w m I hI
      exact (Real.rpow_le_rpow_iff (by positivity) hb (inv_pos.mpr (hpos j))).mp (h ⟨j, w, m, I, hI⟩)
  have dom (x : Increments n p T) (B : ℝ) (h : ∀ j w (m : ℕ) (I : Fin m → Segment T),
        (∀ a b, a < b → (I a).val.2 ≤ (I b).val.1) → (∑ a, |x j w (I a)|) ≤ B)
      (i : Tst n p T) : FF i x ≤ B := by
    obtain ⟨j, w, m, I, hI⟩ := i
    exact (RoughR2.sum_power (fun a => x j w (I a)) (hq j)).trans (h j w m I hI)
  obtain ⟨V, _, _, _, L, inj, full, bound⟩ := RoughR2.testSpace FF add smul cont single
  obtain ⟨all, _⟩ := RoughR2.smoothModel FF dom L inj full bound hT
  obtain ⟨op, small, tiny⟩ :=
    RoughR2.nearComparison FF q (fun i => i.1) hpos add criterion L bound
  have covers (X : Geometric n p T) : ∃ y, L y = X.val := by
    obtain ⟨f, hf, h⟩ := X.property 1 one_pos
    obtain ⟨y, hy⟩ := all f hf
    obtain ⟨b, hb, _, hb'⟩ := (criterion _ _ _).mp h
    obtain ⟨B, hB⟩ := Finite.exists_le fun j => b ^ (q j)⁻¹
    obtain ⟨z, hz⟩ := full (X.val - lift p T f) ⟨max B 0, le_max_right _ _,
      fun i => (hb' i).trans ((hB i.1).trans (le_max_left _ _))⟩
    exact ⟨z+y, by rw [map_add, hz, hy, sub_add_cancel]⟩
  choose s hs using covers
  have sinj : Function.Injective s := fun X Y h => Subtype.ext (by rw [← hs, ← hs, h])
  have dd (y z : V) (B : ℝ) (hB : 0 ≤ B) : dist y z ≤ B ↔ LinBd (L y) (L z) B := by
    rw [dist_eq_norm, bound _ _ hB, linBd_iff, map_sub]
  have appr (X : Geometric n p T) (ε : ℝ) (hε : 0 < ε) : ∃ x : Fin n → ℝ → ℝ, ∃ y,
      (∀ i, ContDiff ℝ ∞ (x i)) ∧ L y = lift p T x ∧ dist (s X) y < ε := by
    obtain ⟨d, hd, h⟩ := tiny ε hε
    obtain ⟨x, hx, hn⟩ := X.property d hd
    obtain ⟨y, hy⟩ := all x hx
    exact ⟨x, y, hx, hy, h _ _ (by rw [hs, hy]; exact hn)⟩
  let M : MetricSpace (Geometric n p T) := MetricSpace.induced s sinj inferInstance
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · change TopologicalSpace.induced s inferInstance = _
    refine le_antisymm ?_ ?_
    · refine le_generateFrom ?_
      rintro U ⟨X, ε, _, rfl⟩
      refine ⟨_, op (s X) ε, ?_⟩
      ext Y
      simp only [mem_preimage, mem_ofPred_eq, hs]
    · rintro _ ⟨O, hO, rfl⟩
      refine (@isOpen_iff_forall_mem_open _ (variationTopology n p T) _).2 fun X hX => ?_
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ hX
      obtain ⟨d, hd, hd'⟩ := tiny ε hε
      refine ⟨{Y : Geometric n p T | near X.val Y.val d}, ?_,
        TopologicalSpace.GenerateOpen.basic _ ⟨X, d, hd, rfl⟩, ?_⟩
      · intro Y hY
        refine hb ?_
        rw [Metric.mem_ball, dist_comm]
        exact hd' _ _ (by rw [hs, hs]; exact hY)
      · obtain ⟨a, ha, ha'⟩ := small d hd
        have := ha' (s X) (s X) (by simpa using ha)
        rw [hs] at this; exact this
  · have ui : @IsUniformInducing _ _ M.toUniformSpace _ s := @IsUniformInducing.mk _ _ M.toUniformSpace _ s rfl
    refine (@completeSpace_iff_isComplete_range _ _ M.toUniformSpace _ s ui).2 ?_
    refine IsClosed.isComplete (isClosed_of_closure_subset fun y hy => ?_)
    have g : ∀ ε : ℝ, 0 < ε → ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧
        near (L y) (lift p T x) ε := by
      intro ε hε
      obtain ⟨d, hd, h⟩ := small ε hε
      obtain ⟨_, ⟨X, rfl⟩, h1⟩ := Metric.mem_closure_iff.1 hy (d/2) (half_pos hd)
      obtain ⟨x, z, hx, hz, h2⟩ := appr X (d/2) (half_pos hd)
      refine ⟨x, hx, hz ▸ h _ _ ?_⟩
      linarith [dist_triangle y (s X) z]
    exact ⟨⟨L y, g⟩, inj (hs _)⟩
  · intro X Y B hB
    change dist (s X) (s Y) ≤ B ↔ _
    rw [dd _ _ _ hB, hs, hs]
  · intro X ε hε
    obtain ⟨x, y, hx, hy, h⟩ := appr X ε hε
    refine ⟨x, hx, ?_⟩
    rw [← hy, ← hs]
    exact (dd _ _ _ hε.le).1 h.le
end

def Gm (n : ℕ) (p T : ℝ) := Geometric n p T

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

instance : MetricSpace (Gm n p T) := (lin_metric n p T hp.out hT.out).choose
instance : CompleteSpace (Gm n p T) := (lin_metric n p T hp.out hT.out).choose_spec.2.1
theorem gm_top : (inferInstance : TopologicalSpace (Gm n p T)) = variationTopology n p T :=
  (lin_metric n p T hp.out hT.out).choose_spec.1
theorem gm_dist (X Y : Gm n p T) {B : ℝ} (hB : 0 ≤ B) : dist X Y ≤ B ↔ LinBd X.val Y.val B :=
  (lin_metric n p T hp.out hT.out).choose_spec.2.2.1 X Y B hB

/-- smooth lifts -/
def sm (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) : Gm n p T :=
  ⟨lift p T x, fun ε hε => ⟨x, hx, 0, le_rfl, hε, fun j w m I _ => by
    have hj : (j.val:ℝ) + 1 ≤ p := by
      have := Nat.floor_le (zero_le_one.trans hp.out)
      have h2 : ((j.val+1 : ℕ):ℝ) ≤ ⌊p⌋₊ := by exact_mod_cast j.isLt
      push_cast at h2; linarith
    have : p / ((j.val:ℝ)+1) ≠ 0 := by
      have : (0:ℝ) < (j.val:ℝ)+1 := by positivity
      have : 0 < p := by linarith
      positivity
    simp [Real.zero_rpow this]⟩⟩

theorem sm_val (x : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) :
    (sm x hx : Gm n p T).val = lift p T x := rfl

theorem sm_dense (X : Gm n p T) {ε : ℝ} (hε : 0 < ε) : ∃ x hx, dist X (sm x hx) < ε := by
  obtain ⟨x, hx, h⟩ := (lin_metric n p T hp.out hT.out).choose_spec.2.2.2 X _ (half_pos hε)
  refine ⟨x, hx, lt_of_le_of_lt ((gm_dist X (sm x hx) (half_pos hε).le).2 ?_) (half_lt_self hε)⟩
  rw [sm_val]
  exact h

/-- the zero path -/
def oo : Gm n p T := sm (fun _ _ => 0) (fun _ => contDiff_const)
theorem oo_val (j w I) : (oo : Gm n p T).val j w I = 0 := by
  change coord _ _ _ _ _ = 0
  simp [coord]

end

section
variable {n : ℕ} {p T : ℝ}

theorem near_of_lin (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z W : Increments n p T, LinBd Z W δ → near Z W ε := by
  have q (j : Fin ⌊p⌋₊) : 0 < p / ((j.val:ℝ)+1) := by positivity
  obtain ⟨d, hd, h⟩ := RoughR2.small_common
    (fun j : Fin ⌊p⌋₊ => (ε/2) ^ (p / ((j.val:ℝ)+1))⁻¹)
    (fun j => Real.rpow_pos_of_pos (half_pos hε) _)
  refine ⟨d, hd, fun Z W H => ⟨ε/2, (half_pos hε).le, half_lt_self hε, fun j w m I hI => ?_⟩⟩
  exact (Real.rpow_le_rpow_iff (by positivity) (half_pos hε).le (inv_pos.mpr (q j))).mp
    ((H j w m I hI).trans (h j).le)

theorem lens_bd (hp : 1 ≤ p) (hT : 0 < T) {H : ℝ} (hH : 0 ≤ H) (Z W : Increments n p T)
    (h : ∀ j w I, |Z j w I - W j w I| ≤ H * (I.val.2 - I.val.1)) : LinBd Z W (H*T) := by
  intro j w m I hI
  have q : 1 ≤ p / ((j.val:ℝ)+1) := by
    rw [one_le_div (by positivity)]
    have := Nat.floor_le (zero_le_one.trans hp)
    have h2 : ((j.val+1 : ℕ):ℝ) ≤ ⌊p⌋₊ := by exact_mod_cast j.isLt
    push_cast at h2; linarith
  refine (RoughR2.sum_power _ q).trans ?_
  refine (Finset.sum_le_sum fun a _ => h j w (I a)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (RoughR2.lengths hT.le I hI) hH

theorem tnorm_mul (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    tnorm p j (fun a => c * v a) = |c| * tnorm p j v := by
  have q0 : p / ((j.val:ℝ)+1) ≠ 0 := by positivity
  unfold tnorm
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (abs_nonneg _) q0]

theorem coord_scale (x : Fin n → ℝ → ℝ) (a s : ℝ) (k : ℕ) (w : Fin k → Fin n) (t : ℝ) :
    coord (fun i t => a * x i t) s k w t = a^k * coord x s k w t := by
  induction k generalizing t with
  | zero => simp [coord]
  | succ k ih =>
    rw [coord, coord, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [ih, deriv_const_mul_field]
    ring
end

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

theorem lin_dense (X : Gm n p T) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (x i)) ∧ LinBd X.val (lift p T x) ε :=
  (lin_metric n p T hp.out hT.out).choose_spec.2.2.2 X _ hε

def big (a : ℝ≥0) : ℝ := (max 1 (a:ℝ))^⌊p⌋₊
theorem big_pos (a : ℝ≥0) : 0 < big (p := p) a := by unfold big; positivity

theorem dil_lin (a : ℝ≥0) {Z W : Increments n p T} {B : ℝ} (hB : 0 ≤ B) (h : LinBd Z W B) :
    LinBd (fun j w I => (a:ℝ)^(j.val+1) * Z j w I) (fun j w I => (a:ℝ)^(j.val+1) * W j w I)
      (big (p := p) a * B) := by
  intro j w m I hI
  simp only [← mul_sub]
  rw [tnorm_mul hp.out, abs_of_nonneg (by positivity)]
  refine mul_le_mul ?_ (h j w m I hI) (by unfold tnorm; positivity) (big_pos a).le
  unfold big
  exact (pow_le_pow_left₀ a.2 (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) j.isLt)

theorem dil_exists (a : ℝ≥0) (X : Gm n p T) :
    ∃ Y : Gm n p T, ∀ j w I, Y.val j w I = (a:ℝ)^(j.val+1) * X.val j w I := by
  refine ⟨⟨fun j w I => (a:ℝ)^(j.val+1) * X.val j w I, fun ε hε => ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, h⟩ := near_of_lin (n := n) (T := T) hp.out hε
  have b := big_pos (p := p) a
  obtain ⟨x, hx, hl⟩ := lin_dense X (div_pos hδ b)
  refine ⟨fun i t => a * x i t, fun i => contDiff_const.mul (hx i), h _ _ ?_⟩
  have := dil_lin a (by positivity) hl
  rw [mul_div_cancel₀ _ b.ne'] at this
  convert this using 4 with j w I
  exact coord_scale x a _ _ _ _

def dil (a : ℝ≥0) (X : Gm n p T) : Gm n p T := (dil_exists a X).choose
theorem dil_val (a : ℝ≥0) (X : Gm n p T) (j w I) :
    (dil a X).val j w I = (a:ℝ)^(j.val+1) * X.val j w I := (dil_exists a X).choose_spec j w I

/-- pairs of end points -/
abbrev Win (T : ℝ) := {q : ℝ × ℝ // 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T}

def seg (q : Win T) (h : q.val.1 < q.val.2) (I : Segment T) : Segment T :=
  ⟨(q.val.1 + (q.val.2-q.val.1) * (I.val.1/T), q.val.1 + (q.val.2-q.val.1) * (I.val.2/T)), by
    have t := hT.out
    have d : 0 < q.val.2 - q.val.1 := sub_pos.2 h
    obtain ⟨a, b, c⟩ := I.property
    refine ⟨add_nonneg q.property.1 (mul_nonneg d.le (div_nonneg a t.le)), ?_, ?_⟩
    · have : I.val.1/T < I.val.2/T := div_lt_div_of_pos_right b t
      dsimp only; nlinarith
    · have : I.val.2/T ≤ 1 := (div_le_one t).2 c
      have := q.property.2.2
      dsimp only; nlinarith⟩

def rsI (q : Win T) (Z : Increments n p T) : Increments n p T := fun j w I =>
  if h : q.val.1 < q.val.2 then Z j w (seg q h I) else 0

theorem rs_lin (q : Win T) {Z W : Increments n p T} {B : ℝ} (hB : 0 ≤ B) (h : LinBd Z W B) :
    LinBd (rsI q Z) (rsI q W) B := by
  intro j w m I hI
  by_cases hq : q.val.1 < q.val.2
  · simp only [rsI, dif_pos hq]
    refine h j w m (fun a => seg q hq (I a)) fun a b hab => ?_
    have t := hT.out
    have : (I a).val.2 / T ≤ (I b).val.1 / T := div_le_div_of_nonneg_right (hI a b hab) t.le
    simp only [seg]
    nlinarith
  · simp only [rsI, dif_neg hq, sub_self]
    have := tnorm_mul hp.out j (m := m) 0 (fun _ => 0)
    simp only [mul_zero, abs_zero, zero_mul] at this
    rw [this]; exact hB

/-- restriction of a smooth path -/
def sr (q : Win T) (x : Fin n → ℝ → ℝ) : Fin n → ℝ → ℝ :=
  fun i u => x i (q.val.1 + (q.val.2 - q.val.1) * (u/T))

theorem aff_smooth (q : Win T) : ContDiff ℝ ∞ fun u : ℝ => q.val.1 + (q.val.2 - q.val.1) * (u/T) := by
  fun_prop

theorem sr_smooth (q : Win T) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (i) :
    ContDiff ℝ ∞ (sr q x i) := (hx i).comp (aff_smooth q)

theorem rsI_lift (q : Win T) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) :
    rsI q (lift p T x) = lift p T (sr q x) := by
  funext j w I
  have e := RoughAlg.lcoord_comp hx (aff_smooth q) I.val.1 (List.ofFn w) I.val.2
  simp only [lift, rsI, AnalyticCore.coord_eq_lcoord]
  refine Eq.trans ?_ e.symm
  split_ifs with h
  · rfl
  · have : q.val.2 - q.val.1 = 0 := by linarith [q.property.2.1]
    simp only [this, zero_mul, add_zero]
    rw [RoughAlg.lcoord_self]
    simp [RoughAlg.tOne]

theorem rs_exists (q : Win T) (X : Gm n p T) :
    ∃ Y : Gm n p T, ∀ j w I, Y.val j w I =
      if h : q.val.1 < q.val.2 then X.val j w (seg q h I) else 0 := by
  refine ⟨⟨rsI q X.val, fun ε hε => ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨δ, hδ, h⟩ := near_of_lin (n := n) (T := T) hp.out hε
  obtain ⟨x, hx, hl⟩ := lin_dense X hδ
  refine ⟨sr q x, sr_smooth q hx, h _ _ ?_⟩
  rw [← rsI_lift q hx]
  exact rs_lin q hδ.le hl

def rs (q : Win T) (X : Gm n p T) : Gm n p T := (rs_exists q X).choose
theorem rs_val (q : Win T) (X : Gm n p T) (j w I) :
    (rs q X).val j w I = if h : q.val.1 < q.val.2 then X.val j w (seg q h I) else 0 :=
  (rs_exists q X).choose_spec j w I

theorem sm_dist (M : ℝ) (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Fin n → ℝ → ℝ) (hx) (hy) (D : ℝ),
    0 ≤ D → (∀ i t, t ∈ Icc 0 T → |deriv (x i) t| ≤ M ∧ |deriv (y i) t| ≤ M ∧
      |deriv (x i) t - deriv (y i) t| ≤ D) → dist (sm x hx : Gm n p T) (sm y hy) ≤ C * D := by
  choose C hC h using fun j : Fin ⌊p⌋₊ =>
    RoughR2.coordBounds n (j.val+1) hM hT.out.le
  obtain ⟨B, hB⟩ := Finite.exists_le C
  have B0 : 0 ≤ max B 0 := le_max_right _ _
  have t := hT.out
  refine ⟨max B 0 * T, by positivity, fun x y hx hy D hD H => ?_⟩
  rw [gm_dist _ _ (by positivity)]
  have := lens_bd hp.out t (H := max B 0 * D) (by positivity) (lift p T x) (lift p T y)
    (fun j w I => by
      refine ((h j x y D hD hx hy H I.val.1 I.val.2 I.property.1 I.property.2.1.le
        I.property.2.2 w).2.1).trans ?_
      have : 0 ≤ I.val.2 - I.val.1 := sub_nonneg.2 I.property.2.1.le
      have : C j ≤ max B 0 := (hB j).trans (le_max_left _ _)
      gcongr)
  rw [mul_right_comm]
  exact this

theorem deriv_bound {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i t, t ∈ Icc 0 T → |deriv (x i) t| ≤ M := by
  choose M hM using fun i => (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    ((hx i).continuous_deriv (by simp)).continuousOn
  obtain ⟨B, hB⟩ := Finite.exists_le M
  exact ⟨max B 0, le_max_right _ _, fun i t ht =>
    ((hM i t ht).trans (hB i)).trans (le_max_left _ _)⟩

theorem sm_family {Q : Type} [TopologicalSpace Q] (y : Q → Fin n → ℝ → ℝ)
    (hy : ∀ q i, ContDiff ℝ ∞ (y q i)) (c : ∀ i, Continuous fun z : Q × ℝ => deriv (y z.1 i) z.2) :
    Continuous fun q => (sm (y q) (hy q) : Gm n p T) := by
  rw [continuous_iff_continuousAt]
  intro q0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, hb⟩ := deriv_bound (hy q0) T
  obtain ⟨C, hC, h⟩ := sm_dist (n := n) (p := p) (T := T) (M+1) (by positivity)
  let D := min 1 (ε / (2*(C+1)))
  have hD : 0 < D := by positivity
  have ev : ∀ᶠ q in 𝓝 q0, ∀ i, ∀ t ∈ Icc 0 T, |deriv (y q i) t - deriv (y q0 i) t| < D := by
    rw [eventually_all]
    intro i
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have c' : Continuous fun z : Q × ℝ => |deriv (y z.1 i) z.2 - deriv (y q0 i) z.2| :=
      ((c i).sub ((c i).comp (continuous_const.prodMk continuous_snd))).abs
    refine c'.continuousAt.eventually (gt_mem_nhds ?_)
    simpa using hD
  filter_upwards [ev] with q hq
  refine (h _ _ (hy q) (hy q0) D hD.le fun i t ht => ⟨?_, ?_, (hq i t ht).le⟩).trans_lt ?_
  · have a := hq i t ht
    have b := hb i t ht
    have : D ≤ 1 := min_le_left _ _
    have := abs_sub_abs_le_abs_sub (deriv (y q i) t) (deriv (y q0 i) t)
    linarith
  · linarith [hb i t ht]
  · calc C * D ≤ C * (ε / (2*(C+1))) := by gcongr; exact min_le_right _ _
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

theorem joint {Q : Type} [TopologicalSpace Q] (F : Q → Gm n p T → Gm n p T) (q0 : Q) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ᶠ q in 𝓝 q0, ∀ X Y, dist (F q X) (F q Y) ≤ K * dist X Y)
    (hs : ∀ x hx, ContinuousAt (fun q => F q (sm x hx)) q0) (X0 : Gm n p T) :
    ContinuousAt (fun z : Q × Gm n p T => F z.1 z.2) (q0, X0) := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (4*(K+1))
  have hη : 0 < η := by positivity
  have Kη : K * η < ε/4 := by
    simp only [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x, hx, hS⟩ := sm_dense X0 hη
  have e1 := (hs x hx).eventually (Metric.ball_mem_nhds _ (show 0 < ε/4 by positivity))
  rw [nhds_prod_eq]
  filter_upwards [(h.and e1).prod_mk (Metric.ball_mem_nhds X0 hη)] with z hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  have h0 := h.self_of_nhds
  have a1 := h1 z.2 (sm x hx)
  have a2 := h0 (sm x hx) X0
  rw [dist_comm] at hS
  have a3 := dist_triangle_right z.2 (sm x hx) X0
  have a4 : dist z.2 X0 < η := h3
  have a5 : dist (F z.1 (sm x hx)) (F q0 (sm x hx)) < ε/4 := h2
  have t1 := dist_triangle (F z.1 z.2) (F z.1 (sm x hx)) (F q0 X0)
  have t2 := dist_triangle (F z.1 (sm x hx)) (F q0 (sm x hx)) (F q0 X0)
  have b1 : K * dist z.2 (sm x hx) ≤ K * (η + η) := by gcongr; linarith
  have b2 : K * dist (sm x hx) X0 ≤ K * η := by gcongr
  change dist (F z.1 z.2) (F q0 X0) < ε
  linarith

theorem dil_sm (a : ℝ≥0) (x : Fin n → ℝ → ℝ) (hx) : dil a (sm x hx : Gm n p T) =
    sm (fun i t => a * x i t) (fun i => contDiff_const.mul (hx i)) :=
  Subtype.ext (funext fun j => funext fun w => funext fun I => by
    rw [dil_val]; exact (coord_scale x a _ _ _ _).symm)

theorem dil_cont : Continuous fun z : ℝ≥0 × Gm n p T => dil z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a0, X0⟩
  refine joint dil a0 (big (p := p) (a0+1)) (big_pos _).le ?_ ?_ X0
  · filter_upwards [gt_mem_nhds (lt_add_one a0)] with a ha X Y
    have b : big (p := p) a ≤ big (p := p) (a0+1) := by
      have : (a:ℝ) ≤ ((a0+1 : ℝ≥0):ℝ) := by exact_mod_cast ha.le
      unfold big; gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b dist_nonneg)
    rw [gm_dist _ _ (mul_nonneg (big_pos _).le dist_nonneg)]
    have := dil_lin a dist_nonneg ((gm_dist X Y dist_nonneg).1 le_rfl)
    intro j w m I hI
    simp only [dil_val]
    exact this j w m I hI
  · intro x hx
    simp only [dil_sm]
    refine (sm_family (fun (a : ℝ≥0) i t => a * x i t) (fun a i => contDiff_const.mul (hx i))
      fun i => ?_).continuousAt
    simp only [deriv_const_mul_field]
    have := (hx i).continuous_deriv (by simp)
    fun_prop

theorem rs_sm (q : Win T) (x : Fin n → ℝ → ℝ) (hx) : rs q (sm x hx : Gm n p T) =
    sm (sr q x) (sr_smooth q hx) :=
  Subtype.ext (funext fun j => funext fun w => funext fun I => by
    rw [rs_val]; exact congrFun (congrFun (congrFun (rsI_lift q hx) j) w) I)

theorem sr_deriv (q : Win T) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (i) (u : ℝ) :
    deriv (sr q x i) u = deriv (x i) (q.val.1 + (q.val.2-q.val.1)*(u/T)) * ((q.val.2-q.val.1)/T) := by
  have h1 : HasDerivAt (fun u : ℝ => q.val.1 + (q.val.2-q.val.1)*(u/T)) ((q.val.2-q.val.1)/T) u := by
    have := (((hasDerivAt_id u).div_const T).const_mul (q.val.2-q.val.1)).const_add q.val.1
    simpa [div_eq_mul_inv] using this
  exact (((hx i).differentiable (by simp) _).hasDerivAt.comp u h1).deriv

theorem rs_lip (q : Win T) (X Y : Gm n p T) : dist (rs q X) (rs q Y) ≤ dist X Y := by
  rw [gm_dist _ _ dist_nonneg]
  have := rs_lin q dist_nonneg ((gm_dist X Y dist_nonneg).1 le_rfl)
  intro j w m I hI
  simp only [rs_val]
  exact this j w m I hI

theorem rs_cont : Continuous fun z : Win T × Gm n p T => rs z.1 z.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨q0, X0⟩
  refine joint rs q0 1 zero_le_one (Eventually.of_forall fun q X Y => ?_) ?_ X0
  · rw [one_mul]; exact rs_lip q X Y
  · intro x hx
    simp only [rs_sm]
    refine (sm_family (fun (q : Win T) => sr q x) (fun q => sr_smooth q hx)
      fun i => ?_).continuousAt
    simp only [sr_deriv _ hx]
    have := (hx i).continuous_deriv (by simp)
    fun_prop
end

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]
def wl (c : Icc (0:ℝ) 1) : Win T := ⟨(0, c*T), le_rfl, mul_nonneg c.2.1 hT.out.le,
  mul_le_of_le_one_left hT.out.le c.2.2⟩
def wr (c : Icc (0:ℝ) 1) : Win T := ⟨(c*T, T), mul_nonneg c.2.1 hT.out.le,
  mul_le_of_le_one_left hT.out.le c.2.2, le_rfl⟩

end

section
open Set OMA.S_mo_337031_c2 OMA.P_mo_337031_c2 AnalyticCore RoughAlg

namespace CutEstimate

variable {n m : ℕ} {p T : ℝ}

/-- Contribution of a subfamily to the test, with the original indices. -/
def partNorm (j : Fin ⌊p⌋₊) (v : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∑ r ∈ S, |v r| ^ exponent j) ^ (exponent j)⁻¹

lemma partNorm_reindex (j : Fin ⌊p⌋₊) (v : Fin m → ℝ) (S : Finset (Fin m)) :
    partNorm j v S = tnorm p j (fun i => v (S.orderEmbOfFin rfl i)) := by
  let e := S.orderEmbOfFin rfl
  suffices h : (∑ r ∈ S, |v r| ^ exponent j) =
      ∑ i : Fin S.card, |v (e i)| ^ exponent j by
    unfold partNorm
    rw [h]
    rfl
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (S.orderIsoOfFin rfl).symm.toEquiv _ _ fun x => ?_
  have hx : e ((S.orderIsoOfFin rfl).symm x) = x.val :=
    congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply x)
  change |v x.val| ^ exponent j = |v (e ((S.orderIsoOfFin rfl).symm x))| ^ exponent j
  rw [hx]

variable [hp : Fact (1 ≤ p)]

include hp in
lemma partNorm_split (j : Fin ⌊p⌋₊) (v : Fin m → ℝ) (S : Finset (Fin m))
    (P : Fin m → Prop) [DecidablePred P] :
    partNorm j v S ≤ partNorm j v (S.filter P) + partNorm j v (S.filter fun r => ¬ P r) := by
  have hq := exponent_one_le hp.out j
  have hq' : 0 < exponent j := zero_lt_one.trans_le hq
  unfold partNorm
  rw [← Finset.sum_filter_add_sum_filter_not S P]
  exact real_rpow_add_le
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (inv_nonneg.mpr hq'.le) (by rw [← one_div]; exact (div_le_one hq').2 hq)

include hp in
lemma tnorm_one (j : Fin ⌊p⌋₊) (x : ℝ) :
    tnorm p j (fun _ : Fin 1 => x) = |x| := by
  have hq : 0 < exponent j := zero_lt_one.trans_le (exponent_one_le hp.out j)
  change (∑ _ : Fin 1, |x| ^ exponent j) ^ (exponent j)⁻¹ = |x|
  rw [Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hq.ne', Real.rpow_one]

include hp in
lemma crossing_norm (j : Fin ⌊p⌋₊) (v : Fin m → ℝ)
    {I : Fin m → Segment T} (hI : Ordered I) {u B : ℝ} (hB : 0 ≤ B)
    (S : Finset (Fin m)) (hS : ∀ r ∈ S, (I r).val.1 < u ∧ u < (I r).val.2)
    (hv : ∀ r ∈ S, |v r| ≤ B) : partNorm j v S ≤ B := by
  have hq : 0 < exponent j := zero_lt_one.trans_le (exponent_one_le hp.out j)
  have huniq : ∀ a ∈ S, ∀ b ∈ S, a = b := by
    intro a ha b hb
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((hS b hb).1.not_ge ((hS a ha).2.le.trans (hI a b h)))
    · exact h
    · exact False.elim ((hS a ha).1.not_ge ((hS b hb).2.le.trans (hI b a h)))
  unfold partNorm
  rcases S.eq_empty_or_nonempty with h | ⟨r, hr⟩
  · rw [h, Finset.sum_empty, Real.zero_rpow (inv_pos.mpr hq).ne']
    exact hB
  · rw [Finset.sum_eq_single_of_mem r hr (fun a ha hne => (hne (huniq a ha r hr)).elim),
        ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hq.ne', Real.rpow_one]
    exact hv r hr

include hp in
/-- First split off the left intervals, then the right intervals. -/
lemma test_split (j : Fin ⌊p⌋₊) (v : Fin m → ℝ) (I : Fin m → Segment T)
    (hI : Ordered I) (u : ℝ) {L R B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ S, (∀ r ∈ S, (I r).val.2 ≤ u) → partNorm j v S ≤ L)
    (hr : ∀ S, (∀ r ∈ S, u ≤ (I r).val.1) → partNorm j v S ≤ R)
    (hc : ∀ r, (I r).val.1 < u → u < (I r).val.2 → |v r| ≤ B) :
    tnorm p j v ≤ L + R + B := by
  let A := Finset.univ.filter (fun r => ¬ (I r).val.2 ≤ u)
  let C := A.filter (fun r => ¬ u ≤ (I r).val.1)
  have hC : ∀ r ∈ C, (I r).val.1 < u ∧ u < (I r).val.2 := by
    intro r h
    obtain ⟨ha, hnot⟩ := Finset.mem_filter.mp h
    exact ⟨not_le.mp hnot, not_le.mp (Finset.mem_filter.mp ha).2⟩
  rw [add_assoc]
  change partNorm j v Finset.univ ≤ _
  refine (partNorm_split j v _ (fun r => (I r).val.2 ≤ u)).trans (add_le_add
    (hl _ (fun _ h => (Finset.mem_filter.mp h).2)) ?_)
  refine (partNorm_split j v A (fun r => u ≤ (I r).val.1)).trans (add_le_add
    (hr _ (fun _ h => (Finset.mem_filter.mp h).2)) ?_)
  exact crossing_norm j v hI hB C hC (fun r h => hc r (hC r h).1 (hC r h).2)

variable [hT : Fact (0 < T)]

/-- The inverse affine map on the window preserves both strict lengths
and the weak inequalities separating consecutive intervals. -/
lemma pullback (q : Win T) (hq : q.val.1 < q.val.2)
    (I : Fin m → Segment T) (hI : Ordered I)
    (hin : ∀ r, q.val.1 ≤ (I r).val.1 ∧ (I r).val.2 ≤ q.val.2) :
    ∃ J : Fin m → Segment T, Ordered J ∧ ∀ r, seg q hq (J r) = I r := by
  let f : ℝ → ℝ := fun t => (t - q.val.1) / (q.val.2 - q.val.1) * T
  have hd := sub_pos.mpr hq
  have hmono : StrictMono f := by
    intro s t hst
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (by linarith : s - q.val.1 < t - q.val.1) hd) hT.out
  have hleft : f q.val.1 = 0 := by simp [f]
  have hright : f q.val.2 = T := by simp [f, div_self hd.ne']
  let J : Fin m → Segment T := fun r =>
    ⟨(f (I r).val.1, f (I r).val.2),
      hleft.ge.trans (hmono.monotone (hin r).1), hmono (I r).property.2.1,
      (hmono.monotone (hin r).2).trans hright.le⟩
  refine ⟨J, fun a b hab => hmono.monotone (hI a b hab), ?_⟩
  have hinv (t : ℝ) : q.val.1 + (q.val.2 - q.val.1) * (f t / T) = t := by
    unfold f
    rw [mul_div_cancel_right₀ _ hT.out.ne', mul_div_cancel₀ _ hd.ne']
    ring
  intro r
  exact Subtype.ext (Prod.ext (hinv (I r).val.1) (hinv (I r).val.2))

lemma window_test (q : Win T) (hq : q.val.1 < q.val.2) (X Y : Gm n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (I : Fin m → Segment T) (hI : Ordered I)
    (hin : ∀ r, q.val.1 ≤ (I r).val.1 ∧ (I r).val.2 ≤ q.val.2) :
    tnorm p j (fun r => X.val j w (I r) - Y.val j w (I r)) ≤ dist (rs q X) (rs q Y) := by
  obtain ⟨J, hord, heq⟩ := pullback q hq I hI hin
  have hb := (gm_dist (rs q X) (rs q Y) dist_nonneg).mp le_rfl j w m J hord
  simpa only [rs_val, dif_pos hq, heq] using hb

lemma window_part (q : Win T) (hq : q.val.1 < q.val.2) (X Y : Gm n p T)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (I : Fin m → Segment T) (hI : Ordered I) (S : Finset (Fin m))
    (hin : ∀ r ∈ S, q.val.1 ≤ (I r).val.1 ∧ (I r).val.2 ≤ q.val.2) :
    partNorm j (fun r => X.val j w (I r) - Y.val j w (I r)) S ≤ dist (rs q X) (rs q Y) := by
  rw [partNorm_reindex]
  let e := S.orderEmbOfFin rfl
  exact window_test q hq X Y j w (fun i => I (e i))
    (fun _ _ hab => hI _ _ (e.strictMono hab))
    (fun i => hin _ (S.orderEmbOfFin_mem rfl i))

lemma window_eval (q : Win T) (hq : q.val.1 < q.val.2) (X Y : Gm n p T)
    (I : Segment T) (hin : q.val.1 ≤ I.val.1 ∧ I.val.2 ≤ q.val.2)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) :
    |X.val j w I - Y.val j w I| ≤ dist (rs q X) (rs q Y) := by
  have hb := window_test q hq X Y j w (fun _ : Fin 1 => I)
    (by intro a b hab; omega) (fun _ => hin)
  rw [tnorm_one] at hb
  exact hb

lemma window_abs (q : Win T) (hq : q.val.1 < q.val.2) (X : Gm n p T)
    (I : Segment T) (hin : q.val.1 ≤ I.val.1 ∧ I.val.2 ≤ q.val.2)
    (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n) :
    |X.val j w I| ≤ dist (rs q X) oo := by
  have hz : rs q (oo : Gm n p T) = oo := by
    apply Subtype.ext
    funext k v J
    rw [rs_val, dif_pos hq, oo_val, oo_val]
  simpa only [hz, oo_val, sub_zero] using window_eval q hq X oo I hin j w

/-- The empty word costs one in the absolute bound and cancels in the
difference. Words above the truncation level contribute zero. -/
lemma word_bounds (q : Win T) (hq : q.val.1 < q.val.2) (X Y : Gm n p T)
    (I : Segment T) (hin : q.val.1 ≤ I.val.1 ∧ I.val.2 ≤ q.val.2)
    (v : List (Fin n)) :
    |incTAlg X.val I.val.1 I.val.2 v - incTAlg Y.val I.val.1 I.val.2 v| ≤
      dist (rs q X) (rs q Y) ∧
    |incTAlg X.val I.val.1 I.val.2 v| ≤ 1 + dist (rs q X) oo := by
  by_cases hv : v = []
  · subst v
    rw [incTAlg_nil, incTAlg_nil, sub_self, abs_zero, abs_one]
    exact ⟨dist_nonneg, le_add_of_nonneg_right dist_nonneg⟩
  by_cases hk : v.length - 1 < ⌊p⌋₊
  · have hlen : v.length = (v.length - 1) + 1 := by
      have := List.length_pos_iff.mpr hv
      omega
    let j : Fin ⌊p⌋₊ := ⟨v.length - 1, hk⟩
    let w : Fin (j.val + 1) → Fin n := listToFin v hlen
    simp only [incTAlg, dif_neg hv, dif_pos I.property, dif_pos hk]
    exact ⟨window_eval q hq X Y I hin j w,
      (window_abs q hq X I hin j w).trans (le_add_of_nonneg_left zero_le_one)⟩
  · simp only [incTAlg, dif_neg hv, dif_pos I.property, dif_neg hk, sub_self, abs_zero]
    exact ⟨dist_nonneg, add_nonneg zero_le_one dist_nonneg⟩

/-- Each cut of the word contributes at most N * L + M * R. -/
lemma tMul_diff (a a' b b' : TAlg n) (v : List (Fin n)) {k : ℕ} (hv : v.length ≤ k)
    {L M R N : ℝ}
    (hleft : ∀ u, |a' u - a u| ≤ L ∧ |a' u| ≤ M)
    (hright : ∀ u, |b u - b' u| ≤ R ∧ |b u| ≤ N) :
    |tMul a b v - tMul a' b' v| ≤ ((k : ℝ) + 1) * (N * L + M * R) := by
  have hterm (u w : List (Fin n)) : |a u * b w - a' u * b' w| ≤ N * L + M * R := by
    obtain ⟨hL, hM⟩ := hleft u
    obtain ⟨hR, hN⟩ := hright w
    rw [show a u * b w - a' u * b' w = b w * (a u - a' u) + a' u * (b w - b' w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_sub_comm (a u)]
    exact add_le_add (mul_le_mul hN hL (abs_nonneg _) ((abs_nonneg _).trans hN))
      (mul_le_mul hM hR (abs_nonneg _) ((abs_nonneg _).trans hM))
  have hnn := (abs_nonneg _).trans (hterm [] [])
  unfold tMul
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (v.length + 1), (N * L + M * R) :=
      Finset.sum_le_sum fun i _ => hterm (v.take i) (v.drop i)
    _ = ((v.length : ℝ) + 1) * (N * L + M * R) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hv) le_rfl) hnn

/-- Chen's formula controls the single interval straddling the cut. -/
lemma crossing_eval (c : Icc (0 : ℝ) 1) (hl : 0 < c.val * T) (hr : c.val * T < T)
    (X Y : Gm n p T) (j : Fin ⌊p⌋₊) (w : Fin (j.val + 1) → Fin n)
    (I : Segment T) (hs : I.val.1 < c.val * T) (ht : c.val * T < I.val.2) :
    |X.val j w I - Y.val j w I| ≤
      ((⌊p⌋₊ : ℝ) + 1) * ((1 + dist (rs (wr c) X) oo) * dist (rs (wl c) X) (rs (wl c) Y) +
        (1 + dist (rs (wl c) Y) oo) * dist (rs (wr c) X) (rs (wr c) Y)) := by
  let A : Segment T := ⟨(I.val.1, c.val * T), I.property.1, hs, hr.le⟩
  let B : Segment T := ⟨(c.val * T, I.val.2), hl.le, ht, I.property.2.2⟩
  have hleft := word_bounds (wl c) hl Y X A ⟨I.property.1, le_rfl⟩
  have hright := word_bounds (wr c) hr X Y B ⟨le_rfl, I.property.2.2⟩
  rw [dist_comm (rs (wl c) Y) (rs (wl c) X)] at hleft
  have hw : (List.ofFn w).length ≤ ⌊p⌋₊ := by
    rw [List.length_ofFn]
    exact j.isLt
  rw [← incTAlg_ofFn X.val j w I, ← incTAlg_ofFn Y.val j w I,
    geometric_chen hp.out hT.out X I.property.1 hs.le ht.le I.property.2.2 _ hw,
    geometric_chen hp.out hT.out Y I.property.1 hs.le ht.le I.property.2.2 _ hw]
  exact tMul_diff _ _ _ _ _ hw hleft hright

end CutEstimate

open CutEstimate

variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

theorem cut_est (c : Icc (0:ℝ) 1) (h0 : 0 < c.1) (h1 : c.1 < 1) (X Y : Gm n p T) :
    dist X Y ≤ ((⌊p⌋₊:ℝ)+2) * ((1 + dist (rs (wr c) X) oo) * dist (rs (wl c) X) (rs (wl c) Y) +
      (1 + dist (rs (wl c) Y) oo) * dist (rs (wr c) X) (rs (wr c) Y)) := by
  have hl : 0 < c.val * T := mul_pos h0 hT.out
  have hr : c.val * T < T := (mul_lt_mul_of_pos_right h1 hT.out).trans_eq (one_mul T)
  let L := dist (rs (wl c) X) (rs (wl c) Y)
  let R := dist (rs (wr c) X) (rs (wr c) Y)
  let B := (1 + dist (rs (wr c) X) oo) * L + (1 + dist (rs (wl c) Y) oo) * R
  have hL : 0 ≤ L := dist_nonneg
  have hR : 0 ≤ R := dist_nonneg
  have hadd : L + R ≤ B := by
    unfold B
    rw [add_mul, add_mul, one_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_right (mul_nonneg dist_nonneg hL))
      (le_add_of_nonneg_right (mul_nonneg dist_nonneg hR))
  have hB : 0 ≤ B := (add_nonneg hL hR).trans hadd
  refine (gm_dist X Y (B := ((⌊p⌋₊ : ℝ) + 2) * B) (by positivity)).mpr ?_
  intro j w m I hI
  let v := fun r => X.val j w (I r) - Y.val j w (I r)
  calc
    tnorm p j v ≤ L + R + ((⌊p⌋₊ : ℝ) + 1) * B := by
      refine test_split j v I hI (c.val * T) (by positivity) ?_ ?_ ?_
      · intro S hS
        exact window_part (wl c) hl X Y j w I hI S (fun r h => ⟨(I r).property.1, hS r h⟩)
      · intro S hS
        exact window_part (wr c) hr X Y j w I hI S (fun r h => ⟨hS r h, (I r).property.2.2⟩)
      · exact fun r hs ht => crossing_eval c hl hr X Y j w (I r) hs ht
    _ ≤ B + ((⌊p⌋₊ : ℝ) + 1) * B := add_le_add hadd le_rfl
    _ = ((⌊p⌋₊ : ℝ) + 2) * B := by ring

end

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

theorem sm_congr {x y : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (h : ∀ i t, t ∈ Icc 0 T → deriv (x i) t = deriv (y i) t) : (sm x hx : Gm n p T) = sm y hy :=
  Subtype.ext (funext fun j => funext fun w => funext fun I =>
    SmoothApprox.same_lift ⟨x, hx⟩ ⟨y, hy⟩ j w I fun i t ht =>
      h i t ⟨I.property.1.trans ht.1, ht.2.trans I.property.2.2⟩)

/-- a velocity which, for d > 0, switches from that of l to that of r between the times c and c + d -/
def swv (l r : Fin n → ℝ → ℝ) (c d : ℝ) (i : Fin n) (u : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((u-c)/d)) * deriv (l i) u +
    Real.smoothTransition ((u-c)/d) * deriv (r i) u

theorem swv_smooth {l r : Fin n → ℝ → ℝ} (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hr : ∀ i, ContDiff ℝ ∞ (r i)) (c d : ℝ) (i) : ContDiff ℝ ∞ (swv l r c d i) := by
  have hw : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition ((u-c)/d) :=
    AnalyticCore.smoothTransition_smooth.comp ((contDiff_id.sub contDiff_const).div_const d)
  exact ((contDiff_const.sub hw).mul (contDiff_infty_iff_deriv.mp (hl i)).2).add
    (hw.mul (contDiff_infty_iff_deriv.mp (hr i)).2)

/-- the primitive of `swv`; for smooth l and r it is a path with that velocity -/
def sw (l r : Fin n → ℝ → ℝ) (c d : ℝ) (i : Fin n) : ℝ → ℝ := SmoothApprox.anti (swv l r c d i)
theorem sw_smooth {l r : Fin n → ℝ → ℝ} (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hr : ∀ i, ContDiff ℝ ∞ (r i)) (c d : ℝ) (i) : ContDiff ℝ ∞ (sw l r c d i) :=
  (SmoothApprox.primitive _ (swv_smooth hl hr c d i)).1
theorem sw_deriv {l r : Fin n → ℝ → ℝ} (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hr : ∀ i, ContDiff ℝ ∞ (r i)) (c d : ℝ) (i) : deriv (sw l r c d i) = swv l r c d i :=
  (SmoothApprox.primitive _ (swv_smooth hl hr c d i)).2

/-- for b > 0, the path x on [0,T] traversed over the window [a, a + b * T] -/
def spr (a b : ℝ) (x : Fin n → ℝ → ℝ) (i : Fin n) (u : ℝ) : ℝ := x i ((u-a)/b)
theorem spr_smooth (a b : ℝ) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (i) :
    ContDiff ℝ ∞ (spr a b x i) := (hx i).comp ((contDiff_id.sub contDiff_const).div_const b)
theorem spr_deriv (a b : ℝ) {x : Fin n → ℝ → ℝ} (hx : ∀ i, ContDiff ℝ ∞ (x i)) (i) (u : ℝ) :
    deriv (spr a b x i) u = deriv (x i) ((u-a)/b) / b := by
  have h1 : HasDerivAt (fun u : ℝ => (u-a)/b) (1/b) u := ((hasDerivAt_id u).sub_const a).div_const b
  have := (((hx i).differentiable (by simp) _).hasDerivAt.comp u h1).deriv
  rw [mul_one_div] at this
  exact this

theorem rs_oo (q : Win T) : rs q (oo : Gm n p T) = oo :=
  Subtype.ext (funext fun j => funext fun w => funext fun I => by
    rw [rs_val]; split_ifs <;> simp only [oo_val])

theorem join_dense (c : Icc (0:ℝ) 1) (h0 : 0 < c.1) (h1 : c.1 < 1)
    (x y : Fin n → ℝ → ℝ) (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z hz, rs (wl c) (sm z hz : Gm n p T) = sm x hx ∧
      dist (rs (wr c) (sm z hz : Gm n p T)) (sm y hy) < ε := by
  have t := hT.out
  obtain ⟨c, hc⟩ := c
  change 0 < c at h0
  change c < 1 at h1
  have c1 : 0 < 1 - c := by linarith
  let l := spr 0 c x
  let r := spr (c*T) (1-c) y
  have hl : ∀ i, ContDiff ℝ ∞ (l i) := spr_smooth 0 c hx
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := spr_smooth (c*T) (1-c) hy
  let q : Win T := wr ⟨c,hc⟩
  have hq (u : ℝ) : q.val.1 + (q.val.2-q.val.1)*(u/T) = c*T + (1-c)*u := by
    simp only [q, wr]; field_simp
  have hq' : (q.val.2-q.val.1)/T = 1-c := by simp only [q, wr]; field_simp
  -- bound for the two velocities
  obtain ⟨M1, hM1, b1⟩ := deriv_bound (sr_smooth q hl) T
  obtain ⟨M2, hM2, b2⟩ := deriv_bound hy T
  let M := max M1 M2
  have hM : 0 ≤ M := hM1.trans (le_max_left _ _)
  obtain ⟨C, hC, sd⟩ := sm_dist (n := n) (p := p) (T := T) M hM
  let K : ℝ := ((⌊p⌋₊:ℝ)+2) * ((1 + dist (sm y hy : Gm n p T) oo) * (C * (2*M)))
  have hK : 0 ≤ K := by positivity
  let δ := min (1/2) (ε / (2*(K+1)))
  have hδ : 0 < δ := by positivity
  have δ2 : δ ≤ 1/2 := min_le_left _ _
  have Kδ : K * δ < ε := by
    calc K * δ ≤ K * (ε / (2*(K+1))) := by gcongr; exact min_le_right _ _
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith
  let d := (1-c)*(δ*T)
  have hd : 0 < d := by positivity
  let z := sw l r (c*T) d
  have hz : ∀ i, ContDiff ℝ ∞ (z i) := sw_smooth hl hr (c*T) d
  refine ⟨z, hz, ?_, ?_⟩
  · rw [rs_sm]
    refine sm_congr _ _ fun i u hu => ?_
    rw [sr_deriv _ hz, sw_deriv hl hr]
    have e : (wl (T := T) ⟨c,hc⟩).val.1 + ((wl (T := T) ⟨c,hc⟩).val.2 - (wl (T := T) ⟨c,hc⟩).val.1) * (u/T) = c*u := by
      simp only [wl]; field_simp; ring
    have e' : ((wl (T := T) ⟨c,hc⟩).val.2 - (wl (T := T) ⟨c,hc⟩).val.1)/T = c := by
      simp only [wl]; field_simp; ring
    rw [e, e', swv, Real.smoothTransition.zero_of_nonpos, spr_deriv 0 c hx]
    · rw [sub_zero, sub_zero, mul_div_cancel_left₀ _ h0.ne', zero_mul, add_zero, one_mul,
        div_mul_cancel₀ _ h0.ne']
    · refine div_nonpos_of_nonpos_of_nonneg ?_ hd.le
      nlinarith [hu.2]
  · let X : Gm n p T := rs q (sm z hz)
    let Y : Gm n p T := sm y hy
    let v := sr q z
    have hv : ∀ i, ContDiff ℝ ∞ (v i) := sr_smooth q hz
    have hX : X = sm v hv := rs_sm q z hz
    have dv (i u) : deriv (v i) u = (1 - Real.smoothTransition (u/(δ*T))) * deriv (sr q l i) u +
        Real.smoothTransition (u/(δ*T)) * deriv (y i) u := by
      have a1 : (c*T + (1-c)*u - c*T)/d = u/(δ*T) := by simp only [d]; field_simp; ring
      have a2 : (c*T + (1-c)*u - c*T)/(1-c) = u := by field_simp; ring
      rw [sr_deriv _ hz, sr_deriv _ hl, sw_deriv hl hr, hq, hq', swv, a1,
        spr_deriv (c*T) (1-c) hy, a2]
      field_simp
    have bv (i u) (hu : u ∈ Icc 0 T) : |deriv (v i) u| ≤ M := by
      have s0 := Real.smoothTransition.nonneg (u/(δ*T))
      have s1 := Real.smoothTransition.le_one (u/(δ*T))
      have h1 := (b1 i u hu).trans (le_max_left M1 M2)
      have h2 := (b2 i u hu).trans (le_max_right M1 M2)
      rw [dv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg s0, abs_of_nonneg (sub_nonneg.2 s1)]
      calc _ ≤ (1 - Real.smoothTransition (u/(δ*T))) * M + Real.smoothTransition (u/(δ*T)) * M := by
            have := sub_nonneg.2 s1
            gcongr
        _ = M := by ring
    let e : Icc (0:ℝ) 1 := ⟨δ, hδ.le, by linarith⟩
    have same : rs (wr e) X = rs (wr e) Y := by
      rw [hX, rs_sm, rs_sm]
      refine sm_congr _ _ fun i u hu => ?_
      rw [sr_deriv _ hv, sr_deriv _ hy, dv, Real.smoothTransition.one_of_one_le]
      · ring
      · rw [one_le_div (by positivity)]
        have : 0 ≤ u/T := div_nonneg hu.1 t.le
        have : δ*T ≤ T := by nlinarith
        simp only [wr, e]; nlinarith
    have near : dist (rs (wl e) X) (rs (wl e) Y) ≤ C * (δ*(2*M)) := by
      rw [hX, rs_sm, rs_sm]
      have e1 : ((wl (T := T) e).val.2 - (wl (T := T) e).val.1)/T = δ := by
        simp only [wl, e]; field_simp; ring
      have e2 (u : ℝ) (hu : u ∈ Icc 0 T) :
          (wl (T := T) e).val.1 + ((wl (T := T) e).val.2 - (wl (T := T) e).val.1)*(u/T) ∈ Icc 0 T := by
        have : (wl (T := T) e).val.1 + ((wl (T := T) e).val.2 - (wl (T := T) e).val.1)*(u/T) = δ*u := by
          simp only [wl, e]; field_simp; ring
        rw [this]
        exact ⟨mul_nonneg hδ.le hu.1, by nlinarith [hu.1, hu.2]⟩
      have small (a : ℝ) (ha : |a| ≤ M) : |a*δ| ≤ δ*M := by
        rw [abs_mul, abs_of_pos hδ, mul_comm]; gcongr
      refine sd _ _ _ _ _ (by positivity) fun i u hu => ?_
      rw [sr_deriv _ hv, sr_deriv _ hy, e1]
      have a1 := small _ (bv i _ (e2 u hu))
      have a2 := small _ ((b2 i _ (e2 u hu)).trans (le_max_right M1 M2))
      have a3 : δ*M ≤ M := by nlinarith
      refine ⟨a1.trans a3, a2.trans a3, (abs_sub _ _).trans ?_⟩
      linarith
    have ce := cut_est e hδ (by change δ < 1; linarith) Y X
    rw [same, dist_self, mul_zero, add_zero] at ce
    have b3 : dist (rs (wr e) Y) oo ≤ dist Y oo := by
      have := rs_lip (wr e) Y oo
      rwa [rs_oo] at this
    change dist X Y < ε
    rw [dist_comm]
    refine ce.trans_lt (lt_of_le_of_lt ?_ Kδ)
    rw [dist_comm (rs (wl e) Y)]
    calc _ ≤ ((⌊p⌋₊:ℝ)+2) * ((1 + dist Y oo) * (C * (δ*(2*M)))) := by gcongr
      _ = K * δ := by simp only [K, Y]; ring
end

namespace DriftAux
open RoughAlg

section

variable {n : ℕ} {x y : Fin n → ℝ → ℝ}

def shift (x : Fin n → ℝ → ℝ) (a : ℝ) (i : Fin n) (t : ℝ) := x i t + a * t

lemma smooth_shift (hx : ∀ i, ContDiff ℝ ∞ (x i)) (a : ℝ) :
    ∀ i, ContDiff ℝ ∞ (shift x a i) :=
  fun i => (hx i).add (contDiff_const.mul contDiff_id)

def sig (x : Fin n → ℝ → ℝ) (s t : ℝ) : TAlg n := fun w => lcoord x s w t

lemma diag (x : Fin n → ℝ → ℝ) (s : ℝ) : sig x s s = tOne :=
  funext (lcoord_self x s)

lemma chen (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s u t : ℝ) :
    tMul (sig x s u) (sig x u t) = sig x s t :=
  funext fun w => (lcoord_chen hx s u w t).symm

def vel (x : Fin n → ℝ → ℝ) (r : ℝ) := tVec (fun i => deriv (x i) r)

/-- At equal endpoints the derivative is supported on one-letter words. -/
lemma diag_deriv (hx : ∀ i, ContDiff ℝ ∞ (x i)) (r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun u => sig x r u w) (vel x r w) r := by
  cases w using List.reverseRecOn with
  | nil => exact hasDerivAt_const r 1
  | append_singleton w i =>
    have h := lcoord_hasDerivAt hx r w i r
    rw [lcoord_self] at h
    change HasDerivAt (lcoord x r (w ++ [i])) _ r
    cases w with
    | nil => simpa [tOne, vel, tVec] using h
    | cons j v =>
      cases v <;> simpa [tOne, vel, tVec] using h

lemma right_deriv (hx : ∀ i, ContDiff ℝ ∞ (x i)) (s r : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun u => sig x s u w) (tMul (sig x s r) (vel x r) w) r := by
  have h := tMul_hasDerivAt (f := fun _ => sig x s r) (g := sig x r)
    (f' := fun _ => 0) (g' := vel x) (r := r)
    (fun v => hasDerivAt_const r (sig x s r v)) (diag_deriv hx r) w
  simpa only [chen hx, zero_tMul, Pi.zero_apply, zero_add] using h

/-- Solve Chen's identity for the empty-prefix term. Every other suffix
is strictly shorter, so its differentiability is already known. -/
lemma left_diff (hx : ∀ i, ContDiff ℝ ∞ (x i)) (r t : ℝ) (w : List (Fin n)) :
    DifferentiableAt ℝ (fun u => sig x u t w) r := by
  suffices ∀ k : ℕ, ∀ v : List (Fin n), v.length ≤ k →
      DifferentiableAt ℝ (fun u => sig x u t v) r from this w.length w le_rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst v
    exact differentiableAt_const (1 : ℝ)
  | succ k ih =>
    intro v hv
    have he : (fun u => sig x u t v) = fun u => sig x r t v -
        ∑ j ∈ Finset.range v.length,
          sig x r u (v.take (j+1)) * sig x u t (v.drop (j+1)) := by
      funext u
      have h := congrFun (chen hx r u t) v
      rw [tMul, Finset.sum_range_succ'] at h
      simp only [List.take_zero, List.drop_zero, show sig x r u [] = 1 from rfl,
        one_mul] at h
      exact eq_sub_of_add_eq (by rw [add_comm]; exact h)
    rw [he]
    exact (DifferentiableAt.fun_sum fun j _ =>
      (right_deriv hx r r _).differentiableAt.mul
        (ih (v.drop (j+1)) (by rw [List.length_drop]; omega))).const_sub _

/-- The left endpoint contributes the negative left multiplication
by the velocity. Differentiate the constant Chen product at the cut r. -/
lemma left_deriv (hx : ∀ i, ContDiff ℝ ∞ (x i)) (r t : ℝ) (w : List (Fin n)) :
    HasDerivAt (fun u => sig x u t w) (-(tMul (vel x r) (sig x r t) w)) r := by
  let D : TAlg n := fun v => deriv (fun u => sig x u t v) r
  have hd (v) : HasDerivAt (fun u => sig x u t v) (D v) r :=
    (left_diff hx r t v).hasDerivAt
  have h := tMul_hasDerivAt (f := sig x r) (g := fun u => sig x u t)
    (f' := vel x) (g' := fun _ => D) (diag_deriv hx r) hd w
  simp only [chen hx, diag, tOne_mul] at h
  have he := h.unique (hasDerivAt_const r (sig x r t w))
  have he' : D w = -(tMul (vel x r) (sig x r t) w) := by linarith
  rw [← he']
  exact hd w

end

section

variable {n : ℕ} {x y : Fin n → ℝ → ℝ}

lemma shift_vel (hx : ∀ i, ContDiff ℝ ∞ (x i)) (a r : ℝ) :
    vel (shift x a) r - vel x r = tVec (fun _ => a) := by
  have hd (i) : deriv (shift x a i) r = deriv (x i) r + a := by
    have h := ((hx i).differentiable (by simp) r).hasDerivAt.fun_add
      ((hasDerivAt_id r).const_mul a)
    change deriv (fun t => x i t + a * t) r = _
    simpa using h.deriv
  funext w
  match w with
  | [] => simp [vel, tVec]
  | [i] => simp [vel, tVec, hd]
  | i :: j :: v => simp [vel, tVec]

lemma vec_cons (B : TAlg n) (a : ℝ) (i : Fin n) (v : List (Fin n)) :
    tMul (tVec (fun _ => a)) B (i :: v) = a * B v := by
  rw [tMul, Finset.sum_eq_single 1]
  · simp [tVec]
  · intro j hjm hj
    match j, v with
    | 0, _ => simp [tVec]
    | 1, _ => exact (hj rfl).elim
    | k+2, [] => simp at hjm
    | k+2, l :: v => simp [tVec]
  · simp

lemma insert_vec (A B : TAlg n) (a : ℝ) (w : List (Fin n)) :
    tMul A (tMul (tVec (fun _ => a)) B) w =
      ∑ j ∈ Finset.range w.length, A (w.take j) * (a * B (w.drop (j+1))) := by
  rw [tMul, Finset.sum_range_succ, List.drop_length]
  have h0 : tMul (tVec (fun _ : Fin n => a)) B [] = 0 := by simp [tMul, tVec]
  rw [h0, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [← List.drop_drop]
  cases hw : w.drop j with
  | nil => exact (hj'.not_ge (List.drop_eq_nil_iff.mp hw)).elim
  | cons i v => rw [vec_cons]; rfl

def bridge (x : Fin n → ℝ → ℝ) (a s t : ℝ) (w : List (Fin n)) (u : ℝ) :=
  tMul (sig (shift x a) s u) (sig x u t) w

def rate (x : Fin n → ℝ → ℝ) (a s t : ℝ) (w : List (Fin n)) (u : ℝ) :=
  ∑ j ∈ Finset.range w.length,
    sig (shift x a) s u (w.take j) * (a * sig x u t (w.drop (j+1)))

/-- The two occurrences of the velocity at the cut cancel. -/
lemma bridge_deriv (hx : ∀ i, ContDiff ℝ ∞ (x i)) (a s t : ℝ)
    (w : List (Fin n)) (r : ℝ) :
    HasDerivAt (bridge x a s t w) (rate x a s t w r) r := by
  let A := sig (shift x a) s
  let B := fun u => sig x u t
  have h := tMul_hasDerivAt (f := A) (g := B)
    (f' := fun u => tMul (A u) (vel (shift x a) u))
    (g' := fun u => -tMul (vel x u) (B u))
    (right_deriv (smooth_shift hx a) s r) (left_deriv hx r t) w
  have hneg : -tMul (vel x r) (B r) = 0 - tMul (vel x r) (B r) := (zero_sub _).symm
  rw [tMul_assoc, hneg, tMul_sub, tMul_zero, zero_sub, Pi.neg_apply, ← sub_eq_add_neg,
    ← Pi.sub_apply, ← tMul_sub, ← sub_tMul, shift_vel hx, insert_vec] at h
  exact h

lemma bridge_jump (x : Fin n → ℝ → ℝ) (a s t : ℝ) (w : List (Fin n)) :
    bridge x a s t w t - bridge x a s t w s =
      sig (shift x a) s t w - sig x s t w := by
  simp only [bridge, diag, tMul_one, tOne_mul]

end

section

/-- A common size bound, also bounding the difference in units of δ. -/
structure PairBd (δ K x y : ℝ) : Prop where
  fst : |x| ≤ K
  snd : |y| ≤ K
  diff : |x - y| ≤ K * δ

namespace PairBd

variable {δ A B x y u v : ℝ}

lemma nonneg (h : PairBd δ A x y) : 0 ≤ A :=
  (abs_nonneg x).trans h.fst

lemma mono (h : PairBd δ A x y) (hδ : 0 ≤ δ) (hab : A ≤ B) : PairBd δ B x y :=
  ⟨h.fst.trans hab, h.snd.trans hab, h.diff.trans (mul_le_mul_of_nonneg_right hab hδ)⟩

lemma add (h : PairBd δ A x y) (g : PairBd δ B u v) :
    PairBd δ (A+B) (x+u) (y+v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.fst g.fst),
    (abs_add_le _ _).trans (add_le_add h.snd g.snd), ?_⟩
  rw [show x+u-(y+v) = (x-y)+(u-v) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.diff g.diff)

lemma mul (h : PairBd δ A x y) (g : PairBd δ B u v) :
    PairBd δ (A*B + A*B) (x*u) (y*v) := by
  have hh := le_add_of_nonneg_right (a := A*B) (mul_nonneg h.nonneg g.nonneg)
  constructor
  · rw [abs_mul]
    exact (mul_le_mul h.fst g.fst (abs_nonneg _) h.nonneg).trans hh
  · rw [abs_mul]
    exact (mul_le_mul h.snd g.snd (abs_nonneg _) h.nonneg).trans hh
  · rw [show x*u-y*v = x*(u-v)+(x-y)*v by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    calc
      _ ≤ A * (B * δ) + (A * δ) * B :=
        add_le_add (mul_le_mul h.fst g.diff (abs_nonneg _) h.nonneg)
          (mul_le_mul h.diff g.snd (abs_nonneg _) ((abs_nonneg _).trans h.diff))
      _ = _ := by ring

lemma sum {k : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i ∈ Finset.range k, PairBd δ A (f i) (g i)) :
    PairBd δ (k*A) (∑ i ∈ Finset.range k, f i) (∑ i ∈ Finset.range k, g i) := by
  have est (F : ℕ → ℝ) (M : ℝ) (hF : ∀ i ∈ Finset.range k, |F i| ≤ M) :
      |∑ i ∈ Finset.range k, F i| ≤ k*M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using (Finset.sum_le_sum hF)
  refine ⟨est f A fun i hi => (h i hi).fst, est g A fun i hi => (h i hi).snd, ?_⟩
  rw [← Finset.sum_sub_distrib, mul_assoc]
  exact est (fun i => f i - g i) (A*δ) fun i hi => (h i hi).diff

lemma jump {s t : ℝ} (hst : s ≤ t) {f g f' g' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (hg : ∀ r, HasDerivAt g (g' r) r)
    (h : ∀ r ∈ Icc s t, PairBd δ A (f' r) (g' r)) :
    PairBd δ (A * (t-s)) (f t - f s) (g t - g s) := by
  have est (F D : ℝ → ℝ) (M : ℝ) (hd : ∀ r, HasDerivAt F (D r) r)
      (hb : ∀ r ∈ Icc s t, |D r| ≤ M) : |F t - F s| ≤ M * (t-s) := by
    rw [← Real.norm_eq_abs]
    exact norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := t) (f' := D)
      (fun r _ => (hd r).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hb r ⟨hr.1, hr.2.le⟩) t ⟨hst, le_rfl⟩
  refine ⟨est f f' A hf fun r hr => (h r hr).fst,
    est g g' A hg fun r hr => (h r hr).snd, ?_⟩
  rw [show f t - f s - (g t - g s) = (f t - g t) - (f s - g s) by ring,
    mul_right_comm]
  exact est (fun r => f r - g r) (fun r => f' r - g' r) (A*δ)
    (fun r => (hf r).fun_sub (hg r)) fun r hr => (h r hr).diff

end PairBd

end

section

variable {n : ℕ} {x y : Fin n → ℝ → ℝ}

def Levels (T δ M : ℝ) (k : ℕ) (x y : Fin n → ℝ → ℝ) : Prop :=
  ∀ w : List (Fin n), w.length ≤ k → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    PairBd δ M (sig x s t w) (sig y s t w)

def Corrections (T δ H : ℝ) (k : ℕ) (x y : Fin n → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ w : List (Fin n), w.length ≤ k → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
    PairBd δ (H * (t-s)) (sig (shift x a) s t w - sig x s t w)
      (sig (shift y b) s t w - sig y s t w)

/-- Every term of the derivative in `bridge_deriv` has a shifted prefix of length at most k. -/
lemma correction_step {T δ M C a b : ℝ} {k : ℕ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (hab : PairBd δ M a b) (hxy : Levels T δ M (k+1) x y)
    (hi : Levels T δ C k (shift x a) (shift y b)) :
    Corrections T δ (((k+1 : ℕ) : ℝ) * (C*(M*M+M*M) + C*(M*M+M*M))) (k+1) x y a b := by
  intro w hw s t hs hst ht
  rw [← bridge_jump, ← bridge_jump]
  refine PairBd.jump hst (bridge_deriv hx a s t w) (bridge_deriv hy b s t w) ?_
  intro r hr
  have hm := hab.nonneg
  have hlen : (w.length : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast hw
  refine PairBd.mono ?_ hδ (mul_le_mul_of_nonneg_right hlen (by positivity))
  unfold rate
  apply PairBd.sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have left := hi (w.take j) (by rw [List.length_take]; omega) s r hs hr.1 (hr.2.trans ht)
  have right := hxy (w.drop (j+1)) (by rw [List.length_drop]; omega) r t
    (hs.trans hr.1) hr.2 ht
  exact left.mul (hab.mul right)

/-- Simultaneous size and difference estimates through level k. In particular,
the difference of corrections has the extra factor t-s. -/
lemma level_bounds (n k : ℕ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 ≤ H ∧
      ∀ (x y : Fin n → ℝ → ℝ) (a b δ : ℝ), 0 ≤ δ →
        (∀ i, ContDiff ℝ ∞ (x i)) → (∀ i, ContDiff ℝ ∞ (y i)) →
        PairBd δ M a b → Levels T δ M k x y →
        Levels T δ C k (shift x a) (shift y b) ∧ Corrections T δ H k x y a b := by
  induction k with
  | zero =>
    refine ⟨M, hM, 0, le_rfl, ?_⟩
    intro x y a b δ hδ hx hy hab hxy
    constructor
    · intro w hw s t hs hst ht
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      exact hxy [] le_rfl s t hs hst ht
    · intro w hw s t _ _ _
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      constructor <;> simp [sig, lcoord_nil]
  | succ k ih =>
    obtain ⟨C, hC, _, _, prev⟩ := ih
    let H := ((k+1 : ℕ) : ℝ) * (C*(M*M+M*M) + C*(M*M+M*M))
    have hH : 0 ≤ H := by unfold H; positivity
    refine ⟨M + H*T, by positivity, H, hH, ?_⟩
    intro x y a b δ hδ hx hy hab hxy
    have hi := (prev x y a b δ hδ hx hy hab (fun v hv => hxy v (by omega))).1
    have corr : Corrections T δ H (k+1) x y a b :=
      correction_step hδ hC hx hy hab hxy hi
    refine ⟨?_, corr⟩
    intro w hw s t hs hst ht
    have h := (corr w hw s t hs hst ht).mono hδ
      (mul_le_mul_of_nonneg_left (show t-s ≤ T by linarith) hH)
    simpa only [sub_add_cancel, add_comm (H*T) M] using h.add (hxy w hw s t hs hst ht)

end

section

/-- Extend values specified by possibly nonunique representatives of a
dense subset. The Lipschitz constant need only be uniform on each ball. -/
lemma extend_dense {E F ι : Type} [MetricSpace E] [MetricSpace F] [CompleteSpace F]
    (o : E) (i : ι → E) (g : ι → F) (hd : DenseRange i)
    (hb : ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ u v,
      dist (i u) o ≤ M → dist (i v) o ≤ M → dist (g u) (g v) ≤ C * dist (i u) (i v)) :
    ∃ f : E → F, Continuous f ∧ ∀ u, f (i u) = g u := by
  have osc (x : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ u v, dist (i u) x < r → dist (i v) x < r → dist (g u) (g v) < ε := by
    obtain ⟨C, hC, h⟩ := hb (1 + dist x o) (le_add_of_nonneg_right dist_nonneg)
    let r := min 1 (ε / C / 2)
    have bd (z : E) (hz : dist z x < r) : dist z o ≤ 1 + dist x o :=
      (dist_triangle z x o).trans (add_le_add (hz.le.trans (min_le_left _ _)) le_rfl)
    refine ⟨r, by unfold r; positivity, ?_⟩
    intro u v hu hv
    apply lt_of_le_of_lt (h u v (bd _ hu) (bd _ hv))
    rw [mul_comm, ← lt_div_iff₀ hC]
    apply lt_of_le_of_lt (dist_triangle (i u) x (i v))
    rw [dist_comm x]
    have hr : r ≤ ε / C / 2 := min_le_right _ _
    linarith
  let S := Set.range i
  have dense : Dense S := hd
  let e : S → E := Subtype.val
  let de : IsDenseInducing e := dense.isDenseInducing_val
  let rep (u : S) : ι := u.property.choose
  have spec (u : S) : i (rep u) = e u := u.property.choose_spec
  let f (u : S) := g (rep u)
  have small (x : E) (ε : ℝ) (hε : 0 < ε) :
      ∃ r : ℝ, 0 < r ∧ ∀ u v : S, dist (e u) x < r → dist (e v) x < r →
        dist (f u) (f v) < ε := by
    obtain ⟨r, hr, h⟩ := osc x ε hε
    refine ⟨r, hr, fun u v hu hv => h (rep u) (rep v) ?_ ?_⟩
    · rwa [spec]
    · rwa [spec]
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨r, hr, h⟩ := small (e u) ε hε
    exact ⟨r, hr, fun v hv => h v u hv (by rw [dist_self]; exact hr)⟩
  have hc (x : E) : Cauchy (map f (comap e (𝓝 x))) := by
    have hn : (comap e (𝓝 x)).NeBot := by
      constructor
      intro he
      have hem : (∅ : Set S) ∈ comap e (𝓝 x) := by rw [he]; simp
      obtain ⟨U, hU, hu⟩ := mem_comap.mp hem
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨z, hz, hs⟩ := Metric.dense_iff.mp dense x r hr
      exact (hu (show (⟨z,hs⟩ : S) ∈ e ⁻¹' U from hsub hz) : False)
    refine Metric.cauchy_iff.mpr ⟨by infer_instance, ?_⟩
    intro ε hε
    obtain ⟨r, hr, h⟩ := small x ε hε
    refine ⟨f '' (e ⁻¹' Metric.ball x r), mem_map.mpr (mem_comap.mpr
      ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, fun z hz => ⟨z, hz, rfl⟩⟩), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact h u v hu hv
  refine ⟨de.extend f, de.continuous_extend_of_cauchy hc, ?_⟩
  intro u
  let z : S := ⟨i u, u, rfl⟩
  change de.extend f (e z) = g u
  rw [de.extend_eq hf]
  have he : i (rep z) = i u := spec z
  obtain ⟨C, _, h⟩ := hb (1 + dist (i u) o) (le_add_of_nonneg_right dist_nonneg)
  have hu : dist (i u) o ≤ 1 + dist (i u) o := le_add_of_nonneg_left zero_le_one
  have hd' := h (rep z) u (by rw [he]; exact hu) hu
  rw [he, dist_self, mul_zero] at hd'
  exact dist_eq_zero.mp (le_antisymm hd' dist_nonneg)

end

section

open RoughR2

variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

lemma exponent_ge_one (j : Fin ⌊p⌋₊) : 1 ≤ p / ((j.val : ℝ) + 1) := by
  apply (one_le_div (by positivity : 0 < (j.val : ℝ) + 1)).2
  exact le_trans (by exact_mod_cast j.isLt : (j.val : ℝ) + 1 ≤ (⌊p⌋₊ : ℝ))
    (Nat.floor_le (zero_le_one.trans hp.out))

lemma single_le (X Y : Gm n p T) (j w I) :
    |X.val j w I - Y.val j w I| ≤ dist X Y := by
  have h := (gm_dist X Y dist_nonneg).mp le_rfl j w 1 (fun _ => I) (by
    intro a b hab
    omega)
  have hq := zero_lt_one.trans_le (exponent_ge_one j)
  rw [tnorm, Fin.sum_univ_one, Real.rpow_rpow_inv (abs_nonneg _) hq.ne'] at h
  exact h

lemma single_abs (X : Gm n p T) (j w I) : |X.val j w I| ≤ dist X oo := by
  simpa only [oo_val, sub_zero] using single_le X oo j w I

lemma pair_of_le {M δ a b : ℝ} (hM : 1 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hd : |a-b| ≤ δ) : PairBd δ M a b :=
  ⟨ha, hb, hd.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hd) hM)⟩

/-- One-interval tests give the hypotheses of the word-length induction. -/
lemma input_levels {x y : Fin n → ℝ → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    {M δ : ℝ} (hM : 1 ≤ M)
    (hX : dist (sm x hx : Gm n p T) oo ≤ M)
    (hY : dist (sm y hy : Gm n p T) oo ≤ M)
    (hd : dist (sm x hx : Gm n p T) (sm y hy) ≤ δ) :
    Levels T δ M ⌊p⌋₊ x y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have hm := zero_le_one.trans hM
  intro w hw s t hs hst ht
  rcases hst.eq_or_lt with he | hst
  · subst t
    rw [diag, diag]
    apply pair_of_le hM
    · unfold tOne; split <;> simp [hM, hm]
    · unfold tOne; split <;> simp [hM, hm]
    · simpa using hδ
  cases he : w.length with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero he
    subst w
    apply pair_of_le hM <;> simp [sig, lcoord_nil, hM, hδ]
  | succ k =>
    let j : Fin ⌊p⌋₊ := ⟨k, by omega⟩
    let I : Segment T := ⟨(s,t), hs, hst, ht⟩
    let v := AnalyticCore.listToFin w he
    have h := pair_of_le hM
      ((single_abs (sm x hx : Gm n p T) j v I).trans hX)
      ((single_abs (sm y hy : Gm n p T) j v I).trans hY)
      ((single_le (sm x hx : Gm n p T) (sm y hy) j v I).trans hd)
    change PairBd δ M (coord x s (k+1) v t) (coord y s (k+1) v t) at h
    rw [AnalyticCore.coord_eq_lcoord, AnalyticCore.coord_eq_lcoord,
      show List.ofFn v = w from AnalyticCore.ofFn_listToFin w he] at h
    exact h

/-- Minkowski's inequality for the original difference plus the correction.
The correction is controlled by total interval length. -/
lemma test_add {m : ℕ} (j : Fin ⌊p⌋₊) (I : Fin m → Segment T) (hI : Ordered I)
    (f g : Fin m → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |g i - f i| ≤ B * ((I i).val.2 - (I i).val.1)) :
    tnorm p j g ≤ tnorm p j f + B*T := by
  let d := fun i => g i - f i
  have he : (fun i => f i + d i) = g := by funext i; unfold d; ring
  have htri : tnorm p j (fun i => f i + d i) ≤ tnorm p j f + tnorm p j d := by
    simpa only [tnorm, one_div] using Real.Lp_add_le Finset.univ f d (exponent_ge_one j)
  rw [he] at htri
  apply htri.trans
  refine add_le_add le_rfl ((sum_power d (exponent_ge_one j)).trans ?_)
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (lengths hT.out.le I hI) hB

lemma shifted_dist {x y : Fin n → ℝ → ℝ} {a b δ H : ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ (x i)) (hy : ∀ i, ContDiff ℝ ∞ (y i))
    (hH : 0 ≤ H) (hd : dist (sm x hx : Gm n p T) (sm y hy) ≤ δ)
    (hc : Corrections T δ H ⌊p⌋₊ x y a b) :
    dist (sm (shift x a) (smooth_shift hx a) : Gm n p T)
      (sm (shift y b) (smooth_shift hy b)) ≤ (1 + H*T) * δ := by
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have ht := hT.out
  rw [show (1 + H*T)*δ = δ + (H*δ)*T by ring]
  apply (gm_dist _ _ (by positivity)).mpr
  intro j w m I hI
  have base := (gm_dist (sm x hx : Gm n p T) (sm y hy) hδ).mp hd j w m I hI
  refine le_trans (test_add j I hI
    (fun i => lift p T x j w (I i) - lift p T y j w (I i)) _ (mul_nonneg hH hδ) ?_)
    (add_le_add base le_rfl)
  intro i
  let s := (I i).val.1
  let t := (I i).val.2
  have hw : (List.ofFn w).length ≤ ⌊p⌋₊ := by rw [List.length_ofFn]; exact j.isLt
  have e := (hc (List.ofFn w) hw s t (I i).property.1 (I i).property.2.1.le
    (I i).property.2.2).diff
  change |(coord (shift x a) s _ w t - coord (shift y b) s _ w t) -
      (coord x s _ w t - coord y s _ w t)| ≤ H*δ*(t-s)
  simp only [AnalyticCore.coord_eq_lcoord]
  rw [sub_sub_sub_comm, mul_right_comm H]
  exact e

end

section

variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

abbrev Input (n : ℕ) := ℝ × {x : Fin n → ℝ → ℝ // ∀ i, ContDiff ℝ ∞ (x i)}

def source (z : Input n) : ℝ × Gm n p T := (z.1, sm z.2.val z.2.property)

def target (z : Input n) : Gm n p T :=
  sm (shift z.2.val z.1) (smooth_shift z.2.property z.1)

lemma source_dense : DenseRange (source (n := n) (p := p) (T := T)) := by
  apply Metric.denseRange_iff.mpr
  rintro ⟨a, X⟩ r hr
  obtain ⟨x,hx,h⟩ := sm_dense X hr
  refine ⟨⟨a, x, hx⟩, ?_⟩
  simpa only [Prod.dist_eq, source, dist_self, max_lt_iff] using And.intro hr h

/-- A single Lipschitz constant works on each ball about (0,oo).
Use the product distance as δ, so each of the two differences is at most δ. -/
lemma on_balls (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : Input n,
      dist (source u) (0, (oo : Gm n p T)) ≤ M →
      dist (source v) (0, (oo : Gm n p T)) ≤ M →
      dist (target u : Gm n p T) (target v) ≤
        C * dist (source u : ℝ × Gm n p T) (source v) := by
  have ht := hT.out
  obtain ⟨_, _, H, hH, h⟩ := level_bounds n ⌊p⌋₊ ht.le (zero_le_one.trans hM)
  refine ⟨1 + H*T, by positivity, ?_⟩
  rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ hu hv
  simp only [source, Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff] at hu hv
  let δ := max |a-b| (dist (sm x hx : Gm n p T) (sm y hy))
  have ha : |a-b| ≤ δ := le_max_left _ _
  have hd : dist (sm x hx : Gm n p T) (sm y hy) ≤ δ := le_max_right _ _
  have hc := (h x y a b δ (dist_nonneg.trans hd) hx hy
    (pair_of_le hM hu.1 hv.1 ha) (input_levels hx hy hM hu.2 hv.2 hd)).2
  rw [Prod.dist_eq]
  simpa only [source, target, Real.dist_eq, δ] using shifted_dist hx hy hH hd hc

end
end DriftAux

open DriftAux

variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

theorem drift : ∃ τ : ℝ × Gm n p T → Gm n p T, Continuous τ ∧ ∀ a x hx,
    τ (a, sm x hx) = sm (fun i t => x i t + a * t)
      (fun i => (hx i).add (contDiff_const.mul contDiff_id)) := by
  obtain ⟨τ, hτ, h⟩ := extend_dense (0, (oo : Gm n p T)) source
    (target (p := p) (T := T)) source_dense on_balls
  exact ⟨τ, hτ, fun a x hx => h ⟨a, x, hx⟩⟩

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

theorem ex_one_le (j : Fin ⌊p⌋₊) : 1 ≤ p / ((j.val:ℝ)+1) := by
  rw [one_le_div (by positivity)]
  have := Nat.floor_le (zero_le_one.trans hp.out)
  have h2 : ((j.val+1 : ℕ):ℝ) ≤ ⌊p⌋₊ := by exact_mod_cast j.isLt
  push_cast at h2; linarith

theorem tnorm_nonneg (p : ℝ) (j : ℕ) {m : ℕ} (v : Fin m → ℝ) : 0 ≤ tnorm p j v := by
  unfold tnorm; positivity

theorem tnorm_smul (j : Fin ⌊p⌋₊) {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    tnorm p j (fun a => c * v a) = |c| * tnorm p j v := by
  have q := ex_one_le (hp := hp) j
  have q0 : p / ((j.val:ℝ)+1) ≠ 0 := by linarith
  unfold tnorm
  simp only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (abs_nonneg _) q0]

theorem gm_ext {X Y : Gm n p T} (h : ∀ j w I, X.val j w I = Y.val j w I) : X = Y :=
  Subtype.ext (funext fun j => funext fun w => funext fun I => h j w I)

theorem test_le (X Y : Gm n p T) (j : Fin ⌊p⌋₊) (w) {m : ℕ} (I : Fin m → Segment T)
    (hI : Ordered I) : tnorm p j (fun a => X.val j w (I a) - Y.val j w (I a)) ≤ dist X Y :=
  (gm_dist X Y dist_nonneg).1 le_rfl j w m I hI

theorem test_o (X : Gm n p T) (j : Fin ⌊p⌋₊) (w) {m : ℕ} (I : Fin m → Segment T)
    (hI : Ordered I) : tnorm p j (fun a => X.val j w (I a)) ≤ dist X oo := by
  simpa only [oo_val, sub_zero] using test_le X oo j w I hI

theorem level (j : Fin ⌊p⌋₊) : (j.val:ℝ) + 1 ≤ ⌊p⌋₊ := by exact_mod_cast j.isLt

theorem dil_small (a : ℝ≥0) (X : Gm n p T) (ha : a ≤ 1) : dist (dil a X) oo ≤ a * dist X oo := by
  have a1 : (a:ℝ) ≤ 1 := by exact_mod_cast ha
  rw [gm_dist _ _ (by positivity)]
  intro j w m I hI
  simp only [oo_val, sub_zero, dil_val]
  rw [tnorm_smul, abs_of_nonneg (by positivity)]
  have := test_o X j w I hI
  have b : (a:ℝ)^(j.val+1) ≤ a := pow_le_of_le_one a.2 a1 (Nat.succ_ne_zero _)
  exact mul_le_mul b this (tnorm_nonneg _ _ _) a.2

theorem dil_big (a : ℝ≥0) (X : Gm n p T) (ha : 1 ≤ a) : a * dist X oo ≤ dist (dil a X) oo := by
  have a1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have a0 : (0:ℝ) < a := by linarith
  rw [mul_comm, ← le_div_iff₀ a0, gm_dist _ _ (by positivity)]
  intro j w m I hI
  simp only [oo_val, sub_zero]
  rw [le_div_iff₀ a0]
  have := test_o (dil a X) j w I hI
  simp only [dil_val] at this
  rw [tnorm_smul, abs_of_nonneg (by positivity)] at this
  have b : (a:ℝ) ≤ (a:ℝ)^(j.val+1) := le_self_pow₀ a1 (Nat.succ_ne_zero _)
  have c := tnorm_nonneg p j (fun a => X.val j w (I a))
  nlinarith

theorem dil_move (a : ℝ≥0) (X : Gm n p T) (ha : a ≤ 1) :
    dist X (dil a X) ≤ (⌊p⌋₊:ℝ) * (dist X oo - dist (dil a X) oo) := by
  have a1 : (a:ℝ) ≤ 1 := by exact_mod_cast ha
  have s := dil_small a X ha
  have R := dist_nonneg (x := X) (y := oo)
  have fl : (0:ℝ) ≤ ⌊p⌋₊ := by positivity
  have e : dist X (dil a X) ≤ (⌊p⌋₊:ℝ) * ((1-a) * dist X oo) := by
    rw [gm_dist _ _ (by have := sub_nonneg.2 a1; positivity)]
    intro j w m I hI
    have : (fun i => X.val j w (I i) - (dil a X).val j w (I i)) =
        fun i => (1-(a:ℝ)^(j.val+1)) * X.val j w (I i) := by
      funext i; rw [dil_val]; ring
    rw [this, tnorm_smul, abs_of_nonneg
      (show (0:ℝ) ≤ 1-(a:ℝ)^(j.val+1) from sub_nonneg.2 (pow_le_one₀ a.2 a1))]
    have b : 1-(a:ℝ)^(j.val+1) ≤ ⌊p⌋₊ * (1-a) := by
      have := one_add_mul_le_pow (a := (a:ℝ)-1) (by linarith [a.2]) (j.val+1)
      push_cast at this
      rw [add_sub_cancel] at this
      have l := level j
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul b (test_o X j w I hI) (tnorm_nonneg _ _ _) (by have := sub_nonneg.2 a1; positivity)
  refine e.trans (mul_le_mul_of_nonneg_left ?_ fl)
  linarith

theorem rs_mono (q q' : Win T) (h1 : q'.val.1 ≤ q.val.1) (h2 : q.val.2 ≤ q'.val.2) (X Y : Gm n p T) :
    dist (rs q X) (rs q Y) ≤ dist (rs q' X) (rs q' Y) := by
  have t := hT.out
  rw [gm_dist _ _ dist_nonneg]
  intro j w m I hI
  by_cases h : q.val.1 < q.val.2
  · have h' : q'.val.1 < q'.val.2 := by linarith
    have d : 0 < q.val.2 - q.val.1 := by linarith
    have d' : 0 < q'.val.2 - q'.val.1 := by linarith
    let φ : ℝ → ℝ := fun s => (q.val.1 + (q.val.2-q.val.1) * (s/T) - q'.val.1) / (q'.val.2-q'.val.1) * T
    have mono : StrictMono φ := by
      intro a b hab
      have : a/T < b/T := div_lt_div_of_pos_right hab t
      simp only [φ]
      gcongr
    have b0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ φ s := by
      have : 0 ≤ s/T := by positivity
      have : 0 ≤ q.val.1 + (q.val.2-q.val.1) * (s/T) - q'.val.1 := by nlinarith
      simp only [φ]; positivity
    have b1 (s : ℝ) (hs : s ≤ T) : φ s ≤ T := by
      have : s/T ≤ 1 := (div_le_one t).2 hs
      have : (q.val.1 + (q.val.2-q.val.1) * (s/T) - q'.val.1) / (q'.val.2-q'.val.1) ≤ 1 := by
        rw [div_le_one d']; nlinarith
      simp only [φ]; nlinarith
    let J : Fin m → Segment T := fun a => ⟨(φ (I a).val.1, φ (I a).val.2),
      b0 _ (I a).property.1, mono (I a).property.2.1, b1 _ (I a).property.2.2⟩
    have hJ : Ordered J := fun a b hab => mono.monotone (hI a b hab)
    have e (a) : seg q' h' (J a) = seg q h (I a) := by
      have g (s : ℝ) : q'.val.1 + (q'.val.2-q'.val.1) * (φ s/T) =
          q.val.1 + (q.val.2-q.val.1) * (s/T) := by
        simp only [φ]; field_simp; ring
      exact Subtype.ext (Prod.ext (g _) (g _))
    have := test_le (rs q' X) (rs q' Y) j w J hJ
    simp only [rs_val, dif_pos h', e] at this
    simpa only [rs_val, dif_pos h] using this
  · simp only [rs_val, dif_neg h, sub_self]
    have := tnorm_smul (hp := hp) j (m := m) 0 (fun _ => 0)
    simp only [mul_zero, abs_zero, zero_mul] at this
    rw [this]; exact dist_nonneg

def full : Win T := ⟨(0,T), le_rfl, hT.out.le, le_rfl⟩
theorem rs_full (X : Gm n p T) : rs full X = X := gm_ext fun j w I => by
  rw [rs_val, dif_pos (show (full (T := T)).val.1 < full.val.2 from hT.out)]
  refine congrArg (X.val j w) (Subtype.ext (Prod.ext ?_ ?_)) <;>
  · have := hT.out.ne'
    simp only [seg, full]; field_simp; ring
theorem rs_o (q : Win T) : rs q (oo : Gm n p T) = oo := gm_ext fun j w I => by
  rw [rs_val]; split_ifs <;> simp only [oo_val]
theorem rs_le (q : Win T) (X Y : Gm n p T) : dist (rs q X) (rs q Y) ≤ dist X Y := by
  simpa only [rs_full] using rs_mono q full q.2.1 q.2.2.2 X Y
theorem rs_o_le (q : Win T) (X : Gm n p T) : dist (rs q X) oo ≤ dist X oo := by
  simpa only [rs_o] using rs_le q X oo

def cc (c : Ioo (0:ℝ) 1) : Icc (0:ℝ) 1 := ⟨c.1, c.2.1.le, c.2.2.le⟩

theorem wl_cont : Continuous (wl (T := T)) := by unfold wl; fun_prop
theorem wr_cont : Continuous (wr (T := T)) := by unfold wr; fun_prop
theorem cc_cont : Continuous cc := by unfold cc; fun_prop

theorem split_inj (c : Ioo (0:ℝ) 1) (X Y : Gm n p T) (h1 : rs (wl (cc c)) X = rs (wl (cc c)) Y)
    (h2 : rs (wr (cc c)) X = rs (wr (cc c)) Y) : X = Y := by
  have := cut_est (cc c) c.2.1 c.2.2 X Y
  rw [h1, h2, dist_self, dist_self] at this
  exact dist_le_zero.1 (by simpa using this)

theorem split_surj (c : Ioo (0:ℝ) 1) (A B : Gm n p T) :
    ∃ X : Gm n p T, rs (wl (cc c)) X = A ∧ rs (wr (cc c)) X = B := by
  have e (k : ℕ) : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
  choose x hx ax using fun k => sm_dense A (e k)
  choose y hy ay using fun k => sm_dense B (e k)
  choose z hz z1 z2 using fun k =>
    join_dense (n := n) (p := p) (T := T) (cc c) c.2.1 c.2.2 (x k) (y k) (hx k) (hy k) (e k)
  let Z : ℕ → Gm n p T := fun k => sm (z k) (hz k)
  have l0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t1 : Tendsto (fun k => rs (wl (cc c)) (Z k)) atTop (𝓝 A) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) l0
    rw [show rs (wl (cc c)) (Z k) = _ from z1 k, dist_comm]; exact (ax k).le
  have t2 : Tendsto (fun k => rs (wr (cc c)) (Z k)) atTop (𝓝 B) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (by simpa only [add_zero] using l0.add l0 :
        Tendsto (fun k : ℕ => 1/((k:ℝ)+1) + 1/((k:ℝ)+1)) atTop (𝓝 0))
    refine (dist_triangle _ _ _).trans (add_le_add (z2 k).le ?_)
    rw [dist_comm]; exact (ay k).le
  obtain ⟨M1, hM1⟩ := (t1.dist (tendsto_const_nhds (x := (oo : Gm n p T)))).bddAbove_range
  obtain ⟨M2, hM2⟩ := (t2.dist (tendsto_const_nhds (x := (oo : Gm n p T)))).bddAbove_range
  have m1 (k) : dist (rs (wl (cc c)) (Z k)) oo ≤ M1 := hM1 ⟨k, rfl⟩
  have m2 (k) : dist (rs (wr (cc c)) (Z k)) oo ≤ M2 := hM2 ⟨k, rfl⟩
  have M10 := dist_nonneg.trans (m1 0)
  have M20 := dist_nonneg.trans (m2 0)
  let K : ℝ := ((⌊p⌋₊:ℝ)+2) * ((1+M2) + (1+M1))
  have K0 : 0 < K := by positivity
  have cz : CauchySeq Z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (t1.prodMk_nhds t2).cauchySeq (ε/K) (by positivity)
    refine ⟨N, fun k hk l hl => ?_⟩
    have h := hN k hk l hl
    rw [Prod.dist_eq, max_lt_iff] at h
    have := cut_est (cc c) c.2.1 c.2.2 (Z k) (Z l)
    refine this.trans_lt ?_
    calc _ ≤ ((⌊p⌋₊:ℝ)+2) * ((1+M2) * dist (rs (wl (cc c)) (Z k)) (rs (wl (cc c)) (Z l)) +
          (1+M1) * dist (rs (wr (cc c)) (Z k)) (rs (wr (cc c)) (Z l))) := by
            gcongr <;> [exact m2 k; exact m1 l]
      _ < ((⌊p⌋₊:ℝ)+2) * ((1+M2) * (ε/K) + (1+M1) * (ε/K)) := by
            gcongr <;> [exact h.1; exact h.2]
      _ = K * (ε/K) := by simp only [K]; ring
      _ = ε := by field_simp
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete cz
  have cont (q : Win T) : Continuous fun X : Gm n p T => rs q X :=
    rs_cont.comp (continuous_const.prodMk continuous_id)
  exact ⟨X, tendsto_nhds_unique (((cont _).tendsto X).comp hX) t1,
    tendsto_nhds_unique (((cont _).tendsto X).comp hX) t2⟩

def splitHomeo : Ioo (0:ℝ) 1 × Gm n p T ≃ₜ Ioo (0:ℝ) 1 × Gm n p T × Gm n p T := by
  let F : Ioo (0:ℝ) 1 × Gm n p T → Ioo (0:ℝ) 1 × Gm n p T × Gm n p T := fun z =>
    (z.1, rs (wl (cc z.1)) z.2, rs (wr (cc z.1)) z.2)
  have bi : Function.Bijective F := by
    constructor
    · rintro ⟨c, X⟩ ⟨d, Y⟩ h
      obtain rfl : c = d := congrArg Prod.fst h
      have := congrArg Prod.snd h
      rw [split_inj c X Y (congrArg Prod.fst this) (congrArg Prod.snd this)]
    · rintro ⟨c, A, B⟩
      obtain ⟨X, h1, h2⟩ := split_surj c A B
      exact ⟨(c, X), Prod.ext rfl (Prod.ext h1 h2)⟩
  refine ⟨Equiv.ofBijective F bi, ?_, ?_⟩
  · change Continuous F
    refine continuous_fst.prodMk (Continuous.prodMk ?_ ?_)
    · exact rs_cont.comp (((wl_cont.comp cc_cont).comp continuous_fst).prodMk continuous_snd)
    · exact rs_cont.comp (((wr_cont.comp cc_cont).comp continuous_fst).prodMk continuous_snd)
  · change Continuous (Equiv.ofBijective F bi).symm
    let G := (Equiv.ofBijective F bi).symm
    have FG (z) : F (G z) = z := (Equiv.ofBijective F bi).apply_symm_apply z
    have G1 (z) : (G z).1 = z.1 := congrArg Prod.fst (FG z)
    have G2 (z) : rs (wl (cc z.1)) (G z).2 = z.2.1 := by
      have := congrArg (fun z => z.2.1) (FG z)
      simp only [F, G1] at this; exact this
    have G3 (z) : rs (wr (cc z.1)) (G z).2 = z.2.2 := by
      have := congrArg (fun z => z.2.2) (FG z)
      simp only [F, G1] at this; exact this
    have c2 : Continuous fun z => (G z).2 := by
      rw [continuous_iff_continuousAt]
      intro z0
      rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      let X0 := (G z0).2
      have cl : Continuous fun z : Ioo (0:ℝ) 1 × Gm n p T × Gm n p T => rs (wl (cc z.1)) X0 :=
        rs_cont.comp (((wl_cont.comp cc_cont).comp continuous_fst).prodMk continuous_const)
      have cr : Continuous fun z : Ioo (0:ℝ) 1 × Gm n p T × Gm n p T => rs (wr (cc z.1)) X0 :=
        rs_cont.comp (((wr_cont.comp cc_cont).comp continuous_fst).prodMk continuous_const)
      let H : Ioo (0:ℝ) 1 × Gm n p T × Gm n p T → ℝ := fun z => ((⌊p⌋₊:ℝ)+2) *
        ((1 + dist z.2.2 oo) * dist z.2.1 (rs (wl (cc z.1)) X0) +
          (1 + dist (rs (wl (cc z.1)) X0) oo) * dist z.2.2 (rs (wr (cc z.1)) X0))
      have cH : Continuous H := by simp only [H]; fun_prop
      have H0 : H z0 = 0 := by simp only [H, X0, G2, G3, dist_self, mul_zero, add_zero]
      refine squeeze_zero (g := H) (fun _ => dist_nonneg) (fun z => ?_)
        (by have := cH.tendsto z0; rwa [H0] at this)
      have := cut_est (cc z.1) z.1.2.1 z.1.2.2 (G z).2 X0
      rw [G2, G3] at this
      exact this
    refine (continuous_fst.prodMk c2).congr fun z => Prod.ext (G1 z).symm rfl

theorem splitHomeo_apply (c) (X : Gm n p T) :
    splitHomeo (c,X) = (c, rs (wl (cc c)) X, rs (wr (cc c)) X) := rfl

theorem floor_one : (1:ℝ) ≤ ⌊p⌋₊ := by
  exact_mod_cast (Nat.one_le_floor_iff _).2 hp.out

def pathData : PathData (Gm n p T) where
  o := oo
  L := dil
  L_cont := dil_cont
  L_one x := gm_ext fun j w I => by rw [dil_val]; simp
  L_mul a b x := gm_ext fun j w I => by simp only [dil_val]; push_cast; ring
  L_zero x := gm_ext fun j w I => by rw [dil_val, oo_val]; simp
  L_o a := gm_ext fun j w I => by rw [dil_val, oo_val]; simp
  L_big a x h := dil_big a x h
  M := ⌊p⌋₊
  M_one := floor_one
  L_move a x h := dil_move a x h
  pre c x := rs (wl c) x
  pre_cont := rs_cont.comp ((wl_cont.comp continuous_fst).prodMk continuous_snd)
  pre_zero x := gm_ext fun j w I => by
    rw [rs_val, dif_neg (by simp [wl]), oo_val]
  pre_mono c d x h := by
    simpa only [rs_o] using rs_mono (wl c) (wl d) le_rfl
      (mul_le_mul_of_nonneg_right h hT.out.le) x oo
  split := splitHomeo
  split_fst c x := rfl
  split_pre c x := rfl
  tail_le c x := rs_o_le _ x
  split_L c x a := by
    simp only [splitHomeo_apply]
    refine Prod.ext (gm_ext fun j w I => ?_) (gm_ext fun j w I => ?_) <;>
    · simp only [rs_val, dil_val]; split_ifs <;> simp
  K := (⌊p⌋₊:ℝ)+2
  K_one := by have := floor_one (hp := hp); linarith
  join_near c a a' b := by
    have key (z : Gm n p T × Gm n p T) : rs (wl (cc c)) (splitHomeo.symm (c,z)).2 = z.1 ∧
        rs (wr (cc c)) (splitHomeo.symm (c,z)).2 = z.2 := by
      have h := splitHomeo.apply_symm_apply (c,z)
      have h1 : (splitHomeo.symm (c,z)).1 = c := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      rw [show splitHomeo.symm (c,z) = (c, (splitHomeo.symm (c,z)).2) from Prod.ext h1 rfl,
        splitHomeo_apply] at h2
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    have := cut_est (cc c) c.2.1 c.2.2 (splitHomeo.symm (c,a,b)).2 (splitHomeo.symm (c,a',b)).2
    rw [(key _).1, (key _).2, (key _).1, (key _).2, dist_self, mul_zero, add_zero, ← mul_assoc] at this
    exact this
end

section
variable {n : ℕ} {p T : ℝ} [hp : Fact (1 ≤ p)] [hT : Fact (0 < T)]

def lev0 : Fin ⌊p⌋₊ := ⟨0, (Nat.floor_pos).2 hp.out⟩
def whole : Segment T := ⟨(0,T), le_rfl, hT.out, le_rfl⟩

/-- mean velocity in direction i -/
def mean (i : Fin n) (X : Gm n p T) : ℝ := X.val lev0 (fun _ => i) whole / T

theorem mean_cont (i : Fin n) : Continuous (mean (p := p) (T := T) i) := by
  refine Continuous.div_const ?_ _
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun X Y => ?_).continuous
  have := test_le X Y lev0 (fun _ => i) (m := 1) (fun _ => whole) (by intro a b h; omega)
  have q0 := (one_pos.trans_le (ex_one_le (hp := hp) lev0)).ne'
  unfold tnorm at this
  rw [Fin.sum_univ_one, Real.rpow_rpow_inv (abs_nonneg _) q0] at this
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact this

theorem mean_sm (i : Fin n) (x : Fin n → ℝ → ℝ) (hx) :
    mean i (sm x hx : Gm n p T) = (x i T - x i 0) / T := by
  unfold mean
  congr 1
  exact RoughR2.firstCoord hx 0 T (fun _ => i)

theorem dense_sm : Dense {X : Gm n p T | ∃ x hx, X = sm x hx} := fun X => by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, h⟩ := sm_dense X hε
  exact ⟨_, ⟨x, hx, rfl⟩, h⟩

theorem line (hn : 0 < n) : ∃ (Z : Type) (_ : TopologicalSpace Z), Nonempty (Gm n p T ≃ₜ Z × ℝ) := by
  obtain ⟨τ, cτ, hτ⟩ := drift (n := n) (p := p) (T := T)
  have T0 := hT.out.ne'
  let i : Fin n := ⟨0, hn⟩
  have ext {Y : Type} [TopologicalSpace Y] [T2Space Y] {F G : Gm n p T → Y} (cF : Continuous F)
      (cG : Continuous G) (h : ∀ x hx, F (sm x hx) = G (sm x hx)) (X) : F X = G X :=
    congrFun (cF.ext_on dense_sm cG (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)) X
  have ca (a : ℝ) : Continuous fun X => τ (a, X) := cτ.comp (continuous_const.prodMk continuous_id)
  have t0 (X) : τ (0, X) = X := by
    refine ext (ca 0) continuous_id (fun x hx => ?_) X
    rw [hτ]
    simp only [zero_mul, add_zero, id]
  have tt (a b X) : τ (a, τ (b, X)) = τ (a+b, X) := by
    refine ext ((ca a).comp (ca b)) (ca (a+b)) (fun x hx => ?_) X
    rw [Function.comp_apply, hτ, hτ, hτ]
    have : (fun (i : Fin n) (t : ℝ) => x i t + b*t + a*t) = fun i t => x i t + (a+b)*t := by
      funext i t; ring
    simp only [this]
  have mt (a X) : mean i (τ (a, X)) = mean i X + a := by
    refine ext (F := fun X => mean i (τ (a, X))) (G := fun X => mean i X + a)
      ((mean_cont i).comp (ca a)) ((mean_cont i).add continuous_const) (fun x hx => ?_) X
    simp only [hτ, mean_sm]
    field_simp; ring
  have cm := mean_cont (p := p) (T := T) i
  refine ⟨{X : Gm n p T // mean i X = 0}, inferInstance, ⟨⟨⟨
    fun X => (⟨τ (-mean i X, X), by rw [mt]; ring⟩, mean i X), fun z => τ (z.2, z.1.val), ?_, ?_⟩, ?_, ?_⟩⟩⟩
  · intro X
    change τ (mean i X, τ (-mean i X, X)) = X
    rw [tt, add_neg_cancel, t0]
  · rintro ⟨⟨X, hX⟩, a⟩
    have h1 : mean i (τ (a, X)) = a := by rw [mt, hX, zero_add]
    refine Prod.ext (Subtype.ext ?_) h1
    change τ (-mean i (τ (a, X)), τ (a, X)) = X
    rw [h1, tt, neg_add_cancel, t0]
  · exact (Continuous.subtype_mk (cτ.comp ((cm.neg).prodMk continuous_id)) _).prodMk cm
  · exact cτ.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))

theorem gm_transfer (P : TopologicalSpace (Geometric n p T) → Prop)
    (h : P (variationTopology n p T)) :
    P (inferInstance : TopologicalSpace (Gm n p T)) := by
  rw [gm_top]; exact h

theorem main_c0 (hn : 0 < n) (hp2 : 2 ≤ p) :
    Nonempty (@Homeomorph (Geometric n p T) C₀(ℕ,ℝ) (variationTopology n p T) inferInstance) := by
  have dom : Dominated (Gm n p T) := by
    refine gm_transfer (fun t => @Dominated (Geometric n p T) t) ?_
    obtain ⟨V, a, b, f, g, h, _, h0, hh⟩ := SmoothApprox.result n p T hp2 hT.out
    exact ⟨V, a, b, f, g, h, h0, hh⟩
  have pol : PolishSpace (Gm n p T) := gm_transfer (fun t => @PolishSpace (Geometric n p T) t)
    (RoughR2.polish n hp.out hT.out)
  have : Nonempty (Gm n p T) := ⟨oo⟩
  obtain ⟨Z, _, l⟩ := line (p := p) (T := T) hn
  have := assemble (Gm n p T) Z dom (power (compress pathData)) l
  have e := gm_top (n := n) (p := p) (T := T)
  exact e ▸ this
end

theorem solution_proof : type_of% @OMA.S_mo_337031_c2.main := by
  intro n p T hp hT
  let _top : TopologicalSpace (Geometric n p T) := variationTopology n p T
  suffices result : ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : NormedSpace ℝ B)
      (_ : CompleteSpace B), Nonempty (Geometric n p T ≃ₜ B) by
    obtain ⟨B, G, M, C, e⟩ := result
    exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, C, inferInstance,
      inferInstance, e⟩
  by_cases h : n = 0 ∨ p < 2
  · exact RoughR2.firstLevel hp hT h
  push Not at h
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (0 < T) := ⟨hT⟩
  exact ⟨C₀(ℕ,ℝ), inferInstance, inferInstance, inferInstance,
    main_c0 (Nat.pos_of_ne_zero h.1) h.2⟩

end RoughC0
end
end MainPart

theorem OMA.solution : type_of% @OMA.S_mo_337031_c2.main := RoughC0.solution_proof
