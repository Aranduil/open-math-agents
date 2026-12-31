import OMAReductions.R_mo_314887_R1
import Mathlib

/-!
# Mary Ellen Rudin's Theorem: `□ℝ^ω` is normal under the Continuum Hypothesis

-- Credit: @bigdegenenergy

We prove `OMA.R_mo_314887_R1.H1`, i.e., that under the Continuum Hypothesis (`𝔠 = ℵ₁`), `ℝ^ω`
equipped with the box topology is a normal topological space.

Following Kenneth Kunen's nabla-product method (*Trans. Amer. Math. Soc.* 240 (1978), 307–316):
1. Equip `Box := ℕ → ℝ` with `boxTopology` and deduce `RegularSpace Box`.
2. Quotient `Box` by eventual equality to obtain `q : Box → Nabla`.
3. `g N w z` splices `w` (below `N`) with `z` (from `N` on); it is continuous from
   `product × box`. This shows `q` is open and closed (tube lemma on compact slices).
4. `Nabla` is a P-space, hence (with regularity of `Box`) has a basis of clopen sets.
5. Under `𝔠 = ℵ₁` there is a well-order on `Nabla` with countable initial segments, giving a
   locally constant choice `c` with `x ∈ O (c x)`.
6. Separate disjoint closed sets along each σ-compact fiber and glue along `c`.
-/

namespace BoxRudin

open Set Filter Topology TopologicalSpace

def Box : Type := ℕ → ℝ

instance : TopologicalSpace Box := OMA.S_mo_314887.boxTopology

lemma isOpen_pi (s : Set ℕ) {U : ℕ → Set ℝ} (hU : ∀ n, IsOpen (U n)) :
    IsOpen (X := Box) (s.pi U) := by
  classical
  exact .basic _ ⟨_, fun n => by split_ifs <;> simp [hU], (univ_pi_ite s U).symm⟩

lemma mem_nhds_box {x : Box} {W : Set Box} (h : W ∈ 𝓝 x) :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ x ∈ univ.pi U ∧ univ.pi U ⊆ W := by
  have hb : IsTopologicalBasis (insert univ
      {B : Set Box | ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ B = univ.pi U}) :=
    isTopologicalBasis_of_subbasis_of_inter rfl fun _ ⟨U, hU, h⟩ _ ⟨V, hV, h'⟩ =>
      ⟨fun n => U n ∩ V n, fun n => (hU n).inter (hV n), by rw [h, h', pi_inter_distrib]; rfl⟩
  obtain ⟨_, rfl | ⟨U, hU, rfl⟩, hx, hW⟩ := hb.mem_nhds_iff.1 h
  exacts [⟨_, fun _ => isOpen_univ, fun _ _ => mem_univ _, fun _ _ => hW hx⟩, ⟨U, hU, hx, hW⟩]

instance : RegularSpace Box := .of_exists_mem_nhds_isClosed_subset fun x W hW => by
  obtain ⟨U, hU, hx, hUW⟩ := mem_nhds_box hW
  choose C hC hCc hCU using fun n =>
    exists_mem_nhds_isClosed_subset ((hU n).mem_nhds (hx n trivial))
  refine ⟨univ.pi C, mem_of_superset ((isOpen_pi univ fun n => isOpen_interior).mem_nhds
    fun n _ => mem_interior_iff_mem_nhds.2 (hC n)) (pi_mono fun n _ => interior_subset),
    ?_, (pi_mono fun n _ => hCU n).trans hUW⟩
  rw [univ_pi_eq_iInter]
  exact isClosed_iInter fun n => (hCc n).preimage
    (continuous_def.2 fun V hV => singleton_pi n (fun _ => V) ▸ isOpen_pi _ fun _ => hV)

abbrev Nabla := Quotient (show Setoid Box from atTop.germSetoid ℝ)

def q : Box → Nabla := Quotient.mk _

def g (N : ℕ) (w z : ℕ → ℝ) : Box := fun n => if n < N then w n else z n

lemma g_eq {N : ℕ} {w z : ℕ → ℝ} (h : ∀ n ≥ N, z n = w n) : g N w z = w :=
  funext fun n => by
    unfold g
    split_ifs with hn
    exacts [rfl, h n (not_lt.1 hn)]

lemma q_g (N : ℕ) (w z : ℕ → ℝ) : q (g N w z) = q z :=
  Quotient.sound (eventually_atTop.2 ⟨N, fun _ hn => if_neg hn.not_gt⟩)

lemma continuous_g (N : ℕ) : Continuous fun p : (ℕ → ℝ) × Box => g N p.1 p.2 := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, hU, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun p hp => mem_of_superset (prod_mem_nhds
    ((isOpen_set_pi (finite_Iio N) fun n _ => hU n).mem_nhds
      fun n (hn : n < N) => by simpa [g, hn] using hp n trivial)
    ((isOpen_pi (Ici N) hU).mem_nhds
      fun n (hn : N ≤ n) => by simpa [g, hn.not_gt] using hp n trivial)) fun a ha n _ => ?_
  dsimp only [g]
  split_ifs with hn
  exacts [ha.1 n hn, ha.2 n (not_lt.1 hn)]

lemma bound {z y : Box} (h : q z = q y) :
    ∃ N : ℕ, (∀ n, dist (z n) (y n) ≤ N) ∧ ∀ n ≥ N, z n = y n := by
  have h' : ∀ᶠ n in atTop, z n = y n := Quotient.exact h
  obtain ⟨B, hB⟩ := (tendsto_nhds_of_eventually_eq (h'.mono fun n hn =>
    show dist (z n) (y n) = 0 by rw [hn, dist_self])).bddAbove_range
  obtain ⟨M, hM⟩ := eventually_atTop.1 h'
  obtain ⟨K, hK⟩ := exists_nat_ge B
  exact ⟨M + K, fun n => (hB ⟨n, rfl⟩).trans (hK.trans (by simp)), fun n hn => hM n (by omega)⟩

lemma diag (x : Box) {V : ℕ → Set Box} (hV : ∀ N, V N ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∀ N, ∀ z ∈ U, g N x z ∈ V N := by
  choose W hW hxW hWV using fun N => mem_nhds_box (hV N)
  refine ⟨univ.pi fun n => ⋂ k ∈ Finset.range (n + 1), W k n,
    (isOpen_pi univ fun n => isOpen_biInter_finset fun k _ => hW k n).mem_nhds
      fun n _ => mem_iInter₂.2 fun k _ => hxW k n trivial,
    fun N z hz => hWV N fun n _ => ?_⟩
  unfold g
  split_ifs
  · exact hxW N n trivial
  · exact mem_iInter₂.1 (hz n trivial) N (Finset.mem_range.2 (by omega))

lemma isOpen_iInter_nabla (O : ℕ → Set Nabla) (hO : ∀ k, IsOpen (O k)) : IsOpen (⋂ k, O k) :=
  isOpen_coinduced.2 <| isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨U, hU, h⟩ := diag x fun k =>
      ((hO k).preimage continuous_quot_mk).mem_nhds (mem_iInter.1 hx k)
    exact mem_of_superset hU fun z hz => mem_iInter.2 fun k => show q z ∈ O k from q_g k x z ▸ h k z hz

lemma isOpenMap_q : IsOpenMap q := fun W hW => by
  have : q ⁻¹' (q '' W) = ⋃ (N : ℕ) (x : ℕ → ℝ), (fun z : Box => g N x z) ⁻¹' W := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Quotient.exact h)
      exact ⟨N, x, show g N x z ∈ W from (g_eq fun n hn => (hN n hn).symm).symm ▸ hx⟩
    · rintro ⟨N, x, h⟩
      exact ⟨_, h, q_g ..⟩
  exact isOpen_coinduced.2 (this ▸ isOpen_iUnion fun N => isOpen_iUnion fun x =>
    hW.preimage ((continuous_g N).comp (Continuous.prodMk_right x)))

lemma isClosedMap_q : IsClosedMap q := fun F hF => by
  refine isClosed_coinduced.2 (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_))
  obtain ⟨U, hU, h⟩ := diag y fun N => (isCompact_univ_pi fun n => isCompact_closedBall (y n) N)
    |>.eventually_forall_of_forall_eventually (x₀ := y) (P := fun z w => g N w z ∉ F) fun w _ =>
      (hF.isOpen_compl.preimage ((continuous_g N).comp continuous_swap)).mem_nhds (x := (y, w))
        fun hw => hy ⟨_, hw, q_g ..⟩
  refine mem_of_superset (inter_mem hU ((isOpen_pi univ (U := fun n => Metric.ball (y n) 1)
    fun _ => Metric.isOpen_ball).mem_nhds fun n _ => Metric.mem_ball_self one_pos))
    fun w ⟨hwU, hwb⟩ ⟨z, hz, hzw⟩ => ?_
  obtain ⟨M, hd, he⟩ := bound hzw
  refine h (M + 1) w hwU z (fun n _ => (dist_triangle _ (w n) _).trans
    (by push_cast; exact add_le_add (hd n) (le_of_lt (hwb n trivial)))) ?_
  have : g (M + 1) z (g (M + 1) y w) = z := g_eq fun n hn => by
    simp [g, hn.not_gt, he n (by omega)]
  exact this.symm ▸ hz

lemma exists_isClopen {p : Nabla} {U : Set Nabla} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ C : Set Nabla, IsClopen C ∧ p ∈ C ∧ C ⊆ U := by
  have step : ∀ V : {V : Set Nabla // IsOpen V ∧ p ∈ V},
      ∃ W : {V : Set Nabla // IsOpen V ∧ p ∈ V}, closure W.1 ⊆ V.1 := fun ⟨V, hV, hpV⟩ => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨K, hK, hKc, hKV⟩ :=
      exists_mem_nhds_isClosed_subset ((hV.preimage continuous_quot_mk).mem_nhds hpV)
    exact ⟨⟨q '' interior K, isOpenMap_q _ isOpen_interior, x, mem_interior_iff_mem_nhds.2 hK, rfl⟩,
      (closure_minimal (image_mono interior_subset) (isClosedMap_q K hKc)).trans
        (image_subset_iff.2 hKV)⟩
  choose next h using step
  let S k := (next^[k] ⟨U, hU, hp⟩).1
  refine ⟨⋂ k, S k, ⟨closure_subset_iff_isClosed.1 (subset_iInter fun k =>
    (closure_mono (iInter_subset _ (k + 1))).trans ?_),
    isOpen_iInter_nabla S fun k => (next^[k] _).2.1⟩,
    mem_iInter.2 fun k => (next^[k] _).2.2, iInter_subset S 0⟩
  simp only [S, Function.iterate_succ_apply']
  exact h _

lemma sepCover {A B : Set Box} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (p : Nabla) : HasSeparatingCover (A ∩ q ⁻¹' {p}) (B ∩ q ⁻¹' {p}) := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep p
  choose u hu hAu huB using fun N : ℕ =>
    (((isCompact_univ_pi fun n => isCompact_closedBall (y n) N).image
      ((continuous_g N).comp (Continuous.prodMk_left y))).inter_left hA).exists_isOpen_closure_subset
        (hB.isOpen_compl.mem_nhdsSet.2 (inter_subset_left.trans (disjoint_left.1 hAB)))
  refine ⟨u, fun z ⟨hzA, hz⟩ => ?_,
    fun N => ⟨hu N, (disjoint_left.2 (huB N)).mono_right inter_subset_left⟩⟩
  obtain ⟨N, hd, he⟩ := bound hz
  exact mem_iUnion.2 ⟨N, hAu N ⟨hzA, z, fun n _ => hd n, g_eq fun n hn => (he n hn).symm⟩⟩

lemma normalSpace_box (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) : NormalSpace Box :=
  ⟨fun A B hA hB hAB => by
    have h : ∀ p : Nabla, ∃ (U V : Set Box) (O : Set Nabla), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        IsOpen O ∧ p ∈ O ∧ (∀ x ∈ A, q x ∈ O → x ∈ U) ∧ ∀ x ∈ B, q x ∈ O → x ∈ V := fun p => by
      obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := hasSeparatingCovers_iff_separatedNhds.1
        ⟨sepCover hA hB hAB p, sepCover hB hA hAB.symm p⟩
      exact ⟨U, V, _, hU, hV, hUV,
        (isClosedMap_q _ ((hA.sdiff hU).union (hB.sdiff hV))).isOpen_compl,
        fun ⟨x, hx, hp⟩ => hx.elim (fun h => h.2 (hAU ⟨h.1, hp⟩)) fun h => h.2 (hBV ⟨h.1, hp⟩),
        fun x hx hO => by_contra fun h => hO ⟨x, .inl ⟨hx, h⟩, rfl⟩,
        fun x hx hO => by_contra fun h => hO ⟨x, .inr ⟨hx, h⟩, rfl⟩⟩
    choose U V O hU hV hUV hO hpO hAU hBV using h
    choose C hC hpC hCO using fun p => exists_isClopen (hO p) (hpO p)
    obtain ⟨_, _, hord⟩ := Cardinal.exists_ord_eq_type_lt Nabla
    have wf : WellFounded ((· < ·) : Nabla → Nabla → Prop) := wellFounded_lt
    let c : Nabla → Nabla := fun x => wf.min {p | x ∈ C p} ⟨x, hpC x⟩
    have hm : ∀ x, x ∈ C (c x) := fun x => wf.min_mem {p | x ∈ C p} ⟨x, hpC x⟩
    have hmin : ∀ x p, x ∈ C p → c x ≤ p := fun x p h => wf.min_le (s := {p | x ∈ C p}) h
    have hle : Cardinal.mk Nabla ≤ Cardinal.aleph 1 :=
      hCH ▸ (Cardinal.mk_le_of_surjective (f := q) Quot.exists_rep).trans
        (by show Cardinal.mk (ℕ → ℝ) ≤ _; simp [Cardinal.mk_real])
    have hc : ∀ p, IsOpen (c ⁻¹' {p}) := fun p => isOpen_iff_mem_nhds.2 fun x (hx : c x = p) => by
      have : Nonempty Nabla := ⟨p⟩
      obtain ⟨f, hf⟩ := countable_iff_exists_subset_range.1
        (Cardinal.le_aleph0_iff_set_countable.1 (Cardinal.lt_aleph_one_iff.1
          ((Cardinal.mk_Iio_lt p hord).trans_le hle)))
      refine mem_of_superset (((hC p).2.inter (isOpen_iInter_nabla _ fun n =>
        isOpen_iInter_of_finite fun (_ : f n < p) => (hC (f n)).1.isOpen_compl)).mem_nhds
          ⟨hx ▸ hm x, mem_iInter₂.2 fun n hn h => (hmin x _ h).not_gt (hx.symm ▸ hn)⟩)
        fun z ⟨hz, hz'⟩ => (hmin z p hz).antisymm (not_lt.1 fun h => ?_)
      obtain ⟨n, hn⟩ := hf h
      exact mem_iInter₂.1 hz' n (hn ▸ h) (hn ▸ hm z)
    have hopen : ∀ W : Nabla → Set Box, (∀ p, IsOpen (W p)) → IsOpen {x | x ∈ W (c (q x))} :=
      fun W hW => by
        have e : {x | x ∈ W (c (q x))} = ⋃ p, W p ∩ q ⁻¹' (c ⁻¹' {p}) := by ext; simp
        exact e ▸ isOpen_iUnion fun p => (hW p).inter ((hc p).preimage continuous_quot_mk)
    exact ⟨_, _, hopen U hU, hopen V hV, fun x hx => hAU _ x hx (hCO _ (hm _)),
      fun x hx => hBV _ x hx (hCO _ (hm _)), disjoint_left.2 fun x h h' => disjoint_left.1 (hUV _) h h'⟩⟩

end BoxRudin

theorem OMA.solution : OMA.R_mo_314887_R1.H1 :=
  BoxRudin.normalSpace_box
