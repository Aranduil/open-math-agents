import OMAStatements.S_mo_243861
import Mathlib

/-!
# A Lindelöf Ḡ_δ-set in a Tychonoff space that is not functionally closed

We refute `OMA.S_mo_243861.main`. Let `D` be an uncountable discrete space and `L` its one-point
compactification. `X` is a subspace of `(ℕ → Bool) × (ℕ → L)`: above each infinite `b ⊆ ℕ` the single
point `(b, ∞)`, and above each finite `s` with `d = |s|` a copy of `L × L` minus its corner `(∞, ∞)`,
placed at the coordinates `d` and `d + 1`. `X` is Tychonoff as a subspace of a compact Hausdorff space.

`F` (the points above infinite sets) is Lindelöf, and with `U n` = the points above sets with at least
`n` elements, `F = ⋂ U n = ⋂ closure (U n)`.

A continuous `f : X → [0,1]` is constant, off countably many points of `D`, on the two edges of each
punctured square (`matrix_lemma`). Fixing one good `t ∈ D`, the edge values `v s` satisfy
`v (insert m s) → v s`. If `f` vanishes on `F`, following a branch of finite sets towards an infinite set
forces `v ∅ = 0`, so `f` vanishes at a point outside `F`. So `F` is not a zero set.
-/

namespace OMA.P_mo_243861

open OMA.S_mo_243861 Filter Set Topology OnePoint unitInterval
open scoped Finset

def D : Type* := ULift ℝ
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩
instance : Uncountable D := inferInstanceAs (Uncountable (ULift ℝ))

abbrev L := OnePoint D

def inX (p : (ℕ → Bool) × (ℕ → L)) : Prop :=
  ({k | p.1 k}.Infinite ∧ p.2 = fun _ => ∞) ∨
  ∃ s : Finset ℕ, {k | p.1 k} = s ∧ (∀ i, i ≠ #s → i ≠ #s + 1 → p.2 i = ∞) ∧
    (p.2 #s ≠ ∞ ∨ p.2 (#s + 1) ≠ ∞)

abbrev X := {p // inX p}

def fiberZ (d : ℕ) (p q : L) : ℕ → L := Function.update (Function.update (fun _ => ∞) d p) (d + 1) q

def chi (s : Finset ℕ) (k : ℕ) : Bool := k ∈ s

def mkFiber (s : Finset ℕ) (p q : L) (h : p ≠ ∞ ∨ q ≠ ∞) : X :=
  ⟨(chi s, fiberZ #s p q), .inr ⟨s, by simp [chi], fun i _ _ => by simp [fiberZ, *], by simpa [fiberZ, Function.update_apply]⟩⟩

def mkEdge0 (s : Finset ℕ) (t : D) : X := mkFiber s t ∞ (.inl (coe_ne_infty t))

def mkEdge1 (s : Finset ℕ) (t : D) : X := mkFiber s ∞ t (.inr (coe_ne_infty t))

def F : Set X := {x | {k | x.1.1 k}.Infinite}

def U (n : ℕ) : Set X :=
  ⋃ (s : Finset ℕ) (_ : #s = n), (fun x : X => x.1.1) ⁻¹' (s : Set ℕ).pi fun _ => {true}

theorem isLindelof_F : IsLindelof F := by
  have h : F = range fun b : {b : ℕ → Bool // {k | b k}.Infinite} =>
      (⟨(b.1, fun _ => ∞), .inl ⟨b.2, rfl⟩⟩ : X) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 fun b => b.2)
    rcases x.2 with ⟨h, hc⟩ | ⟨s, hs, -⟩
    · exact ⟨⟨_, h⟩, Subtype.ext (Prod.ext rfl hc.symm)⟩
    · exact (hx (hs ▸ s.finite_toSet)).elim
  exact h ▸ isLindelof_range (by fun_prop)

lemma not_mem_closure {x : X} {i : ℕ} {t : D} (hx : x.1.2 i = t) : x ∉ closure (U (i + 1)) := by
  intro hc
  have : IsOpen ({↑t} : Set L) := image_singleton ▸ isOpen_image_coe.2 (isOpen_discrete {t})
  obtain ⟨y, hy : y.1.2 i = t, hu⟩ := mem_closure_iff.1 hc _
    (this.preimage (by fun_prop : Continuous fun y : X => y.1.2 i)) hx
  obtain ⟨s, hs, hm⟩ := mem_iUnion₂.1 hu
  rcases y.2 with ⟨-, h⟩ | ⟨w, hw, h, -⟩
  · exact coe_ne_infty t (hy.symm.trans (congrFun h i))
  · have := Finset.card_le_card (s := s) (t := w) fun k hk => show k ∈ (w : Set ℕ) from hw ▸ hm k hk
    exact coe_ne_infty t (hy.symm.trans (h i (by omega) (by omega)))

theorem isBarGδ_F : IsBarGδ F := by
  have h : F = ⋂ n, U n := by
    ext x
    refine ⟨fun hx => mem_iInter.2 fun n => ?_, fun hx hfin => ?_⟩
    · obtain ⟨s, hs, hc⟩ := hx.exists_subset_card_eq n
      exact mem_iUnion₂.2 ⟨s, hc, hs⟩
    · obtain ⟨s, hc, hs⟩ := mem_iUnion₂.1 (mem_iInter.1 hx (#hfin.toFinset + 1))
      have := Finset.card_le_card (s := s) (t := hfin.toFinset) fun k hk => hfin.mem_toFinset.2 (hs k hk)
      omega
  refine ⟨U, fun n => isOpen_iUnion fun s => isOpen_iUnion fun _ =>
    (isOpen_set_pi s.finite_toSet fun _ _ => isOpen_discrete _).preimage (by fun_prop), h,
    Subset.antisymm (h.le.trans (iInter_mono fun _ => subset_closure)) fun x hx => ?_⟩
  rw [mem_iInter] at hx
  rcases x.2 with ⟨h', -⟩ | ⟨s, -, -, h' | h'⟩
  · exact h'
  all_goals
    obtain ⟨t, ht⟩ := ne_infty_iff_exists.1 h'
    exact (not_mem_closure ht.symm (hx _)).elim

lemma half {M : D → D → I} {a b : D → I} (ha : ∀ i, Tendsto (M i) cofinite (𝓝 (a i)))
    (hb : ∀ j, Tendsto (M · j) cofinite (𝓝 (b j))) (i : ℕ ↪ D) :
    ∃ C : Set D, C.Countable ∧ ∀ j ∉ C, Tendsto (a ∘ i) atTop (𝓝 (b j)) :=
  ⟨⋃ n, (M (i n) ⁻¹' {a (i n)})ᶜ,
    countable_iUnion fun n => by rw [← ker_nhds (a (i n))]; exact (ha (i n)).countable_compl_preimage_ker,
    fun j hj => ((hb j).comp (Nat.cofinite_eq_atTop ▸ i.injective.tendsto_cofinite)).congr fun n =>
      of_not_not fun h => hj (mem_iUnion_of_mem n h)⟩

lemma matrix_lemma {M : D → D → I} {a b : D → I} (ha : ∀ i, Tendsto (M i) cofinite (𝓝 (a i)))
    (hb : ∀ j, Tendsto (M · j) cofinite (𝓝 (b j))) :
    ∃ v, {t | ¬ (a t = v ∧ b t = v)}.Countable := by
  obtain ⟨C, hC, h⟩ := half ha hb (Infinite.natEmbedding D)
  obtain ⟨j, hj⟩ := not_forall.1 fun e => not_countable_univ (hC.mono fun x _ => e x)
  have hT : Cᶜ.Infinite := fun f => not_countable_univ (union_compl_self C ▸ hC.union f.countable)
  obtain ⟨C', hC', h'⟩ := half hb ha ((hT.natEmbedding _).trans (Function.Embedding.subtype _))
  refine ⟨b j, (hC'.union hC).mono fun t ht => of_not_not fun n => ht
    ⟨tendsto_nhds_unique (h' t (n ∘ .inl)) (tendsto_const_nhds.congr fun k => ?_),
    tendsto_nhds_unique (h t (n ∘ .inr)) (h j hj)⟩⟩
  exact tendsto_nhds_unique (h j hj) (h _ (hT.natEmbedding _ k).2)

theorem exists_uniform_val (f : C(X, I)) :
    ∃ (t : D) (v : Finset ℕ → I), ∀ s, f (mkEdge0 s t) = v s ∧ f (mkEdge1 s t) = v s := by
  have h (s) : ∃ v, {t | ¬ (f (mkEdge0 s t) = v ∧ f (mkEdge1 s t) = v)}.Countable :=
    matrix_lemma (M := fun i j : D => f (mkFiber s i j (.inl (coe_ne_infty i))))
      (fun i => (continuous_iff_from_discrete _).1 (f.continuous.comp
        (by unfold mkFiber fiberZ; fun_prop : Continuous fun q => mkFiber s i q (.inl (coe_ne_infty i)))))
      (fun j => (continuous_iff_from_discrete _).1 (f.continuous.comp
        (by unfold mkFiber fiberZ; fun_prop : Continuous fun p => mkFiber s p j (.inr (coe_ne_infty j)))))
  choose v hv using h
  obtain ⟨t, ht⟩ := not_forall.1 fun e => not_countable_univ ((countable_iUnion hv).mono fun x _ => e x)
  exact ⟨t, v, fun s => of_not_not fun h => ht (mem_iUnion_of_mem s h)⟩

theorem not_main : ¬ type_of% @main := fun h => by
  obtain ⟨f, hf⟩ := h X F isLindelof_F isBarGδ_F
  obtain ⟨t, v, hv⟩ := exists_uniform_val f
  have child (s) : Tendsto (fun m => v (insert m s)) atTop (𝓝 (v s)) := by
    have : Tendsto (fun m => mkEdge0 (insert m s) t) atTop (𝓝 (mkEdge1 s t)) := by
      refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds
        (tendsto_pi_nhds.2 fun k => tendsto_nhds_of_eventually_eq ?_) (tendsto_nhds_of_eventually_eq ?_))
      · filter_upwards [eventually_ne_atTop k] with m hm
        simp [chi, hm.symm]
      · filter_upwards [Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem] with m hm
        funext i
        simp only [fiberZ, Finset.card_insert_of_notMem hm, Function.update_apply]
        split_ifs <;> first | rfl | omega
    exact ((hv s).2 ▸ (f.continuous.tendsto _).comp this).congr fun m => (hv _).1
  have hv0 : v ∅ = 0 := by
    by_contra hne
    obtain ⟨c, hc0, hc⟩ := exists_between (unitInterval.pos_iff_ne_zero.2 hne)
    have step (s) (hs : c < v s) : ∃ m ∉ s, c < v (insert m s) :=
      ((Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem).and ((child s).eventually_const_lt hs)).exists
    choose! g hg using step
    let S : ℕ → Finset ℕ := Nat.rec ∅ fun _ s => insert (g s) s
    have hS (n) : c < v (S n) ∧ #(S n) = n := by
      induction n with
      | zero => exact ⟨hc, rfl⟩
      | succ n ih =>
        exact ⟨(hg _ ih.1).2, (Finset.card_insert_of_notMem (hg _ ih.1).1).trans (congrArg (· + 1) ih.2)⟩
    have hm : Monotone S := monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
    clear_value S
    let b := {k | ∃ n, k ∈ S n}.boolIndicator
    have mb {n k} (h : k ∈ S n) : b k := (mem_iff_boolIndicator _ _).1 ⟨n, h⟩
    have hb : {k | b k}.Infinite := fun hfin => by
      have := Finset.card_le_card (s := S (#hfin.toFinset + 1)) (t := hfin.toFinset) fun k hk =>
        hfin.mem_toFinset.2 (mb hk)
      rw [(hS _).2] at this
      omega
    let p : X := ⟨(b, fun _ => ∞), .inl ⟨hb, rfl⟩⟩
    have : Tendsto (fun n => mkEdge0 (S n) t) atTop (𝓝 p) := by
      refine tendsto_subtype_rng.2 (Tendsto.prodMk_nhds
        (tendsto_pi_nhds.2 fun k => tendsto_nhds_of_eventually_eq ?_)
        (tendsto_pi_nhds.2 fun k => tendsto_nhds_of_eventually_eq ?_))
      · by_cases e : b k
        · obtain ⟨n, hn⟩ := (mem_iff_boolIndicator _ _).2 e
          filter_upwards [eventually_ge_atTop n] with m h
          exact (decide_eq_true (hm h hn)).trans e.symm
        · filter_upwards with m
          exact (decide_eq_false fun h => e (mb h)).trans (Bool.eq_false_of_not_eq_true e).symm
      · filter_upwards [eventually_gt_atTop k] with n hn
        simp only [fiberZ, (hS n).2, Function.update_apply]
        split_ifs <;> first | rfl | omega
    have h0 : f p = 0 := hf.le (show p ∈ F from hb)
    have := ge_of_tendsto' ((f.continuous.tendsto _).comp this) fun n => (hS n).1.le.trans_eq (hv _).1.symm
    exact (hc0.trans_le (this.trans h0.le)).false
  have : {k | chi ∅ k}.Infinite := (hf.ge ((hv ∅).1.trans hv0) : mkEdge0 ∅ t ∈ F)
  exact this (by simp [chi])

end OMA.P_mo_243861

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243861.main) := OMA.P_mo_243861.not_main
