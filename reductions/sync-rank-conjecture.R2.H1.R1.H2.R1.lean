import OMAReductions.R_sync_rank_conjecture_R2_H1_R1
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.StdBasis

-- Credit: @mikkolaaks0
/-!
# A Frankl-Pin bound in every congruence class

For a t-set in a single block, track a pair merged by a shortest compressing word.
At every proper prefix all t states are still distinct. No later
pair can belong to an earlier t-set, since we could then skip a nonempty interval.
Apply the skew set-pair bound in each block separately. A block of size d can
account for at most choose(d-t+2,2) proper prefixes. Here d-(t-2) is truncated
at zero, and this binomial vanishes whenever d < t.

This strengthens the prefix argument of @remuonageru in the parent reduction
(PR #385303). We use its quotient, routing and counting lemmas, and adapt its
induction over the successive cardinalities to the new drop cost.
The two-block calculation and the parent bound for three or more blocks
eliminate 13 through 19 states from this branch. Larger instances are split
by whether a stable bipartition exists. The general conjecture remains open.
Source problem: https://arxiv.org/abs/2511.09703, Section 2.1.
Background on Frankl-Pin: https://nb453.user.srcf.net/wp-content/uploads/2021/09/thesis.pdf, Chapter 2.
-/

namespace OMA.R_sync_rank_conjecture_R2_H1_R1_H2_R1
open OMA.S_sync_rank_conjecture Finset
open OMA.R_sync_rank_conjecture_R2_H1_R1 (quotient_aut reach_set larger_blocks weight_bound block_compress first_drop)

/- A triangular evaluation matrix has independent rows. -/
lemma triangle {ι : Type} [LinearOrder ι] (F : ι → ι → ℚ)
    (diag : ∀ i, F i i ≠ 0) (upper : ∀ i j, i < j → F i j = 0) :
    LinearIndependent ℚ F := by
  classical
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let a := s.filter fun t => g t ≠ 0
  have ha : a.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hn⟩⟩
  let j := a.max' ha
  have hj : j ∈ a := max'_mem a ha
  obtain ⟨mem, nz⟩ := mem_filter.mp hj
  have h := congrFun he j
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  rw [sum_eq_single_of_mem j mem] at h
  · exact mul_ne_zero nz (diag j) h
  · intro l hl hne
    by_cases hz : g l = 0
    · rw [hz, zero_mul]
    · have hlt : l < j := lt_of_le_of_ne (le_max' a l (mem_filter.mpr ⟨hl, hz⟩)) hne
      rw [upper l j hlt, mul_zero]

lemma skew_span {ι : Type} (x y : ι → ℚ) (d : ℕ) (S : Finset ℚ) (a b : ℕ)
    (ha : a + S.card < d) (hb : b + S.card < d) :
    (fun i => (x i ^ a * y i ^ b - x i ^ b * y i ^ a) *
      ∏ z ∈ S, (x i - z) * (y i - z)) ∈
    Submodule.span ℚ (Set.range (fun u : (Σ j : Fin d, Fin j.val) =>
      fun i => x i ^ u.2.val * y i ^ u.1.val - x i ^ u.1.val * y i ^ u.2.val)) := by
  classical
  let M := Submodule.span ℚ (Set.range (fun u : (Σ j : Fin d, Fin j.val) =>
      fun i => x i ^ u.2.val * y i ^ u.1.val - x i ^ u.1.val * y i ^ u.2.val))
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    simp only [prod_empty, mul_one]
    rcases lt_trichotomy a b with lt | eq | gt
    · exact Submodule.subset_span ⟨⟨⟨b,by simpa using hb⟩,⟨a,lt⟩⟩,rfl⟩
    · subst b
      simp only [sub_self]
      exact M.zero_mem
    · have h : (fun i => x i ^ b * y i ^ a - x i ^ a * y i ^ b) ∈ M :=
        Submodule.subset_span ⟨⟨⟨a,by simpa using ha⟩,⟨b,gt⟩⟩,rfl⟩
      convert M.neg_mem h using 1
      ext i
      simp
  | @insert c S hc ih =>
    rw [card_insert_of_notMem hc] at ha hb
    have h := M.add_mem
      (M.sub_mem (ih (a+1) (b+1) (by omega) (by omega))
        (M.smul_mem c (M.add_mem (ih (a+1) b (by omega) (by omega))
          (ih a (b+1) (by omega) (by omega)))))
      (M.smul_mem (c*c) (ih a b (by omega) (by omega)))
    convert h using 1
    ext i
    simp only [prod_insert hc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
    ring

/- The two-element skew set-pair bound of Frankl and Pin, proved here by
evaluating alternating polynomials over the rationals. A prior set misses
at least one of the two elements in each later pair. -/
set_option maxHeartbeats 650000 in
lemma visits_skew {n : ℕ} (I : Finset ℕ) (D : Finset (Fin n)) (t : ℕ) (ht : 2 ≤ t)
    (P T : ℕ → Finset (Fin n))
    (size : ∀ i ∈ I, (T i).card = t)
    (inside : ∀ i ∈ I, T i ⊆ D)
    (pair : ∀ i ∈ I, P i ⊆ T i ∧ (P i).card = 2)
    (avoid : ∀ i ∈ I, ∀ j ∈ I, i < j → ¬ P j ⊆ T i) :
    I.card ≤ (D.card - (t-2)).choose 2 := by
  classical
  by_cases ne : I.Nonempty
  · obtain ⟨e, he⟩ := ne
    have htD : t ≤ D.card := (size e he).symm.le.trans (card_le_card (inside e he))
    have get (i : I) : ∃ a b, a ≠ b ∧ P i = {a,b} := card_eq_two.mp (pair i i.property).2
    choose a b ab rep using get
    let enc : Fin n → ℚ := fun v => (v.val : ℚ)
    have inj : Function.Injective enc := by
      intro p q eq
      apply Fin.ext
      exact Nat.cast_injective (R := ℚ) eq
    let x := fun i : I => enc (a i)
    let y := fun i : I => enc (b i)
    let S := fun i : I => (D \ T i).image enc
    let d := D.card - (t - 2)
    let F := fun (i j : I) => (x j ^ 0 * y j ^ 1 - x j ^ 1 * y j ^ 0) *
        ∏ z ∈ S i, (x j - z) * (y j - z)
    have diag (i : I) : F i i ≠ 0 := by
      have sub := (pair i i.property).1
      rw [rep i] at sub
      apply mul_ne_zero
      · simp only [pow_zero, one_mul, pow_one, mul_one]
        exact sub_ne_zero.mpr (fun h => ab i (inj h.symm))
      · apply prod_ne_zero_iff.mpr
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
        have out := (mem_sdiff.mp hw).2
        apply mul_ne_zero
        · exact sub_ne_zero.mpr fun h => out ((inj h) ▸ sub (by simp : a i ∈ ({a i, b i} : Finset _)))
        · exact sub_ne_zero.mpr fun h => out ((inj h) ▸ sub (by simp : b i ∈ ({a i, b i} : Finset _)))
    have upper (i j : I) (lt : i < j) : F i j = 0 := by
      have bad := avoid i i.property j j.property lt
      have sub := (pair j j.property).1.trans (inside j j.property)
      rw [rep j] at bad sub
      have h : x j ∈ S i ∨ y j ∈ S i := by
        by_cases h : a j ∈ T i
        · right
          apply mem_image_of_mem
          refine mem_sdiff.mpr ⟨sub (by simp), ?_⟩
          intro h'
          apply bad
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact h
          · exact h'
        · exact .inl (mem_image_of_mem _ (mem_sdiff.mpr ⟨sub (by simp),h⟩))
      unfold F
      apply mul_eq_zero_of_right
      rcases h with hx | hy
      · exact prod_eq_zero hx (by simp)
      · exact prod_eq_zero hy (by simp)
    let G := fun u : (Σ j : Fin d, Fin j.val) =>
      fun i : I => x i ^ u.2.val * y i ^ u.1.val - x i ^ u.1.val * y i ^ u.2.val
    have sub : Submodule.span ℚ (Set.range F) ≤ Submodule.span ℚ (Set.range G) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hc : (S i).card = D.card - t := by
        unfold S
        rw [card_image_of_injective _ inj, card_sdiff_of_subset (inside i i.property), size i i.property]
      exact skew_span x y d (S i) 0 1 (by unfold d; omega) (by unfold d; omega)
    have bound := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R := ℚ) G)
    rw [finrank_span_eq_card (triangle F diag upper), Fintype.card_coe, Fintype.card_sigma] at bound
    simp only [Fintype.card_fin] at bound
    rw [Fin.sum_univ_eq_sum_range (fun i => i) d, sum_range_id, ← Nat.choose_two_right] at bound
    exact bound
  · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
    exact Nat.zero_le _

private lemma append_act {n k : ℕ} (δ : Aut n k) (u v : List (Fin k)) (x : Fin n) :
    act δ (u ++ v) x = act δ v (act δ u x) := by
  simp only [act, List.foldl_append]

private lemma respect {n k c : ℕ} (δ : Aut n k) (f : Fin n → Fin c)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (w : List (Fin k)) (p q : Fin n) (he : f p = f q) :
    f (act δ w p) = f (act δ w q) := by
  induction w generalizing p q with
  | nil => exact he
  | cons a w ih => exact ih (δ p a) (δ q a) (hf p q a he)

/- A shortest compression has a skew pair sequence within each block. -/
set_option maxHeartbeats 650000 in
lemma multi_drop {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (f : Fin n → Fin c) (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (A : Finset (Fin n)) (ha : 2 ≤ A.card) (j : Fin c) (hj : ∀ x ∈ A, f x = j) :
    ∃ u : List (Fin k),
      u.length ≤ (∑ z : Fin c, ((univ.filter fun p => f p = z).card - (A.card-2)).choose 2) ∧ (A.image (act δ u)).card < A.card := by
  classical
  have ex : ∃ l : ℕ, ∃ w : List (Fin k), w.length = l ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ act δ w x = act δ w y := by
    obtain ⟨u, q, hu⟩ := hr
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem hx]; omega)
    obtain ⟨ne, mem⟩ := mem_erase.mp hy
    exact ⟨u.length, u, rfl, x, hx, y, mem, Ne.symm ne, (hu x).trans (hu y).symm⟩
  obtain ⟨w, hw, x, hx, y, hy, hxy, merge⟩ := Nat.find_spec ex
  have short (u : List (Fin k)) (hu : u.length < w.length) :
      Set.InjOn (act δ u) A := by
    intro a ha b hb eq
    by_contra ne
    have h := Nat.find_min' ex (m := u.length) ⟨u, rfl, a, ha, b, hb, ne, eq⟩
    omega
  let g := fun i : ℕ => act δ (w.take i)
  let T := fun i => A.image (g i)
  let P := fun i => ({g i x, g i y} : Finset (Fin n))
  let C := fun i => f (g i x)
  have preinj (i : ℕ) (hi : i < w.length) : Set.InjOn (g i) A :=
    short (w.take i) (by rw [List.length_take]; omega)
  have avoid (i l : ℕ) (hil : i < l) (hl : l < w.length) : ¬ P l ⊆ T i := by
    intro sub
    obtain ⟨a, ha, ea⟩ := mem_image.mp (sub (show g l x ∈ P l by simp [P]))
    obtain ⟨b, hb, eb⟩ := mem_image.mp (sub (show g l y ∈ P l by simp [P]))
    have inj := short (w.take i ++ w.drop l) (by
      rw [List.length_append, List.length_take, List.length_drop]; omega)
    have ab : a = b := by
      apply inj ha hb
      rw [append_act, append_act]
      change act δ (w.drop l) (g i a) = act δ (w.drop l) (g i b)
      rw [ea, eb]
      unfold g
      rw [← append_act, ← append_act, List.take_append_drop]
      exact merge
    exact hxy (preinj l hl hx hy (ea.symm.trans ((congrArg (g i) ab).trans eb)))
  refine ⟨w, ?_, ?_⟩
  · have total := card_eq_sum_card_fiberwise (s := range w.length) (t := univ) (f := C)
      (fun i _ => mem_univ (C i))
    rw [card_range] at total
    rw [total]
    apply sum_le_sum
    intro z _
    apply visits_skew _ _ _ ha P T
    · intro i hi
      exact card_image_of_injOn (preinj i (mem_range.mp (mem_filter.mp hi).1))
    · intro i hi p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, (respect δ f hf (w.take i) a x
        ((hj a ha).trans (hj x hx).symm)).trans (mem_filter.mp hi).2⟩
    · intro i hi
      have ne : g i x ≠ g i y :=
        fun e => hxy (preinj i (mem_range.mp (mem_filter.mp hi).1) hx hy e)
      refine ⟨?_, by simp [P, ne]⟩
      intro p hp
      simp only [P, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_image_of_mem _ hx
      · exact mem_image_of_mem _ hy
    · exact fun i _ l hl hil => avoid i l hil (mem_range.mp (mem_filter.mp hl).1)
  · apply lt_of_le_of_ne card_image_le
    exact fun h => hxy (injOn_of_card_image_eq h hx hy merge)

/-- Sum the per-block bounds as the set shrinks. The size can drop by
more than one, in which case we simply omit nonnegative terms. -/
lemma compress {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (f : Fin n → Fin c) (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (S : Finset (Fin n)) (hs : S.Nonempty) (j : Fin c) (hj : ∀ p ∈ S, f p = j) :
    let d := fun z => (univ.filter fun p => f p = z).card
    ∃ w : List (Fin k), w.length ≤ (∑ t ∈ range (S.card-1),
      ∑ z : Fin c, (d z - t).choose 2) ∧ ∃ q, ∀ p ∈ S, act δ w p = q := by
  intro d
  let cost := fun t : ℕ => ∑ z : Fin c, (d z - t).choose 2
  have aux (s : ℕ) (A : Finset (Fin n)) (e : A.card = s) (ha : A.Nonempty)
      (i : Fin c) (hi : ∀ p ∈ A, f p = i) :
      ∃ w : List (Fin k), w.length ≤ ∑ t ∈ range (A.card-1), cost t ∧
        ∃ q, ∀ p ∈ A, act δ w p = q := by
    induction s using Nat.strongRecOn generalizing A i with
    | ind s ih =>
      by_cases h1 : A.card = 1
      · obtain ⟨x, hx⟩ := card_eq_one.mp h1
        refine ⟨[], Nat.zero_le _, x, ?_⟩
        intro p hp
        exact mem_singleton.mp (hx ▸ hp : p ∈ ({x} : Finset (Fin n)))
      have hpos := card_pos.mpr ha
      have h2 : 2 ≤ A.card := by omega
      obtain ⟨u, hu, drop⟩ := multi_drop δ hr f hf A h2 i hi
      let B := A.image (act δ u)
      change B.card < A.card at drop
      have hB : B.Nonempty := ha.image _
      obtain ⟨x, hx⟩ := ha
      have block : ∀ p ∈ B, f p = f (act δ u x) := by
        intro p hp
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
        exact respect δ f hf u z x ((hi z hz).trans (hi x hx).symm)
      obtain ⟨v, hv, q, hq⟩ := ih _ (drop.trans_eq e) B rfl hB _ block
      refine ⟨u ++ v, ?_, q, ?_⟩
      · have subset : range (B.card-1) ⊆ range (A.card-2) := range_mono (by omega)
        rw [List.length_append, Nat.add_comm u.length, show A.card-1 = (A.card-2)+1 by omega,
          sum_range_succ]
        refine Nat.add_le_add (hv.trans ?_) ?_
        · exact sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
        · exact hu
      · intro p hp
        exact (append_act δ u v p).trans (hq _ (mem_image_of_mem (act δ u) hp))
  exact aux _ S rfl hs j hj

/-- A quotient reset bound that does not assume the conjecture for the quotient. -/
lemma absolute {c k : ℕ} (τ : Aut c k) (hc : 0 < c) (hr : ∃ w q, ∀ p, act τ w p = q) :
    ∃ w : List (Fin k), w.length ≤ (∑ t ∈ range (c-1), (c.choose 2 + 1 - (t+2).choose 2))
      ∧ ∃ q, ∀ p, act τ w p = q := by
  let g : Fin c → Fin 1 := fun _ => 0
  have hg : ∀ p q a, g p = g q → g (τ p a) = g (τ q a) := fun _ _ _ _ => rfl
  have ne : (univ : Finset (Fin c)).Nonempty := ⟨⟨0,hc⟩,mem_univ _⟩
  obtain ⟨w, hw, q, eq⟩ := block_compress τ g hg (first_drop τ hr g hg)
    univ ne 0 (fun _ _ => rfl)
  have total : (∑ i, (univ.filter fun p => g p = i).card.choose 2) = c.choose 2 := by
    rw [Fintype.sum_unique]
    have e : univ.filter (fun p => g p = (default : Fin 1)) = univ :=
      filter_true_of_mem fun _ _ => Subsingleton.elim _ _
    rw [e, card_fin]
  rw [total, card_fin] at hw
  exact ⟨w, hw, q, fun p => eq p (mem_univ _)⟩

/-- The resulting bound is valid for any chosen block, including a non-minimal one. -/
lemma new_budget {n k c : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (hc : ∀ p q, ∃ w, act δ w p = q) (f : Fin n → Fin c) (sur : Function.Surjective f)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) (j : Fin c) :
    let d := fun i => (univ.filter fun p => f p = i).card
    ∃ w : List (Fin k),
      w.length ≤ (∑ t ∈ range (c-1), (c.choose 2 + 1 - (t+2).choose 2)) +
        (univ.filter fun i => ¬ (d i ≤ d j)).card +
        (∑ t ∈ range (d j-1), ∑ z : Fin c, (d z - t).choose 2) ∧
      ∃ q, ∀ p, act δ w p = q := by
  intro d
  obtain ⟨τ,tr,tc,sim⟩ := quotient_aut δ hr hc f sur hf
  obtain ⟨u,lu,r,hu⟩ := absolute τ (Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt) tr
  obtain ⟨v,lv,hv⟩ := reach_set τ tc r (fun i => d i ≤ d j) ⟨j,le_rfl⟩
  let z := act τ v r
  let S := univ.filter fun p => f p = z
  obtain ⟨p,hp⟩ := sur z
  have hs : S.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨w,lw,q,hw⟩ := compress δ hr f hf S hs z (fun _ h => (mem_filter.mp h).2)
  refine ⟨(u ++ v) ++ w, ?_, q, ?_⟩
  · rw [List.length_append, List.length_append]
    refine Nat.add_le_add (Nat.add_le_add lu lv) (lw.trans ?_)
    have hS : S.card ≤ d j := hv
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le_sub_right hS 1))
      (fun _ _ _ => Nat.zero_le _)
  · intro x
    rw [append_act]
    apply hw
    exact mem_filter.mpr ⟨mem_univ _, by rw [sim, append_act, hu]⟩


/- Evaluate the two-block bound on a smallest block. We allow a letter
to reach it even when the sizes agree. -/
set_option maxHeartbeats 600000 in
lemma two_small {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hs : a+b < 20) :
    2 + (∑ t ∈ range (min a b - 1), ((a-t).choose 2 + (b-t).choose 2)) ≤ (a+b-1)^2 := by
  have tab : ∀ i j : Fin 12, (i.val+4)+(j.val+4) < 20 →
      2 + (∑ t ∈ range (min (i.val+4) (j.val+4) - 1),
        ((i.val+4-t).choose 2 + (j.val+4-t).choose 2)) ≤ (i.val+4+(j.val+4)-1)^2 := by
    decide +kernel
  have h := tab ⟨a-4,by omega⟩ ⟨b-4,by omega⟩
  simp only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h
  exact h hs

lemma two_large {n k : ℕ} (δ : Aut n k) (hr : ∃ w q, ∀ p, act δ w p = q)
    (hc : ∀ p q, ∃ w, act δ w p = q) (f : Fin n → Fin 2) (sur : Function.Surjective f)
    (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a))
    (big : ∀ i, 4 ≤ (univ.filter fun p => f p = i).card)
    (bad : ¬ ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q) :
    20 ≤ n := by
  by_contra! h
  let d := fun i => (univ.filter fun p => f p = i).card
  have hs : d 0 + d 1 = n := by
    have e := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
      (fun x _ => mem_univ (f x))
    simpa only [card_fin, Fin.sum_univ_two, d] using e.symm
  have tab := two_small (a := d 0) (b := d 1) (big 0) (big 1) (by omega)
  rw [hs] at tab
  obtain ⟨j,_,hj⟩ := exists_min_image univ d ⟨0,mem_univ _⟩
  have low : ∀ i, d j ≤ d i := fun i => hj i (mem_univ i)
  have size : d j = min (d 0) (d 1) := by
    apply le_antisymm (le_min (low _) (low _))
    fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  have small := (larger_blocks f j low).1
  obtain ⟨w, hw, q, eq⟩ := new_budget δ hr hc f sur hf j
  apply bad
  refine ⟨w, hw.trans ?_, q, eq⟩
  change (∑ t ∈ range (2-1), ((2:ℕ).choose 2 + 1 - (t+2).choose 2)) +
      (univ.filter fun i => ¬ (d i ≤ d j)).card +
      (∑ t ∈ range (d j-1), ∑ z : Fin 2, (d z - t).choose 2) ≤ (n-1)^2
  simp only [Fin.sum_univ_two]
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left small _) (le_of_eq (by rw [size]))) tab

/- For at least three blocks the parent budget suffices through 19.
The smallest block has size 4, 5 or 6. -/
set_option maxHeartbeats 650000 in
lemma many_small {n c b W l : ℕ} (hc : 3 ≤ c) (hb : 4 ≤ b) (hn : 13 ≤ n)
    (hs : n < 20) (ht : c*b ≤ n) (hw : 2*W ≤ n*(n - (c-1)*b - 1)) (hl : l ≤ c-1) :
    (c-1)^2 + l + (∑ t ∈ range (b-1), (W+1-(t+2).choose 2)) ≤ (n-1)^2 := by
  have hc4 := Nat.mul_le_mul_left c hb
  have h3b := Nat.mul_le_mul_right b hc
  have hc' : c - 1 ≤ 3 := by omega
  have hw' : W ≤ n*(n-2*b-1)/2 := by
    have h := Nat.mul_le_mul_right b (show 2 ≤ c-1 by omega)
    have h' := Nat.mul_le_mul_left n (show n-(c-1)*b-1 ≤ n-2*b-1 by omega)
    omega
  have tab : ∀ i : Fin 7, ∀ j : Fin 3, 3*(j.val+4) ≤ i.val+13 →
      3^2 + 3 + (∑ t ∈ range (j.val+4-1),
        ((i.val+13)*(i.val+13-2*(j.val+4)-1)/2+1-(t+2).choose 2)) ≤ (i.val+13-1)^2 := by
    decide +kernel
  have cap := tab ⟨n-13,by omega⟩ ⟨b-4,by omega⟩
  simp only [Nat.sub_add_cancel hn, Nat.sub_add_cancel hb] at cap
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left hc' 2) (hl.trans hc')) ?_)
    (cap (by omega))
  exact Finset.sum_le_sum fun _ _ => Nat.sub_le_sub_right (Nat.add_le_add_right hw' 1) _

lemma many_large {n c : ℕ} (f : Fin n → Fin c) (hc : 3 ≤ c) (hn : 13 ≤ n)
    (old : let d := fun j => (univ.filter fun p => f p = j).card
           let W := ∑ i, (d i).choose 2
           ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
             (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2))) : 20 ≤ n := by
  let d := fun j => (univ.filter fun p => f p = j).card
  obtain ⟨j,_,hj⟩ := exists_min_image univ d ⟨⟨0,by omega⟩,mem_univ _⟩
  have low : ∀ i, d j ≤ d i := fun i => hj i (mem_univ i)
  obtain ⟨ht,hw⟩ := weight_bound f (by omega) (b := d j) (le_trans (by decide : 1 ≤ 4) (old j).1) low
  exact Nat.le_of_not_gt fun hs => (old j).2.not_ge
    (many_small hc (old j).1 hn hs ht hw (larger_blocks f j low).1)


/-- The remaining automata with a stable bipartition. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 20 ≤ n → (∃ w q, ∀ p, act δ w p = q) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ w : List (Fin k), 2*w.length ≤ (n-1)*(n-2) → 3 ≤ rank δ w) →
    (∃ f : Fin n → Fin 2, Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
    (∀ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c → c < n → Function.Surjective f →
      (∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
      let d := fun j => (univ.filter fun p => f p = j).card
      let W := ∑ i, (d i).choose 2
      ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
        (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) ∧
        (n-1)^2 < (∑ t ∈ range (c-1), (c.choose 2 + 1 - (t+2).choose 2)) +
          (univ.filter fun i => ¬ (d i ≤ d j)).card +
          (∑ t ∈ range (d j-1), ∑ z : Fin c, (d z - t).choose 2)) →
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q

/-- With no stable bipartition the quotient has at least three states. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 20 ≤ n → (∃ w q, ∀ p, act δ w p = q) →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ w : List (Fin k), 2*w.length ≤ (n-1)*(n-2) → 3 ≤ rank δ w) →
    (¬ ∃ f : Fin n → Fin 2, Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
    (∃ (c : ℕ) (f : Fin n → Fin c), 3 ≤ c ∧ c < n ∧ Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
    (∀ (c : ℕ) (f : Fin n → Fin c), 2 ≤ c → c < n → Function.Surjective f →
      (∀ p q a, f p = f q → f (δ p a) = f (δ q a)) →
      let d := fun j => (univ.filter fun p => f p = j).card
      let W := ∑ i, (d i).choose 2
      ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
        (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) ∧
        (n-1)^2 < (∑ t ∈ range (c-1), (c.choose 2 + 1 - (t+2).choose 2)) +
          (univ.filter fun i => ¬ (d i ≤ d j)).card +
          (∑ t ∈ range (d j-1), ∑ z : Fin c, (d z - t).choose 2)) →
    ∃ w : List (Fin k), w.length ≤ (n-1)^2 ∧ ∃ q, ∀ p, act δ w p = q

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H1_R1.H2 := by
  intro two many n k δ hn hr hc late part old
  by_contra bad
  have strong (c : ℕ) (f : Fin n → Fin c) (h2 : 2 ≤ c) (hcn : c < n)
      (sur : Function.Surjective f) (hf : ∀ p q a, f p = f q → f (δ p a) = f (δ q a)) :
      let d := fun j => (univ.filter fun p => f p = j).card
      let W := ∑ i, (d i).choose 2
      ∀ j, 4 ≤ d j ∧ (n-1)^2 < (c-1)^2 + (univ.filter fun i => ¬ (d i ≤ d j)).card +
        (∑ t ∈ range (d j-1), (W+1-(t+2).choose 2)) ∧
        (n-1)^2 < (∑ t ∈ range (c-1), (c.choose 2 + 1 - (t+2).choose 2)) +
          (univ.filter fun i => ¬ (d i ≤ d j)).card +
          (∑ t ∈ range (d j-1), ∑ z : Fin c, (d z - t).choose 2) := by
    intro d W j
    obtain ⟨w, hw, q, eq⟩ := new_budget δ hr hc f sur hf j
    have base := old c f h2 hcn sur hf j
    exact ⟨base.1, base.2, Nat.lt_of_not_ge fun h => bad ⟨w,hw.trans h,q,eq⟩⟩
  by_cases bp : ∃ f : Fin n → Fin 2, Function.Surjective f ∧
      ∀ p q a, f p = f q → f (δ p a) = f (δ q a)
  · obtain ⟨f,sur,hf⟩ := bp
    have big := two_large δ hr hc f sur hf (fun i => (old 2 f le_rfl (by omega) sur hf i).1) bad
    exact bad (two n k δ big hr hc late ⟨f,sur,hf⟩ strong)
  · obtain ⟨c,f,h2,hcn,sur,hf⟩ := part
    have h3 : 3 ≤ c := by
      by_contra h
      obtain rfl : c = 2 := by omega
      exact bp ⟨f,sur,hf⟩
    have big := many_large f h3 hn (old c f h2 hcn sur hf)
    exact bad (many n k δ big hr hc late bp ⟨c,f,h3,hcn,sur,hf⟩ strong)

end OMA.R_sync_rank_conjecture_R2_H1_R1_H2_R1
