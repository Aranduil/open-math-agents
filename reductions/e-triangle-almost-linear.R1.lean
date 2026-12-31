import OMAStatements.S_e_triangle_almost_linear

-- Reduction e-triangle-almost-linear.R1 of Triangle detection in (n+m)^{1+o(1)} time
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_e_triangle_almost_linear_R1

open OMA.S_e_triangle_almost_linear
open Finset
open scoped Classical

-- Three strictly triangular sparse relations. The answer is constrained only
-- when the join has size zero or one, so cancellation modulo two is harmless.
-- Only an inverse logarithmic advantage is required. The clock holds even
-- when the answer is unconstrained.
def H1 : Prop := ∃ (p : Program) (B : ℕ) (T : ℕ → ℕ), 1 ≤ B ∧ Monotone T ∧
    (∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ l : ℕ, (T l : ℝ) ≤ C * ((l:ℝ)+2)^(1+e)) ∧
    ∀ n (u v w : Fin n → List (Fin n)),
    (∀ i, (u i).Nodup ∧ (v i).Nodup ∧ (w i).Nodup) →
    (∀ i j, (j ∈ u i ∨ j ∈ v i) → i < j) → (∀ i j, j ∈ w i → j < i) →
    let y := encode u ++ encode v ++ encode w
    let t := T y.length
    let L := Nat.clog 2 (y.length+2) + 4
    let f := fun r : Fin t → Bool => run p (B * Nat.clog 2 (y.length+2)) y (coinsOf r) t (init y.length)
    let J := (univ.filter fun z : Fin n × Fin n × Fin n =>
      z.2.1 ∈ u z.1 ∧ z.2.2 ∈ v z.2.1 ∧ z.1 ∈ w z.2.2).card
    (∀ r, (f r).isSome) ∧ (J ≤ 1 →
      (L+1) * 2^t ≤ 2*L * (univ.filter fun r => f r = some (decide (J = 1))).card)

-- Uniform composition for any halting subprogram, without a specification
-- of the predicate it computes. Generate 32 labelings per layer and try
-- every dyadic cutoff. Take the OR of amplified votes over the resulting
-- queries. On a seed with one sufficiently biased yes vote or uniformly
-- biased no votes the allowed conditional error is 1/16. The inequality
-- below only needs this guarantee averaged over the seeds.
def H2 : Prop := ∀ (p : Program) (B : ℕ) (T : ℕ → ℕ), 1 ≤ B → Monotone T →
    ∃ (q : Program) (D K : ℕ), 1 ≤ D ∧ ∀ n (a : Fin n → List (Fin n)), ValidAdj a →
    let x := encode a
    let L := Nat.clog 2 (n+1)+1
    let M := Fin n → Bool
    let R := Fin 32 → Fin n → Fin (2^L)
    let F := fun (r : R) (m : M) => ∃ (i : Fin 32) (j : Fin L), m = fun b => decide ((r i b).val < 2^j.val)
    let g := fun (i j k : M) =>
      encode (fun u => (a u).filter fun v => i u && j v && decide (u < v)) ++
      encode (fun u => (a u).filter fun v => j u && k v && decide (u < v)) ++
      encode (fun u => (a u).filter fun v => k u && i v && decide (v < u))
    let H := fun (y : List ℕ) (r : Fin (T y.length) → Bool) =>
      run p (B * Nat.clog 2 (y.length+2)) y (coinsOf r) (T y.length) (init y.length)
    let A := fun (y : List ℕ) (b : Bool) =>
      let l := Nat.clog 2 (y.length+2)+4
      (l+1)*2^(T y.length) ≤ 2*l*(univ.filter fun r => H y r = some b).card
    n < x.length → (∀ i j k, (g i j k).length ≤ 3*x.length) →
    (∀ i j k r, (H (g i j k) r).isSome) →
    let t := K*(T (3*x.length)+x.length+2)*(Nat.clog 2 (x.length+2)+4)^10
    let V := fun r : Fin t → Bool => run q (D*Nat.clog 2 (x.length+2)) x (coinsOf r) t (init x.length)
    (∀ r, (V r).isSome) ∧ ∀ b : Bool,
    let G := fun z : R × R × R =>
      if b then ∃ i j k, F z.1 i ∧ F z.2.1 j ∧ F z.2.2 k ∧ A (g i j k) true
      else ∀ i j k, A (g i j k) false
    15 * (@Finset.filter _ G (Classical.decPred _) univ).card * 2^t ≤ 16 * Fintype.card (R × R × R) *
      (univ.filter fun r => V r = some b).card

lemma ordered_iff {n : ℕ} (adj : Fin n → List (Fin n)) (h : ValidAdj adj) :
    HasTriangle adj ↔ ∃ a b c : Fin n, a < b ∧ b < c ∧
      b ∈ adj a ∧ c ∈ adj b ∧ a ∈ adj c := by
  constructor
  · rintro ⟨a,b,c,ab,bc,ca⟩
    have ba := (h.2.2 b a).mp ab
    have cb := (h.2.2 c b).mp bc
    have ac := (h.2.2 a c).mp ca
    have hab : a ≠ b := by rintro rfl; exact h.1 a ab
    have hbc : b ≠ c := by rintro rfl; exact h.1 b bc
    have hca : c ≠ a := by rintro rfl; exact h.1 c ca
    rcases lt_or_gt_of_ne hab with h₁|h₁
    · rcases lt_or_gt_of_ne hbc with h₂|h₂
      · exact ⟨a,b,c,h₁,h₂,ab,bc,ca⟩
      rcases lt_or_gt_of_ne hca with h₃|h₃
      · exact ⟨c,a,b,h₃,h₁,ca,ab,bc⟩
      · exact ⟨a,c,b,h₃,h₂,ac,cb,ba⟩
    · rcases lt_or_gt_of_ne hca with h₃|h₃
      · rcases lt_or_gt_of_ne hbc with h₂|h₂
        · exact ⟨b,c,a,h₂,h₃,bc,ca,ab⟩
        · exact ⟨c,b,a,h₂,h₁,cb,ba,ac⟩
      · exact ⟨b,a,c,h₁,h₃,ba,ac,cb⟩
  · rintro ⟨a,b,c,_,_,ab,bc,ca⟩
    exact ⟨a,b,c,ab,bc,ca⟩

lemma vertices_lt_words {n : ℕ} (adj : Fin n → List (Fin n)) :
    n < (encode adj).length := by
  have hl (l : List (Fin n)) : l.length ≤ (l.flatMap fun v =>
      (adj v).length :: (adj v).map (fun u => (u : ℕ))).length := by
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  simpa only [encode, List.length_cons, Nat.lt_succ_iff, List.length_finRange] using hl (List.finRange n)

-- Swap the label at one vertex with a spare independent label.
lemma fiber_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (x : α) (P : β → Prop) (Q : (α → β) → Prop) [DecidablePred P] [DecidablePred Q]
    (hq : ∀ f b, Q (Function.update f x b) ↔ Q f) :
    Fintype.card β * #{f : α → β | P (f x) ∧ Q f} = #{b | P b} * #{f | Q f} := by
  let g := fun z : β × (α → β) => (z.2 x, Function.update z.2 x z.1)
  have hi : Function.Involutive g := by
    intro z
    simp [g]
  let e := hi.toPerm
  have aux : ∀ (U : β → Prop) [DecidablePred U], ∀ (V : (α → β) → Prop) [DecidablePred V],
      #{b | U b} * #{f | V f} = #{z : β × (α → β) | U z.1 ∧ V z.2} := by
    intro U _ V _
    rw [← card_product]
    congr 1
    ext
    simp
  have h := aux (fun _ => True) (fun f => P (f x) ∧ Q f)
  simp only [filter_true, card_univ] at h
  rw [h, aux P Q, card_filter, card_filter]
  refine Fintype.sum_equiv e _ _ ?_
  intro z
  have hz : e z = (z.2 x, Function.update z.2 x z.1) := rfl
  simp only [hz, true_and, hq]

lemma many_miss {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (P : β → Prop) [DecidablePred P] (s : Finset α) (hp : 0 < Fintype.card β)
    (hu : 2 * #s * #{b | P b} ≤ Fintype.card β) (x : α) :
    Fintype.card (α → β) ≤ 2 * #{f : α → β | ∀ y ∈ s, y ≠ x → ¬ P (f y)} := by
  let E := fun y : α => univ.filter fun f : α → β => P (f y)
  let Q := fun f : α → β => ∀ y ∈ s, y ≠ x → ¬ P (f y)
  have hE (y : α) : Fintype.card β * #(E y) = #{b | P b} * Fintype.card (α → β) := by
    simpa [E] using fiber_count y P (fun _ => True) (by simp)
  have sub : (univ.filter fun f => ¬ Q f) ⊆ s.biUnion E := by
    intro f hf
    simp only [mem_filter, Q, not_forall, not_not] at hf
    obtain ⟨y,hy,_,h⟩ := hf.2
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have he := (card_le_card sub).trans card_biUnion_le
  have hsum : Fintype.card β * (2 * #{f | ¬ Q f}) ≤ Fintype.card β * Fintype.card (α → β) := by
    calc
      _ ≤ Fintype.card β * (2 * ∑ y ∈ s, #(E y)) := by gcongr
      _ = 2 * #s * #{b | P b} * Fintype.card (α → β) := by
        rw [mul_left_comm, mul_sum]
        simp only [hE, sum_const, smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  have h1 := Nat.le_of_mul_le_mul_left hsum hp
  have h2 := card_filter_add_card_filter_not (s := univ) Q
  rw [card_univ] at h2
  change Fintype.card (α → β) ≤ 2 * #(univ.filter Q)
  omega

-- At the correct scale each eligible vertex survives with probability p,
-- with 1/4 ≤ p * |s| ≤ 1/2. Condition on a single label and use the
-- union bound on all other vertices. Unique survivors are disjoint events.
lemma isolate_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (P : β → Prop) [DecidablePred P] (s : Finset α) (hp : 0 < Fintype.card β)
    (hu : 2 * #s * #{b | P b} ≤ Fintype.card β)
    (hl : Fintype.card β ≤ 4 * #s * #{b | P b}) :
    Fintype.card (α → β) ≤ 8 * #{f : α → β | ∃! x, x ∈ s ∧ P (f x)} := by
  let A := fun x : α => univ.filter fun f : α → β =>
    P (f x) ∧ ∀ y ∈ s, y ≠ x → ¬ P (f y)
  have bound (x : α) : #{b | P b} * Fintype.card (α → β) ≤ 2 * (Fintype.card β * #(A x)) := by
    have h := fiber_count x P (fun f => ∀ y ∈ s, y ≠ x → ¬ P (f y)) (by
      intro f b
      apply forall_congr'
      intro y
      apply forall_congr'
      intro _
      apply forall_congr'
      intro ne
      rw [Function.update_of_ne ne])
    unfold A
    rw [h, mul_left_comm]
    exact Nat.mul_le_mul_left _ (many_miss P s hp hu x)
  have hd : (↑s : Set α).PairwiseDisjoint A := by
    intro i _ j hj hne
    apply disjoint_left.mpr
    intro f hi hj'
    exact (mem_filter.mp hi).2.2 j hj (Ne.symm hne) (mem_filter.mp hj').2.1
  have hs : s.biUnion A ⊆ (univ.filter fun f : α → β => ∃! x, x ∈ s ∧ P (f x)) := by
    intro f hf
    obtain ⟨x,hx,hfx⟩ := mem_biUnion.mp hf
    have hh := (mem_filter.mp hfx).2
    exact mem_filter.mpr ⟨mem_univ _, x, ⟨hx, hh.1⟩,
      fun y hy => Classical.byContradiction fun ne => hh.2 y hy.1 ne hy.2⟩
  refine le_trans ?_ (Nat.mul_le_mul_left 8 (card_le_card hs))
  rw [card_biUnion hd]
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ ≤ 4 * #s * #{b | P b} * Fintype.card (α → β) := Nat.mul_le_mul_right _ hl
    _ = 4 * ∑ _x ∈ s, #{b | P b} * Fintype.card (α → β) := by
      rw [sum_const, smul_eq_mul]; ring
    _ ≤ 4 * ∑ x ∈ s, 2 * (Fintype.card β * #(A x)) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun x _ => bound x)
    _ = _ := by rw [← mul_sum, ← mul_sum]; ring

-- The probability that all 32 attempts miss is at most (7/8)^32.
lemma repeat32 {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : Fintype.card α ≤ 8 * #{x | P x}) :
    15 * Fintype.card (Fin 32 → α) ≤ 16 * #{r : Fin 32 → α | ∃ i, P (r i)} := by
  let B := {x : α // ¬ P x}
  let S := {r : Fin 32 → α // ¬ ∃ i, P (r i)}
  let e : S ≃ (Fin 32 → B) :=
    { toFun := fun r i => ⟨r.val i, fun hi => r.property ⟨i,hi⟩⟩
      invFun := fun f => ⟨fun i => (f i).val, by rintro ⟨i,hi⟩; exact (f i).property hi⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hb : 8 * Fintype.card B ≤ 7 * Fintype.card α := by
    unfold B
    rw [Fintype.card_subtype_compl, Fintype.card_subtype]
    omega
  have hp := Nat.pow_le_pow_left hb 32
  rw [mul_pow, mul_pow] at hp
  have hm : 16 * Fintype.card S ≤ Fintype.card (Fin 32 → α) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]
    omega
  unfold S at hm
  rw [Fintype.card_subtype_compl, Fintype.card_subtype] at hm
  omega

lemma scale {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    let L := Nat.clog 2 (n+1) + 1
    ∃ j : Fin L,
      Fintype.card (Fin n → Fin (2^L)) ≤
        8 * #{f : Fin n → Fin (2^L) | ∃! x, x ∈ s ∧ (f x).val < 2^j.val} := by
  let L := Nat.clog 2 (n+1) + 1
  let k := Nat.clog 2 #s
  have hk : k ≤ Nat.clog 2 (n+1) := by
    apply Nat.clog_mono_right
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    omega
  let j : Fin L := ⟨Nat.clog 2 (n+1) - k, by unfold L; omega⟩
  have he : 2^L = 2 * 2^k * 2^j.val := by
    rw [← pow_succ', ← pow_add]
    congr 1
    simp only [L, j]
    omega
  have ht : 2^j.val < 2^L := by exact Nat.pow_lt_pow_right (by decide) j.isLt
  have hc : #{v : Fin (2^L) | v.val < 2^j.val} = 2^j.val := by
    let u : Fin (2^L) := ⟨2^j.val, ht⟩
    have hh : (univ.filter fun v : Fin (2^L) => v.val < 2^j.val) = Iio u := by
      ext v
      simp [u, Fin.lt_def]
    rw [hh, Fin.card_Iio]
  have h1 : #s ≤ 2^k := Nat.le_pow_clog (by decide) _
  have h2 : 2^k ≤ 2 * #s := by
    by_cases ha : 1 < #s
    · have ht' : 0 < k := Nat.clog_pos (by decide) ha
      have ha' : 2^k.pred < #s := Nat.pow_pred_clog_lt_self (by decide) ha
      calc
        2^k = 2 * 2^k.pred := by rw [← pow_succ', Nat.add_one, Nat.succ_pred_eq_of_pos ht']
        _ ≤ _ := by omega
    · have : #s = 1 := by have := hs.card_pos; omega
      simp [k, this]
  refine ⟨j, isolate_one (fun v : Fin (2^L) => v.val < 2^j.val) s (by simp) ?_ ?_⟩
  · rw [Fintype.card_fin, hc, he]
    apply Nat.mul_le_mul_right
    omega
  · rw [Fintype.card_fin, hc, he]
    apply Nat.mul_le_mul_right
    omega

lemma isolate_axis {n : ℕ} (P : Fin n → Prop) (h : ∃ x, P x) :
    let L := Nat.clog 2 (n+1)+1
    let R := Fin 32 → Fin n → Fin (2^L)
    let F := fun (r : R) (m : Fin n → Bool) =>
      ∃ (i : Fin 32) (j : Fin L), m = fun b => decide ((r i b).val < 2^j.val)
    15 * Fintype.card R ≤ 16 * #{r : R | ∃ m, F r m ∧ ∃! x, P x ∧ m x = true} := by
  let s := univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨j,hj⟩ := scale s hs
  refine (repeat32 _ hj).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro r hr
  obtain ⟨i, hi⟩ := (mem_filter.mp hr).2
  refine mem_filter.mpr ⟨mem_univ _, _, ⟨i,j,rfl⟩, ?_⟩
  simpa [s] using hi

lemma sections {α β : Type} [Fintype α] [Fintype β]
    (P : α → Prop) (G : α × β → Prop) [DecidablePred P] [DecidablePred G]
    {a b c d : ℕ} (ha : a * Fintype.card α ≤ b * #{x | P x})
    (hb : ∀ x, P x → c * Fintype.card β ≤ d * #{y | G (x,y)}) :
    a*c * Fintype.card (α × β) ≤ b*d * #{z | G z} := by
  have he : #{z | G z} = ∑ x, #{y | G (x,y)} := by
    rw [card_filter, Fintype.sum_prod_type]
    simp only [card_filter]
  rw [Fintype.card_prod, he]
  calc
    _ = (a * Fintype.card α) * (c * Fintype.card β) := by ring
    _ ≤ (b * #{x | P x}) * (c * Fintype.card β) := Nat.mul_le_mul_right _ ha
    _ = b * ∑ x, (if P x then c * Fintype.card β else 0) := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_assoc]
    _ ≤ b * ∑ x, d * #{y | G (x,y)} := by
      refine Nat.mul_le_mul_left _ (sum_le_sum fun x _ => ?_)
      split
      · exact hb x ‹P x›
      · exact Nat.zero_le _
    _ = _ := by rw [← mul_sum, mul_assoc]

-- Three independent projections, with all dyadic scales tested in each.
-- See Abboud, Safier and Wallheimer, ESA 2026, Lemma 10, for the sieving method.
lemma sieve {n : ℕ} (W : Fin n → Fin n → Fin n → Prop) (hw : ∃ a b c, W a b c)
    (A : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → Prop)
    (ha : ∀ i j k, (∃! z : Fin n × Fin n × Fin n,
        W z.1 z.2.1 z.2.2 ∧ i z.1 = true ∧ j z.2.1 = true ∧ k z.2.2 = true) → A i j k) :
    let L := Nat.clog 2 (n+1)+1
    let R := Fin 32 → Fin n → Fin (2^L)
    let F := fun (r : R) (m : Fin n → Bool) =>
      ∃ (i : Fin 32) (j : Fin L), m = fun b => decide ((r i b).val < 2^j.val)
    let G := fun z : R × R × R =>
      ∃ i j k, F z.1 i ∧ F z.2.1 j ∧ F z.2.2 k ∧ A i j k
    3 * Fintype.card (R × R × R) ≤ 4 * #(univ.filter G) := by
  intro L R F G
  suffices h : 15*(15*15) * Fintype.card (R × R × R) ≤ 16*(16*16) * #(univ.filter G) by omega
  refine sections _ G (isolate_axis (fun a => ∃ b c, W a b c) hw) ?_
  rintro r ⟨i,hi,a,⟨hw₁,ia⟩,ua⟩
  refine sections _ (fun y => G (r,y)) (isolate_axis (fun b => ∃ c, W a b c) hw₁) ?_
  rintro s ⟨j,hj,b,⟨hw₂,jb⟩,ub⟩
  refine (isolate_axis (W a b) hw₂).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro t ht
  obtain ⟨k,hk,c,⟨hw₃,kc⟩,uc⟩ := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _, i,j,k,hi,hj,hk, ha i j k ?_⟩
  refine ⟨(a,b,c), ⟨hw₃,ia,jb,kc⟩, ?_⟩
  rintro ⟨x,y,z⟩ ⟨hxyz,hx,hy,hz⟩
  change W x y z at hxyz
  have ex := ua x ⟨⟨y,z,hxyz⟩,hx⟩
  subst x
  have ey := ub y ⟨⟨z,hxyz⟩,hy⟩
  subst y
  have ez := uc z ⟨hxyz,hz⟩
  subst z
  rfl

-- Padding a run changes neither its verdict nor the coins already read.
lemma run_succ {p : Program} {w : ℕ} {x : List ℕ} {c d : ℕ → Bool}
    (t : ℕ) (s : State) (b : Bool)
    (hc : ∀ i, i < s.time + t → c i = d i)
    (hr : run p w x c t s = some b) : run p w x d (t+1) s = some b := by
  induction t generalizing s with
  | zero => simp [run] at hr
  | succ t ih =>
    have he : step p w x d s = step p w x c s := by
      unfold step
      rw [hc s.time (by omega)]
    rw [run, he]
    rw [run] at hr
    cases h : step p w x c s with
    | inl v => rw [h] at hr; exact hr
    | inr s' =>
      rw [h] at hr
      have ht : s'.time = s.time + 1 := by
        unfold step at h
        split at h <;> cases h <;> rfl
      exact ih s' (fun i hi => hc i (by omega)) hr

lemma pad {p : Program} {w : ℕ} {x : List ℕ} {b : Bool} {t u : ℕ}
    (hd : DecidesWithin p w x t b) (h : t ≤ u) : DecidesWithin p w x u b := by
  induction u, h using Nat.le_induction with
  | base => exact hd
  | succ u _ ih =>
    let e : Bool × (Fin u → Bool) ≃ (Fin (u+1) → Bool) := Fin.snocEquiv (fun _ => Bool)
    have extn (r : Bool × (Fin u → Bool)) (v : Bool)
        (h : run p w x (coinsOf r.2) u (init x.length) = some v) :
        run p w x (coinsOf (e r)) (u+1) (init x.length) = some v := by
      refine run_succ u _ _ ?_ h
      intro i hi
      have h0 : i < u := by simpa [init] using hi
      have h1 : i < u+1 := by omega
      rw [coinsOf, coinsOf, dif_pos h0, dif_pos h1]
      exact (Fin.snoc_castSucc (α := fun _ => Bool) r.1 r.2 ⟨i,h0⟩).symm
    constructor
    · intro r
      obtain ⟨r,rfl⟩ := e.surjective r
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (ih.1 r.2)
      exact Option.isSome_iff_exists.mpr ⟨v,extn r _ hv⟩
    · let U := univ.filter fun r : Fin u → Bool =>
        run p w x (coinsOf r) u (init x.length) = some b
      let V := univ.filter fun r : Fin (u+1) → Bool =>
        run p w x (coinsOf r) (u+1) (init x.length) = some b
      have hv : #((univ : Finset Bool) ×ˢ U) ≤ #V := by
        apply card_le_card_of_injOn e _ e.injective.injOn
        intro r hr
        exact mem_filter.mpr ⟨mem_univ _,extn r _ (mem_filter.mp (mem_product.mp hr).2).2⟩
      rw [card_product, card_univ, Fintype.card_bool] at hv
      have ha : 2 * 2^u ≤ 3 * #U := ih.2
      change 2 * 2^(u+1) ≤ 3 * #V
      rw [pow_succ]
      omega

lemma log_slack (d : ℝ) (hd : 0 < d) (l : ℕ) :
    (Nat.clog 2 (l+2) : ℝ) + 4 ≤ (5 + 1/(Real.log 2 * d)) * ((l : ℝ)+2)^d := by
  let x : ℝ := (l : ℝ) + 2
  have hx : 1 ≤ x := by unfold x; linarith [(Nat.cast_nonneg (α := ℝ) l)]
  have hx' : 0 < x := by linarith
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : (2:ℝ)^((Nat.clog 2 (l+2)).pred) ≤ x := by
    unfold x
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < l+2 by omega)).le
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at he
  have hn : (Nat.clog 2 (l+2) : ℝ) ≤ ((Nat.clog 2 (l+2)).pred : ℝ) + 1 := by
    exact_mod_cast (show Nat.clog 2 (l+2) ≤ (Nat.clog 2 (l+2)).pred + 1 by
      exact (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) (by omega))).symm.le)
  have he' := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx' d)
  rw [Real.log_rpow hx'] at he'
  have hl : ((Nat.clog 2 (l+2)).pred : ℝ) ≤ 1/(Real.log 2*d) * x^d := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right he hd.le).trans (by linarith)
  have hm := Real.one_le_rpow hx hd.le
  change _ ≤ (5 + 1/(Real.log 2*d)) * x^d
  rw [add_mul]
  linarith

-- Spend half the exponent slack on the ten powers of the logarithm.
lemma clock_bound (T : ℕ → ℕ)
    (ht : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ l : ℕ, (T l : ℝ) ≤ C * ((l:ℝ)+2)^(1+e))
    (K : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, ∀ l : ℕ, K*(T (3*l)+l+2)*(Nat.clog 2 (l+2)+4)^10 ≤
      ⌊C * ((l:ℝ)+2)^(1+e)⌋₊ := by
  obtain ⟨A,ha⟩ := ht (e/2) (by linarith)
  let c := |A| * (3:ℝ)^(1+e/2)+1
  let d := 5 + 1/(Real.log 2*(e/20))
  refine ⟨K * c * d^10, fun l => Nat.le_floor ?_⟩
  let x := (l:ℝ)+2
  have hx : 1 ≤ x := by unfold x; linarith [(Nat.cast_nonneg (α := ℝ) l)]
  have hx' : 0 < x := by linarith
  have hu : (T (3*l) : ℝ) + l + 2 ≤ c * x^(1+e/2) := by
    have h1 : (T (3*l) : ℝ) ≤ |A| * (3*x)^(1+e/2) := by
      refine (ha _).trans (mul_le_mul (le_abs_self A) ?_ (by positivity) (abs_nonneg _))
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      push_cast
      unfold x
      linarith
    rw [Real.mul_rpow (by norm_num) hx'.le] at h1
    have h2 : x ≤ x^(1+e/2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx (show (1:ℝ) ≤ 1+e/2 by linarith)
    unfold c
    rw [add_mul, one_mul, mul_assoc]
    change _ + (l:ℝ) + 2 ≤ _
    linarith [show x = (l:ℝ)+2 from rfl]
  have hv : (Nat.clog 2 (l+2) : ℝ)+4 ≤ d*x^(e/20) := log_slack _ (by linarith) l
  push_cast
  calc
    _ ≤ (K:ℝ) * (c * x^(1+e/2)) * (d*x^(e/20))^10 := by gcongr
    _ = K * c * d^10 * x^(1+e) := by
      have hp : (x^(e/20))^(10:ℕ) = x^(e/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le]
        norm_num
        ring_nf
      rw [mul_pow, hp, show 1+e = 1+e/2 + e/2 by ring, Real.rpow_add hx' (1+e/2) (e/2)]
      ring

lemma joined {n : ℕ} (a : Fin n → List (Fin n)) (i j k : Fin n → Bool)
    (z : Fin n × Fin n × Fin n) :
    (z.2.1 ∈ (a z.1).filter (fun v => i z.1 && j v && decide (z.1 < v)) ∧
      z.2.2 ∈ (a z.2.1).filter (fun v => j z.2.1 && k v && decide (z.2.1 < v)) ∧
      z.1 ∈ (a z.2.2).filter (fun v => k z.2.2 && i v && decide (v < z.2.2))) ↔
    (z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.1 ∈ a z.1 ∧ z.2.2 ∈ a z.2.1 ∧ z.1 ∈ a z.2.2) ∧
      i z.1 = true ∧ j z.2.1 = true ∧ k z.2.2 = true := by
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h₁,⟨hi,hj⟩,hlt⟩,⟨h₂,⟨_,hk⟩,hlt'⟩,h₃,_⟩
    exact ⟨⟨hlt,hlt',h₁,h₂,h₃⟩,hi,hj,hk⟩
  · rintro ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hi,hj,hk⟩
    exact ⟨⟨h₃,⟨hi,hj⟩,h₁⟩,⟨h₄,⟨hj,hk⟩,h₂⟩,h₅,⟨hk,hi⟩,h₁.trans h₂⟩

lemma combine_rates (r g t h : ℕ) (hr : 0 < r)
    (h₁ : 3*r ≤ 4*g) (h₂ : 15*g*2^t ≤ 16*r*h) :
    2*2^t ≤ 3*h := by
  have h₃ := Nat.mul_le_mul_right (2^t) h₁
  apply Nat.le_of_mul_le_mul_left _ hr
  nlinarith only [h₂,h₃,Nat.zero_le (r*h)]

lemma filtered_length {n : ℕ} (a : Fin n → List (Fin n)) (f : Fin n → Fin n → Bool) :
    (encode (fun u => (a u).filter (f u))).length ≤ (encode a).length := by
  simp only [encode, List.length_cons, Nat.add_le_add_iff_right]
  induction (List.finRange n) with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map]
    have len (l : List (Fin n)) : ((do
        let v ← l
        pure (v : ℕ)) : List ℕ).length = l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg Nat.succ ih
    rw [len, len]
    exact Nat.add_le_add (Nat.add_le_add_right (List.length_filter_le _ _) _) ih

-- A unique surviving triple gives a positive bias. If the original
-- graph is triangle-free, every possible masked query has a negative bias.
lemma coverage {n : ℕ} (a : Fin n → List (Fin n)) (h : ValidAdj a)
    (A : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → Bool → Prop) :
    let M := Fin n → Bool
    let U := fun (i j : M) (x : Fin n) => (a x).filter fun y => i x && j y && decide (x < y)
    let V := fun (k i : M) (x : Fin n) => (a x).filter fun y => k x && i y && decide (y < x)
    let J := fun (i j k : M) => univ.filter fun z : Fin n × Fin n × Fin n =>
      z.2.1 ∈ U i j z.1 ∧ z.2.2 ∈ U j k z.2.1 ∧ z.1 ∈ V k i z.2.2
    (∀ i j k, #(J i j k) ≤ 1 → A i j k (decide (#(J i j k) = 1))) →
    let L := Nat.clog 2 (n+1)+1
    let R := Fin 32 → Fin n → Fin (2^L)
    let F := fun (r : R) (m : M) =>
      ∃ (i : Fin 32) (j : Fin L), m = fun b => decide ((r i b).val < 2^j.val)
    let G := fun z : R × R × R =>
      if decide (HasTriangle a) then ∃ i j k, F z.1 i ∧ F z.2.1 j ∧ F z.2.2 k ∧ A i j k true
      else ∀ i j k, A i j k false
    3 * Fintype.card (R × R × R) ≤ 4 * (@Finset.filter _ G (Classical.decPred _) univ).card := by
  intro M U V J sub L R F
  dsimp only
  let W := fun (x y z : Fin n) => x < y ∧ y < z ∧ y ∈ a x ∧ z ∈ a y ∧ x ∈ a z
  by_cases hw : HasTriangle a
  · rw [decide_eq_true hw]
    refine le_trans (sieve W ((ordered_iff a h).mp hw) (fun i j k => A i j k true) ?_)
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    swap
    · intro z hz
      have tr (P : R × R × R → Prop) (hp : P z) :
          z ∈ @Finset.filter _ P (Classical.decPred P) univ := by
        exact mem_filter.mpr ⟨mem_univ _, hp⟩
      apply tr
      exact (mem_filter.mp hz).2
    intro i j k hu
    have he : #(J i j k) = 1 := by
      obtain ⟨z,hz,huniq⟩ := hu
      refine card_eq_one.mpr ⟨z, ?_⟩
      ext y
      rw [mem_singleton]
      constructor
      · intro hy
        exact huniq y ((joined a i j k y).mp (mem_filter.mp hy).2)
      · rintro rfl
        exact mem_filter.mpr ⟨mem_univ _, (joined a i j k _).mpr hz⟩
    have hh := sub i j k he.le
    rw [decide_eq_true he] at hh
    exact hh
  · have hno (i j k : M) : A i j k false := by
      have he : #(J i j k) = 0 := by
        apply card_eq_zero.mpr
        refine filter_eq_empty_iff.mpr ?_
        intro z _ hz
        exact hw ((ordered_iff a h).mpr ⟨z.1,z.2.1,z.2.2, ((joined a i j k z).mp hz).1⟩)
      have hh := sub i j k (he.le.trans (by decide))
      rw [decide_eq_false (by rw [he]; decide)] at hh
      exact hh
    rw [decide_eq_false hw]
    have aux : (fun _z : R × R × R => ∀ i j k, A i j k false) = fun _ => True := by
      funext z
      exact propext ⟨fun _ => trivial,fun _ => hno⟩
    simp only [Bool.false_eq_true, if_false, aux, filter_true, card_univ]
    omega

set_option maxHeartbeats 300000 in
theorem main : H1 → H2 → type_of% @OMA.S_e_triangle_almost_linear.main := by
  rintro ⟨p,B,T,hB,hm,ht,hp⟩ hcomp
  obtain ⟨q,D,K,hD,hq⟩ := hcomp p B T hB hm
  refine ⟨q,D,hD,fun e he => ?_⟩
  obtain ⟨C,hC⟩ := clock_bound T ht K e he
  refine ⟨C,fun n a h => ?_⟩
  let M := Fin n → Bool
  let U := fun (i j : M) (x : Fin n) => (a x).filter fun y => i x && j y && decide (x < y)
  let V := fun (k i : M) (x : Fin n) => (a x).filter fun y => k x && i y && decide (y < x)
  let g := fun (i j k : M) => encode (U i j) ++ encode (U j k) ++ encode (V k i)
  let H := fun (y : List ℕ) (r : Fin (T y.length) → Bool) =>
    run p (B * Nat.clog 2 (y.length+2)) y (coinsOf r) (T y.length) (init y.length)
  let A := fun (y : List ℕ) (b : Bool) =>
    let l := Nat.clog 2 (y.length+2)+4
    (l+1)*2^(T y.length) ≤ 2*l*(univ.filter fun r => H y r = some b).card
  let J := fun (i j k : M) => univ.filter fun z : Fin n × Fin n × Fin n =>
    z.2.1 ∈ U i j z.1 ∧ z.2.2 ∈ U j k z.2.1 ∧ z.1 ∈ V k i z.2.2
  have sub (i j k : M) : (∀ r, (H (g i j k) r).isSome) ∧
      (#(J i j k) ≤ 1 → A (g i j k) (decide (#(J i j k) = 1))) := by
    refine hp n (U i j) (U j k) (V k i) ?_ ?_ ?_
    · intro x
      exact ⟨(h.2.1 x).filter _, (h.2.1 x).filter _, (h.2.1 x).filter _⟩
    · simp only [U, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      rintro x y (hxy|hxy) <;> exact hxy.2.2
    · simp only [V, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact fun x y hxy => hxy.2.2
  have size (i j k : M) : (g i j k).length ≤ 3*(encode a).length := by
    have hu (s t : M) : (encode (U s t)).length ≤ (encode a).length :=
      filtered_length a (fun x y => s x && t y && decide (x < y))
    have hv : (encode (V k i)).length ≤ (encode a).length :=
      filtered_length a (fun x y => k x && i y && decide (y < x))
    simp only [g, List.length_append]
    have ha := hu i j
    have hb := hu j k
    clear * - ha hb hv
    omega
  have hc := hq n a h (vertices_lt_words a) size (fun i j k => (sub i j k).1)
  refine pad ⟨hc.1, ?_⟩ (hC (encode a).length)
  let L := Nat.clog 2 (n+1)+1
  let R := Fin 32 → Fin n → Fin (2^L)
  have hr : 0 < Fintype.card (R × R × R) := by
    unfold R
    exact Fintype.card_pos
  refine combine_rates _ _ _ _ hr ?_ (hc.2 (decide (HasTriangle a)))
  exact coverage a h (fun i j k => A (g i j k)) (fun i j k => (sub i j k).2)

end OMA.R_e_triangle_almost_linear_R1
