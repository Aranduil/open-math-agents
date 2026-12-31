import OMAReductions.R_arxiv_2604_28116_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://arxiv.org/abs/2604.28116 (parent conjecture of Green and Sawhney)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292504 (target)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0785381541b493e8095e480b4b2e779a64c4c222/reductions/arxiv-2604.28116.R1.lean (orbit splitting and normalized partial sums by @Corcholog)

/-!
# Uniform bounds for permutations fixing a set

Write p(i) for the probability of fixing some k-set and S(n) for the sum
of p(i) over i < n. Mark an arbitrary point of a permutation of n letters.
Remove its cycle, remembering the ordered list starting at the mark.
The number of pairs admitting an invariant k-set *avoiding* the mark is
n! S(n). Each successful permutation allows at least n-k such marks.

Thus S(n) ≤ n p(n) ≤ S(n) + k. So the average A(n) = S(n)/n increases,
A(n) + k/n decreases, both tend to the limit, and both p(n) and the limit
lie between them.
-/

namespace Marked281
open Equiv Finset OMA.S_arxiv_2604_28116
open scoped Classical

noncomputable section

variable {n : ℕ} {m : Fin n}

abbrev Blocks (m : Fin n) :=
  ↥((univ : Finset (Fin n)).powersetCard m.val)

abbrev Outside (s : Blocks m) :=
  {x : Fin n // x ∉ s.val}

abbrev Layout (s : Blocks m) :=
  Fin (n - m.val) ≃ Outside s

abbrev DataAt (n : ℕ) :=
  Σ m : Fin n, Σ s : Blocks m, Layout s × Perm (Fin m.val)

variable {s : Blocks m}

def names (s : Blocks m) : Fin m.val ≃ ↥s.val :=
  (s.val.equivFinOfCardEq (mem_powersetCard.mp s.property).2).symm

def pt (s : Blocks m) (i : Fin m.val) : Fin n :=
  names s i

theorem pt_inj (s : Blocks m) : Function.Injective (pt s) :=
  Subtype.val_injective.comp (names s).injective

def join (s : Blocks m) (e : Layout s) (p : Perm (Fin m.val)) : Perm (Fin n) :=
  Perm.subtypeCongr ((names s).permCongr p) (e.permCongr (finRotate _))

def origin (m : Fin n) : Fin (n - m.val) := ⟨0, Nat.sub_pos_of_lt m.isLt⟩

def pack (w : DataAt n) : Perm (Fin n) × Fin n :=
  ⟨join w.2.1 w.2.2.1 w.2.2.2, w.2.2.1 (origin w.1)⟩

theorem join_pt (e : Layout s) (p : Perm (Fin m.val)) (i : Fin m.val) :
    join s e p (pt s i) = pt s (p i) := by
  simp [join, pt]

theorem walk (e : Layout s) (p : Perm (Fin m.val)) (j : ℕ) :
    (join s e p)^[j] (e (origin m)) = e ((finRotate _)^[j] (origin m)) :=
  ((Function.Semiconj.iterate_right (f := fun i => (e i).val)
    (fun i => show _ = join s e p (e i) by simp [join, Perm.subtypeCongr.right_apply_subtype]) j).eq _).symm

theorem read_order (e : Layout s) (p : Perm (Fin m.val)) (i : Fin (n - m.val)) :
    (join s e p)^[i.val] (e (origin m)) = (e i).val := by
  have := i.neZero
  rw [walk, ← finCycle_eq_finRotate_iterate, finCycle_apply, show origin m = 0 from rfl, zero_add]

theorem recover_block (e : Layout s) (p : Perm (Fin m.val)) (x : Fin n) :
    x ∉ s.val ↔ ∃ j : ℕ, (join s e p)^[j] (e (origin m)) = x := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i.val,(read_order e p i).trans (congrArg Subtype.val hi)⟩
  · rintro ⟨j,rfl⟩
    rw [walk]
    exact (e _).property

theorem pack_inj (n : ℕ) : Function.Injective (pack (n := n)) := by
  rintro ⟨m,s,e,p⟩ ⟨r,t,d,q⟩ h
  obtain ⟨eq, ini⟩ : join s e p = join t d q ∧ (e (origin m)).val = (d (origin r)).val :=
    Prod.mk.inj h
  have st : s.val = t.val := by
    ext x
    rw [← not_iff_not,recover_block e p,recover_block d q,eq,ini]
  obtain rfl : m = r := Fin.ext <| by
    rw [← (mem_powersetCard.mp s.property).2,← (mem_powersetCard.mp t.property).2, st]
  obtain rfl : s = t := Subtype.ext st
  have ed : e = d := by
    ext i
    rw [← read_order e p i,← read_order d q i,eq,ini]
  have pq : p = q := Equiv.ext fun i => pt_inj s <| by
    rw [← join_pt e p,← join_pt d q,eq]
  rw [ed,pq]

theorem sum_data (n : ℕ) (g : ∀ i : ℕ, Perm (Fin i) → ℝ) :
    (∑ w : DataAt n, g w.1 w.2.2.2) =
      (n.factorial : ℝ) * ∑ i ∈ range n, (∑ p : Perm (Fin i), g i p) / (i.factorial : ℝ) := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range
    (fun i => (∑ p : Perm (Fin i), g i p) / (i.factorial : ℝ)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have layout_count (s : Blocks i) : Fintype.card (Layout s) = (n - i.val).factorial := by
    have hc : Fintype.card (Outside s) = n - i.val := by
      rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp s.property).2]
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hc).symm,Fintype.card_fin]
  rw [Fintype.sum_sigma, ← Nat.choose_mul_factorial_mul_factorial i.isLt.le]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,layout_count,Fintype.card_coe,
    card_powersetCard,Fintype.card_fin]
  push_cast
  field_simp

theorem pack_bij (n : ℕ) : Function.Bijective (pack (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨pack_inj n,?_⟩
  have t := sum_data n fun _ _ => 1
  simp [Fintype.card_perm, Nat.factorial_ne_zero, -Fintype.card_sigma] at t ⊢
  exact_mod_cast t

def Good (k : ℕ) (p : Perm (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), A.card = k ∧ A.image p = A

def Avoid (k : ℕ) (w : Perm (Fin n) × Fin n) : Prop :=
  ∃ A : Finset (Fin n), A.card = k ∧ A.image w.1 = A ∧ w.2 ∉ A

theorem all_out (e : Layout s) (p : Perm (Fin m.val)) (A : Finset (Fin n))
    (h : A.image (join s e p) = A) (ha : (e (origin m)).val ∉ A) : A ⊆ s.val := by
  intro x hx
  by_contra ht
  obtain ⟨i,rfl⟩ := (recover_block e p x).mp ht
  apply ha
  clear ht
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← h] at hx
    exact ih ((join s e p).injective.mem_finset_image.mp hx)

theorem avoid_iff (k : ℕ) (w : DataAt n) :
    Avoid k (pack w) ↔ Good k w.2.2.2 := by
  rcases w with ⟨m,s,e,p⟩
  have key (B : Finset (Fin m.val)) :
      (B.image (pt s)).image (join s e p) = B.image (pt s) ↔ B.image p = B := by
    rw [image_image, show join s e p ∘ pt s = pt s ∘ p from funext (join_pt e p), ← image_image]
    exact (image_injective (pt_inj s)).eq_iff
  constructor
  · rintro ⟨A,hc,h,ha⟩
    obtain ⟨B,-,rfl⟩ := subset_image_iff.mp (show A ⊆ univ.image (pt s) from fun x hx => by
      obtain ⟨i,hi⟩ := (names s).surjective ⟨x, all_out e p A h ha hx⟩
      exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩)
    exact ⟨B, (card_image_of_injective _ (pt_inj s)).symm.trans hc, (key B).mp h⟩
  · rintro ⟨B,hc,h⟩
    refine ⟨B.image (pt s), (card_image_of_injective _ (pt_inj s)).trans hc, (key B).mpr h,
      fun hx => ?_⟩
    obtain ⟨i,-,he⟩ := mem_image.mp (show (e (origin m)).val ∈ B.image (pt s) from hx)
    exact (e (origin m)).property (he ▸ (names s i).property)

def win (k : ℕ) (p : Perm (Fin n)) : ℝ := if Good k p then 1 else 0

theorem pi_eq (n k : ℕ) :
    fixedSetProbability n k = (∑ p : Perm (Fin n), win k p) / (n.factorial : ℝ) := by
  unfold win
  rw [sum_boole]
  simp [fixedSetProbability, Good, Bind.bind, Pure.pure, filter_image]
  congr 2
  convert card_image_of_injective _ (show Function.Injective (fun p : Perm (Fin n) => ⇑p) from
    DFunLike.coe_injective)
  congr

theorem recurrence (n k : ℕ) :
    (n:ℝ)*fixedSetProbability n k ≤ (∑ i ∈ range n, fixedSetProbability i k) + k ∧
    (∑ i ∈ range n, fixedSetProbability i k) ≤ n*fixedSetProbability n k := by
  have mark_sum : (∑ p : Perm (Fin n), ∑ x : Fin n, if Avoid k (p,x) then (1:ℝ) else 0) =
      (n.factorial : ℝ) * ∑ i ∈ range n, fixedSetProbability i k := by
    simp_rw [pi_eq]
    rw [← sum_data n fun i p => win k p, ← Fintype.sum_prod_type',
      ← (Equiv.ofBijective _ (pack_bij n)).sum_comp]
    exact sum_congr rfl fun w _ => if_congr (avoid_iff k w) rfl rfl
  have mark_bounds (p : Perm (Fin n)) :
      n*win k p ≤ (∑ x : Fin n, if Avoid k (p,x) then (1:ℝ) else 0) + k ∧
      (∑ x : Fin n, if Avoid k (p,x) then (1:ℝ) else 0) ≤ n*win k p := by
    rw [sum_boole]
    by_cases ok : Good k p
    · rw [win, if_pos ok, mul_one]
      obtain ⟨S,hs,h⟩ := ok
      have := card_le_card (show Sᶜ ⊆ univ.filter (fun x => Avoid k (p,x)) from
        fun x hx => mem_filter.mpr ⟨mem_univ _, S, hs, h, mem_compl.mp hx⟩)
      rw [card_compl, Fintype.card_fin, hs] at this
      exact ⟨mod_cast (by omega : n ≤ _ + k),
        mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)⟩
    · rw [filter_false_of_mem fun x _ ⟨S,hs,h,_⟩ => ok ⟨S,hs,h⟩, win, if_neg ok]
      simp
  have h := sum_le_sum (s := univ) fun p _ => (mark_bounds p).1
  have j := sum_le_sum (s := univ) fun p _ => (mark_bounds p).2
  simp only [sum_add_distrib, ← mul_sum, mark_sum, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul] at h j
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [pi_eq, mul_div_assoc', div_le_iff₀ hp, le_div_iff₀ hp]
  constructor <;> linarith

end
end Marked281

open Finset Filter OMA.S_arxiv_2604_28116 in
open scoped Topology in
theorem OMA.solution : OMA.R_arxiv_2604_28116_R1_H2_R1.H1 := by
  intro k n a _ _ ha
  let A := fun i : ℕ => (∑ j ∈ range (i+1), fixedSetProbability j k) / (i+1)
  have hA (i : ℕ) : A i ≤ fixedSetProbability (i+1) k ∧
      fixedSetProbability (i+1) k ≤ A i + k/(i+1) := by
    have h := Marked281.recurrence (i+1) k
    have hi : (0:ℝ) < i+1 := by positivity
    push_cast at h
    simp only [A, ← add_div, div_le_iff₀ hi, le_div_iff₀ hi]
    constructor <;> linarith
  have step (i : ℕ) : A (i+1) - A i = (fixedSetProbability (i+1) k - A i)/(i+1+1) := by
    simp only [A, sum_range_succ _ (i+1), Nat.cast_succ]
    field_simp
    ring
  have mono : Monotone A := monotone_nat_of_le_succ fun i => by
    rw [← sub_nonneg, step]
    exact div_nonneg (sub_nonneg.mpr (hA i).1) (by positivity)
  have anti : Antitone (fun i : ℕ => A i + k/(i+1)) := antitone_nat_of_succ_le fun i => by
    have : (fixedSetProbability (i+1) k - A i)/(i+1+1) ≤ k/(i+1) - k/(i+1+1) := by
      rw [show (k:ℝ)/(i+1) - k/(i+1+1) = k/(i+1)/(i+1+1) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [(hA i).2]) (by positivity)
    push_cast
    linarith [step i]
  have lim : Tendsto A atTop (𝓝 a) :=
    (ha.cesaro.comp (tendsto_add_atTop_nat 1)).congr fun i => by simp [A, div_eq_inv_mul]
  have lim' : Tendsto (fun i : ℕ => A i + k/(i+1)) atTop (𝓝 a) := by
    simpa [div_eq_mul_inv] using lim.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (k:ℝ))
  obtain _|i := n
  · omega
  have := mono.ge_of_tendsto lim i
  have := anti.le_of_tendsto lim' i
  obtain ⟨_,_⟩ := hA i
  rw [abs_le]
  push_cast
  constructor <;> linarith
