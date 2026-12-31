import OMAReductions.R_arxiv_2604_28116_R1_H2_R1

-- Credit: @Aranduil
-- Source: https://arxiv.org/abs/2604.28116 (parent conjecture of Green and Sawhney)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292504 (target)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0785381541b493e8095e480b4b2e779a64c4c222/reductions/arxiv-2604.28116.R1.lean (orbit splitting and normalized partial sums by @Corcholog)

/-!
# Relative bounds for permutations fixing a set

Write p(i) for the probability of fixing some k-set and S(n) for the sum
of p(i) over i < n. Mark an arbitrary point of a permutation of n letters.
Remove its cycle, remembering the ordered list starting at the mark.
The number of pairs admitting an invariant k-set *avoiding* the mark is
n! S(n). Each successful permutation allows at least n-k such marks.

Thus (n-k) p(n) ≤ S(n) ≤ n p(n). Induction gives
(n-k) p(n) ≤ n p(m) and (n-k) p(m) ≤ n p(n) for all m ≥ n ≥ k ≥ 1.
Both relative inequalities persist in the limit. Taking p(n) and the
limit to be at most one gives the requested additive bound.
-/
open Equiv Finset Filter
open scoped Classical Topology

namespace Marked281

noncomputable section

variable {n : ℕ}

abbrev Blocks (m : Fin n) :=
  ↥((univ : Finset (Fin n)).powersetCard m.val)

abbrev Outside {m : Fin n} (s : Blocks m) :=
  {x : Fin n // x ∉ s.val}

abbrev Layout {m : Fin n} (s : Blocks m) :=
  Fin (n - m.val) ≃ Outside s

abbrev DataAt (n : ℕ) :=
  Σ m : Fin n, Σ s : Blocks m, Layout s × Perm (Fin m.val)

variable {m : Fin n} {s : Blocks m}

def names (s : Blocks m) : Fin m.val ≃ ↥s.val :=
  (Fintype.equivFinOfCardEq
    ((Fintype.card_coe _).trans (mem_powersetCard.mp s.property).2)).symm

def pt (s : Blocks m) (i : Fin m.val) : Fin n :=
  names s i

theorem pt_inj (s : Blocks m) : Function.Injective (pt s) :=
  Subtype.val_injective.comp (names s).injective

def join (s : Blocks m) (e : Layout s) (p : Perm (Fin m.val)) : Perm (Fin n) :=
  Perm.subtypeCongr (names s |>.permCongr p) (e.permCongr (finRotate _))

def origin (m : Fin n) : Fin (n - m.val) := ⟨0, Nat.sub_pos_of_lt m.isLt⟩

def pack (w : DataAt n) : Perm (Fin n) × Fin n :=
  ⟨join w.2.1 w.2.2.1 w.2.2.2, w.2.2.1 (origin w.1)⟩

theorem join_pt (e : Layout s) (p : Perm (Fin m.val)) (i : Fin m.val) :
    join s e p (pt s i) = pt s (p i) := by
  unfold join pt
  rw [Perm.subtypeCongr.left_apply_subtype,permCongr_apply,Equiv.symm_apply_apply]

theorem join_out (e : Layout s) (p : Perm (Fin m.val)) (i : Fin (n - m.val)) :
    join s e p (e i) = e (finRotate _ i) := by
  unfold join
  rw [Perm.subtypeCongr.right_apply_subtype,permCongr_apply,Equiv.symm_apply_apply]

theorem rotate_inc {r i : ℕ} (h : i+1 < r) :
    finRotate r ⟨i, by omega⟩ = ⟨i+1, h⟩ := by
  cases r with
  | zero => omega
  | succ r => exact finRotate_of_lt (by omega)

theorem read_order (e : Layout s) (p : Perm (Fin m.val)) (i : Fin (n - m.val)) :
    (join s e p)^[i.val] (e (origin m)) = (e i).val := by
  obtain ⟨i,h⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    change (join s e p)^[i+1] (e (origin m)) = _
    rw [Function.iterate_succ_apply', ih (by omega),join_out,rotate_inc h]

theorem recover_block (e : Layout s) (p : Perm (Fin m.val)) (x : Fin n) :
    x ∉ s.val ↔ ∃ j : ℕ, (join s e p)^[j] (e (origin m)) = x := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i.val,(read_order e p i).trans (congrArg Subtype.val hi)⟩
  · rintro ⟨j,rfl⟩
    induction j with
    | zero => exact (e (origin m)).property
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hb (x : Fin n) (hx : x ∉ s.val) : join s e p x ∉ s.val := by
        unfold join
        rw [Perm.subtypeCongr.right_apply _ _ hx]
        exact (e.permCongr (finRotate _) ⟨_,hx⟩).property
      exact hb _ ih

theorem pack_inj (n : ℕ) : Function.Injective (pack (n := n)) := by
  rintro ⟨m,s,e,p⟩ ⟨r,t,d,q⟩ h
  have eq : join s e p = join t d q := congrArg Prod.fst h
  have ini : (e (origin m)).val = (d (origin r)).val := congrArg Prod.snd h
  have st : s.val = t.val := by
    ext x
    rw [← not_iff_not,recover_block e p,recover_block d q,eq,ini]
  have mr : m = r := Fin.ext <| by
    rw [← (mem_powersetCard.mp s.property).2,← (mem_powersetCard.mp t.property).2, st]
  subst r
  have bst : s = t := Subtype.ext st
  subst t
  have ed : e = d := by
    ext i
    rw [← read_order e p i,← read_order d q i,eq,ini]
  have pq : p = q := by
    apply Equiv.ext
    intro i
    apply pt_inj s
    rw [← join_pt e p,← join_pt d q,eq]
  rw [ed,pq]

end
end Marked281



open Equiv Finset Filter
open scoped Classical Topology

namespace Marked281

noncomputable section

variable {n : ℕ} {m : Fin n} {s : Blocks m}

theorem layout_count (s : Blocks m) :
    Fintype.card (Layout s) = (n - m.val).factorial := by
  have hc : Fintype.card (Outside s) = n - m.val := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
    rw [(mem_powersetCard.mp s.property).2]
  let e : Layout s := (Fintype.equivFinOfCardEq hc).symm
  rw [Fintype.card_equiv e,Fintype.card_fin]

theorem blocks_count (m : Fin n) : Fintype.card (Blocks m) = n.choose m.val := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem sum_data (n : ℕ) (g : ∀ i : ℕ, Perm (Fin i) → ℝ) :
    (∑ w : DataAt n, g w.1 w.2.2.2) =
      (n.factorial : ℝ) * ∑ i ∈ range n, (∑ p : Perm (Fin i), g i p) / (i.factorial : ℝ) := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range
    (fun i => (∑ p : Perm (Fin i), g i p) / (i.factorial : ℝ)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,layout_count,blocks_count]
  have h : (n.choose i.val : ℝ) * i.val.factorial * (n - i.val).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial i.isLt.le
  rw [← h]
  have hp := Nat.factorial_pos i.val
  field_simp

theorem pack_bij (n : ℕ) : Function.Bijective (pack (n := n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨pack_inj n,?_⟩
  have hc (i : ℕ) : (∑ _p : Perm (Fin i), (1 : ℝ)) / i.factorial = 1 := by
    simp [Fintype.card_perm,(Nat.factorial_pos i).ne']
  have t := sum_data n (fun _ _ => 1)
  rw [sum_congr (s₁ := range n) rfl (fun i _ => hc i)] at t
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,card_range] at t
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
  exact_mod_cast t

def Good (k : ℕ) (p : Perm (Fin n)) : Prop :=
  ∃ A : Finset (Fin n), A.card = k ∧ A.image p = A

def Avoid (k : ℕ) (w : Perm (Fin n) × Fin n) : Prop :=
  ∃ A : Finset (Fin n), A.card = k ∧ A.image w.1 = A ∧ w.2 ∉ A

theorem stable_iff (A : Finset (Fin n)) (p : Perm (Fin n)) :
    A.image p = A ↔ ∀ x ∈ A, p x ∈ A := by
  constructor
  · intro h x hx
    exact h ▸ mem_image_of_mem p hx
  · intro h
    apply eq_of_subset_of_card_le _ (card_image_of_injective A p.injective).ge
    exact image_subset_iff.mpr h

theorem all_out (e : Layout s) (p : Perm (Fin m.val)) (A : Finset (Fin n))
    (h : A.image (join s e p) = A) (ha : (e (origin m)).val ∉ A) : A ⊆ s.val := by
  have back (x : Fin n) (hx : join s e p x ∈ A) : x ∈ A := by
    obtain ⟨y,hy,he⟩ := mem_image.mp (show join s e p x ∈ A.image (join s e p) by rwa [h])
    exact (join s e p).injective he ▸ hy
  intro x hx
  by_contra ht
  obtain ⟨i,rfl⟩ := (recover_block e p x).mp ht
  apply ha
  clear ht
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hx
    exact ih (back _ hx)

theorem avoid_iff (k : ℕ) (w : DataAt n) :
    Avoid k (pack w) ↔ Good k w.2.2.2 := by
  rcases w with ⟨m,s,e,p⟩
  change (∃ A : Finset (Fin n), A.card = k ∧ A.image (join s e p) = A ∧
      (e (origin m)).val ∉ A) ↔ Good k p
  constructor
  · rintro ⟨A,hc,h,ha⟩
    let B := univ.filter (fun i => pt s i ∈ A)
    have im : B.image (pt s) = A := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        have hs := all_out e p A h ha hx
        obtain ⟨i,hi⟩ := (names s).surjective ⟨x,hs⟩
        have val : pt s i = x := congrArg Subtype.val hi
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,val.symm ▸ hx⟩,val⟩
    refine ⟨B,by rw [← card_image_of_injective B (pt_inj s),im,hc],
      (stable_iff B p).mpr ?_⟩
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [← join_pt e p]
    exact (stable_iff A _).mp h _ (mem_filter.mp hi).2
  · rintro ⟨B,hc,h⟩
    refine ⟨B.image (pt s),by rw [card_image_of_injective _ (pt_inj s),hc],
      (stable_iff _ _).mpr ?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [join_pt]
      exact mem_image_of_mem _ ((stable_iff _ _).mp h _ hi)
    · intro hx
      obtain ⟨i,_,he⟩ := mem_image.mp hx
      exact (e (origin m)).property (he ▸ (names s i).property)

end
end Marked281


open Equiv Finset Filter OMA.S_arxiv_2604_28116
open scoped Classical Topology

namespace Marked281

noncomputable section

variable {n : ℕ}

def win (k : ℕ) (p : Perm (Fin n)) : ℝ := if Good k p then 1 else 0
def winAvoid (k : ℕ) (w : Perm (Fin n) × Fin n) : ℝ := if Avoid k w then 1 else 0

/-- Re-express the probability using the actual permutations. The implicit coercion
to a function in the definition only changes the finite type being counted. -/
theorem pi_eq (n k : ℕ) :
    fixedSetProbability n k = (∑ p : Perm (Fin n), win k p) / (n.factorial : ℝ) := by
  unfold win
  rw [sum_boole]
  unfold fixedSetProbability
  dsimp only
  congr 2
  let names := fun (p : Perm (Fin n)) => (p : Fin n → Fin n)
  rw [← card_image_of_injective _ (show Function.Injective names from DFunLike.coe_injective)]
  congr 1
  ext f
  simp only [names,Bind.bind,Pure.pure,Finset.mem_filter,Finset.mem_sup,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨p,rfl⟩,h⟩
    exact ⟨p,h,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,rfl⟩,h⟩

theorem pi_bounds (n k : ℕ) : 0 ≤ fixedSetProbability n k ∧ fixedSetProbability n k ≤ 1 := by
  rw [pi_eq]
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold win
  rw [sum_boole]
  refine ⟨by positivity, (div_le_one hp).mpr ?_⟩
  have h := Finset.card_filter_le (univ : Finset (Perm (Fin n))) (Good k)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin] at h
  exact_mod_cast h

/-- The probability summed over smaller sizes counts successful marked
permutations admitting a witnessing set away from the mark. -/
theorem mark_sum (n k : ℕ) :
    (∑ p : Perm (Fin n), ∑ x : Fin n, winAvoid k (p,x)) =
    (n.factorial : ℝ) * ∑ i ∈ range n, fixedSetProbability i k := by
  simp_rw [pi_eq]
  rw [← sum_data n (fun i (p : Perm (Fin i)) => win k p)]
  let b := Equiv.ofBijective pack (pack_bij n)
  rw [← Fintype.sum_prod_type (fun w : Perm (Fin n) × Fin n => winAvoid k w),
    ← b.sum_comp (winAvoid k)]
  apply sum_congr rfl
  intro w _
  change (if Avoid k (pack w) then (1:ℝ) else 0) = _
  rw [avoid_iff]
  rfl

theorem mark_bounds (p : Perm (Fin n)) (k : ℕ) :
    ((n:ℝ)-k)*win k p ≤ (∑ x : Fin n, winAvoid k (p,x)) ∧
    (∑ x : Fin n, winAvoid k (p,x)) ≤ n*win k p := by
  by_cases ok : Good k p
  · obtain ⟨S,hs,h⟩ := ok
    have ws : win k p = 1 := if_pos ⟨S,hs,h⟩
    rw [ws,mul_one,mul_one]
    constructor
    · have hsize := hs ▸ card_le_univ S
      rw [Fintype.card_fin] at hsize
      calc
        _ = ∑ x : Fin n, if x ∈ Sᶜ then (1:ℝ) else 0 := by
          rw [sum_boole]
          rw [show (univ.filter fun x => x ∈ Sᶜ) = Sᶜ by ext; simp,card_compl,
            Fintype.card_fin,hs,Nat.cast_sub (show k ≤ n from hsize)]
        _ ≤ _ := by
          apply sum_le_sum
          intro x _
          by_cases hmem : x ∈ Sᶜ
          · have av : Avoid k (p,x) := ⟨S,hs,h,mem_compl.mp hmem⟩
            rw [if_pos hmem]
            exact le_of_eq (if_pos av).symm
          · rw [if_neg hmem]
            unfold winAvoid
            split <;> norm_num
    · unfold winAvoid
      rw [sum_boole]
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  · have no (x : Fin n) : ¬ Avoid k (p,x) := by
      rintro ⟨S,hs,h,_⟩
      exact ok ⟨S,hs,h⟩
    simp [win,winAvoid,ok,no]

theorem recurrence (n k : ℕ) :
    ((n:ℝ)-k)*fixedSetProbability n k ≤ (∑ i ∈ range n, fixedSetProbability i k) ∧
    (∑ i ∈ range n, fixedSetProbability i k) ≤ n*fixedSetProbability n k := by
  have h := sum_le_sum (s := (univ : Finset (Perm (Fin n)))) fun p _ => (mark_bounds p k).1
  have j := sum_le_sum (s := (univ : Finset (Perm (Fin n)))) fun p _ => (mark_bounds p k).2
  rw [← mul_sum,mark_sum] at h
  rw [← mul_sum,mark_sum] at j
  have hp : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [pi_eq,mul_div_assoc',mul_div_assoc',div_le_iff₀ hp,le_div_iff₀ hp]
  constructor
  · rwa [mul_comm _ (n.factorial:ℝ)]
  · rwa [mul_comm _ (n.factorial:ℝ)]

end
end Marked281


open Equiv Finset Filter OMA.S_arxiv_2604_28116
open scoped Classical Topology

namespace Marked281

/-- All later finite probabilities obey the same pair of relative bounds. -/
theorem later {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {m : ℕ} (hm : n ≤ m) :
    ((n:ℝ)-k)*fixedSetProbability n k ≤ n*fixedSetProbability m k ∧
    ((n:ℝ)-k)*fixedSetProbability m k ≤ n*fixedSetProbability n k := by
  let p := fun i => fixedSetProbability i k
  let S := fun i => ∑ j ∈ range i, p j
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnk : (0 : ℝ) ≤ n-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast hn)
  have hsum (i : ℕ) : ((i:ℝ)-k)*p i ≤ S i ∧ S i ≤ i*p i := recurrence i k
  have liftLower (i : ℕ) (hi : n ≤ i)
      (h : i * (((n:ℝ)-k)*p n) ≤ n*S i) :
      ((n:ℝ)-k)*p n ≤ n*p i := by
    have ip : (0:ℝ) < i := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n) hi
    apply le_of_mul_le_mul_left _ ip
    exact h.trans ((mul_le_mul_of_nonneg_left (hsum i).2 hn0).trans_eq (by ring))
  have liftUpper (i : ℕ) (hi : n ≤ i)
      (h : ((n:ℝ)-k)*S i ≤ (i-(k:ℝ))*(n*p n)) :
      ((n:ℝ)-k)*p i ≤ n*p n := by
    rcases lt_or_eq_of_le (hn.trans hi) with hi'|hi'
    · have ip : (0:ℝ) < i-(k:ℝ) := sub_pos.mpr (by exact_mod_cast hi')
      apply le_of_mul_le_mul_left _ ip
      calc
        _ = ((n:ℝ)-k) * ((i-(k:ℝ))*p i) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (hsum i).1 hnk).trans h
    · have hni : n = k := by omega
      rw [hni,sub_self,zero_mul]
      exact mul_nonneg (by positivity) (pi_bounds k k).1
  have carry (i : ℕ) (hi : n ≤ i) :
      i * (((n:ℝ)-k)*p n) ≤ n*S i ∧
      ((n:ℝ)-k)*S i ≤ (i-(k:ℝ))*(n*p n) := by
    induction i,hi using Nat.le_induction with
    | base =>
      exact ⟨mul_le_mul_of_nonneg_left (hsum n).1 hn0,
        mul_le_mul_of_nonneg_left (hsum n).2 hnk⟩
    | succ i hi ih =>
      have step : S (i+1) = S i + p i := sum_range_succ p i
      rw [step,Nat.cast_succ]
      constructor
      · nlinarith only [ih.1,liftLower i hi ih.1]
      · nlinarith only [ih.2,liftUpper i hi ih.2]
  exact ⟨liftLower m hm (carry m hm).1,liftUpper m hm (carry m hm).2⟩

theorem relative {k n : ℕ} {a : ℝ} (hk : 1 ≤ k) (hn : k ≤ n)
    (ha : Tendsto (fun m => fixedSetProbability m k) atTop (𝓝 a)) :
    ((n:ℝ)-k)*fixedSetProbability n k ≤ n*a ∧
    ((n:ℝ)-k)*a ≤ n*fixedSetProbability n k := by
  constructor
  · apply ge_of_tendsto (ha.const_mul (n:ℝ))
    filter_upwards [eventually_ge_atTop n] with m hm using (later hk hn hm).1
  · apply le_of_tendsto (ha.const_mul ((n:ℝ)-k))
    filter_upwards [eventually_ge_atTop n] with m hm using (later hk hn hm).2

theorem error {k n : ℕ} {a : ℝ} (hk : 1 ≤ k) (hn : k ≤ n)
    (ha : Tendsto (fun m => fixedSetProbability m k) atTop (𝓝 a)) :
    |fixedSetProbability n k - a| ≤ (k:ℝ)/n := by
  have ha1 : a ≤ 1 := le_of_tendsto ha (Eventually.of_forall fun i => (pi_bounds i k).2)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h,j⟩ := relative hk hn ha
  have hk0 : (0:ℝ) ≤ k := by positivity
  rw [le_div_iff₀ hn0,← abs_of_pos hn0,← abs_mul,abs_le]
  constructor
  · nlinarith only [j,mul_le_mul_of_nonneg_left ha1 hk0]
  · nlinarith only [h,mul_le_mul_of_nonneg_left (pi_bounds n k).2 hk0]

end Marked281

theorem OMA.solution : OMA.R_arxiv_2604_28116_R1_H2_R1.H1 := by
  intro k n a hk hn ha
  exact Marked281.error hk hn ha
