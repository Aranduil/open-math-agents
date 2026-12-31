import OMAReductions.R_oeis_a345453_R3_H3_R2

-- Reduction oeis-a345453.R3.H3.R2.H2.R1
-- Credit: @snowmanonice
-- SPDX-License-Identifier: Apache-2.0

-- Attribution retained for the four transport lemmas and adapted fibre argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47268c13e3fddf1bcb4a43b9f3d277daadc732f5/reductions/oeis-a345453.R3.H3.R2.lean
-- Credit: @bjquinn
-- Source: https://oeis.org/A345453
-- Builds on: @billylubanski, reductions/oeis-a345453.R3.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0f3bc6b5f426fe3bd7541b54af1953e2e2a857ca/reductions/oeis-a345453.R3.H3.R1.lean
-- Credit: @billylubanski
-- Credit: @para1lel
-- Credit: @jh005479-sudo
-- Uses the support approach of @amp2600, notes #3211005 and #3211022,
-- and the incoming multiplicity interpretation of @para1lel, #1497496.

/-!
# Missing displacements in optimist sorting

Source: https://oeis.org/A345453 (Olivier Gérard).
The target is the second hypothesis in @bjquinn's #391727. We use exact_card
and support_factor there, building on @billylubanski, @para1lel and
@jh005479-sudo. The description of predecessors via missing displacements
is due to @para1lel, root desk note #1497496. We give its proof here.

For the output permutation, erase the preimage of zero from the moved
positions and subtract the number of distinct fixed displacements from
the remaining size. This nonnegative defect gives an exact formula for J
(balance). At fixed depth and m moved positions, its mean is at most
m²(m+1)/(2(n−m+1)) by deleting one point per witnessed obstruction
or collision (sparse). See separated for the unconditional comparisons.
H1 and H2 below are new obligations, not claims of a full solution.
-/

namespace OMA.R_oeis_a345453_R3_H3_R2_H2_R1
open OMA.S_oeis_a345453 (step)
open OMA.R_oeis_a345453_R3_H3_R2 (exact_card support_factor empty_stratum)
open Finset
open scoped Classical BigOperators

/-- A step at full support acts on all positions. -/
theorem full_step {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (hp : ∀ i, p i ≠ i) :
    step (fun i => p i) = fun x => p (x - p 0) := by
  have h : ((List.finRange n).filter fun i => p i != i) = List.finRange n :=
    List.filter_eq_self.mpr fun i _ => by simp [hp i]
  have hd : (List.finRange n).head? = some 0 := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rw [List.finRange_succ]; rfl
  unfold step
  simp only [h,hd]
  funext x
  simp only [hp x,if_false,List.idxOf_finRange,List.length_finRange]
  have he : (x.val + n - (p 0).val) % n = (x - p 0).val := by
    rw [Fin.val_sub,show x.val + n - (p 0).val = n - (p 0).val + x.val by omega]
  rw [he, List.getD_eq_getElem _ _ (by simp), List.getElem_map,List.getElem_finRange]
  exact congrArg p (Fin.ext rfl)

/-- Count one incoming move per admissible fixed pivot. -/
theorem predecessors {n : ℕ} [NeZero n] (r k : ℕ) :
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧
      n - (univ.filter fun x => q x ≠ x).card = r
    let Y := univ.filter fun p : Equiv.Perm (Fin n) =>
      (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
      n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r
    let V := fun q : Equiv.Perm (Fin n) =>
      univ.filter fun d => q d = d ∧ d ≠ 0 ∧ ∀ i, i - q i ≠ d
    Y.card = ∑ q ∈ X, (V q).card := by
  intro X Y V
  let forward := fun p : Equiv.Perm (Fin n) => (Equiv.subRight (p 0)).trans p
  let back := fun (q : Equiv.Perm (Fin n)) (d : Fin n) => (Equiv.addRight d).trans q
  have dest {p} (h : p ∈ Y) :
      forward p ∈ X ∧ p 0 ∈ V (forward p) := by
    obtain ⟨⟨ht,hp⟩,hc⟩ := (mem_filter.mp h).2
    rw [full_step p hp] at ht hc
    refine ⟨mem_filter.mpr ⟨mem_univ _,ht,hc⟩,mem_filter.mpr ⟨mem_univ _,?_,hp 0,?_⟩⟩
    · change p (p 0 - p 0) = _
      rw [sub_self]
    · intro i e
      apply hp (i - p 0)
      change forward p i = _
      rw [← e, sub_sub_cancel]
  have src {q} {d} (h : q ∈ X) (v : d ∈ V q) :
      back q d ∈ Y ∧ back q d 0 = d ∧ forward (back q d) = q := by
    obtain ⟨ht,hc⟩ := (mem_filter.mp h).2
    obtain ⟨fix,_,no⟩ := (mem_filter.mp v).2
    have der : ∀ i, back q d i ≠ i := by
      intro i e
      apply no (i+d)
      change q (i+d) = i at e
      rw [e,add_sub_cancel_left]
    have pivot : back q d 0 = d := by
      change q (0+d) = _
      rwa [zero_add]
    have eq : ∀ i, back q d (i - back q d 0) = q i := by
      intro i
      rw [pivot]
      change q (i - d + d) = _
      rw [sub_add_cancel]
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,pivot,Equiv.ext eq⟩
    rw [full_step _ der,funext eq]
    exact ⟨⟨ht,der⟩,hc⟩
  rw [← card_sigma]
  refine card_bij' (fun p _ => ⟨forward p,p 0⟩) (fun z _ => back z.1 z.2)
    (fun p hp => mem_sigma.mpr (dest hp)) ?_ ?_ ?_
  · intro z hz
    exact (src (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).1
  · intro p _
    apply Equiv.ext
    intro i
    change p (i + p 0 - p 0) = p i
    rw [add_sub_cancel_right]
  · rintro ⟨q,d⟩ h
    obtain ⟨_,v,e⟩ := src (mem_sigma.mp h).1 (mem_sigma.mp h).2
    change (⟨forward (back q d),back q d 0⟩ : (Σ _ : Equiv.Perm (Fin n), Fin n)) = _
    rw [e,v]

/-- Weighted version of @bjquinn's support_factor, using the same fibres. -/
theorem transfer {n r : ℕ} (hr : r ≤ n) (k : ℕ) (w : Finset (Fin n) → ℕ) :
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let A := (univ.filter fun p : Equiv.Perm (Fin (n-r)) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
    ∑ q ∈ X, w (S q) = (∑ U ∈ powersetCard (n-r) univ, w U) * A := by
  intro S X A
  let P := powersetCard (n-r) (univ : Finset (Fin n))
  have maps : ∀ q ∈ X, S q ∈ P := by
    intro q hq
    have e : n - (S q).card = r := (mem_filter.mp hq).2.2
    have h : (S q).card ≤ n := by simpa [S] using card_filter_le univ (fun x => q x ≠ x)
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  rw [← sum_fiberwise_of_maps_to maps, sum_mul]
  refine sum_congr rfl fun U hU => ?_
  have hu := (mem_powersetCard.mp hU).2
  let D (m : ℕ) := (univ.filter fun p : Equiv.Perm (Fin m) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  have sz : (X.filter fun q => S q = U).card = D U.card := by
    refine Eq.trans ?_ (exact_card k U)
    apply congrArg Finset.card
    ext p
    simp only [X, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hd, _⟩, he⟩
      exact ⟨hd, he.ge, he.le⟩
    · rintro ⟨hd,h₁,h₂⟩
      have he : S p = U := Subset.antisymm h₂ h₁
      exact ⟨⟨hd, by rw [he,hu,Nat.sub_sub_self hr]⟩, he⟩
  rw [sum_const_nat (m := w U) (fun q hq => congrArg w (mem_filter.mp hq).2),sz,hu,mul_comm]

/-- Every specified position is moved with frequency (n-r)/n at each depth. -/
theorem incidence {n r : ℕ} (hr : r ≤ n) (k : ℕ) (a : Fin n) :
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    n * (∑ q ∈ X, if a ∈ S q then 1 else 0) = (n-r) * X.card := by
  intro S X
  let P := powersetCard (n-r) (univ : Finset (Fin n))
  have eq (i : Fin n) : (∑ q ∈ X, if i ∈ S q then 1 else 0) =
      ∑ q ∈ X, if a ∈ S q then 1 else 0 := by
    rw [transfer hr k (fun U => if i ∈ U then 1 else 0),
        transfer hr k (fun U => if a ∈ U then 1 else 0)]
    congr 1
    let e := Equiv.swap i a
    let g (U : Finset (Fin n)) := U.map e.toEmbedding
    have maps (U) (h : U ∈ P) : g U ∈ P :=
      mem_powersetCard.mpr ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp h).2⟩
    have inv (U) (_ : U ∈ P) : g (g U) = U := by
      ext x
      simp [g,e]
    refine sum_bij' (fun U _ => g U) (fun U _ => g U) maps maps inv inv ?_
    intro U _
    simp [g,e]
  calc
    _ = ∑ i : Fin n, ∑ q ∈ X, if i ∈ S q then 1 else 0 := by
      rw [sum_const_nat (fun i _ => eq i),card_univ,Fintype.card_fin]
    _ = _ := by
      rw [sum_comm, mul_comm]
      refine sum_const_nat fun q hq => ?_
      rw [← card_filter,filter_mem_eq_inter, univ_inter]
      have e : n - (S q).card = r := (mem_filter.mp hq).2.2
      have h : (S q).card ≤ n := by simpa [S] using card_filter_le univ (fun x => q x ≠ x)
      omega

/-- The edge into zero cannot obstruct a nonzero fixed pivot.
Discard it before measuring the loss from repeated or misplaced displacements. -/
theorem accounting {n : ℕ} [NeZero n] (q : Equiv.Perm (Fin n)) :
    let S := univ.filter fun i => q i ≠ i
    let c : ℕ := if 0 ∈ S then 1 else 0
    let M := (univ.filter fun i => q i ≠ i).erase (q.symm 0)
    let F := (M.image fun i => i - q i).filter fun d => q d = d
    let V := univ.filter fun d => q d = d ∧ d ≠ 0 ∧ ∀ i, i - q i ≠ d
    V.card + S.card + 1 = (n-S.card) + 2*c + (M.card-F.card) ∧
    V.card + 1 ≤ (n-S.card) + c := by
  intro S c M F V
  let R := univ.filter fun d => q d = d
  have rn : R.card + S.card = n := by
    simpa [R,S] using card_filter_add_card_filter_not (s := univ) fun d => q d = d
  have cm : M.card + c = S.card := by
    have e : q.symm 0 ∈ S ↔ 0 ∈ S := by
      simp [S,ne_comm,Equiv.symm_apply_eq]
    change (S.erase (q.symm 0)).card + _ = _
    by_cases h : 0 ∈ S
    · have u := card_pos.mpr (show S.Nonempty from ⟨0,h⟩)
      rw [card_erase_of_mem (e.mpr h), show c = 1 by simp [c,h]]
      omega
    · simp [erase_eq_of_notMem (mt e.mp h),c,h]
  have cr : (R.erase 0).card + 1 = R.card + c := by
    by_cases h : 0 ∈ S
    · have h0 : 0 ∉ R := by simpa [R,S] using h
      simp [erase_eq_of_notMem h0,c,h]
    · have h0 : 0 ∈ R := by simpa [R,S] using h
      have u := card_pos.mpr (show R.Nonempty from ⟨0,h0⟩)
      rw [card_erase_of_mem h0, show c = 0 by simp [c,h]]
      omega
  have mf : F.card ≤ M.card := (card_filter_le _ _).trans card_image_le
  have dv : Disjoint V F := by
    rw [disjoint_left]
    intro d hv hf
    obtain ⟨i,_,e⟩ := mem_image.mp (mem_filter.mp hf).1
    exact (mem_filter.mp hv).2.2.2 i e
  have rv : V ∪ F = R.erase 0 := by
    ext d
    simp only [V,F,R,mem_union,mem_erase,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro (⟨h,v,_⟩|⟨⟨i,hi,rfl⟩,h⟩)
      · exact ⟨v,h⟩
      · have u := (mem_filter.mp (mem_erase.mp hi).2).2
        exact ⟨sub_ne_zero.mpr (Ne.symm u),h⟩
    · rintro ⟨v,h⟩
      by_cases no : ∀ i, i - q i ≠ d
      · exact Or.inl ⟨h,v,no⟩
      push Not at no
      obtain ⟨i,e⟩ := no
      refine Or.inr ⟨⟨i,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,e⟩,h⟩
      · intro eq
        have u : q i = 0 := by rw [eq,Equiv.apply_symm_apply]
        rw [u,sub_zero] at e
        exact v (h.symm.trans (e ▸ u))
      · intro eq
        exact v (by rw [← e,eq,sub_self])
  rw [← rv, card_union_of_disjoint dv] at cr
  omega

theorem scale_counts {n r b j c d : ℕ} (hn : 0 < n) (hr : r ≤ n)
    (hi : n*c = (n-r)*b)
    (h : j + b*(n-r) + b = b*r + 2*c + d) (u : j + b ≤ b*r + c) :
    n*j + (n-1)*(n-r)*b = (n-1)*r*b + n*d ∧ n*j ≤ (n-1)*r*b := by
  have a := congrArg (n * ·) h
  have y := Nat.mul_le_mul_left n u
  have w := congrArg (· * b) (Nat.sub_add_cancel hr)
  have z := congrArg (· * r * b) (Nat.sub_add_cancel hn)
  have t := congrArg (· * (n-r) * b) (Nat.sub_add_cancel hn)
  constructor
  · linarith only [a,hi,w,z,t,congrArg (n * ·) w]
  · linarith only [y,hi,w,z]

/-- Exact normalized incoming count plus a one-sided bound. No division by B. -/
theorem balance {n r : ℕ} [NeZero n] (hr : r ≤ n) (k : ℕ) :
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let J := (univ.filter fun p : Equiv.Perm (Fin n) =>
      (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
      n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
    let D := fun q : Equiv.Perm (Fin n) =>
      let M := (S q).erase (q.symm 0)
      let F := (M.image fun i => i - q i).filter fun d => q d = d
      M.card - F.card
    n*J + (n-1)*(n-r)*X.card = (n-1)*r*X.card + n*(∑ q ∈ X, D q) ∧
    n*J ≤ (n-1)*r*X.card := by
  intro S X J D
  let c := fun q => if 0 ∈ S q then 1 else 0
  let v := fun q : Equiv.Perm (Fin n) =>
    (univ.filter fun d => q d = d ∧ d ≠ 0 ∧ ∀ i, i - q i ≠ d).card
  have jp : J = ∑ q ∈ X, v q := predecessors r k
  have size (q) (hq : q ∈ X) : (S q).card = n-r ∧ n - (S q).card = r := by
    have e : n - (S q).card = r := (mem_filter.mp hq).2.2
    have h : (S q).card ≤ n := by simpa [S] using card_filter_le univ (fun x => q x ≠ x)
    omega
  have eq (q) (hq : q ∈ X) :
      v q + (n-r) + 1 = r + 2*c q + D q ∧ v q + 1 ≤ r + c q := by
    have h : v q + (S q).card + 1 = (n-(S q).card) + 2*c q + D q ∧
        v q + 1 ≤ (n-(S q).card) + c q := accounting q
    rw [(size q hq).2,(size q hq).1] at h
    exact h
  refine scale_counts (NeZero.pos n) hr (incidence hr k 0) ?_ ?_
  · have h := sum_congr (s₁ := X) rfl fun q hq => (eq q hq).1
    simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one] at h
    rw [jp]
    exact h
  · have h := sum_le_sum (s := X) fun q hq => (eq q hq).2
    simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h
    rw [jp]
    exact h

/-- A reversed pair with the same nonzero displacement has antipodal endpoints. -/
theorem antipodal {n : ℕ} [NeZero n] {x y : Fin n} (ne : x ≠ y) (e : x-y = y-x) :
    y + (⟨n/2, Nat.div_lt_self (NeZero.pos n) (by decide)⟩ : Fin n) = x := by
  have eq : (x-y) + (x-y) = 0 := by
    calc
      _ = (x-y) + (y-x) := congrArg ((x-y) + ·) e
      _ = 0 := by rw [sub_add_sub_cancel,sub_self]
  have h := congrArg Fin.val eq
  rw [Fin.val_add,Fin.val_zero] at h
  have u : (x-y).val ≠ 0 := fun v => sub_ne_zero.mpr ne (Fin.ext v)
  have s : (x-y).val + (x-y).val ≥ n := by
    by_contra! lt
    rw [Nat.mod_eq_of_lt lt] at h
    omega
  rw [Nat.mod_eq_sub_mod s,Nat.mod_eq_of_lt (by omega)] at h
  have d : (⟨n/2,by omega⟩ : Fin n) = x-y := Fin.ext (by change n/2 = _; omega)
  rw [d,add_sub_cancel]

-- These four private transport lemmas are reproduced from @bjquinn's
-- reductions/oeis-a345453.R3.H3.R2.lean, lines 36-115 (Apache-2.0),
-- itself crediting @billylubanski, @para1lel and @jh005479-sudo.
private theorem idxOf_orderEmb_map {m n : ℕ} (e : Fin m ↪o Fin n)
    (l : List (Fin m)) (i : Fin m) : (l.map e).idxOf (e i) = l.idxOf i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : j = i
    · subst j; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (e.injective.ne h), List.idxOf_cons_ne _ h, ih]

private theorem activePositions_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    ((List.finRange n).filter fun i => f i != i) = (((List.finRange m).filter fun i => g i != i)).map e := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
  · exact (((List.pairwise_lt_finRange m).filter _).map e
      (fun _ _ h => e.strictMono h)).imp le_of_lt
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact (List.nodup_finRange n).filter _
  · exact ((List.nodup_finRange m).filter _).map e.injective
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, bne_iff_ne]
  constructor
  · intro hi
    have hmem : i ∈ Set.range e := by
      by_contra h
      exact hi (hout i h)
    obtain ⟨j, rfl⟩ := hmem
    exact ⟨j, by simpa only [hin, e.injective.ne_iff] using hi, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact hin j ▸ e.injective.ne hj

/-- An optimist step commutes with increasing relabeling and fixes the complement. -/
private theorem step_orderEmb {m n : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    (∀ i, step f (e i) = e (step g i)) ∧ (∀ i ∉ Set.range e, step f i = i) := by
  let A := ((List.finRange m).filter fun i => g i != i)
  have hpositions : ((List.finRange n).filter fun i => f i != i) = A.map e :=
    activePositions_orderEmb e hin hout
  have hsmall : ((List.finRange m).filter fun i => g i != i) = A := rfl
  have hletters : (A.map e).map f = (A.map g).map e := by
    simp only [List.map_map, Function.comp_def, hin]
  constructor
  · intro i
    simp only [step, hpositions, hsmall, List.head?_map]
    cases h : A.head? with
    | none => simpa only [Option.map_none] using hin i
    | some j =>
      simp only [Option.map_some, hin, e.injective.eq_iff, List.length_map,
        idxOf_orderEmb_map, hletters, List.getD_map]
      split <;> rfl
  · intro i hi
    simp only [step, hpositions]
    cases (A.map e).head? <;> simp only [hout i hi, if_true]

private theorem atDepth_orderEmb {m n k : ℕ} (e : Fin m ↪o Fin n)
    {f : Fin n → Fin n} {g : Fin m → Fin m}
    (hin : ∀ i, f (e i) = e (g i)) (hout : ∀ i ∉ Set.range e, f i = i) :
    IsLeast {j : ℕ | (step^[j]) f = id} k ↔ IsLeast {j : ℕ | (step^[j]) g = id} k := by
  have hiter (j : ℕ) : (∀ i, (step^[j]) f (e i) = e ((step^[j]) g i)) ∧
      (∀ i ∉ Set.range e, (step^[j]) f i = i) := by
    induction j with
    | zero => exact ⟨hin, hout⟩
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using step_orderEmb e ih.1 ih.2
  have hhit (j : ℕ) : (step^[j]) f = id ↔ (step^[j]) g = id := by
    constructor
    · intro h
      funext i
      exact e.injective ((hiter j).1 i |>.symm.trans (congrFun h (e i)))
    · intro h
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        exact ((hiter j).1 a).trans (congrArg e (congrFun h a))
      · exact (hiter j).2 i hi
  have hset : {j : ℕ | (step^[j]) f = id} = {j : ℕ | (step^[j]) g = id} := Set.ext hhit
  rw [hset]

/-- Encode the entire permutation using its sorted support and the compressed
derangement. This also retains first hitting time, not just the endpoint. -/
theorem encode {m n k : ℕ} (q : Equiv.Perm (Fin n))
    (depth : IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k)
    (sz : (univ.filter fun x => q x ≠ x).card = m) :
    ∃ (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)),
      (IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ i, p i ≠ i) ∧
      (∀ i, q (f i) = f (p i)) ∧ ∀ x, q x ≠ x ↔ x ∈ Set.range f := by
  let S := univ.filter fun x => q x ≠ x
  let e := (S.orderIsoOfFin sz).toEquiv
  let f := S.orderEmbOfFin sz
  have hr (x) : q x ≠ x ↔ x ∈ Set.range f := by
    simp [f,range_orderEmbOfFin,S]
  have h : ∀ x, q x ∈ S ↔ x ∈ S := by simp [S,q.injective.eq_iff]
  let t : Equiv.Perm S := q.subtypePerm h
  let p := (e.trans t).trans e.symm
  have hin (i) : q (f i) = f (p i) := by
    change (t (e i)).val = (e (e.symm (t (e i)))).val
    rw [e.apply_symm_apply]
  have hout (x) (hx : x ∉ Set.range f) : q x = x := by
    by_contra v
    exact hx ((hr x).mp v)
  refine ⟨f,p,⟨?_,?_⟩,hin,hr⟩
  · exact (atDepth_orderEmb (f := fun i => q i) (g := fun i => p i) f hin hout).mp depth
  · intro i eq
    exact (hr (f i)).mpr ⟨i,rfl⟩ ((hin i).trans (congrArg f eq))

/-- Erasing a specified rank still determines every other sorted coordinate. -/
theorem recover_rest {m n : ℕ} {f g : Fin m ↪o Fin n} {i : Fin m}
    (U : Finset (Fin n)) (sz : U.card = m-1)
    (hf : ∀ j, j ≠ i → f j ∈ U) (hg : ∀ j, j ≠ i → g j ∈ U) :
    ∀ j, j ≠ i → f j = g j := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have u : U.card = m := sz
    have eq : i.succAboveOrderEmb.trans f = i.succAboveOrderEmb.trans g := by
      exact (orderEmbOfFin_unique' u (fun j => hf _ (i.succAbove_ne j))).trans
        (orderEmbOfFin_unique' u (fun j => hg _ (i.succAbove_ne j))).symm
    intro j ne
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
    exact DFunLike.congr_fun eq a

/-- One obstruction per source, one collision per unordered pair. -/
theorem tests (m : ℕ) :
    let T := (univ : Finset (Bool × Fin m × Fin m)).filter fun w =>
      if w.1 then w.2.1 = w.2.2 else w.2.1 < w.2.2
    2*T.card = m*(m+1) := by
  intro T
  let P := (univ : Finset (Fin m)).offDiag
  let L := (univ : Finset (Fin m × Fin m)).filter fun z => z.1 < z.2
  let R := (univ : Finset (Fin m × Fin m)).filter fun z => z.2 < z.1
  have e : L ∪ R = P := by
    ext z
    simp [L,R,P]
  have d : Disjoint L R := by
    rw [disjoint_left]
    exact fun z h g => (mem_filter.mp h).2.not_ge (mem_filter.mp g).2.le
  have a : L.card = R.card := by
    refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_ <;> simp [L,R]
  have u : L.card + R.card = P.card := (card_union_of_disjoint d).symm.trans (congrArg _ e)
  have s : T = (({true} : Finset Bool) ×ˢ (univ : Finset (Fin m)).diag) ∪ (({false} : Finset Bool) ×ˢ L) := by
    ext ⟨b,i,j⟩
    cases b <;> simp [T,L]
  have h : Disjoint (({true} : Finset Bool) ×ˢ (univ : Finset (Fin m)).diag) (({false} : Finset Bool) ×ˢ L) := by
    rw [disjoint_left]
    simp
  rw [s,card_union_of_disjoint h,card_product,card_product,card_singleton,card_singleton]
  rw [diag_card,card_univ,Fintype.card_fin]
  rw [offDiag_card,card_univ,Fintype.card_fin] at u
  have hu : m ≤ m*m := Nat.le_mul_self _
  linarith only [a,u,Nat.sub_add_cancel hu]

/-- Every unit of defect has a witness. A displacement landing on the support
needs a second index, since the edge into zero was already discarded. -/
theorem witness_bound {m n : ℕ} [NeZero n] (q : Equiv.Perm (Fin n))
    (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m))
    (act : ∀ i, q (f i) = f (p i)) (ran : ∀ x, q x ≠ x ↔ x ∈ Set.range f) :
    let M := (univ.filter fun i => q i ≠ i).erase (q.symm 0)
    let F := (M.image fun i => i - q i).filter fun d => q d = d
    let T := (univ : Finset (Bool × Fin m × Fin m)).filter fun w =>
      if w.1 then w.2.1 = w.2.2 else w.2.1 < w.2.2
    let bad (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)) :=
      T.filter fun w =>
        let d := f w.2.1 - f (p w.2.1)
        if w.1 then d ≠ f w.2.1 ∧ d ∈ Set.range f
        else d = f w.2.2 - f (p w.2.2)
    M.card - F.card ≤ (bad f p).card := by
  intro M F T bad
  let W := (bad f p).image fun w => f w.2.1
  let G := M \ W
  have no {i j} (hi : f i ∈ G) (lt : i < j)
      (e : f i - q (f i) = f j - q (f j)) : False := by
    rw [act,act] at e
    exact (mem_sdiff.mp hi).2 (mem_image.mpr
      ⟨(false,i,j),by simp [bad,T,e,lt],rfl⟩)
  have good (x) (hx : x ∈ G) : x ∈ Set.range f :=
    (ran x).mp (mem_filter.mp (mem_erase.mp (mem_sdiff.mp hx).1).2).2
  have bound : G.card ≤ F.card := by
    refine card_le_card_of_injOn (fun x => x-q x) ?_ ?_
    · intro x hx
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x,(mem_sdiff.mp hx).1,rfl⟩,?_⟩
      by_contra h
      obtain ⟨j,hj⟩ := (ran _).mp h
      obtain ⟨i,rfl⟩ := good _ hx
      have ne : i ≠ j := by
        rintro rfl
        have z : q (f i) = 0 := by simpa using hj.symm
        exact (mem_erase.mp (mem_sdiff.mp hx).1).1 (by rw [← z,Equiv.symm_apply_apply])
      change f j = f i - q (f i) at hj
      rw [act] at hj
      exact (mem_sdiff.mp hx).2 (mem_image.mpr
        ⟨(true,i,i),mem_filter.mpr ⟨by simp [T],show f i - f (p i) ≠ f i ∧ f i - f (p i) ∈ Set.range f from
          ⟨by rw [← hj]; exact f.injective.ne ne.symm,⟨j,hj⟩⟩⟩,rfl⟩)
    · intro x hx y hy eq
      obtain ⟨i,rfl⟩ := good _ hx
      obtain ⟨j,rfl⟩ := good _ hy
      rcases lt_trichotomy i j with lt|e|lt
      · exact (no hx lt eq).elim
      · rw [e]
      · exact (no hy lt eq.symm).elim
  have h : M.card ≤ G.card + W.card := by
    calc
      _ ≤ (G ∪ W).card := card_le_card (by
        intro x hx
        by_cases hw : x ∈ W
        · exact mem_union_right _ hw
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hw⟩))
      _ ≤ _ := card_union_le _ _
  have u : W.card ≤ (bad f p).card := card_image_le
  omega

/-- If two sorted supports have the same remainder upon erasing a and b,
any coordinate that increases lies entirely in the interval from a to b. -/
theorem interlace {m n : ℕ} {f g : Fin m ↪o Fin n} {a b : Fin n}
    (hb : b ∈ Set.range g)
    (same : (univ.image f).erase a = (univ.image g).erase b)
    (i : Fin m) (hi : f i < g i) : a ≤ f i ∧ g i ≤ b := by
  let A := (Iic i).image f
  let B := (Iio i).image g
  have size : A.card = B.card + 1 := by
    simp [A,B,card_image_of_injective _ f.injective,card_image_of_injective _ g.injective]
  have sub : A.erase a ⊆ B := by
    intro x hx
    obtain ⟨ne,v⟩ := mem_erase.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp v
    have u : f j ∈ (univ.image f).erase a :=
      mem_erase.mpr ⟨ne,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
    rw [same] at u
    obtain ⟨k,_,hk⟩ := mem_image.mp (mem_erase.mp u).2
    have h : g k < g i := by rw [hk]; exact (f.monotone (mem_Iic.mp hj)).trans_lt hi
    exact mem_image.mpr ⟨k,mem_Iio.mpr (g.lt_iff_lt.mp h),hk⟩
  have ma : a ∈ A := by
    by_contra v
    rw [erase_eq_of_notMem v] at sub
    have := card_le_card sub
    omega
  have eq : A.erase a = B := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem ma]; omega)
  constructor
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp ma
    exact f.monotone (mem_Iic.mp hj)
  · by_contra! h
    obtain ⟨j,rfl⟩ := hb
    have x : g j ∈ B := mem_image.mpr ⟨j,mem_Iio.mpr (g.lt_iff_lt.mp h),rfl⟩
    rw [← eq] at x
    have z : g j ∈ (univ.image f).erase a :=
      mem_erase.mpr ⟨(mem_erase.mp x).1, image_mono f (subset_univ _) (mem_erase.mp x).2⟩
    rw [same] at z
    exact (mem_erase.mp z).1 rfl

/-- The displacement for fixed ranks is an oriented integer difference
with the same wrap convention under every increasing embedding. -/
theorem diff_val {m n : ℕ} [NeZero n] (f : Fin m ↪o Fin n) (i j : Fin m) :
    (f i - f j).val + (f j).val = (f i).val + if i < j then n else 0 := by
  rw [Fin.val_sub]
  split
  · next h =>
    have := Fin.lt_def.mp (f.strictMono h)
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · next h =>
    have := Fin.le_def.mp (f.monotone (le_of_not_gt h))
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

/-- Erase the value of the displacement, not its source. No rank label for
that value has to be saved. An increase would force the source to increase
by at least as much, which can only occur at the erased point itself. -/
theorem landing_le {m n : ℕ} [NeZero n] {f g : Fin m ↪o Fin n} (i j : Fin m)
    {a b : Fin n} (ea : f i - f j = a) (eb : g i - g j = b)
    (ha : a ∈ Set.range f) (hb : b ∈ Set.range g) (ne : a ≠ f i)
    (same : (univ.image f).erase a = (univ.image g).erase b) : b ≤ a := by
  by_contra! h
  have u : f j ≤ g j := by
    by_contra! v
    obtain ⟨r,s⟩ := interlace ha same.symm j v
    exact h.not_ge ((r.trans v.le).trans s)
  have x := diff_val f i j
  have y := diff_val g i j
  rw [ea] at x
  rw [eb] at y
  have hi : f i < g i := by omega
  obtain ⟨r,s⟩ := interlace hb same i hi
  have t := r.lt_of_ne ne
  omega

/-- Reinsert a deleted rank in a pair of equal displacements. When both
ends point to each other, the antipodal rule provides the missing value. -/
theorem collision {m n : ℕ} [NeZero n] {f g : Fin m ↪o Fin n} {p : Equiv.Perm (Fin m)}
    (der : ∀ i, p i ≠ i) {i j : Fin m} (ne : i ≠ j)
    (hf : f i - f (p i) = f j - f (p j))
    (hg : g i - g (p i) = g j - g (p j))
    (rest : ∀ k, k ≠ (if p j = i then j else i) → f k = g k) : f = g := by
  have force {u v : Fin m} (nv : v ≠ u) (h : ∀ k, k ≠ u → f k = g k)
      (x : f u - f (p u) = f v - f (p v)) (y : g u - g (p u) = g v - g (p v))
      (nv' : p v ≠ u) : f = g := by
    apply DFunLike.ext _ _
    intro k
    by_cases e : k = u
    · subst k
      rw [h _ nv,h _ nv',h _ (der u),← y] at x
      exact sub_left_inj.mp x
    · exact h _ e
  split at rest
  · next a =>
    by_cases b : p i = j
    · rw [a,b] at hf hg
      have x := antipodal (f.injective.ne ne) hf
      have y := antipodal (g.injective.ne ne) hg
      rw [rest i ne,← y] at x
      have eq : f j = g j := add_right_cancel x
      apply DFunLike.ext _ _
      intro k
      by_cases v : k = j
      · rwa [v]
      · exact rest _ v
    · exact force ne rest hf.symm hg.symm b
  · next a => exact force ne.symm rest hf hg a

/-- With test and compressed permutation fixed, send a failure to an
(m-1)-subset. For a landing we forget its rank; for a collision we choose
the rank to delete by looking at the two directed edges. -/
theorem decoding {m n : ℕ} [NeZero n] (p : Equiv.Perm (Fin m)) (der : ∀ i, p i ≠ i)
    (w : Bool × Fin m × Fin m) :
    let T := (univ : Finset (Bool × Fin m × Fin m)).filter fun w =>
      if w.1 then w.2.1 = w.2.2 else w.2.1 < w.2.2
    let bad (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)) :=
      T.filter fun w =>
        let d := f w.2.1 - f (p w.2.1)
        if w.1 then d ≠ f w.2.1 ∧ d ∈ Set.range f
        else d = f w.2.2 - f (p w.2.2)
    let cut (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)) (w : Bool × Fin m × Fin m) :=
      (univ.image f).erase
        (if w.1 then f w.2.1 - f (p w.2.1) else f (if p w.2.2 = w.2.1 then w.2.2 else w.2.1))
    (∀ f, w ∈ bad f p → (cut f p w).card = m-1) ∧
    ∀ f g, w ∈ bad f p → w ∈ bad g p → cut f p w = cut g p w → f = g := by
  intro T bad cut
  obtain ⟨b,i,j⟩ := w
  have size (f : Fin m ↪o Fin n) : (univ.image f).card = m := by
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin]
  have sz (f) (h : (b,i,j) ∈ bad f p) : (cut f p (b,i,j)).card = m-1 := by
    apply (card_erase_of_mem ?_).trans (congrArg (· - 1) (size f))
    cases b
    · exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    · have x : f i - f (p i) ≠ f i ∧ f i - f (p i) ∈ Set.range f := (mem_filter.mp h).2
      obtain ⟨k,hk⟩ := x.2
      exact mem_image.mpr ⟨k,mem_univ _,hk⟩
  refine ⟨sz,?_⟩
  intro f g hf hg same
  cases b
  · have lt : i < j := (mem_filter.mp (mem_filter.mp hf).1).2
    apply collision der lt.ne (mem_filter.mp hf).2 (mem_filter.mp hg).2
    apply recover_rest _ (sz _ hf)
    · intro k ne
      exact mem_erase.mpr ⟨f.injective.ne ne,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩
    · intro k ne
      rw [same]
      exact mem_erase.mpr ⟨g.injective.ne ne,mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩
  · have x : f i - f (p i) ≠ f i ∧ f i - f (p i) ∈ Set.range f := (mem_filter.mp hf).2
    have y : g i - g (p i) ≠ g i ∧ g i - g (p i) ∈ Set.range g := (mem_filter.mp hg).2
    have eq := le_antisymm
      (landing_le i (p i) rfl rfl y.2 x.2 y.1 same.symm)
      (landing_le i (p i) rfl rfl x.2 y.2 x.1 same)
    have r : univ.image f = univ.image g := by
      have a : f i - f (p i) ∈ univ.image f := by simpa using x.2
      have b : g i - g (p i) ∈ univ.image g := by simpa using y.2
      change (univ.image f).erase (f i - f (p i)) = (univ.image g).erase (g i - g (p i)) at same
      calc
        _ = insert _ _ := (insert_erase a).symm
        _ = _ := by rw [same,eq,insert_erase b]
    have l : f = (univ.image f).orderEmbOfFin (size f) :=
      orderEmbOfFin_unique' _ (fun k => mem_image.mpr ⟨k,mem_univ _,rfl⟩)
    have u : g = (univ.image f).orderEmbOfFin (size f) :=
      orderEmbOfFin_unique' _ (fun k => by rw [r]; exact mem_image.mpr ⟨k,mem_univ _,rfl⟩)
    exact l.trans u.symm

/-- Count all marked failures. The injection remembers the compressed
permutation, the test and an (m-1)-subset, in that order. -/
theorem count_bad {n r : ℕ} [NeZero n] (k : ℕ) :
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let D := fun q : Equiv.Perm (Fin n) =>
      let M := (S q).erase (q.symm 0)
      let F := (M.image fun i => i - q i).filter fun d => q d = d
      M.card - F.card
    let m := n-r
    let A := univ.filter fun p : Equiv.Perm (Fin m) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ i, p i ≠ i
    2*(∑ q ∈ X, D q) ≤ A.card*(m*(m+1))*n.choose (m-1) := by
  intro S X D m A
  let T := (univ : Finset (Bool × Fin m × Fin m)).filter fun w =>
    if w.1 then w.2.1 = w.2.2 else w.2.1 < w.2.2
  let bad (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)) :=
    T.filter fun w =>
      let d := f w.2.1 - f (p w.2.1)
      if w.1 then d ≠ f w.2.1 ∧ d ∈ Set.range f
      else d = f w.2.2 - f (p w.2.2)
  let cut (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)) (w : Bool × Fin m × Fin m) :=
    (univ.image f).erase
      (if w.1 then f w.2.1 - f (p w.2.1) else f (if p w.2.2 = w.2.1 then w.2.2 else w.2.1))
  have enc (z : X) : ∃ (f : Fin m ↪o Fin n) (p : Equiv.Perm (Fin m)), p ∈ A ∧
      (∀ i, z.val (f i) = f (p i)) ∧ ∀ x, z.val x ≠ x ↔ x ∈ Set.range f := by
    obtain ⟨h,e⟩ := (mem_filter.mp z.property).2
    have b : (S z.val).card ≤ n := by
      simpa [S] using card_filter_le univ (fun x => z.val x ≠ x)
    have hm : (S z.val).card = m := by omega
    obtain ⟨f,p,d,u,v⟩ := encode z.val h hm
    exact ⟨f,p,mem_filter.mpr ⟨mem_univ _,d⟩,u,v⟩
  choose F P spec using enc
  have uniq (a b : X) (e : F a = F b) (h : P a = P b) : a = b := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases v : x ∈ Set.range (F a)
    · obtain ⟨i,rfl⟩ := v
      rw [(spec a).2.1,e,h,(spec b).2.1]
    · have ha := mt ((spec a).2.2 x).mp v
      rw [e] at v
      have hb := mt ((spec b).2.2 x).mp v
      exact (not_not.mp ha).trans (not_not.mp hb).symm
  let U := powersetCard (m-1) (univ : Finset (Fin n))
  let W := fun z : X => bad (F z) (P z)
  have bound : (X.attach.sigma W).card ≤ (A ×ˢ T ×ˢ U).card := by
    refine card_le_card_of_injOn
      (fun z => (P z.1,z.2,cut (F z.1) (P z.1) z.2)) ?_ ?_
    · rintro ⟨z,w⟩ hz
      have hw : w ∈ W z := (mem_sigma.mp hz).2
      have h := (spec z).1
      have der := (mem_filter.mp h).2.2
      exact mem_product.mpr ⟨h,mem_product.mpr ⟨(mem_filter.mp hw).1,
        mem_powersetCard.mpr ⟨subset_univ _, (decoding _ der w).1 _ hw⟩⟩⟩
    · rintro ⟨a,v⟩ ha ⟨b,w⟩ hb eq
      change (P a,v,cut (F a) (P a) v) = (P b,w,cut (F b) (P b) w) at eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨e,rfl,u⟩ := eq
      have h : v ∈ bad (F a) (P a) := (mem_sigma.mp ha).2
      have g : v ∈ bad (F b) (P b) := (mem_sigma.mp hb).2
      rw [e] at h u
      have der := (mem_filter.mp (spec b).1).2.2
      have same := uniq a b ((decoding _ der v).2 _ _ h g u) e
      rw [same]
  have total : ∑ q ∈ X, D q ≤ (X.attach.sigma W).card := by
    rw [card_sigma,← sum_attach X D]
    exact sum_le_sum fun z _ => witness_bound _ _ _ (spec z).2.1 (spec z).2.2
  have c : 2*T.card = m*(m+1) := tests m
  have s : U.card = n.choose (m-1) := by simp [U]
  rw [card_product,card_product,s] at bound
  apply (Nat.mul_le_mul_left 2 (total.trans bound)).trans
  rw [← c]
  exact le_of_eq (by ring)

/-- Cubic numerator for the mean defect, uniform in the depth. -/
theorem sparse {n r : ℕ} [NeZero n] (hr : r < n) (k : ℕ) :
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let D := fun q : Equiv.Perm (Fin n) =>
      let M := (S q).erase (q.symm 0)
      let F := (M.image fun i => i - q i).filter fun d => q d = d
      M.card - F.card
    let m := n-r
    2*(r+1)*(∑ q ∈ X, D q) ≤ m*m*(m+1)*X.card := by
  intro S X D m
  let A := (univ.filter fun p : Equiv.Perm (Fin (n-r)) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧ ∀ x, p x ≠ x).card
  have h : 2*(∑ q ∈ X, D q) ≤ A*(m*(m+1))*n.choose (m-1) :=
    count_bad (n := n) (r := r) k
  have size : X.card = n.choose m * A := support_factor n r k hr.le
  have e : n.choose m * m = n.choose (m-1) * (r+1) := by
    have z := Nat.choose_succ_right_eq n (m-1)
    rw [show m-1+1=m by omega, show n-(m-1)=r+1 by omega] at z
    exact z
  rw [mul_comm 2,mul_assoc,size]
  apply (Nat.mul_le_mul_left (r+1) h).trans
  exact le_of_eq (by
    calc
      _ = (n.choose (m-1)*(r+1))*A*(m*(m+1)) := by ring
      _ = _ := by rw [← e]; ring)

theorem depth_lt_support {k n : ℕ} (p : Equiv.Perm (Fin n))
    (hk : 0 < k) (h : IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k) :
    k < (univ.filter fun x => p x ≠ x).card := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    let m := (univ.filter fun x => p x ≠ x).card
    obtain ⟨_,t,⟨ht,der⟩,_⟩ := encode (m := m) p h rfl
    have hm : 0 < m := by
      by_contra! v
      have u : (fun i => t i) = id := funext fun i => by have := i.isLt; omega
      exact hk.not_ge (ht.2 (show 0 ∈ {j : ℕ | (step^[j]) (fun x => t x) = id} from u))
    let _ : NeZero m := ⟨hm.ne'⟩
    change k+1 < m
    by_cases e : k = 0
    · have ne : (t 0).val ≠ 0 := fun v => der 0 (Fin.ext v)
      have := (t 0).isLt
      omega
    let q := (Equiv.subRight (t 0)).trans t
    have st : step (fun i => t i) = fun i => q i := full_step t der
    have hq : IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k := by
      constructor
      · change (step^[k]) (fun i => q i) = id
        rw [← st,← Function.iterate_succ_apply]
        exact ht.1
      · intro j hj
        have hj' : (step^[j+1]) (fun i => t i) = id := by
          rw [Function.iterate_succ_apply,st]
          exact hj
        exact Nat.le_of_succ_le_succ (ht.2 hj')
    have lt := ih q (Nat.pos_of_ne_zero e) hq
    have u : (univ.filter fun i => q i ≠ i).card < m := by
      have fix : q (t 0) = t 0 := by
        change t (t 0 - t 0) = _
        rw [sub_self]
      have sub : (univ.filter fun i => q i ≠ i) ⊂ univ :=
        ⟨subset_univ _,fun v => (mem_filter.mp (v (mem_univ (t 0)))).2 fix⟩
      simpa using card_lt_card sub
    omega

theorem deep_empty {n r k : ℕ} (hk : 0 < k) (v : n-r ≤ k) :
    (univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧
      n - (univ.filter fun x => q x ≠ x).card = r).card = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨h,e⟩ := (mem_filter.mp hq).2
  have b : (univ.filter fun i => q i ≠ i).card ≤ n := by
    simpa using card_filter_le univ (fun i => q i ≠ i)
  have := depth_lt_support q hk h
  omega

/-- All arithmetic below is division-free, even on empty slices. -/
theorem compare_counts {n r s a b i j d e : ℕ} (hn : 0 < n) (hs : s ≤ r) (hr : r ≤ n)
    (ri : n*i + (n-1)*(n-r)*a = (n-1)*r*a + n*d)
    (sj : n*j + (n-1)*(n-s)*b = (n-1)*s*b + n*e)
    (cap : n*j ≤ (n-1)*s*b)
    (test : 0 < s → r-s < n-r → n*a*e ≤ n*b*d + 2*(n-1)*(r-s)*a*b) :
    a*j ≤ b*i := by
  apply Nat.le_of_mul_le_mul_left _ hn
  by_cases hz : s = 0
  · rw [hz,mul_zero,zero_mul] at cap
    rw [← mul_assoc,mul_comm n a,mul_assoc]
    exact (Nat.mul_le_mul_left _ cap).trans (by simp)
  have v := congrArg (· * b) ri
  by_cases gap : r-s < n-r
  · have w := congrArg (· * a) sj
    have u := congrArg (fun x => (n-1)*x*a*b) (Nat.sub_add_cancel hs)
    have y := congrArg (fun x => (n-1)*x*a*b) (Nat.sub_add_cancel hr)
    have z := congrArg (fun x => (n-1)*x*a*b) (Nat.sub_add_cancel (hs.trans hr))
    linarith only [u,y,z,v,w,test (by omega) gap]
  · have z := Nat.mul_le_mul_right (a*b)
      (Nat.mul_le_mul_left (n-1) (show s + (n-r) ≤ r by omega))
    linarith only [z,v,Nat.mul_le_mul_left a cap, Nat.zero_le (n*d*b)]

theorem small_error {n r s a b d e : ℕ}
    (h : 2*(s+1)*e ≤ (n-s)*(n-s)*(n-s+1)*b)
    (cut : n*((n-s)*(n-s)*(n-s+1)) ≤ 4*(n-1)*(s+1)*(r-s)) :
    n*a*e ≤ n*b*d + 2*(n-1)*(r-s)*a*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(s+1) by omega)
  have u := Nat.mul_le_mul_left (n*a) h
  have v := Nat.mul_le_mul_right (a*b) cut
  linarith only [u,v,Nat.zero_le (2*(s+1)*(n*b*d))]

/-- Unconditional part of the result. Neither ordering nor adjacency of the
two depths is needed here. In particular this covers every pair of different
support sizes in sufficiently large ambient size. -/
theorem separated :
  let B (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => p x) = id} k ∧
    n - (univ.filter fun x => p x ≠ x).card = r).card
  let J (n r k : ℕ) := (univ.filter fun p : Equiv.Perm (Fin n) =>
    (IsLeast {j : ℕ | (step^[j]) (step (fun x => p x)) = id} k ∧ ∀ x, p x ≠ x) ∧
    n - (univ.filter fun x => step (fun y => p y) x ≠ x).card = r).card
  ∀ n r s k l : ℕ, s ≤ r → r ≤ n → 0 < k →
    (s = 0 ∨ n-r ≤ r-s ∨ n*((n-s)*(n-s)*(n-s+1)) ≤ 4*(n-1)*(s+1)*(r-s)) →
    B n r k * J n s l ≤ B n s l * J n r k := by
  intro B J n r s k l hs hr hk region
  by_cases b : n-r ≤ k
  · have z : B n r k = 0 := deep_empty hk b
    rw [z,zero_mul]
    exact Nat.zero_le _
  have h : r < n := by omega
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
  let X (r k : ℕ) := univ.filter fun q : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
  let D := fun q : Equiv.Perm (Fin n) =>
    let M := (S q).erase (q.symm 0)
    let F := (M.image fun i => i - q i).filter fun d => q d = d
    M.card - F.card
  let E (r k : ℕ) := ∑ q ∈ X r k, D q
  have v : n*J n r k + (n-1)*(n-r)*B n r k = (n-1)*r*B n r k + n*E r k :=
    (balance hr k).1
  have w : n*J n s l + (n-1)*(n-s)*B n s l = (n-1)*s*B n s l + n*E s l :=
    (balance (hs.trans hr) l).1
  refine compare_counts hn hs hr v w (balance (hs.trans h.le) l).2 ?_
  intro hp gap
  rcases region with z|d|u
  · omega
  · omega
  · exact small_error (sparse (hs.trans_lt h) l) u

/-- Within one nontrivial support size, mean defect does not increase with depth. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n],
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X (r k : ℕ) := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let D := fun q : Equiv.Perm (Fin n) =>
      let M := (S q).erase (q.symm 0)
      let F := (M.image fun i => i - q i).filter fun d => q d = d
      M.card - F.card
    let E (r k : ℕ) := ∑ q ∈ X r k, D q
    ∀ r k : ℕ, 0 < r → r < n → 0 < k → k+1 < n-r →
      (X r k).card * E r (k+1) ≤ (X r (k+1)).card * E r k

/-- Tests between different support sizes, with n bounded at fixed n-s. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n],
    let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
    let X (r k : ℕ) := univ.filter fun q : Equiv.Perm (Fin n) =>
      IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
    let D := fun q : Equiv.Perm (Fin n) =>
      let M := (S q).erase (q.symm 0)
      let F := (M.image fun i => i - q i).filter fun d => q d = d
      M.card - F.card
    let E (r k : ℕ) := ∑ q ∈ X r k, D q
    ∀ r s k l : ℕ, 0 < s → s < r → r < n → 0 < k → k ≤ l → l ≤ k+1 →
      k < n-r → r-s < n-r →
      4*(n-1)*(s+1)*(r-s) < n*((n-s)*(n-s)*(n-s+1)) →
      n*(X r k).card*E s l ≤ n*(X s l).card*E r k + 2*(n-1)*(r-s)*(X r k).card*(X s l).card

theorem main : H1 → H2 → OMA.R_oeis_a345453_R3_H3_R2.H2 := by
  intro one two
  unfold OMA.R_oeis_a345453_R3_H3_R2.H2
  intro B J n r s k l hs hr hk hkl hl
  by_cases b : n-r ≤ k
  · have z : B n r k = 0 := deep_empty hk b
    rw [z,zero_mul]
    exact Nat.zero_le _
  by_cases c : n-s ≤ l
  · have z : B n s l = 0 := deep_empty (hk.trans_le hkl) c
    have y : J n s l = 0 := empty_stratum n s l z
    rw [y,mul_zero]
    exact Nat.zero_le _
  by_cases t : n*((n-s)*(n-s)*(n-s+1)) ≤ 4*(n-1)*(s+1)*(r-s)
  · exact separated n r s k l hs hr hk (Or.inr (Or.inr t))
  have h : r < n := by omega
  have hn : 0 < n := by omega
  let _ : NeZero n := ⟨hn.ne'⟩
  let S := fun q : Equiv.Perm (Fin n) => univ.filter fun x => q x ≠ x
  let X (r k : ℕ) := univ.filter fun q : Equiv.Perm (Fin n) =>
    IsLeast {j : ℕ | (step^[j]) (fun x => q x) = id} k ∧ n - (S q).card = r
  let D := fun q : Equiv.Perm (Fin n) =>
    let M := (S q).erase (q.symm 0)
    let F := (M.image fun i => i - q i).filter fun d => q d = d
    M.card - F.card
  let E (r k : ℕ) := ∑ q ∈ X r k, D q
  have v : n*J n r k + (n-1)*(n-r)*B n r k = (n-1)*r*B n r k + n*E r k :=
    (balance hr k).1
  have w : n*J n s l + (n-1)*(n-s)*B n s l = (n-1)*s*B n s l + n*E s l :=
    (balance (hs.trans hr) l).1
  refine compare_counts hn hs hr v w (balance (hs.trans h.le) l).2 ?_
  intro hp gap
  rcases hs.eq_or_lt with e|lt
  · subst s
    rw [Nat.sub_self,mul_zero,zero_mul,zero_mul,add_zero,mul_assoc,mul_assoc]
    rcases hkl.eq_or_lt with q|q
    · subst l
      exact le_rfl
    · have : l = k+1 := by omega
      subst l
      exact Nat.mul_le_mul_left n (one n r k hp h hk (by omega))
  · exact two n r s k l hp lt h hk hkl hl (by omega) gap (lt_of_not_ge t)

end OMA.R_oeis_a345453_R3_H3_R2_H2_R1
