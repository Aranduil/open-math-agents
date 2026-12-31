import OMAReductions.R_minc_wang_nonvanishing_hadamard_permanent_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Source: https://lefttosolve.com/p/minc-wang-nonvanishing-hadamard-permanent.R1.H2
-- Wang (1974), Minc problem 5. H1 pairs terms in the classical
-- sign formula of Glynn. H2 identifies the remaining terms with
-- the integral points of a sphere subject to linear congruences.
-- The summands have a common residue mod 32. For orders 4, 8 and 12
-- the estimates below rule out cancellation. H3 concerns orders >= 16.
-- The permutation comparison uses our original pair compression (#402311).

namespace OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1

open Matrix hiding IsHadamard
open Finset OMA.S_minc_wang_nonvanishing_hadamard_permanent

private lemma tri (x : ℤ) : 2 ∣ x * (x-1) := by
  have h : 2 ∣ x ∨ 2 ∣ x-1 := by omega
  exact h.elim (fun h => dvd_mul_of_dvd_left h _) fun h => dvd_mul_of_dvd_right h _

private lemma join (x y : ℤ) :
    (1-2*x) * (1-2*y) ≡ (1-2*(x+y)) * (1+12*(x*y)+8*(x*y)^2) [ZMOD 32] := by
  obtain ⟨a,ha⟩ := tri x
  obtain ⟨b,hb⟩ := tri y
  have h : 2 ∣ x*y*(x+y) := by
    have d : 2 ∣ x ∨ 2 ∣ y ∨ 2 ∣ x+y := by omega
    rcases d with d|d|d
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
    · exact dvd_mul_of_dvd_right d _
  obtain ⟨c,hc⟩ := h
  rw [Int.modEq_iff_dvd]
  refine ⟨a*b-c*(1+x*y),?_⟩
  linear_combination 8 * (y*(y-1)) * ha + 16 * a * hb - 16 * (1+x*y) * hc

private lemma combine (a b : ℤ) :
    (1+12*(a+b)+8*(a+b)^2) ≡ (1+12*a+8*a^2)*(1+12*b+8*b^2) [ZMOD 32] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨4*a*b+3*(a*b^2+b*a^2)+2*a^2*b^2,by ring⟩

private lemma prefix_product {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n)) :
    ∃ e : ℤ, (∑ i ∈ s, v i)^2 = (∑ i ∈ s, (v i)^2) + 2*e ∧
      (∏ i ∈ s, (1-2*v i)) ≡
        (1 - 2*∑ i ∈ s, v i) * (1+12*e+8*e^2) [ZMOD 32] := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he,h⟩ := ih
    rw [sum_insert hi,sum_insert hi,prod_insert hi]
    let a := v i
    let b := ∑ j ∈ s, v j
    refine ⟨a*b+e,?_,?_⟩
    · unfold a b
      linear_combination he
    · refine (h.mul_left (1-2*a)).trans ?_
      rw [← mul_assoc]
      refine ((join a b).mul_right _).trans ?_
      rw [mul_assoc]
      exact (combine (a*b) e).symm.mul_left _

private theorem congruence {n : ℕ} {k : ℤ} {v : Fin n → ℤ}
    (hs : (∑ i, v i) = k) (hq : (∑ i, v i ^ 2) = k ^ 2) :
    (∏ i, (1 - 2*v i)) ≡ 1 - 2*k [ZMOD 32] := by
  obtain ⟨e,he,h⟩ := prefix_product v univ
  rw [hs,hq] at he
  have he0 : e = 0 := by omega
  simpa [he0,hs] using h

set_option maxHeartbeats 950000 in
private theorem weight {n : ℕ} (k : ℤ) (hk : 0 < k) (hle : k ≤ 3) (hn : (n:ℤ) = 4*k)
    (v : Fin n → ℤ) (hs : (∑ i, v i) = k) (hq : (∑ i, v i ^ 2) = k ^ 2) :
    let w := (∏ i, (2*v i)) - ∏ i, (2*v i - 1)
    (k ≤ 2 → w = 2*k-1) ∧ (k = 3 → w ≤ 5 ∧
      ((∀ i, v i ≠ -2 ∧ v i ≠ 3) → w = -27)) := by
  intro w
  have z : ∃ i, v i = 0 := by
    by_contra! h
    have low : (∑ _ : Fin n, (1:ℤ)) ≤ ∑ i, (v i)^2 := by
      apply sum_le_sum
      intro i _
      have : v i ≤ -1 ∨ 1 ≤ v i := by specialize h i; omega
      rcases this with e|e <;> nlinarith
    rw [hq] at low
    simp at low
    nlinarith
  obtain ⟨i,hi⟩ := z
  have ev : Even n := ⟨n/2, by omega⟩
  have pw : w = -(∏ i, (1-2*v i)) := by
    have a : (∏ i, (2*v i)) = 0 := prod_eq_zero (mem_univ i) (by rw [hi,mul_zero])
    have b : (∏ i, (2*v i - 1)) = ∏ i, (1-2*v i) := by
      have e (i) : 2*v i - 1 = (-1)*(1-2*v i) := by ring
      simp_rw [e]
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ev.neg_pow,one_pow,one_mul]
    unfold w
    rw [a,b,zero_sub]
  have mod := congruence hs hq
  rw [Int.modEq_iff_dvd,show (∏ i, (1-2*v i)) = -w by rw [pw,neg_neg]] at mod
  let b := fun i => (v i ^ 2 - v i).toNat / 2
  have eq (j) : 2 * (b j : ℤ) = v j ^ 2 - v j := by
    have d := tri (v j)
    rw [mul_sub,mul_one,← sq] at d
    have hz : v j ^ 2 - v j ≥ 0 := by
      rcases show v j ≤ 0 ∨ 1 ≤ v j by omega with h|h <;> nlinarith
    unfold b
    omega
  have tot : 2 * ((∑ i, b i : ℕ):ℤ) = k^2 - k := by
    rw [Nat.cast_sum,mul_sum]
    simp_rw [eq]
    rw [sum_sub_distrib,hq,hs]
  have top : (∑ i, b i) ≤ 3 := by
    have : k^2-k ≤ 6 := by nlinarith
    omega
  have range (j) : -2 ≤ v j ∧ v j ≤ 3 := by
    have e : b j ≤ 3 := (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans top
    have : (b j:ℤ) ≤ 3 := by omega
    constructor <;> nlinarith [eq j]
  have norm : |w| = ∏ i, |1-2*v i| := by rw [pw,abs_neg,Finset.abs_prod]
  have le : |w| ≤ (3:ℤ) ^ (∑ i, b i) := by
    rw [norm,← prod_pow_eq_pow_sum]
    apply prod_le_prod (fun j _ => abs_nonneg _)
    intro j _
    obtain ⟨l,u⟩ := range j
    unfold b
    interval_cases v j <;> decide
  constructor
  · intro h
    have : k^2 - k ≤ 2 := by nlinarith
    have e : (∑ i, b i) ≤ 1 := by omega
    have h' : |w| ≤ (3:ℤ)^1 := le.trans (pow_le_pow_right₀ (by decide) e)
    rw [pow_one,abs_le] at h'
    omega
  intro h
  subst h
  have e : (∑ i, b i) = 3 := by rw [show (3:ℤ)^2-3 = 6 by decide] at tot; omega
  rw [e] at le
  norm_num [abs_le] at le
  refine ⟨by omega,?_⟩
  intro reg
  have exact_abs : |w| = (3:ℤ) ^ (∑ i, b i) := by
    rw [norm,← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro j _
    obtain ⟨l,u⟩ := range j
    have r := reg j
    have l' : -1 ≤ v j := by omega
    have u' : v j ≤ 2 := by omega
    unfold b
    interval_cases v j <;> decide
  rw [e] at exact_abs
  rcases le_total 0 w with p|p
  · rw [abs_of_nonneg p] at exact_abs
    norm_num at exact_abs
    omega
  · rw [abs_of_nonpos p] at exact_abs
    norm_num at exact_abs
    omega

private theorem exceptional {n : ℕ} (hn : n = 12)
    (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n)
    (hb : ∀ i j, B i j = 1 ∨ B i j = -1) (hc : ∀ i, B i z = 1)
    (x : Fin n → Bool) (t : Fin n → ℤ)
    (ht : ∀ j, t j = if x j then -1 else 1) (hz : t z = 1)
    (i : Fin n) (h : (∑ j, B i j * t j) = -8 ∨ (∑ j, B i j * t j) = 12) :
    ∃ j : Fin n, x = fun r =>
      if j = z ∨ r = z ∨ r = j then decide (B i r = -1) else decide (B i r = 1) := by
  let A := univ.filter (fun j => B i j * t j = 1)
  have az : z ∈ A := mem_filter.mpr ⟨mem_univ _,by rw [hc,hz,one_mul]⟩
  have count : (∑ j, B i j * t j) = 2*(A.card : ℤ) - n := by
    calc
      _ = ∑ j : Fin n, ((if B i j * t j = 1 then (2:ℤ) else 0) - 1) := by
        apply sum_congr rfl
        intro j _
        rcases hb i j with e|e <;> cases f : x j <;> simp [e,ht,f]
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter]
        simp [A,mul_comm]
  have code (j : Fin n) (hj : ∀ r, r ∈ A ↔ j = z ∨ r = z ∨ r = j) :
      x = fun r => if j = z ∨ r = z ∨ r = j then decide (B i r = -1)
                   else decide (B i r = 1) := by
    funext r
    simp only [← hj]
    rcases hb i r with e|e <;> cases f : x r <;> simp [A,e,ht,f]
  rcases h with h|h
  · have size : A.card = 2 := by omega
    have one : (A.erase z).card = 1 := by rw [card_erase_of_mem az,size]
    obtain ⟨j,hj⟩ := card_eq_one.mp one
    have jne : j ≠ z := (mem_erase.mp (show j ∈ A.erase z by simp [hj])).1
    have e : A = insert z {j} := by rw [← hj,insert_erase az]
    exact ⟨j,code j (by simp [e,jne])⟩
  · have size : A.card = n := by omega
    have e : A = univ := eq_of_subset_of_card_le (subset_univ A) (by simp [size])
    exact ⟨z,code z (by simp [e])⟩

private theorem small {n : ℕ} (k : ℤ) (hk : 0 < k) (hle : k ≤ 3) (hn : (n:ℤ) = 4*k)
    (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n)
    (hb : ∀ i j, B i j = 1 ∨ B i j = -1) (hc : ∀ i, B i z = 1)
    (t : (Fin n → Bool) → Fin n → ℤ) (ht : ∀ x j, t x j = if x j then -1 else 1)
    (E : Finset (Fin n → Bool)) (hz : ∀ x ∈ E, t x z = 1)
    (num : 4*(E.card:ℤ) = 2^n)
    (g : (Fin n → Bool) → Fin n → ℤ)
    (hg : ∀ x ∈ E, B *ᵥ t x = (4:ℤ) • g x)
    (spec : ∀ x ∈ E, (∑ i, g x i) = k ∧ (∑ i, (g x i)^2) = k^2) :
    (∑ x ∈ E, ((∏ i, (2*g x i)) - ∏ i, (2*g x i - 1))) ≠ 0 := by
  let w := fun x => (∏ i, (2*g x i)) - ∏ i, (2*g x i - 1)
  have bound (x) (hx : x ∈ E) := weight k hk hle hn (g x) (spec x hx).1 (spec x hx).2
  change (∑ x ∈ E, w x) ≠ 0
  by_cases low : k ≤ 2
  · have eq : (∑ x ∈ E, w x) = ∑ _ ∈ E, (2*k-1) :=
      sum_congr rfl fun x hx => (bound x hx).1 low
    have pos : 0 < (E.card:ℤ) := by
      have : (0:ℤ) < 2 ^ n := by positivity
      omega
    rw [eq,sum_const,nsmul_eq_mul]
    exact mul_ne_zero pos.ne' (by omega)
  have ek : k = 3 := by omega
  have en : n = 12 := by omega
  let f := fun u : Fin n × Fin n => fun r =>
    if u.2 = z ∨ r = z ∨ r = u.2 then decide (B u.1 r = -1) else decide (B u.1 r = 1)
  let A := univ.image f
  have size : (E.filter (· ∈ A)).card ≤ 144 := by
    have sub : E.filter (· ∈ A) ⊆ A := fun _ h => (mem_filter.mp h).2
    exact (card_le_card sub).trans (card_image_le.trans (by simp [Fintype.card_prod,en]))
  have costs (x) (hx : x ∈ E) : w x ≤ (if x ∈ A then 32 else 0) - 27 := by
    obtain ⟨le,reg⟩ := (bound x hx).2 ek
    split
    · exact le.trans (by decide)
    next h =>
      have good : ∀ i, g x i ≠ -2 ∧ g x i ≠ 3 := by
        intro i
        by_contra he
        have at_i : (∑ j, B i j * t x j) = 4*g x i := congrFun (hg x hx) i
        obtain ⟨j,hj⟩ := exceptional en B z hb hc x (t x) (ht x) (hz x hx) i (by omega)
        exact h (mem_image.mpr ⟨(i,j),mem_univ _,hj.symm⟩)
      exact (reg good).le.trans (by decide)
  have le := sum_le_sum costs
  conv_rhs at le => rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have pow : (2:ℤ)^n = 4096 := by rw [en]; norm_num
  rw [pow] at num
  omega

private theorem pair_exists {n : ℕ} (h : 4 ∣ n) :
    ∃ p : Fin n → Fin n, Function.Involutive p ∧ ∀ i, p i ≠ i := by
  let p := fun i : Fin n =>
    (⟨if i.val < n/2 then i.val + n/2 else i.val - n/2, by split <;> omega⟩ : Fin n)
  refine ⟨p,?_,?_⟩
  · intro i
    apply Fin.ext
    dsimp [p]
    split_ifs <;> omega
  · intro i hi
    have := congrArg Fin.val hi
    dsimp [p] at this
    split_ifs at this <;> omega

private theorem scale {n : ℕ} (f : Fin n → ℤ) :
    (∏ i, 2 * f i) = 2 ^ n * ∏ i, f i := by
  rw [prod_mul_distrib]
  simp

-- Credit: @iKzN, auxiliary lemmas from #402311.
variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)

private theorem local_swap (i j : Fin n) (hne : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    ∃ r : ℤ, (∏ k, B (σ k) k) = B (σ i) i * B (σ j) j * r ∧
      (∏ k, B ((σ * Equiv.swap i j) k) k) = B (σ j) i * B (σ i) j * r := by
  let U := (univ.erase i).erase j
  refine ⟨∏ k ∈ U, B (σ k) k, ?_, ?_⟩
  · rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hne.symm]), mul_assoc]
  · have eq : (∏ k ∈ U, B ((σ * Equiv.swap i j) k) k) = ∏ k ∈ U, B (σ k) k := by
      apply prod_congr rfl
      intro k hk
      obtain ⟨hj, hi, _⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ (univ : Finset (Fin n)) by
        simpa only [U, mem_erase] using hk
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hne.symm]), eq,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, mul_assoc]

private theorem pair_sign (a b c d : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    a * b = c * d ∨ a * b = -(c * d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

/-- Compress an arbitrary set of disjoint pairs, one at a time. -/
private theorem compress (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (p : Fin n → Fin n) (hp : Function.Involutive p)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, i < p i) :
    B.permanent = (2 : ℤ) ^ S.card *
      ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) =>
        ∀ i ∈ S, σ i < σ (p i) ∧
          B (σ i) i * B (σ (p i)) (p i) = B (σ (p i)) i * B (σ i) (p i)),
        ∏ i, B (σ i) i := by
  let ok := fun (σ : Equiv.Perm (Fin n)) (k : Fin n) =>
    σ k < σ (p k) ∧ B (σ k) k * B (σ (p k)) (p k) = B (σ (p k)) k * B (σ k) (p k)
  let F := fun (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) =>
    if ∀ k ∈ s, ok σ k then ∏ k, B (σ k) k else (0 : ℤ)
  rw [sum_filter]
  change B.permanent = 2 ^ S.card * ∑ σ, F S σ
  induction S using Finset.induction_on with
  | empty => simp [F, Matrix.permanent]
  | @insert i s hi ih =>
    have hlt := hS i (mem_insert_self i s)
    have hsub : ∀ k ∈ s, k < p k := fun k hk => hS k (mem_insert_of_mem hk)
    let e : Equiv.Perm (Fin n) := Equiv.swap i (p i)
    have step (σ : Equiv.Perm (Fin n)) :
        F s σ + F s (σ * e) = 2 * (F (insert i s) σ + F (insert i s) (σ * e)) := by
      have prior : (∀ k ∈ s, ok (σ * e) k) ↔ ∀ k ∈ s, ok σ k := by
        apply forall_congr'
        intro k
        apply forall_congr'
        intro hk
        have hkl := hsub k hk
        have ki : k ≠ i := ne_of_mem_of_not_mem hk hi
        have kj : k ≠ p i := by
          intro h
          rw [h, hp i] at hkl
          exact (not_lt_of_ge hlt.le) hkl
        have pi : p k ≠ i := by
          intro h
          apply kj
          rw [← h, hp k]
        have pj : p k ≠ p i := fun h => ki (hp.injective h)
        simp only [ok, e, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ki kj,
          Equiv.swap_apply_of_ne_of_ne pi pj]
      simp only [F, forall_mem_insert, prior]
      by_cases good : ∀ k ∈ s, ok σ k
      · simp only [eq_true good, and_true, if_true]
        obtain ⟨r, hr, hr'⟩ := local_swap B i (p i) hlt.ne σ
        have hrow := σ.injective.ne hlt.ne
        have hsign := pair_sign _ _ _ _ (hs (σ i) i) (hs (σ (p i)) (p i))
          (hs (σ (p i)) i) (hs (σ i) (p i))
        dsimp only [e]
        rw [hr, hr']
        simp only [ok, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        by_cases h : B (σ i) i * B (σ (p i)) (p i) = B (σ (p i)) i * B (σ i) (p i)
        · rcases lt_or_gt_of_ne hrow with hlt' | hlt' <;>
            simp [h, hlt', not_lt_of_ge hlt'.le] <;> ring
        · have hn := hsign.resolve_left h
          simp only [h, Ne.symm h, and_false, if_false]
          rw [hn]
          ring
      · simp [good]
    have eq (t : Finset (Fin n)) : (∑ σ, F t (σ * e)) = ∑ σ, F t σ :=
      (Group.mulRight_bijective e).sum_comp (F t)
    have both := sum_congr (s₁ := univ) rfl (fun σ _ => step σ)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, eq, eq] at both
    have single : (∑ σ, F s σ) = 2 * ∑ σ, F (insert i s) σ := by omega
    rw [ih hsub, single, card_insert_of_notMem hi, pow_succ, mul_assoc]

private theorem weight_sign (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (∏ i ∈ s, B (σ i) i) = 1 ∨ (∏ i ∈ s, B (σ i) i) = -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi]
    rcases hs (σ i) i with h | h <;> rcases ih with g | g <;> simp [h, g]

private theorem imbalance (hs : ∀ i j, B i j = 1 ∨ B i j = -1)
    (C : Finset (Equiv.Perm (Fin n))) :
    (∑ σ ∈ C, ∏ i, B (σ i) i) =
      ((C.filter (fun σ => (∏ i, B (σ i) i) = 1)).card : ℤ) -
      ((C.filter (fun σ => (∏ i, B (σ i) i) = -1)).card : ℤ) := by
  have count (x : ℤ) :
      ((C.filter (fun σ => (∏ i, B (σ i) i) = x)).card : ℤ) =
        ∑ σ ∈ C, if (∏ i, B (σ i) i) = x then (1 : ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count, count, ← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  rcases weight_sign B hs σ univ with h | h <;> simp [h]

def H1 : Prop :=
  ∀ (n : ℕ), Even n → ∀ (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n), (∀ i, B i z = 1) →
    let t := fun (x : Fin n → Bool) (i : Fin n) => if x i then (-1:ℤ) else 1
    let E := univ.filter (fun x : Fin n → Bool => t x z = 1 ∧ (∏ j, t x j) = 1)
    (4:ℤ) * E.card = 2^n ∧
    (2:ℤ)^n * B.permanent = 2 * ∑ x ∈ E,
      ((∏ i, (B *ᵥ t x) i) - ∏ i, ((B *ᵥ t x) i - 2))

def H2 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 0 < k → (n : ℤ) = 4*k →
    ∀ (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n), IsHadamard B →
      (∀ j, B z j = 1) → (∀ i, B i z = 1) →
    let t := fun (x : Fin n → Bool) (i : Fin n) => if x i then (-1:ℤ) else 1
    let E := univ.filter (fun x : Fin n → Bool => t x z = 1 ∧ (∏ j, t x j) = 1)
    ∃ g : (Fin n → Bool) → (Fin n → ℤ), Set.InjOn g ↑E ∧
      (∀ x ∈ E, B *ᵥ t x = (4:ℤ) • g x) ∧
      ∀ v, v ∈ E.image g ↔
      (∑ i, v i) = k ∧ (∑ i, v i ^ 2) = k ^ 2 ∧
        ∀ j, (2*k) ∣ (Bᵀ *ᵥ v) j - k

def H3 : Prop :=
  ∀ (n : ℕ) (k : ℤ), 4 ≤ k → (n : ℤ) = 4*k →
    ∀ (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n), IsHadamard B →
      (∀ j, B z j = 1) → (∀ i, B i z = 1) →
    ∀ D : Finset (Fin n → ℤ), (4:ℤ) * D.card = 2^n → (∀ v, v ∈ D ↔
      (∑ i, v i) = k ∧ (∑ i, v i ^ 2) = k ^ 2 ∧
        ∀ j, (2*k) ∣ (Bᵀ *ᵥ v) j - k) →
      (∑ v ∈ D, ((∏ i, (2 * v i)) - ∏ i, (2 * v i - 1))) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1.H2 := by
  have shell_value (h₁ : H1) (h₂ : H2)
      (n : ℕ) (k : ℤ) (hk : 0 < k) (hn : (n:ℤ) = 4*k)
      (B : Matrix (Fin n) (Fin n) ℤ) (z : Fin n) (hb : IsHadamard B)
      (hr : ∀ j, B z j = 1) (hc : ∀ i, B i z = 1) :
      ∃ D : Finset (Fin n → ℤ), (∀ v, v ∈ D ↔
        (∑ i, v i) = k ∧ (∑ i, v i ^ 2) = k ^ 2 ∧
          ∀ j, (2*k) ∣ (Bᵀ *ᵥ v) j - k) ∧
        (4:ℤ) * D.card = 2^n ∧
        (k ≤ 3 → (∑ v ∈ D, ((∏ i, (2 * v i)) - ∏ i, (2 * v i - 1))) ≠ 0) ∧
        B.permanent = 2 * ∑ v ∈ D, ((∏ i, (2 * v i)) - ∏ i, (2 * v i - 1)) := by
    have hn' : Even n := ⟨n/2,by omega⟩
    let t := fun (x : Fin n → Bool) (i : Fin n) => if x i then (-1:ℤ) else 1
    let E := univ.filter (fun x : Fin n → Bool => t x z = 1 ∧ (∏ j, t x j) = 1)
    obtain ⟨g,inj,hg,im⟩ := h₂ n k hk hn B z hb hr hc
    obtain ⟨num,form⟩ := h₁ n hn' B z hc
    refine ⟨E.image g,im,by rw [card_image_of_injOn inj]; exact num,?_,?_⟩
    · intro low
      rw [sum_image inj]
      apply small k hk low hn B z hb.1 hc t (fun _ _ => rfl) E (fun _ hx => (mem_filter.mp hx).2.1)
        num g hg
      intro x hx
      have e := (im (g x)).mp (mem_image.mpr ⟨x,hx,rfl⟩)
      exact ⟨e.1,e.2.1⟩
    rw [sum_image inj]
    apply mul_left_cancel₀ (show (2:ℤ)^n ≠ 0 by positivity)
    rw [form,mul_left_comm ((2:ℤ)^n) 2]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    have u : B *ᵥ t x = (4:ℤ) • g x := hg x hx
    have a : (∏ i, (B *ᵥ t x) i) = 2 ^ n * ∏ i, (2 * g x i) := by
      rw [← scale (fun i => 2 * g x i)]
      apply prod_congr rfl
      intro i _
      rw [u,Pi.smul_apply,smul_eq_mul]
      ring
    have b : (∏ i, ((B *ᵥ t x) i - 2)) = 2 ^ n * ∏ i, (2 * g x i - 1) := by
      rw [← scale (fun i => 2 * g x i - 1)]
      apply prod_congr rfl
      intro i _
      rw [u,Pi.smul_apply,smul_eq_mul]
      ring
    exact (congrArg₂ (· - ·) a b).trans (mul_sub _ _ _).symm
  intro h₁ h₂ h₃ n hn hd B z hb hr hc
  obtain ⟨p,hp,hpf⟩ := pair_exists hd
  refine ⟨p,hp,hpf,?_⟩
  intro S C eq
  have zero : B.permanent = 0 := by
    rw [compress B hb.1 p hp S (fun i hi => (mem_filter.mp hi).2), imbalance B hb.1]
    rw [eq,sub_self,mul_zero]
  obtain ⟨l,hl⟩ := hd
  have ek : (n:ℤ) = 4*(l:ℤ) := by exact_mod_cast hl
  obtain ⟨D,spec,num,smallCase,e⟩ := shell_value h₁ h₂ n l (by omega) ek B z hb hr hc
  rcases le_or_gt 4 (l:ℤ) with large|low
  · exact (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (h₃ n l large ek B z hb hr hc D num spec))
      (e.symm.trans zero)
  · exact (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (smallCase (by omega))) (e.symm.trans zero)

end OMA.R_minc_wang_nonvanishing_hadamard_permanent_R1_H2_R1
