import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1
import Mathlib

-- Credit: @kumagi
/-!
# Finite approximation by weighted column selection

For background on oblivious rounding for matrix games see Neal Young,
https://arxiv.org/abs/cs/0205036 . Here we work directly with finite
products and sums and keep track of the slack at every choice.

The rows come in opposite pairs. At each step it suffices to satisfy one
weighted average inequality, with slack 1/24. The weights are rational.
Averaging over the columns always gives a choice even with zero slack.
The open issue is producing the choices uniformly in polynomial time.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R3
open Finset

private theorem factor (z : ℚ) (hz : |z| ≤ 1) :
    Real.exp ((z : ℝ)/24 - 1/288) ≤ 1 + (z:ℝ)/24 := by
  have b : |(z:ℝ)| ≤ 1 := by exact_mod_cast hz
  obtain ⟨lo,hi⟩ := abs_le.mp b
  let t := (z:ℝ)/24
  have tl : -(1/24:ℝ) ≤ t := by unfold t; linarith
  have th : t ≤ (1/24:ℝ) := by unfold t; linarith
  have sq : t^2 ≤ 1/576 := by nlinarith
  have a := Real.add_one_le_exp (-(t - 1/288))
  rw [Real.exp_neg] at a
  change Real.exp (t - 1/288) ≤ 1+t
  have b₁ : 1 ≤ (1+t) * (Real.exp (t - 1/288))⁻¹ :=
    le_trans (by nlinarith : 1 ≤ (1+t)*(-(t - 1/288)+1))
      (mul_le_mul_of_nonneg_left a (by linarith))
  rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),one_mul] at b₁
  exact b₁

private theorem product_est (u : ℕ → ℚ) (T : ℕ) (hu : ∀ i < T, |u i| ≤ 1) :
    Real.exp (((∑ i ∈ range T, u i : ℚ) : ℝ)/24 - (T:ℝ)/288) ≤
      ((∏ i ∈ range T, (1 + u i/24) : ℚ) : ℝ) := by
  have e : (((∑ i ∈ range T, u i : ℚ) : ℝ)/24 - (T:ℝ)/288) =
      ∑ i ∈ range T, ((u i : ℝ)/24 - 1/288) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_div]
    push_cast
    ring
  rw [e,Real.exp_sum]
  push_cast
  exact prod_le_prod (fun i _ => (Real.exp_pos _).le)
    (fun i hi => factor _ (hu i (mem_range.mp hi)))

private theorem total_est {X : Type} [Fintype X] (F : X → ℕ → ℚ) (T : ℕ) :
    let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
    (∀ t < T, ∑ x, W x t * F x t ≤ (∑ x, W x t) / 24) →
    (∑ x, W x T) ≤ Fintype.card X * (1 + 1/576 : ℚ)^T := by
  intro W h
  induction T with
  | zero => simp [W]
  | succ t ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h t (by omega)
    have e : ∀ x, W x (t+1) = W x t + W x t * F x t / 24 := by
      intro x
      unfold W
      rw [prod_range_succ]
      ring
    simp_rw [e]
    rw [sum_add_distrib,← sum_div,pow_succ,← mul_assoc]
    linarith

private theorem upper {X : Type} [Fintype X] (n T : ℕ)
    (size : Fintype.card X = 2^(n+1)) (large : 1152*(n+1) ≤ T)
    (F : X → ℕ → ℚ) (b : ∀ x, ∀ i < T, |F x i| ≤ 1) :
    let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
    (∀ t < T, ∑ x, W x t * F x t ≤ (∑ x, W x t) / 24) →
    ∀ x, ∑ i ∈ range T, F x i < (T:ℚ)/6 := by
  intro W h x
  have a : W x T ≤ ∑ y, W y T := by
    apply single_le_sum _ (mem_univ x)
    intro y _
    apply prod_nonneg
    intro i hi
    linarith [(abs_le.mp (b y i (mem_range.mp hi))).1]
  have c : W x T ≤ (2:ℚ)^(n+1)*(1+1/576:ℚ)^T := by
    have u := total_est F T h
    rw [size] at u
    exact a.trans (by exact_mod_cast u)
  have r : ((W x T):ℝ) ≤ (2:ℝ)^(n+1)*(1+1/576:ℝ)^T := by
    have s : ((W x T):ℝ) ≤ ↑((2:ℚ)^(n+1)*(1+1/576:ℚ)^T) := Rat.cast_le.mpr c
    push_cast at s
    exact s
  have m : (2:ℝ)^(n+1)*(1+1/576:ℝ)^T ≤ Real.exp (((n:ℝ)+1) + (T:ℝ)/576) := by
    rw [Real.exp_add,show (n:ℝ)+1 = ↑(n+1:ℕ)*1 by push_cast;ring,
      show (T:ℝ)/576 = ↑T*(1/576:ℝ) by ring,Real.exp_nat_mul,Real.exp_nat_mul]
    gcongr
    · linarith [Real.add_one_le_exp 1]
    · linarith [Real.add_one_le_exp (1/576)]
  have s := Real.exp_le_exp.mp ((product_est (F x) T (b x)).trans (r.trans m))
  have l : (1152:ℝ)*(n+1) ≤ T := by exact_mod_cast large
  have d : (((∑ i ∈ range T, F x i : ℚ) : ℝ)) < (T:ℝ)/6 := by linarith
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast at d ⊢
  exact d

/-- Even the zero-slack choice exists for any weights. -/
theorem average_column {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (B : X → A → ℚ) (center : ∀ x, ∑ a, B x a = 0) (w : X → ℚ) :
    ∃ a, ∑ x, w x * B x a ≤ 0 := by
  by_contra! bad
  have h := sum_pos (s := univ) (fun a _ => bad a) univ_nonempty
  rw [sum_comm] at h
  simp_rw [← mul_sum,center,mul_zero,sum_const_zero] at h
  exact lt_irrefl _ h

theorem history {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (B : X → A → ℚ) (center : ∀ x, ∑ a, B x a = 0) (T : ℕ) :
    ∃ g : ℕ → A, ∀ t < T,
      ∑ x, (∏ i ∈ range t, (1 + B x (g i)/24)) * B x (g t) ≤ 0 := by
  classical
  induction T with
  | zero => exact ⟨fun _ => Classical.arbitrary _,by simp⟩
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨a,ha⟩ := average_column B center
      (fun x => ∏ i ∈ range t, (1 + B x (g i)/24))
    refine ⟨Function.update g t a,?_⟩
    intro j hj
    have e (x : X) : (∏ i ∈ range j, (1 + B x (Function.update g t a i)/24)) =
        ∏ i ∈ range j, (1 + B x (g i)/24) := by
      refine prod_congr rfl ?_
      intro i hi
      rw [Function.update_of_ne (show i ≠ t by have := mem_range.mp hi; omega)]
    simp_rw [e]
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | h
    · simp only [Function.update_self]; exact ha
    · simp only [Function.update_of_ne h.ne]; exact hg j h

private theorem mean_bounds {A : Type} [Fintype A] [Nonempty A] (b : A → Bool) :
    let m := ((univ.filter fun a => b a = true).card : ℚ) / Fintype.card A
    (0 ≤ m ∧ m ≤ 1) ∧ ∑ a, ((if b a then (1:ℚ) else 0) - m) = 0 := by
  intro m
  have hp : (0:ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨by unfold m; positivity,?_⟩,?_⟩
  · apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast card_filter_le _ _ |>.trans (le_of_eq card_univ)
  · rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,sub_eq_zero]
    unfold m
    field_simp

/-- For a fixed finite Boolean matrix there is a common list of columns
of any prescribed length meeting the local inequalities with zero slack. -/
theorem finite_selector {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (b : X → A → Bool) (T : ℕ) :
    let m := fun x => ((univ.filter fun a => b x a = true).card : ℚ) / Fintype.card A
    ∃ g : ℕ → A,
      let F := fun (x : X × Bool) i =>
        (if x.2 then (1:ℚ) else -1) * ((if b x.1 (g i) then 1 else 0) - m x.1)
      let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
      ∀ t < T, ∑ x, W x t * F x t ≤ 0 := by
  intro m
  apply history (fun (x : X × Bool) a =>
    (if x.2 then (1:ℚ) else -1) * ((if b x.1 a then 1 else 0) - m x.1)) _ T
  intro x
  rw [← mul_sum]
  have e : ∑ a, ((if b x.1 a then (1:ℚ) else 0) - m x.1) = 0 := (mean_bounds (b x.1)).2
  rw [e,mul_zero]

/-- A local weighted average bound suffices for simultaneous one-sided
discrepancy of all rows. Include each row and its negative for two sides. -/
def H1 : Prop := ∀ (n T : ℕ), 1152*(n+1) ≤ T →
    ∀ F : ((Fin n → Bool) × Bool) → ℕ → ℚ,
    (∀ x, ∀ i < T, |F x i| ≤ 1) →
    let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
    (∀ t < T, ∑ x, W x t * F x t ≤ (∑ x, W x t) / 24) →
    ∀ x, ∑ i ∈ range T, F x i < (T:ℚ)/6

/-- One weighted inequality at each index. The choices must be generated
uniformly from the unary length and the index. -/
def H2 : Prop := ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    0 < p.natDegree → ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : List Bool × ℕ → List Bool),
    ComplexityTheory.IsPolyTime G ∧ ∀ n : ℕ,
    1152*(n+1) ≤ q.eval n ∧
    (∀ i < q.eval n, (G (List.replicate n false, i)).length = p.eval n) ∧
    let μ := fun x : Fin n → Bool =>
      ((univ.filter fun r : Fin (p.eval n) → Bool =>
        R (List.ofFn x, List.ofFn r) = true).card : ℚ) / (2:ℚ)^(p.eval n)
    let F := fun (x : (Fin n → Bool) × Bool) (i : ℕ) =>
      (if x.2 then (1:ℚ) else -1) *
        ((if R (List.ofFn x.1, G (List.replicate n false, i)) then 1 else 0) - μ x.1)
    let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
    ∀ t < q.eval n, ∑ x, W x t * F x t ≤ (∑ x, W x t) / 24

theorem H1_holds : H1 := by
  intro n T size F b
  exact upper n T (by simp [pow_succ]) size F b

private theorem accuracy (h : H1) (n T : ℕ) (size : 1152*(n+1) ≤ T)
    (B : (Fin n → Bool) → ℕ → Bool) (m : (Fin n → Bool) → ℚ)
    (hm : ∀ x, 0 ≤ m x ∧ m x ≤ 1) :
    let F := fun (x : (Fin n → Bool) × Bool) (i : ℕ) =>
      (if x.2 then (1:ℚ) else -1) * ((if B x.1 i then 1 else 0) - m x.1)
    let W := fun x t => ∏ i ∈ range t, (1 + F x i / 24)
    (∀ t < T, ∑ x, W x t * F x t ≤ (∑ x, W x t) / 24) →
    ∀ x, |(((range T).filter fun i => B x i).card : ℚ) / T - m x| < 1/6 := by
  intro F W good x
  have b (y : (Fin n → Bool) × Bool) (i : ℕ) : |F y i| ≤ 1 := by
    obtain ⟨lo,hi⟩ := hm y.1
    unfold F
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have s := h n T size F (fun y i _ => b y i) good
  have hi := s (x,true)
  have lo := s (x,false)
  simp only [F, Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,sum_neg_distrib] at hi lo
  have eq : ∑ i ∈ range T, ((if B x i then (1:ℚ) else 0) - m x) =
      (((range T).filter fun i => B x i).card : ℚ) - T*m x := by
    rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
      nsmul_eq_mul,mul_one]
  rw [eq] at hi lo
  have pos : (0:ℚ) < T := by exact_mod_cast (show 0 < T by omega)
  rw [abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ pos,sub_lt_iff_lt_add,div_lt_iff₀ pos]
  constructor <;> linarith

/-- A single sample of linear length works simultaneously for every row
of an arbitrary Boolean matrix on n-bit inputs. No efficiency assumption. -/
theorem simultaneous {A : Type} [Fintype A] [Nonempty A] (n T : ℕ)
    (size : 1152*(n+1) ≤ T) (b : (Fin n → Bool) → A → Bool) :
    ∃ g : ℕ → A, ∀ x,
      |(((range T).filter fun i => b x (g i)).card : ℚ)/T -
       ((univ.filter fun a => b x a).card : ℚ) / Fintype.card A| < 1/6 := by
  obtain ⟨g,hg⟩ := finite_selector b T
  let m := fun x => ((univ.filter fun a => b x a).card : ℚ) / Fintype.card A
  let B := fun x i => b x (g i)
  have hm (x) : 0 ≤ m x ∧ m x ≤ 1 := (mean_bounds (b x)).1
  refine ⟨g,accuracy H1_holds n T size B m hm ?_⟩
  intro t ht
  apply (hg t ht).trans
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro x _
  apply prod_nonneg
  intro i _
  obtain ⟨lo,hi⟩ := hm x.1
  dsimp only
  split_ifs <;> linarith

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H2 := by
  intro bound select p R hp hR
  obtain ⟨q,G,hG,hq⟩ := select p R hp hR
  refine ⟨q,G,hG,?_⟩
  intro x
  let n := x.length
  obtain ⟨size,len,localBound⟩ := hq n
  refine ⟨show 0 < q.eval n by omega,len,?_⟩
  let B := fun (z : Fin n → Bool) (i : ℕ) => R (List.ofFn z, G (List.replicate n false,i))
  let m := fun z : Fin n → Bool =>
    ((univ.filter fun r : Fin (p.eval n) → Bool =>
      R (List.ofFn z,List.ofFn r) = true).card : ℚ) / (2:ℚ)^(p.eval n)
  have hm (z) : 0 ≤ m z ∧ m z ≤ 1 := by
    have u := (mean_bounds (fun r : Fin (p.eval n) → Bool => R (List.ofFn z,List.ofFn r))).1
    simpa [m] using u
  have h := accuracy bound n (q.eval n) size B m hm localBound x.get
  unfold B m at h
  rw [List.ofFn_get] at h
  exact h

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R3
