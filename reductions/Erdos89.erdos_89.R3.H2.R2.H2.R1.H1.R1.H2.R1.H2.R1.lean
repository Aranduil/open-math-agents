import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib
section

section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α : Type*} [Fintype α] {f : α → ℝ} {t : ℝ}
-- Sampling
lemma word_product {R : Type*} [CommSemiring R] (p : α → R) (k : ℕ) :
    ∑ w : Fin k → α, ∏ i, p (w i) = (∑ a, p a)^k := by
  simpa using (Fintype.prod_sum (κ := fun _ : Fin k => α) (fun _ x => p x)).symm
lemma exp_moment (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ a, Real.exp (t * f a) ≤ Fintype.card α * Real.exp (t^2) := by
  have h (a : α) : Real.exp (t * f a) ≤ Real.exp (t^2) + t*f a := by
    have ha : |t*f a| ≤ t := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht (hf a)
    have hh := le_abs_self (Real.exp (t*f a) - 1 - t*f a)
    have he := Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h₂
    linarith [Real.add_one_le_exp (t^2)]
  apply (sum_le_sum (s:=univ) (fun a _ => h a)).trans_eq
  simp [sum_add_distrib,← mul_sum,hs]
lemma highWords_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    (((fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)) f k t).card:ℝ) ≤ (Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4) := by
  let u := t / 2
  have h₀ : 0 ≤ u := by unfold u; positivity
  have hm := exp_moment hf hs h₀ (by unfold u; linarith)
  have h₁ (w : Fin k → α) (hw : w ∈ (fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)) f k t) :
      Real.exp (u*(k*t)) ≤ ∏ i, Real.exp (u*f (w i)) := by
    rw [← Real.exp_sum,← mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 h₀)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (u*(k*t)))
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum h₁).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => prod_nonneg
    (fun _ _ => (Real.exp_pos _).le))).trans
  rw [word_product (fun a => Real.exp (u*f a))]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) hm k).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  unfold u
  ring_nf
lemma outliers_bound (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a, f a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    (((fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t < |∑ i, f (w i)|) f k t).card:ℝ) ≤ 2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4)) := by
  have h : (fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t < |∑ i, f (w i)|) f k t ⊆ (fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)) f k t ∪ (fun {α : Type _} [Fintype α] (f : α → ℝ) (k : ℕ) (t : ℝ) => univ.filter fun w : Fin k → α => (k:ℝ) * t ≤ ∑ i, f (w i)) (-f) k t := by
    intro w hw
    have hh := (mem_filter.mp hw).2
    simp only [mem_union,mem_filter,mem_univ,true_and,Pi.neg_apply,sum_neg_distrib]
    rcases lt_abs.mp hh with h|h
    · exact Or.inl h.le
    exact Or.inr (by linarith)
  have he := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card h).trans (card_union_le _ _))
  rw [Nat.cast_add] at he
  apply he.trans
  rw [two_mul]
  exact add_le_add (highWords_bound hf hs ht hu k)
    (highWords_bound (by simpa) (by simp [hs]) ht hu k)
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {α β : Type*} [Fintype α] [Fintype β] {t m : ℝ} {k : ℕ}
variable {f : β → α → ℝ}
-- Empirical
lemma badArgs_sum (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ∑ w : Fin k → α, (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤
      Fintype.card β * (2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4))) := by
  dsimp only
  simp_rw [← sum_boole]
  rw [sum_comm]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact outliers_bound (hf x) (hs x) ht hu k
lemma accurate_card (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 < t) (hu : t ≤ 1) (hm : 0 < m)
    (h : 4 * Fintype.card β * Real.exp (-(k:ℝ)*t^2/4) ≤ t*m) :
    Fintype.card α ^ k ≤ 2 * ((fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) f k t m).card := by
  let S := univ \ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) f k t m
  have h₁ : (S.card:ℝ) * (t*m) ≤ ∑ w : Fin k → α, (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro w hw
    exact le_of_not_ge fun h' => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have he := h₁.trans (badArgs_sum hf hs ht.le hu k)
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card α:ℝ)^k by positivity)
  have h₂ : 2*S.card ≤ Fintype.card α ^ k := by
    suffices (2:ℝ)*S.card ≤ (Fintype.card α:ℝ)^k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
    linarith
  have h₃ : S.card + ((fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) f k t m).card = Fintype.card α ^ k := by
    rw [show S = univ \ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) f k t m by rfl,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
  omega
lemma accurate_error (hf : ∀ x a, |f x a| ≤ 1) (ht : 0 ≤ t)
    {w : Fin k → α} (hw : w ∈ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) f k t m)
    {S : Finset β} (hS : (S.card:ℝ) = m) :
    |∑ x ∈ S, (fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x| ≤ 2*k*t*m := by
  have hba := (mem_filter.mp hw).2
  have he (x : β) : |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x| ≤ (k:ℝ)*t + (if x ∈ (fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |f x (w i)|) 1 (fun _ _ => hf _ _)
    · rename_i h
      rw [add_zero]
      exact le_of_not_gt fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ (fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w) ⊆ (fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hba)
    (Nat.cast_nonneg k)]
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
-- WordShifts
lemma large_fiber {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → β) :
    ∃ y, S.card ≤ (S.filter (fun x => f x = y)).card * Fintype.card β := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun y => (S.filter fun x => f x = y).card) univ_nonempty
  refine ⟨y,?_⟩
  rw [← card_univ]
  exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _ => mem_univ _) _ hy
lemma shifts_of_words (W : Finset (Fin k → A)) (hW : W.Nonempty) :
    ∃ (v : Fin k → A) (_ : v ∈ W) (T : Finset G),
      W.card * Fintype.card G ≤ T.card * Fintype.card G ^ k ∧
      ∀ u ∈ T, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + u := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let S := W ×ˢ (univ : Finset G)
  obtain ⟨y,hy⟩ := large_fiber S f
  let B := S.filter fun z => f z = y
  have he : W.card * Fintype.card G ≤ B.card * Fintype.card G ^ k := by
    simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
  have hp := card_pos.mpr hW
  obtain ⟨⟨v,t⟩,hv⟩ := card_pos.mp
    (Nat.pos_of_mul_pos_right ((show 0 < W.card * Fintype.card G by positivity).trans_le he))
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  let d := fun z : (Fin k → A) × G => t - z.2
  have hinj : Set.InjOn d (↑B : Set ((Fin k → A) × G)) := by
    rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
    have heq : u = u' := sub_right_inj.mp h
    subst u'
    refine Prod.ext ?_ rfl
    change w = w'
    funext i
    apply Subtype.ext
    have e := (mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
    exact add_right_cancel (congrFun e i)
  refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
  intro u hu
  obtain ⟨⟨w,s⟩,hw,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hs⟩ := mem_filter.mp hw
  refine ⟨w,(mem_product.mp hw).1,?_⟩
  intro i
  have h : (w i : G) + s = (v i : G) + t := congrFun (hs.trans ht.symm) i
  change (w i : G) = (v i : G) + (t-s)
  rw [← add_sub_assoc,← h, add_sub_cancel_right]
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
variable {h : G → ℝ}
omit [DecidableEq G] [Fintype G] in
-- AlmostPeriods
lemma centered_sum (ha : A.Nonempty) (h : G → ℝ) (x : G) :
    ∑ a, (fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h x a = 0 := by
  have hp : (A.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ha)).ne'
  simp only [sum_sub_distrib,sum_coe_sort A (fun a => h (x-a)),sum_const,card_univ,
    Fintype.card_coe,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]
omit [DecidableEq G] [Fintype G] in
lemma centered_abs (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : G) (a : A) :
    |(fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h x a| ≤ 1 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have h₀ : (0:ℝ) ≤ ∑ b ∈ A, h (x-b) := sum_nonneg (fun _ _ => (hh _).1)
  have h₁ : (∑ b ∈ A, h (x-b)) / A.card ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    simpa using sum_le_card_nsmul A (fun b => h (x-b)) 1 (fun _ _ => (hh _).2)
  rw [abs_le]
  constructor <;> linarith [(hh (x-(a:G))).1,(hh (x-(a:G))).2,div_nonneg h₀ hp.le]
omit [DecidableEq G] [Fintype G] in
lemma sum_err (A : Finset G) (w : Fin k → A) (h : G → ℝ) (x : G) :
    (∑ a ∈ A, (fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) ((fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h) w (x+a)) =
      (fun {A : Finset G} {k : ℕ} (h : G → ℝ) (w : Fin k → A) (x : G) => ∑ a ∈ A, ∑ i, h (x+a-(w i:G))) h w x - k * (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h x / A.card := by
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,← sum_div,mul_div_assoc]
lemma probe_approx (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (ht : 0 < t)
    {w : Fin k → A} (hw : w ∈ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) ((fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h) k t A.card) (x : G) :
    |(fun {A : Finset G} {k : ℕ} (h : G → ℝ) (w : Fin k → A) (x : G) => ∑ a ∈ A, ∑ i, h (x+a-(w i:G))) h w x - k * (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have hc : ((A.image f).card : ℝ) = A.card := by rw [card_image_of_injective _ hi]
  have h' := accurate_error (centered_abs ha hh) ht.le hw hc
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'
lemma shift_estimate (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hk : 0 < k) (ht : 0 < t) {v w : Fin k → A}
    (hv : v ∈ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) ((fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h) k t A.card)
    (hw : w ∈ (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) ((fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A h) k t A.card)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h x ≤ (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h (x+u) + 4*t*A.card^2 := by
  have h₀ := probe_approx ha hh ht hv x
  have h₁ := probe_approx ha hh ht hw (x+u)
  have h₂ : (fun {A : Finset G} {k : ℕ} (h : G → ℝ) (w : Fin k → A) (x : G) => ∑ a ∈ A, ∑ i, h (x+a-(w i:G))) h w (x+u) = (fun {A : Finset G} {k : ℕ} (h : G → ℝ) (w : Fin k → A) (x : G) => ∑ a ∈ A, ∑ i, h (x+a-(w i:G))) h v x := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he : (k:ℝ) * (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h x / A.card - k * (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A h (x+u) / A.card ≤
      4*k*t*A.card := by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  rw [← sub_div,div_le_iff₀ hp] at he
  apply le_of_mul_le_mul_left _ hk'
  linarith
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
omit [DecidableEq G] in
-- Shifts
lemma Dense.nonempty (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) : A.Nonempty := by
  by_contra! e
  have ha : A.card = 0 := card_eq_zero.mpr e
  rw [ha,Nat.cast_zero,mul_zero] at h
  exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h
omit [DecidableEq G] in
lemma Dense.parameters (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) :
    4 * Fintype.card G * Real.exp (-((↑(1024*l^3 : ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
      1/(8*(l:ℝ)) * A.card := by
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  push_cast
  rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
    Real.exp_neg,← div_eq_mul_inv,one_div,inv_mul_eq_div, div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hq : 32 * l ≤ Real.exp (3 * (l:ℝ)) := by
    have hh : Real.exp (3 * (l:ℝ)) = Real.exp (l:ℝ) ^ 3 := by
      simpa using Real.exp_nat_mul (l:ℝ) 3
    rw [hh]
    have hu : (l:ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp (l:ℝ)]
    apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
    have hx : (32:ℝ) ≤ (l:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  calc
    _ = (32*(l:ℝ)) * Fintype.card G := by ring
    _ ≤ Real.exp (3*(l:ℝ)) * (Real.exp ((l:ℝ)/8) * A.card) :=
      mul_le_mul hq h (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add,mul_comm]
      gcongr
      linarith
omit [DecidableEq G] in
lemma Dense.transfer (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) {w : ℕ} {T : Finset G}
    (hw : A.card ^ (1024*l^3) ≤ 2*w)
    (ht : w * Fintype.card G ≤ T.card * Fintype.card G ^ (1024*l^3)) :
    (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card := by
  let k := 1024*l^3
  have hc : (A.card:ℝ)^k ≤ 2*(w:ℝ) := by unfold k; exact_mod_cast hw
  have ht' : (w:ℝ)*Fintype.card G ≤ T.card*(Fintype.card G:ℝ)^k := by
    unfold k
    exact_mod_cast ht
  have ha := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (Dense.nonempty h))
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₄ : (l:ℝ) ≤ (l:ℝ)^4 := by
    exact le_self_pow₀ (by linarith) (by decide)
  have he : 2 * Real.exp ((l:ℝ) / 8)^k ≤ Real.exp (1024 * (l:ℝ)^4) := by
    rw [← Real.exp_nat_mul]
    have he₀ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold k
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
  calc
    _ ≤ Fintype.card G * (2*(w:ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * ((w:ℝ)*Fintype.card G) := by ring
    _ ≤ 2 * (T.card * (Real.exp ((l:ℝ)/8)*A.card)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
        (by positivity))
    _ = 2 * Real.exp ((l:ℝ) / 8)^k * T.card * (A.card:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
set_option maxHeartbeats 900000 in
lemma Dense.walk (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) {p : G → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ w : Fin l → T, (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A p 0 ≤ (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A p (∑ i, (w i:G)) + (A.card:ℝ)^2/2 := by
  let t : ℝ := 1/(8*(l:ℝ))
  let k := 1024*l^3
  let W := (fun {α β : Type _} [Fintype α] [Fintype β] (f : β → α → ℝ) (k : ℕ) (t m : ℝ) => univ.filter fun w : Fin k → α => (((fun {α β : Type _} [Fintype β] {k : ℕ} (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) => univ.filter fun x => (k:ℝ)*t < |(fun {α β : Type _} {k : ℕ} (f : β → α → ℝ) (w : Fin k → α) (x : β) => ∑ i, f x (w i)) f w x|) f t w).card:ℝ) ≤ t*m) ((fun (A : Finset G) (h : G → ℝ) (x : G) (a : A) => h (x-(a:G)) - (∑ b ∈ A, h (x-b)) / A.card) A p) k t A.card
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < l := by omega
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hk : 0 < k := by unfold k; positivity
  have ha := card_pos.mpr (Dense.nonempty h)
  have hw : A.card^k ≤ 2 * W.card := by
    have normed := accurate_card (α:=↥A) (β:=G) (k:=k) (t:=t) (m:=(A.card:ℝ))
      (f:=fun (x:G) (a:A) => p (x-(a:G)) - (∑ b ∈ A, p (x-b)) / A.card)
      (centered_abs (Dense.nonempty h) hp) (centered_sum (Dense.nonempty h) p)
      ht hu (Nat.cast_pos.mpr ha) (Dense.parameters h hl)
    rw [Fintype.card_coe] at normed
    exact normed
  have hw' : 0 < W.card := Nat.pos_of_mul_pos_left ((by positivity : 0 < A.card^k).trans_le hw)
  obtain ⟨v,hv,T,hT,hsh⟩ := shifts_of_words W (card_pos.mp hw')
  refine ⟨T, (Dense.transfer h) hl hw hT,?_⟩
  intro w
  have he (s : Finset (Fin l)) : (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A p 0 ≤
      (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A p (∑ i ∈ s, (w i:G)) + s.card * (4*t*A.card^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨u,hu',he⟩ := hsh (w i) (w i).property
      have hh := shift_estimate (Dense.nonempty h) hp hk ht hv hu' he (∑ j ∈ s, (w j:G))
      rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith only [ih,hh]
  have e := he univ
  rw [card_univ,Fintype.card_fin] at e
  apply e.trans_eq
  congr 1
  unfold t
  field_simp
  ring
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Frequencies
lemma charSum_le (A : Finset G) (χ : AddChar G ℂ) : ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ≤ A.card := by
  apply (norm_sum_le _ _).trans
  simp [AddChar.norm_apply]
omit [DecidableEq G] in
lemma charSum_sq (A : Finset G) (χ : AddChar G ℂ) :
    (↑(‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2) : ℂ) = ∑ a ∈ A, ∑ b ∈ A, χ (a-b) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  rw [sum_comm]
lemma charSum_energy (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2 = Fintype.card G * (A.card:ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [charSum_sq]
  rw [sum_comm]
  have h (a : G) (ha : a ∈ A) :
      (∑ χ : AddChar G ℂ, ∑ b ∈ A, χ (a-b)) = (Fintype.card G:ℂ) := by
    rw [sum_comm]
    simp [AddChar.sum_apply_eq_ite,sub_eq_zero,ha]
  rw [sum_congr rfl h]
  simp [mul_comm]
omit [Fintype G] in
lemma test_zero (A : Finset G) : (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) 0 = (A.card:ℝ)^2 := by
  dsimp only
  have h (a : G) (ha : a ∈ A) : (∑ b ∈ A, (fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A) (0+a-b)) = A.card := by
    have he (b : G) (hb : b ∈ A) : (fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A) (0+a-b) = 1 := by
      dsimp only
      rw [zero_add,if_pos (mem_sub.mpr ⟨a,ha,b,hb,rfl⟩)]
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl h]
  simp [sq]
lemma test_expand (D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * (fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D x =
      ∑ χ : AddChar G ℂ, χ x * conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) D χ) := by
  simp only [map_sum,mul_sum,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg]
  rw [sum_comm]
  by_cases hx : x ∈ D <;> simp [AddChar.sum_apply_eq_ite,sub_eq_zero,hx]
lemma correlate_expand (A D : Finset G) (x : G) :
    (Fintype.card G:ℂ) * (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) x =
      ∑ χ : AddChar G ℂ, χ x * (fun (A D : Finset G) (χ : AddChar G ℂ) => ((‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2:ℝ) : ℂ) * conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) D χ)) A D χ := by
  simp only [Complex.ofReal_sum,mul_sum,test_expand,charSum_sq,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro χ _
  rw [add_sub_assoc,AddChar.map_add_eq_mul,mul_assoc]
lemma coeff_sum (A D : Finset G) :
    ∑ χ : AddChar G ℂ, ‖(fun (A D : Finset G) (χ : AddChar G ℂ) => ((‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2:ℝ) : ℂ) * conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) D χ)) A D χ‖ ≤
      (Fintype.card G:ℝ) * A.card * Fintype.card G := by
  rw [← charSum_energy,sum_mul]
  apply sum_le_sum
  intro χ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left ((charSum_le D χ).trans
    (Nat.cast_le.mpr (card_le_univ _))) (sq_nonneg _)
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [Fintype G] [DecidableEq G] in
-- Spectrum
lemma apply_sum {ι : Type*} (s : Finset ι) (w : ι → G) (χ : AddChar G ℂ) :
    χ (∑ i ∈ s, w i) = ∏ i ∈ s, χ (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
omit [Fintype G] [DecidableEq G] in
lemma walk_char (T : Finset G) (l : ℕ) (χ : AddChar G ℂ) :
    (∑ w : Fin l → T, χ ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w)) = (fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ ^ l := by
  simp only [apply_sum]
  rw [word_product (fun a : T => χ (a:G)),sum_coe_sort]

omit [DecidableEq G] in
lemma walk_factor (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
    (χ : AddChar G ℂ) :
    ‖(χ x - 1) * (fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ ^ l‖ ≤ Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l := by
  rw [norm_mul,norm_pow]
  by_cases h : χ ∈ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T
  · exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (charSum_le T χ) _)
      (by positivity) (by positivity)
  have hh : ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖ ≤ (T.card:ℝ)/2 := by
    simp only [mem_filter,mem_univ,true_and,not_le] at h
    linarith
  have h₂ : ‖χ x - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
  apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
    (by positivity) (by positivity)).trans
  rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : (2:ℝ)⁻¹ ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:= (2:ℝ))
    ·
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [show (64:ℝ) ≤ l by exact_mod_cast hl]
lemma walk_expand (A D T : Finset G) (l : ℕ) (x : G) :
    (Fintype.card G:ℂ) * (fun (A D T : Finset G) (l : ℕ) (x : G) => ∑ w : Fin l → T, ((fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) (x+(fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) - (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w))) A D T l x =
    ∑ χ : AddChar G ℂ, (χ x-1) * (fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ ^ l * (fun (A D : Finset G) (χ : AddChar G ℂ) => ((‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2:ℝ) : ℂ) * conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) D χ)) A D χ := by
  let F (x:G) : ℝ := ∑ a ∈ A, ∑ b ∈ A, if x+a-b ∈ D then 1 else 0
  have ex (x:G) : (Fintype.card G:ℂ) * F x = ∑ χ : AddChar G ℂ, χ x * (fun (A D : Finset G) (χ : AddChar G ℂ) => ((‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) A χ‖ ^ 2:ℝ) : ℂ) * conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) D χ)) A D χ := correlate_expand A D x
  change (Fintype.card G:ℂ) * ((∑ w : Fin l → T, (F (x + ∑ i, (w i:G)) - F (∑ i, (w i:G)))):ℝ) = _
  simp only [Complex.ofReal_sum,Complex.ofReal_sub,mul_sum,mul_sub,
    ex,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [← walk_char]
  simp only [mul_sum,sum_mul,AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro w _
  ring
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
-- SpectrumControl
lemma walk_bound (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D : Finset G) :
    |(fun (A D T : Finset G) (l : ℕ) (x : G) => ∑ w : Fin l → T, ((fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) (x+(fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) - (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w))) A D T l x| ≤ (T.card:ℝ)^l * ((A.card:ℝ)^2 / 4) := by
  have h₀ : ‖(Fintype.card G:ℂ) * (fun (A D T : Finset G) (l : ℕ) (x : G) => ∑ w : Fin l → T, ((fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) (x+(fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) - (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) D) ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w))) A D T l x‖ ≤
      Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l * ((Fintype.card G:ℝ) * A.card * Fintype.card G) := by
    rw [walk_expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum A D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (walk_factor hl hx χ) (norm_nonneg _)
  have h₁ : Real.exp (-(l:ℝ)/4) * Fintype.card G ≤ (A.card:ℝ)/4 := by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring, Real.exp_neg,
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ) ≤ l by exact_mod_cast hl]
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]
lemma pos_summand {ι : Type*} {S : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ S, f i) : ∃ i ∈ S, 0 < f i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')
omit [Fintype G] in
lemma correlate_support {x : G} (h : 0 < (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) x) :
    x ∈ 2 • A - 2 • A := by
  obtain ⟨a,ha,h⟩ := pos_summand h
  obtain ⟨b,hb,h⟩ := pos_summand h
  have hx : x + a - b ∈ A-A := by
    by_contra hn
    simp [hn] at h
  obtain ⟨c,hc,d,hd,e⟩ := mem_sub.mp hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)+b-a by abel,e]; abel⟩
omit [Fintype G] in
lemma cancel_walk {x u : G} (h : 0 < (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) u)
    (h' : 0 < (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) (x+u)) :
    x ∈ 4 • A - 4 • A := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (correlate_support h)
  obtain ⟨c,hc,d,hd,hf⟩ := mem_sub.mp (correlate_support h')
  rw [show 4 • A = 2 • A + 2 • A by rw [← add_nsmul]]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)-(a-b) by abel,hf,he]; abel⟩
lemma Dense.spectrum (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ x, (∀ χ ∈ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) → x ∈ 4 • A - 4 • A := by
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr (Dense.nonempty h))
  obtain ⟨T,hT,hw⟩ := (Dense.walk h) hl (p := (fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) (by intro x; dsimp only; split <;> norm_num)
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  refine ⟨T,hT,?_⟩
  intro x hx
  by_contra he
  have h₀ := (abs_le.mp (walk_bound h hl hx (A-A))).1
  have h₁ (w : Fin l → T) :
      (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) (x+(fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) - (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) ≤
        -((A.card:ℝ)^2/2) := by
    have hu := hw w
    rw [test_zero] at hu
    have hp : (A.card:ℝ)^2 ≤ (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) ((fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) + (A.card:ℝ)^2/2 := hu
    have hq : (fun (A : Finset G) (h : G → ℝ) (x : G) => ∑ a ∈ A, ∑ b ∈ A, h (x+a-b)) A ((fun (D : Finset G) (x : G) => (if x ∈ D then 1 else 0 : ℝ)) (A-A)) (x+(fun {T : Finset G} {l : ℕ} (w : Fin l → T) => ∑ i, (w i:G)) w) ≤ 0 :=
      le_of_not_gt fun hz => he (cancel_walk (by nlinarith) hz)
    linarith
  have h₂ := sum_le_sum (s:=univ) (fun w _ => h₁ w)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow] at h₂
  dsimp only at h₀
  linarith [show 0 < (T.card:ℝ)^l * (A.card:ℝ)^2 by positivity]
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Riesz
lemma eval_orth {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (z : ι → ℂ)
    (hf : Set.InjOn f (↑s : Set ι)) :
    (∑ x, ‖∑ i ∈ s, z i * f i x‖^2) = (Fintype.card G:ℝ) * ∑ i ∈ s, ‖z i‖^2 := by
  have hh (i : ι) (hi : i ∈ s) :
      (∑ j ∈ s, ∑ x, z i * f i x * conj (z j * f j x)) =
        (Fintype.card G:ℂ) * (‖z i‖^2:ℝ) := by
    rw [sum_eq_single_of_mem i hi]
    · have he (x : G) : z i * f i x * conj (z i * f i x) = (↑(‖z i‖^2) : ℂ) := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_congr rfl (fun x _ => he x),sum_const,card_univ,nsmul_eq_mul]
    · intro j hj hji
      have hz : f i / f j ≠ 1 := div_ne_one.mpr fun e => hji (hf hj hi e.symm)
      have he (x : G) :
          z i * f i x * conj (z j * f j x) = (z i * conj (z j)) * (f i / f j) x := by
        rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
        ring
      rw [sum_congr rfl (fun x _ => he x),← mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
  conv_lhs =>
    arg 2
    ext x
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
    simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,hh i hi]
omit [DecidableEq G] in
lemma riesz_energy {S : Finset (AddChar G ℂ)} (z : AddChar G ℂ → ℂ)
    (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
    ∑ x, ‖(fun (S : Finset (AddChar G ℂ)) (z : AddChar G ℂ → ℂ) (x : G) => ∏ χ ∈ S, (1 + z χ * χ x)) S z x‖^2 = (Fintype.card G:ℝ) * ∏ χ ∈ S, (1+‖z χ‖^2) := by
  have h : Set.InjOn (fun t : Finset (AddChar G ℂ) => ∏ χ ∈ t, χ) (↑S.powerset) := by
    intro x hx y hy he
    exact hs (show (↑x : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hx)
      (show (↑y : Set (AddChar G ℂ)) ⊆ S from mem_powerset.mp hy) he
  have e := eval_orth S.powerset _ (fun t => ∏ χ ∈ t, z χ) h
  simp only [prod_one_add,prod_mul_distrib]
  simpa only [AddChar.prod_apply,norm_prod,prod_pow] using e
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Tilt
lemma tilt_norm (hT : T.Nonempty) (χ : AddChar G ℂ) : ‖(fun (T : Finset G) (χ : AddChar G ℂ) => conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ) / (32 * (T.card:ℂ))) T χ‖ ≤ 1/32 := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  rw [norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith [charSum_le T χ]
omit [DecidableEq G] in
lemma tilt_sum (hT : T.Nonempty) {χ : AddChar G ℂ} (hχ : χ ∈ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T) :
    (T.card:ℝ)/128 ≤ ∑ x ∈ T, (fun (T : Finset G) (χ : AddChar G ℂ) (x : G) => 2 * ((fun (T : Finset G) (χ : AddChar G ℂ) => conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ) / (32 * (T.card:ℂ))) T χ * χ x).re - 1/128) T χ x := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ : (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖ := (mem_filter.mp hχ).2
  have h₂ := pow_le_pow_left₀ ht.le h₁ 2
  have h₃ : (T.card:ℝ)/128 ≤ ((fun (T : Finset G) (χ : AddChar G ℂ) => conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ) / (32 * (T.card:ℂ))) T χ * (fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ).re := by
    rw [div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h₀ : (32:ℂ)*T.card = ↑((32:ℝ)*T.card) := by push_cast; rfl
    rw [h₀,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
    linarith
  dsimp only
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← mul_sum,sum_const,nsmul_eq_mul]
  dsimp only at h₃
  linarith
lemma tilt_exp {z : ℂ} (h : ‖z‖ ≤ 1/32) :
    Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2 := by
  have hh := (Complex.abs_re_le_norm z).trans h
  let x := 2*z.re-1/128
  have h' : |x| ≤ 9/128 := by
    unfold x
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hs := pow_le_pow_left₀ (abs_nonneg x) h' 2
  rw [sq_abs] at hs
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
  change Real.exp x ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im]
  unfold x at *
  nlinarith [sq_nonneg z.im]
lemma exp_sum_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : S.card * c ≤ ∑ i ∈ S, f i) :
    S.card * Real.exp c ≤ ∑ i ∈ S, Real.exp (f i) := by
  have h₀ (i : ι) : Real.exp c * ((f i - c) + 1) ≤ Real.exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
    rw [← Real.exp_add,add_sub_cancel]
  apply le_trans _ (sum_le_sum fun i _ => h₀ i)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
omit [DecidableEq G] in
lemma riesz_lower (hT : T.Nonempty) {S : Finset (AddChar G ℂ)} (hs : S ⊆ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤ ∑ x ∈ T, ‖(fun (S : Finset (AddChar G ℂ)) (z : AddChar G ℂ → ℂ) (x : G) => ∏ χ ∈ S, (1 + z χ * χ x)) S ((fun (T : Finset G) (χ : AddChar G ℂ) => conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ) / (32 * (T.card:ℂ))) T) x‖^2 := by
  apply le_trans (b := ∑ x ∈ T, Real.exp (∑ χ ∈ S, (fun (T : Finset G) (χ : AddChar G ℂ) (x : G) => 2 * ((fun (T : Finset G) (χ : AddChar G ℂ) => conj ((fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ) / (32 * (T.card:ℂ))) T χ * χ x).re - 1/128) T χ x))
  · apply exp_sum_lower
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s:=S) (fun χ h => tilt_sum hT (hs h)))
    rw [sum_const,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  apply sum_le_sum
  intro x _
  rw [Real.exp_sum,norm_prod,← prod_pow]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro χ _
  exact tilt_exp (by rw [norm_mul,AddChar.norm_apply,mul_one]; exact tilt_norm hT χ)
end Erdos89.Additive
end
end
section
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}
open scoped ComplexConjugate
variable {T D : Finset G}
omit [DecidableEq G] in
-- Chang
lemma dissociated_bound {S : Finset (AddChar G ℂ)} (hT : T.Nonempty) (hs : S ⊆ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T)
    (h : MulDissociated (↑S : Set (AddChar G ℂ))) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤
      Fintype.card G * Real.exp ((S.card:ℝ)/1024) := by
  apply (riesz_lower hT hs).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
  rw [riesz_energy _ h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.prod_one_add_le_exp_sum S (fun _ => sq_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans (b := ∑ _ ∈ S, (1:ℝ)/1024)
  · exact sum_le_sum fun χ _ => (pow_le_pow_left₀ (norm_nonneg _) (tilt_norm hT χ) 2).trans_eq
      (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)
omit [DecidableEq G] in
lemma chang (hT : (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T ⊆ S.mulSpan := by
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  have h (S : Finset (AddChar G ℂ)) (hS : S ⊆ (fun (T : Finset G) => (univ.filter fun χ : AddChar G ℂ => (T.card:ℝ) ≤ 2 * ‖(fun (A : Finset G) (χ : AddChar G ℂ) => ∑ a ∈ A, χ a) T χ‖)) T) (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
      S.card ≤ 262144 * l^4 := by
    have ha := dissociated_bound (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
    have hb := ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
    rw [mul_comm _ (T.card:ℝ),mul_assoc,← Real.exp_add] at hb
    have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
    have hh : (S.card:ℝ) ≤ 262144 * (l:ℝ)^4 := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    exact_mod_cast hh
  obtain ⟨S,_,hs,hh⟩ := exists_subset_mulSpan_card_le_of_forall_mulDissociated h
  exact ⟨S,hs,hh⟩
omit [DecidableEq G] in
lemma prod_close {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (x : G) :
    ‖(∏ i ∈ s, f i) x - 1‖ ≤ ∑ i ∈ s, ‖f i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
    let y := (∏ j ∈ s, f j) x
    have he : f i x * y - 1 = (f i x-1)*y+(y-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
    exact add_le_add le_rfl ih
omit [DecidableEq G] in
lemma span_close {S : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} (h : χ ∈ S.mulSpan) (x : G) :
    ‖χ x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := by
  obtain ⟨ε,hε,rfl⟩ := mem_mulSpan.mp h
  apply (prod_close S (fun i => i ^ ε i) x).trans
  apply sum_le_sum
  intro i _
  rw [AddChar.zpow_apply]
  rcases hε i with hh | hh | hh
  · rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,← Complex.norm_conj (i x-1),map_sub,map_one]
  · rw [hh,zpow_zero,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hh,zpow_one]
lemma Dense.bohr (h : ((Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card)) (hl : 64 ≤ l) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧
      ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ 4 • A - 4 • A := by
  obtain ⟨T,hT,hx⟩ := (Dense.spectrum h) hl
  obtain ⟨S,hs,he⟩ := chang hT
  exact ⟨S,hs,fun x h => hx x (fun _ hχ => (span_close (he hχ) x).trans h)⟩
end Erdos89.Additive
end
end
end
section

open Finset Polynomial
open scoped Classical ComplexConjugate InnerProductSpace

namespace Erdos89.BeckPure

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma rich_lines {P : Finset ℂ} {f : ℂ → ℂ} {t m : ℕ}
    (hp : P.Nonempty) (ht : 0 < t) (U : Finset (ℂ × ℂ))
    (hu : ∀ g ∈ U, 8*t ≤ (P.filter fun x => g.1*x+g.2 = f x).card)
    (hm : ∀ g ∈ U, (P.filter fun x => g.1*x+g.2 = f x).card ≤ m) :
    (∑ g ∈ U, ((P.filter fun x => g.1*x+g.2 = f x).card:ℝ)^2) ≤
      192 * P.card^2 / t + m * ((P.card:ℝ)*t) := by
  classical
  let act (g : (ℂ × ℂ)) (z : ℂ) : ℂ := g.1 * z + g.2

  have motion_eq_of_agree {g h : (ℂ × ℂ)} {x y : ℂ} (hxy : x ≠ y)
      (hx : act g x = act h x) (hy : act g y = act h y) : g = h := by
    have du : g.1 = h.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
      rw [mul_sub,mul_sub]
      unfold act at hx hy
      linear_combination hx - hy
    have dv : g.2 = h.2 := by
      unfold act at hx
      rw [du] at hx
      exact add_left_cancel hx
    cases g
    cases h
    exact Prod.ext du dv

  have det_update {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (x : V) (f : V →ₗ[ℂ] ℂ) :
      LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
    let b := Module.finBasis ℂ V
    let u := fun i => b.repr x i
    let v := fun i => f (b i)
    have he : LinearMap.toMatrix b b (f.smulRight x) =
        Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
      ext i j
      simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
    have h : v ⬝ᵥ u = f x := by
      have h' := congrArg f (b.sum_repr x)
      rw [map_sum] at h'
      simpa [v,u,dotProduct,mul_comm] using h'
    rw [← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
      Matrix.det_one_add_replicateCol_mul_replicateRow,h]

  let shrink {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) : V →ₗ[ℂ] V := LinearMap.id +
    (innerₛₗ ℂ x).smulRight ((-1/2 : ℂ) • x)

  have det_shrink {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {x : V} (hx : ‖x‖ = 1) :
      LinearMap.det (shrink x) = 1/2 := by
    unfold shrink
    rw [det_update,map_smul,smul_eq_mul]
    change 1 + -1 / 2 * inner ℂ x x = (1:ℂ) / 2
    rw [inner_self_eq_norm_sq_to_K,hx]
    norm_num

  have shrink_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : V} (hx : ‖x‖ = 1) (y : V) :
      ‖shrink x y‖^2 = ‖y‖^2 - 3/4 * ‖inner ℂ x y‖^2 := by
    have he : shrink x y = y - (inner ℂ x y / 2) • x := by
      change y + inner ℂ x y • ((-1/2:ℂ) • x) = _
      rw [smul_smul,sub_eq_add_neg,← neg_smul,show inner ℂ x y * (-1/2) =
        -(inner ℂ x y/2) by ring]
    rw [he,norm_sub_sq (𝕜:=ℂ),inner_smul_right,← inner_conj_symm y x,norm_smul,hx,mul_one,
      div_mul_eq_mul_div,RCLike.mul_conj,norm_div]
    simp [← Complex.ofReal_pow]
    ring

  let rescale (d : ℕ) : ℝ := 2 ^ ((d:ℝ)⁻¹)

  have rescale_one (d : ℕ) : 1 ≤ rescale d :=
    Real.one_le_rpow (by norm_num) (by positivity)

  let step {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x : V) : V →ₗ[ℂ] V := (rescale (Module.finrank ℂ V) : ℂ) • shrink x

  have step_det {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {x : V} (hx : ‖x‖ = 1) (hd : 0 < Module.finrank ℂ V) :
      LinearMap.det (step x) = 1 := by
    unfold step
    rw [LinearMap.det_smul,det_shrink hx,← Complex.ofReal_pow]
    unfold rescale
    rw [Real.rpow_inv_natCast_pow (by norm_num) hd.ne']
    norm_num

  let direction {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (y : V) := ((‖y‖:ℂ)⁻¹) • y

  have norm_direction {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {y : V} (hy : 1 ≤ ‖y‖) : ‖direction y‖ = 1 := by
    unfold direction
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (one_pos.trans_le hy).ne']

  let cost {V : Type} [NormedAddCommGroup V] (y : V) := Real.log (1 + ‖y‖^2)

  have cost_nonneg {V : Type} [NormedAddCommGroup V] (y : V) : 0 ≤ cost y :=
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))

  have shrink_cost {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : V} (hx : ‖x‖ = 1) (y : V) :
      cost (shrink x y) - cost y ≤
        -(if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
    unfold cost
    rw [← Real.log_div (by positivity) (by positivity)]
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [shrink_norm hx,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    split
    · rename_i hy
      have hy' := one_pos.trans_le hy
      unfold direction
      rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _)]
      field_simp
      nlinarith only [sq_nonneg ‖inner ℂ x y‖,
        mul_nonneg (show 0 ≤ ‖y‖^2-1 by nlinarith) (sq_nonneg ‖inner ℂ x y‖)]
    · linarith [sq_nonneg ‖inner ℂ x y‖]

  have step_cost {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x : V} (hx : ‖x‖ = 1) (y : V) :
      cost (step x y) - cost y ≤ 2 / (Module.finrank ℂ V:ℝ) -
        (if 1 ≤ ‖y‖ then ‖inner ℂ x (direction y)‖^2 else 0)/4 := by
    let d := Module.finrank ℂ V
    have r := rescale_one d
    have hr := one_pos.trans_le r
    have hh : cost (step x y) ≤ 2/(d:ℝ) + cost (shrink x y) := by
      have h₁ : 1 + ‖step x y‖^2 ≤ (rescale d)^2 * (1 + ‖shrink x y‖^2) := by
        unfold step
        rw [LinearMap.smul_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le,
          mul_pow]
        nlinarith
      unfold cost
      apply (Real.log_le_log (by positivity) h₁).trans
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      unfold rescale
      rw [Real.log_rpow (by norm_num)]
      apply add_le_add _ le_rfl
      push_cast
      rw [div_eq_mul_inv]
      nlinarith [Real.log_two_lt_d9,inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) d)]
    unfold d at hh
    linarith only [hh,shrink_cost hx y]

  have bounded_in_span {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : Set V} {x : V} (h : x ∈ Submodule.span ℂ S) :
      ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R := by
    induction h using Submodule.span_induction with
    | mem x hx => exact ⟨1,fun _ ha => ha x hx⟩
    | zero => exact ⟨0,fun _ _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      refine ⟨a+b,fun A hA => ?_⟩
      rw [map_add]
      exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
    | smul c x _ hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨‖c‖*a,fun A hA => ?_⟩
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)

  have det_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (S : Set V) :
      ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, (∀ y ∈ S, ‖A y‖ ≤ 1) → Submodule.span ℂ S = ⊤ →
      ‖LinearMap.det A‖ ≤ R := by
    by_cases hs : Submodule.span ℂ S = ⊤
    · let b := stdOrthonormalBasis ℂ V
      have h (i) : b i ∈ Submodule.span ℂ S := by rw [hs]; exact Submodule.mem_top
      choose f hf using fun i => bounded_in_span (h i)
      obtain ⟨R,hR⟩ := Finite.exists_le f
      refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
        (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
      rw [← LinearMap.det_toMatrix b.toBasis]
      apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
      intro i j
      rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
      change ‖inner ℂ (b i) (A (b j))‖ ≤ R
      apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
      rw [b.norm_eq_one,one_mul]
      exact (hf j A ha).trans (hR j)
    · exact ⟨0,fun _ _ h => (hs h).elim⟩

  have exceptional_bound {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ι : Type} (P : Finset ι) (v : ι → V) :
      ∃ R : ℝ, ∀ A : V →ₗ[ℂ] V, R < ‖LinearMap.det A‖ →
      Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖) : Set ι)) ≠ ⊤ := by
    choose f hf using (fun Q : ↥P.powerset => det_bound (v '' (Q.val : Set ι)))
    obtain ⟨R,hR⟩ := Finite.exists_le f
    refine ⟨R,?_⟩
    intro A ha hs
    let Q : ↥P.powerset := ⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
    apply ha.not_ge
    apply le_trans _ (hR Q)
    apply hf Q A _ hs
    rintro _ ⟨i,hi,rfl⟩
    exact le_of_not_ge (mem_filter.mp hi).2

  have radial {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ι : Type} (P : Finset ι) (v : ι → V) (hd : 0 < Module.finrank ℂ V)
      (hp : P.Nonempty) :
      ∃ (A : V →ₗ[ℂ] V) (G : Finset ι), G ⊆ P ∧
        Submodule.span ℂ (v '' (↑(P \ G) : Set ι)) ≠ ⊤ ∧
        (∀ i ∈ G, ‖direction (A (v i))‖ = 1) ∧
        ∀ x : V, ‖x‖ = 1 → (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2) ≤
          12 * P.card / (Module.finrank ℂ V : ℝ) := by
    let d := Module.finrank ℂ V
    obtain ⟨R,hR⟩ := exceptional_bound P v
    let Φ (A : V →ₗ[ℂ] V) := ∑ i ∈ P, cost (A (v i))
    let S := Φ '' {A | R < ‖LinearMap.det A‖}
    have he : S.Nonempty := by
      let r := max R 1 + 1
      have hr : 1 ≤ r := by unfold r; linarith [le_max_right R 1]
      refine ⟨_,⟨(r:ℂ) • LinearMap.id,?_,rfl⟩⟩
      change R < ‖LinearMap.det ((r:ℂ) • LinearMap.id : V →ₗ[ℂ] V)‖
      rw [LinearMap.det_smul,LinearMap.det_id,mul_one,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hr)]
      have hr' : R < r := by unfold r; linarith [le_max_left R 1]
      exact hr'.trans_le (by simpa using pow_le_pow_right₀ hr (show 1 ≤ Module.finrank ℂ V from hd))
    have hb : BddBelow S := by
      refine ⟨0,?_⟩
      rintro _ ⟨A,_,rfl⟩
      exact sum_nonneg (fun i _ => cost_nonneg _)
    have hε : 0 < (P.card:ℝ) / d := div_pos (Nat.cast_pos.mpr (card_pos.mpr hp)) (Nat.cast_pos.mpr hd)
    obtain ⟨_,⟨A,ha,rfl⟩,hA⟩ := exists_lt_of_csInf_lt he (lt_add_of_pos_right _ hε)
    let G := P.filter fun i => 1 ≤ ‖A (v i)‖
    refine ⟨A,G,filter_subset ..,?_,fun _ hi => norm_direction (mem_filter.mp hi).2,?_⟩
    · have h : P \ G = P.filter fun i => ¬1 ≤ ‖A (v i)‖ := by
        ext i
        simp [G]
        tauto
      rw [h]
      exact hR A ha
    intro x hx
    let B := (step x).comp A
    have hB : sInf S ≤ Φ B := by
      apply csInf_le hb
      refine ⟨B,?_,rfl⟩
      change R < ‖LinearMap.det ((step x).comp A)‖
      rw [LinearMap.det_comp,step_det hx hd,one_mul]
      exact ha
    have hh := sum_le_sum (s:=P) (fun i _ => step_cost hx (A (v i)))
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_div,← sum_filter] at hh
    change Φ B - Φ A ≤ (P.card:ℝ)*(2/d) -
      (∑ i ∈ G, ‖inner ℂ x (direction (A (v i)))‖^2)/4 at hh
    change _ ≤ 12 * P.card / (d:ℝ)
    simp only [div_eq_mul_inv] at hA hh ⊢
    linarith only [hh,hA,hB]

  let frame {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (x : V) : V :=
    ∑ i ∈ S, inner ℂ (v i) x • v i

  have mul_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (x y : V) : inner ℂ x y * inner ℂ y x = (‖inner ℂ x y‖:ℂ)^2 := by
    rw [← inner_conj_symm y x,RCLike.mul_conj]
    rfl

  have frame_diag {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (x : V) :
      ‖inner ℂ (frame S v x) x‖ = ∑ i ∈ S, ‖inner ℂ (v i) x‖^2 := by
    have he : inner ℂ (frame S v x) x = (↑(∑ i ∈ S, ‖inner ℂ (v i) x‖^2) : ℂ) := by
      unfold frame
      rw [sum_inner,Complex.ofReal_sum]
      apply sum_congr rfl
      intro i _
      rw [inner_smul_left,inner_conj_symm,mul_comm,mul_inner,Complex.ofReal_pow]
    rw [he,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

  have frame_sum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) {α : Type} [Fintype α]
      (b : OrthonormalBasis α ℂ V) :
      (∑ j, ‖frame S v (b j)‖^2) = ∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2 := by
    apply Complex.ofReal_injective
    have hn (x : V) : (‖x‖:ℂ)^2 = inner ℂ x x := (inner_self_eq_norm_sq_to_K x).symm
    simp_rw [Complex.ofReal_sum,Complex.ofReal_pow,hn]
    simp_rw [frame,sum_inner,inner_sum,inner_smul_right,inner_smul_left,inner_conj_symm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    calc
      _ = (∑ j, inner ℂ (v k) (b j) * inner ℂ (b j) (v i)) * inner ℂ (v i) (v k) := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [b.sum_inner_mul_inner,mul_comm,mul_inner]

  have welch {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1) :
      (S.card:ℝ)^2 ≤ (Module.finrank ℂ V:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
    let b := stdOrthonormalBasis ℂ V
    have ht : (S.card:ℝ) = ∑ j, ‖inner ℂ (frame S v (b j)) (b j)‖ := by
      simp_rw [frame_diag]
      rw [sum_comm]
      simp_rw [b.sum_sq_norm_inner_left]
      rw [sum_congr rfl (g:= fun _ => (1:ℝ)) (fun i hi => by rw [hv i hi,one_pow])]
      simp
    conv_lhs => rw [ht]
    apply sq_sum_le_card_mul_sum_sq.trans
    rw [card_univ,Fintype.card_fin,← frame_sum S v b]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,mul_one])) 2

  have welch_subspace {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
      (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) :
      (S.card:ℝ)^2 ≤ (Module.finrank ℂ W:ℝ) * (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) := by
    let u : ι → W := fun i => if h : i ∈ S then ⟨v i,hw i h⟩ else 0
    have he (i) (hi : i ∈ S) : (u i : V) = v i := by simp [u,hi]
    have hh := welch S u (fun i hi => by change ‖(u i : V)‖ = _; rw [he i hi,hv i hi])
    apply hh.trans_eq
    congr 1
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro k hk
    change ‖inner ℂ (u i : V) (u k : V)‖^2 = _
    rw [he i hi,he k hk]

  let correlation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} (v : ι → V) (a : ι × ι) : ℝ := ‖inner ℂ (v a.1) (v a.2)‖^2

  have welch_pairs {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
      (W : Submodule ℂ V) (hw : ∀ i ∈ S, v i ∈ W) {r : ℕ}
      (hr : Module.finrank ℂ W ≤ r) (hs : 2*r ≤ S.card) :
      (S.card:ℝ)^2 ≤ 2*r*∑ a ∈ S.offDiag, correlation v a := by
    have h₁ := welch_subspace S v hv W hw
    have he : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
        S.card + ∑ a ∈ S.offDiag, correlation v a := by
      have he' : (∑ i ∈ S, ∑ k ∈ S, ‖inner ℂ (v i) (v k)‖^2) =
          ∑ a ∈ S ×ˢ S, correlation v a := (sum_product S S (correlation v)).symm
      rw [he',← diag_union_offDiag,sum_union (disjoint_diag_offDiag _),sum_diag]
      congr 1
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (by
        intro i hi
        simp [correlation,inner_self_eq_norm_sq_to_K,hv i hi])]
      simp
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr)
      (sum_nonneg (fun i _ => sum_nonneg (fun k _ => sq_nonneg _))))
    rw [he] at h₂
    have hs' : 2*(r:ℝ) ≤ S.card := by exact_mod_cast hs
    linarith only [h₂,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg S.card)]

  have correlation_total {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type} (S : Finset ι) (v : ι → V) (hv : ∀ i ∈ S, ‖v i‖ = 1)
      {c : ℝ} (h : ∀ x : V, ‖x‖ = 1 → (∑ i ∈ S, ‖inner ℂ x (v i)‖^2) ≤ c) :
      ∑ a ∈ S ×ˢ S, correlation v a ≤ S.card * c := by
    rw [sum_product]
    exact (sum_le_card_nsmul S _ c (fun i hi => h _ (hv _ hi))).trans_eq (nsmul_eq_mul ..)

  let Idx (t : ℕ) := Fin t × Fin t

  let Space (t : ℕ) := EuclideanSpace ℂ (Idx t)

  let basis (t : ℕ) := (EuclideanSpace.basisFun (Idx t) ℂ).toBasis

  have dim_space (t : ℕ) : Module.finrank ℂ (Space t) = t^2 := by
    rw [Module.finrank_eq_card_basis (basis t)]
    simp [Idx,sq]

  let lift (t : ℕ) (x y : ℂ) : Space t :=
    ∑ i : Idx t, (x^i.1.val * y^i.2.val) • basis t i

  let linePoly {t : ℕ} (g : (ℂ × ℂ)) (i : Idx t) : ℂ[X] := X^i.1.val * (C g.1 * X+C g.2)^i.2.val

  have line_degree {t : ℕ} (g : (ℂ × ℂ)) (i : Idx t) : (linePoly g i).natDegree < 2*t := by
    have h : (C g.1 * X+C g.2).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        simp
      · simp
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow,natDegree_pow]
    have := Nat.mul_le_mul_left i.2.val h
    omega

  have line_eval {t : ℕ} (g : (ℂ × ℂ)) (i : Idx t) (x : ℂ) :
      (linePoly g i).eval x = x^i.1.val * (act g x)^i.2.val := by
    simp [linePoly,act]

  let col (t : ℕ) (g : (ℂ × ℂ)) (k : ℕ) : Space t :=
    ∑ i : Idx t, (linePoly g i).coeff k • basis t i

  have expand {t : ℕ} (g : (ℂ × ℂ)) (x : ℂ) :
      lift t x (act g x) = ∑ k ∈ range (2*t), x^k • col t g k := by
    unfold col lift
    simp_rw [Finset.smul_sum]
    rw [sum_comm (s:=range (2*t))]
    apply sum_congr rfl
    intro i _
    rw [← line_eval,eval_eq_sum_range' (line_degree g i),sum_smul]
    apply sum_congr rfl
    intro k _
    rw [smul_smul,mul_comm]

  have line_space {t : ℕ} (A : Space t →ₗ[ℂ] Space t) (g : (ℂ × ℂ)) :
      ∃ W : Submodule ℂ (Space t), Module.finrank ℂ W ≤ 2*t ∧
        ∀ x : ℂ, direction (A (lift t x (act g x))) ∈ W := by
    let S := (range (2*t)).image (fun k => A (col t g k))
    let W := Submodule.span ℂ (S : Set (Space t))
    have hs : S.card ≤ 2*t := card_image_le.trans (card_range _).le
    refine ⟨W,(finrank_span_finset_le_card _).trans hs,?_⟩
    intro x
    unfold direction
    apply W.smul_mem
    rw [expand,map_sum]
    apply W.sum_mem
    intro k hk
    rw [map_smul]
    exact W.smul_mem _ (Submodule.subset_span (mem_image_of_mem _ hk))

  let testPoly {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (g : (ℂ × ℂ)) :=
    ∑ i : Idx t, C (a (basis t i)) * linePoly g i

  have test_degree {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (g : (ℂ × ℂ)) (ht : 0 < t) :
      (testPoly a g).natDegree < 2*t := by
    apply lt_of_le_of_lt (b:=2*t-1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    have := line_degree g i
    omega

  have test_eval {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (g : (ℂ × ℂ)) (x : ℂ) :
      (testPoly a g).eval x = a (lift t x (act g x)) := by
    simp [testPoly,lift,eval_finsetSum,mul_comm,line_eval]

  have identically_zero {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (g : (ℂ × ℂ))
      {S : Finset ℂ} (h : 2*t < S.card) (ht : 0 < t)
      (hS : ∀ x ∈ S, a (lift t x (act g x)) = 0) (z : ℂ) : a (lift t z (act g z)) = 0 := by
    have he := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (testPoly a g) S
      (fun x hx => by rw [test_eval,hS x hx]) ((test_degree a g ht).trans h)
    rw [← test_eval,he,eval_zero]

  let series {t : ℕ} (f : Fin t → ℂ) : ℂ[X] := ∑ i, C (f i) * X^i.val

  have series_degree {t : ℕ} (f : Fin t → ℂ) : (series f).natDegree ≤ t := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add,natDegree_X_pow]
    exact i.isLt.le

  have series_coeff {t : ℕ} {f : Fin t → ℂ} (h : series f = 0) (i : Fin t) : f i = 0 := by
    have hh := congrArg (fun p : ℂ[X] => p.coeff i.val) h
    simp only [series,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hh
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
      if_neg (fun e => hji (Fin.ext e.symm))),if_pos rfl] at hh
    exact hh

  let rowPoly {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (j : Fin t) : ℂ[X] :=
    series (fun i => a (basis t (i,j)))

  let vertical {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (x : ℂ) : ℂ[X] :=
    series (fun j => (rowPoly a j).eval x)

  have vertical_eval {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (x y : ℂ) :
      (vertical a x).eval y = a (lift t x y) := by
    simp only [vertical,rowPoly,series,lift,eval_finsetSum,eval_mul,eval_C,eval_pow,
      eval_X,map_sum,map_smul,smul_eq_mul,Fintype.sum_prod_type]
    conv_rhs =>
      change ∑ k : Fin t × Fin t, x^k.1.val * y^k.2.val * a (basis t k)
      rw [Fintype.sum_prod_type]
    rw [sum_comm (f:= fun i : Fin t => fun j : Fin t =>
      x^i.val * y^j.val * a (basis t (i,j)))]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring

  have few_lines_through {t : ℕ} (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0)
      {x y : ℂ} (G : Finset (ℂ × ℂ)) (hg : ∀ g ∈ G, act g x = y)
      (hz : ∀ g ∈ G, ∀ z, a (lift t z (act g z)) = 0) : G.card ≤ t := by
    by_contra! ht
    have hv (z : ℂ) (hzx : z ≠ x) : vertical a z = 0 := by
      let f (g : G) := act g.val z
      have hinj : Function.Injective f := by
        intro g h he
        exact Subtype.ext (motion_eq_of_agree hzx he
          ((hg g.val g.property).trans (hg h.val h.property).symm))
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
      · intro g
        rw [vertical_eval]
        exact hz _ g.property z
      · rw [Fintype.card_coe]
        exact lt_of_le_of_lt (series_degree _) ht
    have hr (j : Fin t) : rowPoly a j = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.finite_singleton x).infinite_compl.mono
      intro z hzx
      rw [Set.mem_ofPred,eval_zero]
      exact series_coeff (hv z hzx) j
    apply ha
    apply (basis t).ext
    rintro ⟨i,j⟩
    exact series_coeff (hr j) i

  let sectionOf (P : Finset ℂ) (f : ℂ → ℂ) (g : (ℂ × ℂ)) :=
    P.filter fun x => act g x = f x

  have mem_section {P : Finset ℂ} {f : ℂ → ℂ} {g : ℂ × ℂ} {x} : x ∈ sectionOf P f g ↔ x ∈ P ∧ act g x = f x := mem_filter

  have many_good {P : Finset ℂ} {G : Finset ℂ} {f : ℂ → ℂ} {g : ℂ × ℂ} {t : ℕ} (A : Space t →ₗ[ℂ] Space t)
      (h : ∀ x ∈ G, ‖direction (A (lift t x (f x)))‖ = 1)
      (hsize : 8*t ≤ (sectionOf P f g).card)
      (hb : (sectionOf (P \ G) f g).card ≤ 2*t) :
      ((sectionOf P f g).card:ℝ)^2 ≤ 16*t * ∑ a ∈ (sectionOf G f g).offDiag,
        correlation (fun x => direction (A (lift t x (f x)))) a := by
    have hh : sectionOf P f g ⊆ sectionOf (P \ G) f g ∪ sectionOf G f g := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_section.mp hx
      by_cases hg : x ∈ G
      · exact mem_union_right _ (mem_section.mpr ⟨hg,he⟩)
      exact mem_union_left _ (mem_section.mpr ⟨mem_sdiff.mpr ⟨hx,hg⟩,he⟩)
    have hc := (card_le_card hh).trans (card_union_le ..)
    have hs : ((sectionOf P f g).card:ℝ) ≤ 2*(sectionOf G f g).card := by
      exact_mod_cast (show (sectionOf P f g).card ≤ 2*(sectionOf G f g).card by omega)
    obtain ⟨W,hw,hmem⟩ := line_space A g
    let u (x : ℂ) := direction (A (lift t x (f x)))
    have he (x) (hx : x ∈ sectionOf G f g) : u x ∈ W := by
      unfold u
      rw [← (mem_section.mp hx).2]
      exact hmem x
    have hp := welch_pairs (sectionOf G f g) u (fun x hx => h _ (mem_section.mp hx).1)
      W he hw (by omega)
    push_cast at hp
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2).trans
    unfold u at hp
    linarith only [hp]

  have line_sums (U : Finset (ℂ × ℂ)) (G : Finset ℂ) (f : ℂ → ℂ)
      (w : (ℂ × ℂ) → ℝ) (hw : ∀ a, 0 ≤ w a) :
      (∑ g ∈ U, ∑ a ∈ (sectionOf G f g).offDiag, w a) ≤ ∑ a ∈ G ×ˢ G, w a := by
    have hd : (U : Set (ℂ × ℂ)).PairwiseDisjoint (fun g => (sectionOf G f g).offDiag) := by
      intro g _ h _ hne
      apply disjoint_left.mpr
      intro a ha ha'
      obtain ⟨hx,hy,hne'⟩ := mem_offDiag.mp ha
      obtain ⟨hx',hy',-⟩ := mem_offDiag.mp ha'
      exact hne (motion_eq_of_agree hne'
        ((mem_section.mp hx).2.trans (mem_section.mp hx').2.symm)
        ((mem_section.mp hy).2.trans (mem_section.mp hy').2.symm))
    rw [← sum_biUnion hd]
    apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hw a)
    apply biUnion_subset.mpr
    intro g _ a ha
    obtain ⟨hx,hy,-⟩ := mem_offDiag.mp ha
    exact mem_product.mpr ⟨(mem_section.mp hx).1,(mem_section.mp hy).1⟩

  have bad_sums {P : Finset ℂ} {G : Finset ℂ} {f : ℂ → ℂ} {t : ℕ} {m : ℕ} (U : Finset (ℂ × ℂ)) (ht : 0 < t)
      (a : Space t →ₗ[ℂ] ℂ) (ha : a ≠ 0) (hz : ∀ x ∈ P \ G, a (lift t x (f x)) = 0)
      (hu : ∀ g ∈ U, 2*t < (sectionOf (P \ G) f g).card)
      (hm : ∀ g ∈ U, (sectionOf P f g).card ≤ m) :
      (∑ g ∈ U, (sectionOf P f g).card ^ 2) ≤ m * (P.card * t) := by
    have hzero (g) (hg : g ∈ U) (z) : a (lift t z (act g z)) = 0 := by
      apply identically_zero a g (hu g hg) ht _ z
      intro y hy
      obtain ⟨hy,he⟩ := mem_section.mp hy
      rw [he]
      exact hz y hy
    have hn : ∑ g ∈ U, (sectionOf P f g).card ≤ P.card*t := by
      unfold sectionOf
      simp_rw [card_filter]
      rw [sum_comm]
      apply (sum_le_card_nsmul P _ t ?_).trans_eq (smul_eq_mul ..)
      intro x _
      rw [← card_filter]
      exact few_lines_through a ha _ (fun _ h => (mem_filter.mp h).2)
        (fun _ h => hzero _ (mem_filter.mp h).1)
    apply le_trans _ (Nat.mul_le_mul_left m hn)
    rw [mul_sum]
    exact sum_le_sum fun g hg => by rw [sq]; exact Nat.mul_le_mul_right _ (hm g hg)

  obtain ⟨A,G,hG,hbad,h₁,h₂⟩ := radial P (fun x => lift t x (f x))
    (by rw [dim_space]; positivity) hp
  let d (g : (ℂ × ℂ)) := (sectionOf (P \ G) f g).card ≤ 2*t
  let I := U.filter d
  let J := U.filter (fun g => ¬d g)
  let u (x) := direction (A (lift t x (f x)))
  have hi : ∑ g ∈ I, ((sectionOf P f g).card:ℝ)^2 ≤ 192 * P.card^2 / t := by
    have hw := correlation_total G u h₁ h₂
    rw [dim_space,Nat.cast_pow] at hw
    have hle : (G.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hG)
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    calc
      _ ≤ ∑ g ∈ I, 16*t * ∑ a ∈ (sectionOf G f g).offDiag, correlation u a :=
        sum_le_sum fun g h => many_good A h₁ (hu g (mem_filter.mp h).1) (mem_filter.mp h).2
      _ ≤ 16*t * ((G.card:ℝ) * (12*P.card/(t:ℝ)^2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((line_sums I G f _ (fun _ => sq_nonneg _)).trans hw) (by positivity)
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
          (by positivity : 0 ≤ 12*P.card/(t:ℝ)^2)) (by positivity : 0 ≤ 16*(t:ℝ))).trans_eq
        field_simp
        ring
  obtain ⟨a,ha,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hbad)
  have hj : ∑ g ∈ J, ((sectionOf P f g).card:ℝ)^2 ≤ m * ((P.card:ℝ)*t) := by
    have hj' : ∑ g ∈ J, (sectionOf P f g).card^2 ≤ m * (P.card*t) :=
      bad_sums (G:=G) J ht a ha (fun x hx => hker (Submodule.subset_span ⟨x,hx,rfl⟩))
        (fun g h => lt_of_not_ge (mem_filter.mp h).2) (fun g h => hm g (mem_filter.mp h).1)
    exact_mod_cast hj'
  rw [← sum_filter_add_sum_filter_not U d]
  exact add_le_add hi hj

end Erdos89.BeckPure
end
namespace Build89
noncomputable section
open scoped Classical
open Filter Finset Real MeasureTheory
open scoped ENNReal
section
section
open Filter Finset Asymptotics
namespace qa
variable {X:Type*} [MetricSpace X]
lemma qdT {P:Finset X} {r:ℝ} :
  r∈distanceSet P ↔ ∃ x∈P, ∃ y∈P,x≠y∧dist x y=r:=by
 constructor
 ·intro hr
  obtain ⟨⟨x,y⟩,hp,e⟩:=mem_image.mp hr
  obtain ⟨hx,hy,h⟩:=mem_offDiag.mp hp
  exact ⟨x,hx,y,hy,h,e⟩
 ·rintro ⟨x,hx,y,hy,h,rfl⟩
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,h⟩,rfl⟩
lemma qgB {P:Finset X} (h:2≤ P.card) :
  0 < distinctDistances P:=by
 obtain ⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp h
 exact card_pos.mpr ⟨dist x y,qdT.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩
end qa
end
section
open Finset
namespace qa.qb
section Sum
variable {α:Type*} {G:Finset α} {f:α→ℝ} {A l u:ℝ}
set_option maxHeartbeats 1800000 in
lemma qgE (ha:0≤ A) (hl:0 < l)
  (h : ∀ H⊆G, ∀ t,l≤ t→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (m:ℕ) (hg : ∀ g∈G,l≤ f g∧f g < l*2^m) :
  (∑ g∈G,f g^2)≤4*A*m∧(∑ g∈G,f g)*l≤4*A:=by
 induction m generalizing G l with
 | zero =>
  have:G = ∅:=eq_empty_iff_forall_notMem.mpr fun g h=>by
   have he:=hg g h
   simp only [pow_zero,mul_one] at he
   exact he.2.not_ge he.1
  simp [this,ha]
 | succ m ih =>
  let H:=G.filter fun g=>f g < l*2
  let J:=G.filter fun g => ¬f g < l*2
  have hl':l≤ l*2:=by linarith
  have hn:=h H (filter_subset _ _) l le_rfl (fun g h=>(hg g (mem_filter.mp h).1).1)
  have hm (g) (hh:g∈H):=(mem_filter.mp hh).2.le
  have hp:=sum_le_card_nsmul H (fun g=>f g^2) ((l*2)^2)
   (fun g hh=>pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
  have hq:=sum_le_card_nsmul H f (l*2) hm
  rw [nsmul_eq_mul] at hp hq
  have hsub:J⊆G:=filter_subset ..
  obtain ⟨h₁,h₂⟩:=ih (G:=J) (l:=l*2) (hl.trans_le hl')
   (fun K hK t ht=>h _ (hK.trans hsub) t (hl'.trans ht)) (by
    intro g hj
    refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
    apply (hg g (hsub hj)).2.trans_eq
    rw [pow_succ]
    ring)
  have he (v:α→ℝ) : ∑ g∈G,v g = ∑ g∈H,v g + ∑ g∈J,v g:=
   (sum_filter_add_sum_filter_not ..).symm
  constructor
  ·rw [he,Nat.cast_succ]
   linarith only [hp,h₁,hn]
  ·rw [he]
   linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1800000 in
lemma dyadic (ha:0≤ A) (hl:0 < l) (hu:l≤ u)
  (h : ∀ H⊆G, ∀ t,l≤ t→ t≤ u→(∀ g∈H,t≤ f g)→(H.card:ℝ)*t^2≤ A)
  (hg : ∀ g∈G,l≤ f g∧f g≤ u) :
  (∑ g∈G,f g^2)≤8*A*(1+Real.log u - Real.log l) ∧
  (∑ g∈G,f g)*l≤4*A:=by
 have h₂:=Real.log_two_gt_d9
 have hu':=hl.trans_le hu
 let m:=⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
 have hlog:=Real.log_le_log hl hu
 have hm:(m:ℝ)≤2*(1+Real.log u-Real.log l):=by
  have hfloor:=Nat.floor_le (show 0≤(Real.log u - Real.log l)/Real.log 2 from
   div_nonneg (sub_nonneg.mpr hlog) (by linarith))
  have he:(Real.log u - Real.log l)/Real.log 2≤2*(Real.log u-Real.log l):=by
   rw [div_le_iff₀ (by linarith:0 < Real.log 2)]
   nlinarith
  unfold m
  push_cast
  linarith
 have hmu:u < l*2^m:=by
  rw [←Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
   Real.log_pow]
  have he:(Real.log u-Real.log l)/Real.log 2 < (m:ℝ):=by
   unfold m
   push_cast
   exact Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ (by linarith:0 < Real.log 2)).mp he]
 have h' (H) (hh:H⊆G) (t) (ht:l≤ t) (ht' : ∀ g∈H,t≤ f g) :
   (H.card:ℝ)*t^2≤ A:=by
  obtain he|⟨g,hg'⟩:=H.eq_empty_or_nonempty
  ·simpa [he] using ha
  exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
 obtain ⟨h₁,h₂⟩:=qgE ha hl h' m
  (fun g hh=>⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
 exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity:0≤4*A)).trans_eq
  (by ring)),h₂⟩
end Sum
end qa.qb
namespace qa
open qb
lemma qky {α β:Type*} [DecidableEq β] {S:Finset α} {B:Finset β}
  {f:α→β} (hf : ∀ x∈S,f x∈B) {w:α→ℝ} {v:β→ℝ}
  (h : ∀ y∈B, ∑ x∈S with f x=y,w x≤ v y) :
  ∑ x∈S,w x ≤ ∑ y∈B,v y:=by
 rw [←sum_fiberwise_of_maps_to hf w]
 exact sum_le_sum h
lemma qaA {α β:Type*} [DecidableEq β] {S:Finset α} {B:Finset β}
  {f:α→β} (hf : ∀ x∈S,f x∈B) {b:ℝ}
  (hb : ∀ y∈B,((S.filter fun x=>f x=y).card:ℝ)≤ b)
  (v:β→ℝ) (hv : ∀ i∈B,0≤ v i) :
  ∑ x∈S,v (f x)≤ b * ∑ y∈B,v y:=by
 rw [←sum_fiberwise_of_maps_to' hf v,mul_sum]
 apply sum_le_sum
 intro y hy
 rw [sum_const,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (hb y hy) (hv y hy)
namespace qmg
variable {T:ℝ}
set_option maxHeartbeats 1800000 in
lemma je.qbA {n k l a y T:ℝ} (hk:0 < k)
  (ha:0 < a) (hy:0 < y) (ht:1≤ T)
  (h₁:k*a≤ l*n*T) (h₂:k*y≤ l*n*T)
  (h₃:l*n≤ k*T*Real.sqrt (a*y)) :
  a≤ T^4*y∧y≤ T^4*a∧l*n≤ k*T^3*a∧l*n≤ k*T^3*y:=by
 have ht':0 < T:=by linarith
 have h (x:ℝ) (hx:k*x≤ l*n*T):x≤ T^2*Real.sqrt (a*y):=by
  apply le_of_mul_le_mul_left _ hk
  exact (hx.trans (mul_le_mul_of_nonneg_right h₃ ht'.le)).trans_eq (by ring)
 have hsq (x:ℝ) (hx':0 < x) (hx:k*x≤ l*n*T) :
   x^2≤ T^4*(a*y):=by
  apply (pow_le_pow_left₀ hx'.le (h x hx) 2).trans_eq
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring
 have he:a≤ T^4*y:=le_of_mul_le_mul_left (by linarith [hsq a ha h₁]) ha
 have he':y≤ T^4*a:=le_of_mul_le_mul_left (by linarith [hsq y hy h₂]) hy
 have hit (x:ℝ) (hx:0 < x) (hxy:a*y≤ T^4*x^2) :
   l*n≤ k*T^3*x:=by
  have hq:Real.sqrt (a*y)≤ T^2*x:=
   Real.sqrt_le_iff.mpr ⟨by positivity,hxy.trans_eq (by ring)⟩
  exact (h₃.trans (mul_le_mul_of_nonneg_left hq (by positivity))).trans_eq (by ring)
 exact ⟨he,he',hit a ha (by linarith [mul_le_mul_of_nonneg_left he' ha.le]),
  hit y hy (by linarith [mul_le_mul_of_nonneg_right he hy.le])⟩
end qmg
end qa
end
section
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace qa.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
lemma qlv (x:V) (f:V→ₗ[ℂ] ℂ) :
  LinearMap.det (LinearMap.id+f.smulRight x)=1+f x:=by
 let b:=Module.finBasis ℂ V
 let u:=fun i=>b.repr x i
 let v:=fun i=>f (b i)
 have he:LinearMap.toMatrix b b (f.smulRight x) =
   Matrix.replicateCol Unit u*Matrix.replicateRow Unit v:=by
  ext i j
  simp [u,v,LinearMap.toMatrix_apply,Matrix.mul_apply,mul_comm]
 have h:v ⬝ᵥ u=f x:=by
  have h':=congrArg f (b.sum_repr x)
  rw [map_sum] at h'
  simpa [v,u,dotProduct,mul_comm] using h'
 rw [←LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_id,he,
  Matrix.det_one_add_replicateCol_mul_replicateRow,h]
end qa.Beck
namespace qa.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
lemma qfN {S:Set V} {x:V} (h:x∈Submodule.span ℂ S) :
  ∃ R:ℝ, ∀ A:V→ₗ[ℂ] V,(∀ y∈S, ‖A y‖ ≤ 1) → ‖A x‖ ≤ R:=by
 induction h using Submodule.span_induction with
 | mem x hx=>exact ⟨1,fun _ ha=>ha x hx⟩
 | zero=>exact ⟨0,fun _ _=>by simp⟩
 | add x y _ _ hx hy =>
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  refine ⟨a+b,fun A hA => ?_⟩
  rw [map_add]
  exact (norm_add_le ..).trans (add_le_add (ha _ hA) (hb _ hA))
 | smul c x _ hx =>
  obtain ⟨a,ha⟩:=hx
  refine ⟨‖c‖*a,fun A hA => ?_⟩
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (ha A hA) (norm_nonneg _)
lemma qgs (S:Set V) :
  ∃ R:ℝ, ∀ A:V→ₗ[ℂ] V,(∀ y∈S, ‖A y‖ ≤ 1)→ Submodule.span ℂ S = ⊤ →
  ‖LinearMap.det A‖ ≤ R:=by
 by_cases hs:Submodule.span ℂ S = ⊤
 ·let b:=stdOrthonormalBasis ℂ V
  have h (i):b i∈Submodule.span ℂ S:=by rw [hs]; exact Submodule.mem_top
  choose f hf using fun i=>qfN (h i)
  obtain ⟨R,hR⟩:=Finite.exists_le f
  refine ⟨(Fintype.card (Fin (Module.finrank ℂ V))).factorial • R^Fintype.card
   (Fin (Module.finrank ℂ V)),fun A ha _ => ?_⟩
  rw [←LinearMap.det_toMatrix b.toBasis]
  apply Matrix.det_le (abv:=NormedField.toAbsoluteValue ℂ)
  intro i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
   OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis]
  change ‖inner ℂ (b i) (A (b j))‖ ≤ R
  apply (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
  rw [b.norm_eq_one,one_mul]
  exact (hf j A ha).trans (hR j)
 ·exact ⟨0,fun _ _ h=>(hs h).elim⟩
variable {ι:Type}
lemma qly (P:Finset ι) (v:ι→ V) :
  ∃ R:ℝ, ∀ A:V→ₗ[ℂ] V,R < ‖LinearMap.det A‖ →
  Submodule.span ℂ (v '' (↑(P.filter fun i => ¬1 ≤ ‖A (v i)‖):Set ι)) ≠ ⊤:=by
 choose f hf using (fun Q : ↥P.powerset=>qgs (v '' (Q.val:Set ι)))
 obtain ⟨R,hR⟩:=Finite.exists_le f
 refine ⟨R,?_⟩
 intro A ha hs
 let Q : ↥P.powerset:=⟨P.filter (fun i => ¬1 ≤ ‖A (v i)‖),mem_powerset.mpr (filter_subset ..)⟩
 apply ha.not_ge
 apply le_trans _ (hR Q)
 apply hf Q A _ hs
 rintro _ ⟨i,hi,rfl⟩
 exact le_of_not_ge (mem_filter.mp hi).2
end qa.Beck
namespace qa.Beck
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
omit [FiniteDimensional ℂ V] in
lemma qlK (x y:V):inner ℂ x y*inner ℂ y x=(‖inner ℂ x y‖:ℂ)^2:=by
 rw [←inner_conj_symm y x,RCLike.mul_conj]
 rfl
end qa.Beck
end
section
open Finset
namespace qa.qb
variable {ι:Type*} [DecidableEq ι]
omit [DecidableEq ι] in
lemma qgG [Nonempty ι] {m:ℕ} (I:Finset ι) (hi:I.card≤ m) :
  ∃ f:Fin m→ι, ∀ i∈I, ∃ j,f j=i:=by
 obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card I≤ Fintype.card (Fin m) by simpa)
 by_cases hn:I.Nonempty
 ·have:Nonempty I:=hn.to_subtype
  exact ⟨fun j=>(Function.invFun e j).val,fun i h =>
   ⟨e ⟨i,h⟩,congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨i,h⟩)⟩⟩
 exact ⟨fun _=>Classical.arbitrary _,fun i h=>(hn ⟨i,h⟩).elim⟩
end qa.qb
namespace qa.Scale
open qb Real
lemma quantile {α:Type*} (A:Finset α) (f:α→ℝ)
  {u:ℝ} (hp:0 < u) (ha:u≤ A.card) :
  ∃ x∈A,u≤((A.filter fun y=>f y≤ f x).card:ℝ) ∧
   ((A.filter fun y=>f y < f x).card:ℝ) < u:=by
 have hn:=card_pos.mp (Nat.cast_pos.mp (hp.trans_le ha))
 let B:=A.filter fun x=>u≤((A.filter fun y=>f y≤ f x).card:ℝ)
 have hb:B.Nonempty:=by
  obtain ⟨x,hx,hm⟩:=exists_max_image A f hn
  refine ⟨x,mem_filter.mpr ⟨hx,?_⟩⟩
  rwa [filter_true_of_mem hm]
 obtain ⟨x,hx,hm⟩:=exists_min_image B f hb
 obtain ⟨hx',hu⟩:=mem_filter.mp hx
 refine ⟨x,hx',hu,?_⟩
 by_contra! hs
 obtain ⟨y,hy,ht⟩:=exists_max_image _ f (card_pos.mp (Nat.cast_pos.mp (hp.trans_le hs)))
 obtain ⟨hy',hxy⟩:=mem_filter.mp hy
 refine hxy.not_ge (hm _ (mem_filter.mpr ⟨hy',hs.trans (Nat.cast_le.mpr (card_le_card ?_))⟩))
 exact fun a ha=>mem_filter.mpr ⟨(mem_filter.mp ha).1,ht a ha⟩
end qa.Scale
namespace qa
open qb
namespace qmg
variable {T:ℝ}
variable {H:ℝ}
lemma qkg {n k l a y u:ℝ} (ht:1≤ T) (hn:0≤ n)
  (ha:0≤ a) (hy:0≤ y) (hu:0≤ u)
  (hk:H^2≤ k) (hl:H^2≤ l) (hh:n*T^5≤ H^2*a) (he:T^8*y < a) :
  (n*T≤ k*(a+u) ∧ ¬(a≤ T^4*u∧u≤ T^4*a)) ∨
  (n*T≤ l*(y+u) ∧ ¬(y≤ T^4*u∧u≤ T^4*y)):=by
 have ht':0 < T:=by linarith
 have hk₀:=(sq_nonneg H).trans hk
 have hl₀:=(sq_nonneg H).trans hl
 have h₁:n*T≤ k*(a+u):=calc
  _≤ n*T^5:=by gcongr; exact le_self_pow₀ ht (by decide)
  _≤_:=hh.trans (mul_le_mul hk (by linarith) ha (by positivity))
 by_cases h:a≤ T^4*u
 ·refine Or.inr ⟨?_,fun hz=>he.not_ge (h.trans ?_)⟩
  ·apply le_of_mul_le_mul_left _ (show 0 < T^4 by positivity)
   calc
    _=n*T^5:=by ring
    _≤ H^2*a:=hh
    _≤ l*(T^4*u):=mul_le_mul hl h ha (by positivity)
    _≤ T^4*(l*(y+u)):=by nlinarith [mul_nonneg (by positivity:0≤ T^4*l) hy]
  exact (mul_le_mul_of_nonneg_left hz.2 (by positivity:0≤ T^4)).trans_eq (by ring)
 exact Or.inl ⟨h₁,fun hx=>h hx.1⟩
end qmg
end qa
end
section
open Finset
open scoped Pointwise
namespace qa.qd
open Module MeasureTheory Metric
variable {α V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S:Finset α} {f:α→ V} {R r:ℝ}
set_option maxHeartbeats 1800000 in
lemma packing (hr:0 < r) (hrR:r≤ R)
  (hf : ∀ i∈S, ‖f i‖ ≤ R)
  (hs:(↑S:Set α).Pairwise (fun i j=>r≤ dist (f i) (f j))) :
  (S.card:ℝ)≤(6*R/r)^finrank ℝ V:=by
 let:=FiniteDimensional.proper ℝ V
 let:MeasurableSpace V:=borel V
 let:BorelSpace V:=⟨rfl⟩
 let μ:Measure V:=Measure.addHaar
 let B:=fun i=>closedBall (f i) (r/3)
 have hd:(↑S:Set α).PairwiseDisjoint B:=by
  intro i hi j hj hn
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  have h₃:=mem_closedBall.mp h₁
  have h₄:=mem_closedBall.mp h₂
  linarith [dist_triangle_left (f i) (f j) x,dist_comm x (f i),dist_comm x (f j),
   hs hi hj hn]
 have hc:(⋃ i∈S,B i)⊆closedBall 0 (2*R):=by
  apply Set.iUnion₂_subset
  intro i hi
  apply closedBall_subset_closedBall'
  rw [dist_zero_right]
  linarith [hf i hi]
 have h:=measureReal_mono (μ:=μ) hc (isCompact_closedBall _ _).measure_lt_top.ne
 rw [measureReal_biUnion_finset hd (fun _ _=>measurableSet_closedBall)
   (fun _ _=>(isCompact_closedBall _ _).measure_lt_top.ne)] at h
 have hR:=hr.trans_le hrR
 simp only [B,Measure.addHaar_real_closedBall μ _ (show 0≤ r/3 by positivity),
  Measure.addHaar_real_closedBall μ _ (show 0≤2*R by positivity),sum_const,nsmul_eq_mul] at h
 have hp:0 < μ.real (ball 0 1):=by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne'
   ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
 rw [←mul_assoc] at h
 have ht:=le_of_mul_le_mul_right h hp
 rw [show 6*R/r=2*R/(r/3) by ring,div_pow,le_div_iff₀ (by positivity)]
 exact ht
lemma qgV [DecidableEq α] {X:Type*} [PseudoMetricSpace X] (S:Finset α)
  (f:α→ X) (hr:0 < r) :
  ∃ B⊆S,(↑B:Set α).Pairwise (fun i j=>r≤ dist (f i) (f j)) ∧
   ∀ i∈S, ∃ j∈B,dist (f i) (f j) < r:=by
 let D:=fun i j=>r≤ dist (f i) (f j)
 let E:=S.powerset.filter fun B:Finset α=>(↑B:Set α).Pairwise D
 have h₀:E.Nonempty:=⟨∅,by simp [E]⟩
 obtain ⟨B,hB,hmax⟩:=exists_max_image E card h₀
 obtain ⟨hB,hD⟩:=mem_filter.mp hB
 have hb:=mem_powerset.mp hB
 refine ⟨B,hb,hD,?_⟩
 intro i hi
 by_contra! hn
 have he:i ∉ B:=fun h=>hr.not_ge ((hn i h).trans_eq (dist_self _))
 have hi':insert i B∈E:=by
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (insert_subset hi hb),?_⟩
  have:Std.Symm D:=⟨fun a b ha=>by unfold D at ha ⊢; rwa [dist_comm]⟩
  rw [coe_insert,Set.pairwise_insert_of_symm]
  exact ⟨hD,fun j hj _=>hn j hj⟩
 have hlt:=hmax _ hi'
 rw [card_insert_of_notMem he] at hlt
 omega
lemma qbo [DecidableEq α] (S:Finset α) (f:α→ V) {m:ℕ}
  (hr:0 < r) (hrR:r≤ R) (hf : ∀ i∈S, ‖f i‖ ≤ R)
  (hm : ∀ j∈S,(S.filter fun i=>dist (f i) (f j) < r).card≤ m) :
  (S.card:ℝ)≤(6*R/r)^finrank ℝ V*m:=by
 obtain ⟨B,hb,hsep,hcov⟩:=qgV S f hr
 let F:=fun j=>S.filter fun i=>dist (f i) (f j) < r
 have hs:S⊆B.biUnion F:=by
  intro i hi
  obtain ⟨j,hj,h⟩:=hcov i hi
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩
 have h₀:=(card_le_card hs).trans (card_biUnion_le_card_mul B F m (fun j h=>hm j (hb h)))
 have h₁:=Nat.cast_le (α:=ℝ) |>.mpr h₀
 rw [Nat.cast_mul] at h₁
 exact h₁.trans (mul_le_mul_of_nonneg_right
  (packing hr hrR (fun i h=>hf i (hb h)) hsep) (Nat.cast_nonneg _))
end qa.qd
namespace qa.qd
open Module
variable {G V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f:G→ V}
variable [AddCommGroup G] [DecidableEq G]
omit [FiniteDimensional ℝ V] [DecidableEq G] in
lemma Phase.inject {v:G} {W:Submodule ℝ V} (hn:f v ∉ W)
  {a b:G} (ha:f a∈W) (hb:f b∈W)
  {i j:ℤ} (h:i • v+a=j • v+b)
  (he:(i:ℝ) • f v+f a=(j:ℝ) • f v+f b):(i,a)=(j,b):=by
 have he':(i:ℝ)=j:=by
  by_contra hi
  have hu:((i:ℝ) - (j:ℝ)) • f v=f b - f a:=by
   rw [sub_smul,sub_eq_sub_iff_add_eq_add]
   simpa only [add_comm] using he
  exact hn ((W.smul_mem_iff (sub_ne_zero.mpr hi)).mp (hu.symm ▸ W.sub_mem hb ha))
 have hi:i=j:=by exact_mod_cast he'
 subst i
 rw [add_left_cancel h]
end qa.qd
namespace qa.qd
open Module
variable {δ R:ℝ}
lemma qjh {s q:ℝ} (hs:0 < s) (hR:0 < R) (hd:0 < δ)
  (hq:δ/s≤ q) (k:ℕ) :
  (6*R/s)^(k+1)*(6^(k^2)*(s/δ)^k) ≤
   (6:ℝ)^((k+1)^2)*(R/δ)^(k+1)*q:=by
 have hh:(6:ℝ)^(k+1+k^2)≤6^((k+1)^2):=
  pow_le_pow_right₀ (by norm_num) (by nlinarith)
 calc
  _=6^(k+1+k^2)*(R/δ)^(k+1)*(δ/s):=by
   rw [pow_add _ (k+1),div_pow,mul_pow,div_pow,div_pow]
   simp only [pow_succ]
   field_simp
  _≤_:=by gcongr
end qa.qd
namespace qa.qd
variable {α:Type*} [Fintype α] {f:α→ℝ} {t:ℝ}
lemma qlX {R:Type*} [CommSemiring R] (p:α→ R) (k:ℕ) :
  ∑ w:Fin k→α, ∏ i,p (w i)=(∑ a,p a)^k:=by
 simpa using (Fintype.prod_sum (κ:=fun _:Fin k=>α) (fun _ x=>p x)).symm
lemma qlA (hf : ∀ a, |f a| ≤ 1) (hs : ∑ a,f a=0)
  (ht:0≤ t) (hu:t≤1) :
  ∑ a,Real.exp (t*f a)≤ Fintype.card α*Real.exp (t^2):=by
 have h (a:α):Real.exp (t*f a)≤ Real.exp (t^2)+t*f a:=by
  have ha : |t*f a| ≤ t:=by
   rw [abs_mul,abs_of_nonneg ht]
   exact mul_le_of_le_one_right ht (hf a)
  have hh:=le_abs_self (Real.exp (t*f a) - 1 - t*f a)
  have he:=Real.abs_exp_sub_one_sub_id_le (ha.trans hu)
  have h₂:=pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h₂
  linarith [Real.add_one_le_exp (t^2)]
 apply (sum_le_sum (s:=univ) (fun a _=>h a)).trans_eq
 simp [sum_add_distrib,←mul_sum,hs]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A:Finset G} {k:ℕ} {t:ℝ}
lemma qdJ {α β:Type*} [Fintype β] [DecidableEq β] [Nonempty β]
  (S:Finset α) (f:α→β) :
  ∃ y,S.card≤(S.filter (fun x=>f x=y)).card*Fintype.card β:=by
 obtain ⟨y,_,hy⟩:=exists_max_image univ (fun y=>(S.filter fun x=>f x=y).card) univ_nonempty
 refine ⟨y,?_⟩
 rw [←card_univ]
 exact card_le_mul_card_image_of_maps_to (f:=f) (fun _ _=>mem_univ _) _ hy
set_option maxHeartbeats 1800000 in
lemma qlQ (W:Finset (Fin k→ A)) (hW:W.Nonempty) :
  ∃ (v:Fin k→ A) (_:v∈W) (T:Finset G),
   W.card*Fintype.card G≤ T.card*Fintype.card G^k ∧
   ∀ u∈T, ∃ w∈W, ∀ i,(w i:G)=(v i:G)+u:=by
 let f:=fun z:(Fin k→ A) × G=>fun i=>(z.1 i:G)+z.2
 let S:=W ×ˢ (univ:Finset G)
 obtain ⟨y,hy⟩:=qdJ S f
 let B:=S.filter fun z=>f z=y
 have he:W.card*Fintype.card G≤ B.card*Fintype.card G^k:=by
  simpa only [B,S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] using hy
 have hp:=card_pos.mpr hW
 obtain ⟨⟨v,t⟩,hv⟩:=card_pos.mp
  (Nat.pos_of_mul_pos_right ((show 0 < W.card*Fintype.card G by positivity).trans_le he))
 obtain ⟨hv,ht⟩:=mem_filter.mp hv
 let d:=fun z:(Fin k→ A) × G=>t - z.2
 have hinj:Set.InjOn d (↑B:Set ((Fin k→ A) × G)):=by
  rintro ⟨w,u⟩ hw ⟨w',u'⟩ hw' h
  have heq:u=u':=sub_right_inj.mp h
  subst u'
  refine Prod.ext ?_ rfl
  change w=w'
  funext i
  apply Subtype.ext
  have e:=(mem_filter.mp hw).2.trans (mem_filter.mp hw').2.symm
  exact add_right_cancel (congrFun e i)
 refine ⟨v,(mem_product.mp hv).1,B.image d,by rw [card_image_iff.mpr hinj]; exact he,?_⟩
 intro u hu
 obtain ⟨⟨w,s⟩,hw,rfl⟩:=mem_image.mp hu
 obtain ⟨hw,hs⟩:=mem_filter.mp hw
 refine ⟨w,(mem_product.mp hw).1,?_⟩
 intro i
 have h:(w i:G)+s=(v i:G)+t:=congrFun (hs.trans ht.symm) i
 change (w i:G)=(v i:G)+(t-s)
 rw [←add_sub_assoc,←h,add_sub_cancel_right]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
omit [Fintype G] [DecidableEq G] in
lemma qlt {ι:Type*} (s:Finset ι) (w:ι→ G) (χ:AddChar G ℂ) :
  χ (∑ i∈s,w i) = ∏ i∈s,χ (w i):=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih =>
  rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
end qa.qd
namespace qa.qd
open scoped ComplexConjugate
lemma qlM {ι:Type*} {S:Finset ι} {f:ι→ℝ}
  (h:0 < ∑ i∈S,f i) : ∃ i∈S,0 < f i:=by
 by_contra! h'
 exact h.not_ge (sum_nonpos h')
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
omit [DecidableEq G] in
set_option maxHeartbeats 1800000 in
lemma qlx {ι:Type*} (s:Finset ι) (f:ι→ AddChar G ℂ) (z:ι→ℂ)
  (hf:Set.InjOn f (↑s:Set ι)) :
  (∑ x, ‖∑ i∈s,z i*f i x‖^2)=(Fintype.card G:ℝ) * ∑ i∈s, ‖z i‖^2:=by
 have hh (i:ι) (hi:i∈s) :
   (∑ j∈s, ∑ x,z i*f i x*conj (z j*f j x)) =
    (Fintype.card G:ℂ)*(‖z i‖^2:ℝ):=by
  rw [sum_eq_single_of_mem i hi]
  ·have he (x:G):z i*f i x*conj (z i*f i x)=(↑(‖z i‖^2):ℂ):=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_mul,AddChar.norm_apply,mul_one]
   rw [sum_congr rfl (fun x _=>he x),sum_const,card_univ,nsmul_eq_mul]
  ·intro j hj hji
   have hz:f i/f j≠1:=div_ne_one.mpr fun e=>hji (hf hj hi e.symm)
   have he (x:G) :
     z i*f i x*conj (z j*f j x)=(z i*conj (z j))*(f i/f j) x:=by
    rw [map_mul,AddChar.div_apply,AddChar.map_neg_eq_conj]
    ring
   rw [sum_congr rfl (fun x _=>he x),←mul_sum,AddChar.sum_eq_zero_of_ne_one hz,mul_zero]
 apply Complex.ofReal_injective
 rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,mul_sum]
 conv_lhs =>
  arg 2
  ext x
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro i hi
 rw [sum_comm,hh i hi]
end qa.qd
namespace qa.qd
open scoped ComplexConjugate
lemma qlV {z:ℂ} (h : ‖z‖ ≤ 1/32) :
  Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2:=by
 have hh:=(Complex.abs_re_le_norm z).trans h
 let x:=2*z.re-1/128
 have h' : |x| ≤ 9/128:=by
  unfold x
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
 have hs:=pow_le_pow_left₀ (abs_nonneg x) h' 2
 rw [sq_abs] at hs
 have he:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
 change Real.exp x≤_
 rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
  Complex.one_im]
 unfold x at *
 nlinarith [sq_nonneg z.im]
lemma qlB {ι:Type*} (S:Finset ι) (f:ι→ℝ) (c:ℝ)
  (h:S.card*c ≤ ∑ i∈S,f i) :
  S.card*Real.exp c ≤ ∑ i∈S,Real.exp (f i):=by
 have h₀ (i:ι):Real.exp c*((f i - c)+1)≤ Real.exp (f i):=by
  apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
  rw [←Real.exp_add,add_sub_cancel]
 apply le_trans _ (sum_le_sum fun i _=>h₀ i)
 rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
omit [DecidableEq G] in
lemma qjc {ι:Type*} (s:Finset ι) (f:ι→ AddChar G ℂ) (x:G) :
  ‖(∏ i∈s,f i) x - 1‖ ≤ ∑ i∈s, ‖f i x - 1‖:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih =>
  rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
  let y:=(∏ j∈s,f j) x
  have he:f i x*y - 1=(f i x-1)*y+(y-1):=by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
  exact add_le_add le_rfl ih
omit [DecidableEq G] in
lemma qlS {S:Finset (AddChar G ℂ)} {χ:AddChar G ℂ} (h:χ∈S.mulSpan) (x:G) :
  ‖χ x - 1‖ ≤ ∑ γ∈S, ‖γ x - 1‖:=by
 obtain ⟨ε,hε,rfl⟩:=mem_mulSpan.mp h
 apply (qjc S (fun i=>i^ε i) x).trans
 apply sum_le_sum
 intro i _
 rw [AddChar.zpow_apply]
 rcases hε i with hh | hh | hh
 ·rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,←Complex.norm_conj (i x-1),map_sub,map_one]
 ·rw [hh,zpow_zero,sub_self,norm_zero]
  exact norm_nonneg _
 rw [hh,zpow_one]
end qa.qd
namespace qa.qd
variable {G:Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
open scoped ComplexConjugate
open Module
omit [DecidableEq G] in
lemma qbM (χ:AddChar G ℂ) (x:G) :
  Complex.exp (↑(Complex.arg (χ x))*Complex.I)=χ x:=by
 simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)
lemma qcH {x:ℝ} (h : ‖x‖ ≤ 1) :
  (Complex.exp (x*Complex.I)).arg=x:=by
 rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
 rw [Real.norm_eq_abs,abs_le] at h
 constructor <;> linarith [Real.pi_gt_three]
end qa.qd
namespace qa.qd
open scoped ComplexConjugate
open Module
theorem costs {d L:ℝ} (hd:1≤ d) (hL:L≤ d) :
  d^2*Real.exp (-(3*d))≤ Real.exp (-L/4)∧d*Real.exp (-(3*d))≤1:=by
 have h₀:0 < d:=by linarith
 have h₁:d≤ Real.exp d:=by linarith [Real.add_one_le_exp d]
 constructor
 ·apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
  rw [sq,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith
 apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
 rw [←Real.exp_add,Real.exp_le_one_iff]
 linarith
theorem volume_cost {r m d:ℕ} (hd:1≤ d) (hr:r≤ m) (hm:m≤ d) :
  24^m*((6:ℝ)^(r^2)*(1/Real.exp (-(3*(d:ℝ))))^r)≤ Real.exp (32*(d:ℝ)^2):=by
 have h₁:(24:ℝ)≤ Real.exp 24:=by linarith [Real.add_one_le_exp 24]
 have h₂:(6:ℝ)≤ Real.exp 5:=by linarith [Real.add_one_le_exp 5]
 rw [Real.exp_neg,one_div,inv_inv]
 have h₃:(1:ℝ)≤ d:=by exact_mod_cast hd
 apply le_trans (b:=Real.exp 24^d*(Real.exp 5^(d^2)*Real.exp (3*d)^d))
 ·have h₄:1≤ Real.exp (3*(d:ℝ)):=Real.one_le_exp_iff.mpr (by positivity)
  have hr':=hr.trans hm
  have ha:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤24) hm).trans
   (pow_le_pow_left₀ (by norm_num) h₁ d)
  have hb:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤6) (Nat.pow_le_pow_left hr' 2)).trans
   (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
  have he:=pow_le_pow_right₀ h₄ hr'
  exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
 rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,
  Real.exp_le_exp,Nat.cast_pow]
 nlinarith
end qa.qd
namespace qa.qd
variable {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H] {A:Finset G} {M m n:ℕ}
set_option maxHeartbeats 1800000 in
lemma qfF {ι:Type*} [DecidableEq ι] [Fintype ι]
  (hm:Fintype.card ι < m)
  (P:ι→(ι→ Fin m)→ Prop)
  (h : ∀ i v w,P i v→ P i w→(∀ j,j≠i→ v j=w j)→ v i=w i) :
  ∃ w, ∀ i, ¬P i w:=by
 have hm':0 < m:=by omega
 have:NeZero m:=⟨hm'.ne'⟩
 let W:=(univ:Finset (ι→ Fin m))
 let E:=fun i=>W.filter (P i)
 have he (i):(E i).card*m≤ W.card:=by
  have hh:(E i).card*(univ:Finset (Fin m)).card≤ W.card:=by
   rw [←card_product]
   apply card_le_card_of_injOn (fun p=>Function.update p.1 i p.2)
   ·exact fun _ _=>mem_univ _
   rintro ⟨v,a⟩ hv ⟨w,b⟩ hw e
   have hx : ∀ j,j≠i→ v j=w j:=by
    intro j hj
    simpa only [Function.update_of_ne hj] using congrFun e j
   refine Prod.ext (funext fun j => ?_) ?_
   ·by_cases hj:j=i
    ·subst j
     exact h i v w (mem_filter.mp (mem_product.mp hv).1).2
      (mem_filter.mp (mem_product.mp hw).1).2 hx
    exact hx j hj
   simpa using congrFun e i
  simpa using hh
 by_contra! hh
 have hS:W⊆univ.biUnion E:=by
  intro w hw
  obtain ⟨i,hi⟩:=hh w
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw,hi⟩⟩
 have h₁:=Nat.mul_le_mul_right m ((card_le_card hS).trans card_biUnion_le)
 rw [sum_mul] at h₁
 have h₂:=h₁.trans (sum_le_sum (fun i _=>he i))
 rw [sum_const,smul_eq_mul,card_univ,mul_comm] at h₂
 exact (Nat.mul_lt_mul_of_pos_right hm (card_pos.mpr (show W.Nonempty from univ_nonempty))).not_ge h₂
lemma qfG {x:ℝ} {i j:Fin m} {a b:ℤ} (hm:3*m≤ M)
  (ha : |x+(i.val:ℝ)*3 - (M:ℝ)*a| ≤ 1)
  (hb : |x+(j.val:ℝ)*3 - (M:ℝ)*b| ≤ 1):i=j:=by
 have h₁:(i.val:ℤ)*3 - j.val*3 - (M:ℤ)*(a-b)≤2:=by
  suffices (i.val:ℝ)*3 - j.val*3 - (M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
 have h₂:(j.val:ℤ)*3 - i.val*3+(M:ℤ)*(a-b)≤2:=by
  suffices (j.val:ℝ)*3 - i.val*3+(M:ℝ)*((a:ℝ)-(b:ℝ))≤2 by exact_mod_cast this
  linarith [(abs_le.mp ha).1,(abs_le.mp hb).2]
 apply Fin.ext
 rcases lt_trichotomy a b with h|rfl|h
 ·have h':=mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega) (Int.ofNat_nonneg M)
  omega
 ·simp only [sub_self,mul_zero] at h₁ h₂
  omega
 ·have h':=mul_le_mul_of_nonneg_left (show 1≤ a-b by omega) (Int.ofNat_nonneg M)
  omega
lemma qeC {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
  (h : ∀ z∈C, ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
  (n:ℕ) (z:G × ZMod M) (hz:z∈n • C) :
  ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-n*y| ≤ n:=by
 induction n generalizing z with
 | zero =>
  rw [zero_smul,Finset.mem_zero] at hz
  subst z
  exact ⟨0,by simp⟩
 | succ n ih =>
  rw [succ_nsmul] at hz
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_add.mp hz
  obtain ⟨k,hk,he⟩:=ih _ ha
  obtain ⟨l,hl,hf⟩:=h _ hb
  refine ⟨k+l,by simp [hk,hl],?_⟩
  rw [Prod.fst_add,map_add,Int.cast_add,Nat.cast_succ,abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
lemma qjJ {C:Finset (G × ZMod M)} {u:G →+ ℝ} {y:ℝ}
  (h : ∀ z∈C, ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |64*(u z.1-k)-y| ≤ 1)
  (z:G × ZMod M) (hz:z∈12 • C - 12 • C) :
  ∃ k:ℤ,(k:ZMod M)=z.2 ∧ |u z.1-k| < 1:=by
 obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp hz
 obtain ⟨k,hk,he⟩:=qeC h 12 _ ha
 obtain ⟨l,hl,hf⟩:=qeC h 12 _ hb
 refine ⟨k-l,by simp [hk,hl],?_⟩
 push_cast at he hf
 rw [Prod.fst_sub,map_sub,Int.cast_sub,abs_lt]
 constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hf).1,(abs_le.mp hf).2]
lemma qak (A B:Finset G) (n:ℕ):n • (A-B)=n • A - n • B:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]
  ext x
  constructor
  ·intro hx
   obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_add.mp hx
   obtain ⟨a,ha,b,hb',rfl⟩:=mem_sub.mp ha₀
   obtain ⟨c,hc,d,hd,rfl⟩:=mem_sub.mp hb₀
   exact mem_sub.mpr ⟨_,add_mem_add ha hc,_,add_mem_add hb' hd,by abel⟩
  intro hx
  obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_sub.mp hx
  obtain ⟨a,ha,c,hc,rfl⟩:=mem_add.mp ha₀
  obtain ⟨b,hb,d,hd,rfl⟩:=mem_add.mp hb₀
  exact mem_add.mpr ⟨_,sub_mem_sub ha hb,_,sub_mem_sub hc hd,by abel⟩
lemma qbT (f:G →+ H) (A:Finset G):(A-A).image f=A.image f - A.image f:=by
 ext x
 constructor
 ·intro hx
  obtain ⟨_,ha₀,rfl⟩:=mem_image.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩:=mem_sub.mp ha₀
  rw [map_sub]
  exact sub_mem_sub (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
 intro hx
 obtain ⟨_,ha₀,_,hb₀,rfl⟩:=mem_sub.mp hx
 obtain ⟨a,ha,rfl⟩:=mem_image.mp ha₀
 obtain ⟨b,hb,rfl⟩:=mem_image.mp hb₀
 exact mem_image.mpr ⟨_,sub_mem_sub ha hb,map_sub f _ _⟩
lemma qfl (ha:A.Nonempty):0∈A-A:=by
 obtain ⟨a,ha⟩:=ha
 simpa using sub_mem_sub ha ha
lemma qgv {a b c:G} (ha:a∈n • (A-A)) (hb:b∈m • (A-A))
  (hc:c∈M • (A-A)):a+b-c∈(n+m+M) • (A-A):=by
 rw [add_nsmul,add_nsmul,sub_eq_add_neg (a+b)]
 refine add_mem_add (add_mem_add ha hb) ?_
 rw [qak] at hc ⊢
 obtain ⟨x,hx,y,hy,rfl⟩:=mem_sub.mp hc
 rw [neg_sub]
 exact sub_mem_sub hy hx
end qa.qd
end
section
open Finset
namespace qa.Scale
open qb Real
variable {P:Finset ℂ}
open scoped Pointwise
lemma qas {E:Finset ℂ} (h:E⊆P) :
  ((P \ E).card:ℝ)+E.card=P.card:=by exact_mod_cast card_sdiff_add_card_eq_card h
lemma qct {E:Finset ℂ} {k:ℝ} (h:E⊆P) (hn:(0:ℝ) < P.card)
  (he:((P \ E).card:ℝ)*P.card≤ k) (hk:k≤(P.card:ℝ)^2/4) :
  3*P.card≤4*E.card:=by
 have hh:((P \ E).card:ℝ)≤ P.card/4:=by
  apply le_of_mul_le_mul_right _ hn
  linarith
 have ha:3*(P.card:ℝ)≤4*E.card:=by linarith [qas h]
 exact_mod_cast ha
end qa.Scale
namespace qa.Scale
open qb Real
lemma fibers {α β:Type*} [DecidableEq β] {A:Finset α} {B:Finset β}
  {f:α→β} {D:ℝ}
  (h : ∀ x∈A,f x∈B) (he : ∀ y∈B,((A.filter fun x=>f x=y).card:ℝ)≤ D) :
  (A.card:ℝ)≤ B.card*D:=by
 rw [card_eq_sum_card_fiberwise h,Nat.cast_sum,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum he
lemma vq {α β:Type*} [DecidableEq β] (S:Finset α) (f:α→β) :
  ∃ A⊆S,A.card=(S.image f).card∧Set.InjOn f (A:Set α):=by
 obtain ⟨A,ha,he,hf⟩:=exists_subset_injOn_image_eq_of_surjOn (f:=f) S (S.image f)
  (fun _ hx=>mem_image.mp hx)
 exact ⟨A,ha,(card_image_iff.mpr he).symm.trans (congrArg Finset.card hf),he⟩
end qa.Scale
namespace qa.Scale
open qb Real
variable {n:ℕ}
variable {t:ℝ}
set_option maxHeartbeats 1800000 in
lemma qjA {x y X Y α β:ℂ} (hn:1≤ n)
  (ht:512*n≤ t) (hx:1 ≤ ‖x‖) (hy:1 ≤ ‖y‖) (hX:1 ≤ ‖X‖)
  (hd:t*‖x-X‖ ≤ 4) (hd':t*‖y-Y‖ ≤ 4)
  (h:y=α*x) (h':Y=β*X) :
  32*(n:ℝ)*‖β/α-1‖ ≤ 1:=by
 have hn':1≤(n:ℝ):=by exact_mod_cast hn
 have ht':0 < t:=by linarith
 have hx':=norm_pos_iff.mp (by linarith:0 < ‖x‖)
 have hy':=norm_pos_iff.mp (by linarith:0 < ‖y‖)
 have hX':=norm_pos_iff.mp (by linarith:0 < ‖X‖)
 have h₁ : ‖x‖ ≤ 2*‖X‖:=by
  have hq : ‖x-X‖ ≤ 1:=le_of_mul_le_mul_left (by linarith) ht'
  linarith [norm_le_norm_sub_add x X]
 have h₂:β/α-1=((Y-y)*x+y*(x-X))/(y*X):=by
  rw [show β=Y/X from (eq_div_iff hX').mpr h'.symm,
   show α=y/x from (eq_div_iff hx').mpr h.symm]
  field_simp
  ring
 rw [h₂,norm_div,norm_mul y X,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
 apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity:0≤32*(n:ℝ))).trans
 rw [norm_mul,norm_mul,norm_sub_rev Y y]
 have h₃:32*(n:ℝ)*‖x-X‖ ≤ 1/4:=by
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (x-X))]
 have h₄:32*(n:ℝ)*‖y-Y‖ ≤ 1/4:=by
  linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (y-Y))]
 have h₅:=mul_le_mul_of_nonneg_right h₃ (norm_nonneg y)
 have h₆:=mul_le_mul_of_nonneg_right h₄ (norm_nonneg x)
 linarith [le_mul_of_one_le_left (norm_nonneg X) hy,le_mul_of_one_le_right (norm_nonneg y) hX]
end qa.Scale
end
section
open Finset
open scoped ComplexConjugate
namespace qa
namespace Beck
variable {E:Subfield ℂ} {x y:ℂ}
lemma qee {f:ℂ→ₗ[E] ℂ} (hy:y≠0) (h:x/y∈E) :
  f x*y=f y*x:=by
 let c:E:=⟨x/y,h⟩
 have he:x=c • y:=(div_mul_cancel₀ _ hy).symm
 rw [he,map_smul,Subfield.smul_def,Subfield.smul_def,smul_eq_mul,smul_eq_mul]
 ring
end Beck
end qa
namespace qa.Beck
lemma qdZ {z w:ℂ} (h : ‖z‖ = ‖z-w‖) :
  z*conj w+conj z*w=w*conj w:=by
 have he:z*conj z=(z-w)*conj (z-w):=by
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
 rw [map_sub] at he
 linear_combination he
end qa.Beck
end
section
open Finset
namespace qa.qb
open Filter
theorem retained {m n d f a:ℝ}
  (hm:0≤ m) (hn:4≤ n) (hf:1048576*(m+1)^2≤ f) (hd:d*f≤ n)
  (h:n*n-n≤ a+m*(192*n^2/(2048*(m+1))+2*d*(n*(2048*(m+1))))) :
  n^2/2≤ a:=by
 have hn':0≤ n:=by linarith
 have hb:0 < m+1:=by positivity
 have h₁:m*(192*n^2/(2048*(m+1)))≤ n^2/8:=by
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hm (sq_nonneg n)]
 have h₂:m*(2*d*(n*(2048*(m+1))))≤ n^2/8:=by
  by_cases hh:0≤ d
  ·have hh':32768*m*(m+1)≤ f:=by
    nlinarith [sq_nonneg m]
   have hh'':=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hh' hh).trans hd) hn'
   linarith
  ·have:=mul_nonpos_of_nonneg_of_nonpos (show 0≤ m*(2*(n*(2048*(m+1)))) by positivity)
    (le_of_not_ge hh)
   nlinarith
 nlinarith
end qa.qb
end
section
open Cardinal
namespace qa
lemma qdq {K L:Type} [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] (f:K →+* ℂ) :
  ∃ g:L →+* ℂ, ∀ x,g (algebraMap K L x)=f x:=by
 let:Algebra K ℂ:=f.toAlgebra
 let g:L→ₐ[K] ℂ:=IsAlgClosed.lift
 exact ⟨g.toRingHom,fun x=>g.commutes x⟩
lemma qiI {F:Type} [Field F] [Algebra F ℂ] {ι:Type} {v:ι→ℂ} (h:IsTranscendenceBasis F v)
  (p:Equiv.Perm ι) : ∃ g:ℂ →+* ℂ, ∀ i,g (v i)=v (p i):=by
 let E:=IntermediateField.adjoin F (Set.range v)
 let E':=IntermediateField.adjoin F (Set.range (v ∘ p))
 have hv:=h.1
 have hw:=hv.comp p p.injective
 let e:E ≃ₐ[F] E':=hv.aevalEquivField.symm.trans hw.aevalEquivField
 let f:=(E'.val.comp e.toAlgHom).toRingHom
 let:Algebra.IsAlgebraic E ℂ:=h.isAlgebraic_field
 obtain ⟨g,hg⟩:=qdq (L:=ℂ) f
 refine ⟨g,fun i => ?_⟩
 let a:=algebraMap (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i)
 have hi:=hg (hv.aevalEquivField a)
 change g (hv.aevalEquivField a:ℂ) =
  (hw.aevalEquivField (hv.aevalEquivField.symm (hv.aevalEquivField a)):ℂ) at hi
 rw [AlgEquiv.symm_apply_apply] at hi
 simpa only [a,AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe,
  MvPolynomial.aeval_X,Function.comp_apply] using hi
set_option maxHeartbeats 1800000 in
lemma qhp {K:Subfield ℂ} {x:K}
  (h:Transcendental ℚ x):Infinite (K →+* ℂ):=by
 have h':Transcendental ℚ (x:ℂ):=fun e =>
  h ((isAlgebraic_algHom_iff K.subtype.toRatAlgHom K.subtype.toRatAlgHom.injective).mp e)
 have hi:AlgebraicIndepOn ℚ id {(x:ℂ)}:=
  (algebraicIndependent_singleton_iff (x:=id ∘ ((↑):({(x:ℂ)} : Set ℂ)→ℂ))
   (⟨x,rfl⟩:({(x:ℂ)} : Set ℂ))).mpr h'
 obtain ⟨S,hs,hv⟩:=exists_isTranscendenceBasis_superset hi
 let j:S:=⟨x,hs rfl⟩
 let:Nonempty S:=⟨j⟩
 have:Infinite S:=by
  by_contra! hh
  have hr:=hv.lift_rank_eq_max_lift
  simp only [lift_id,Complex.rank_rat_complex] at hr
  exact aleph0_lt_continuum.not_ge (hr.le.trans
   (max_le (max_le mk_le_aleph0 mk_lt_aleph0.le) le_rfl))
 choose f hf using fun k:S=>qiI hv (Equiv.swap j k)
 have hx (k:S):f k ↑x=k:=by simpa using hf k j
 apply Infinite.of_injective (fun k=>(f k).comp K.subtype)
 intro i k e
 have he:f i ↑x=f k ↑x:=DFunLike.congr_fun e x
 exact Subtype.ext ((hx i).symm.trans (he.trans (hx k)))
lemma qiu (K:Subfield ℂ) [Finite (K →+* ℂ)] :
  NumberField K:=by
 have:Algebra.IsAlgebraic ℚ K:=by
  constructor
  intro x
  by_contra hx
  have:=qhp (x:=x) hx
  exact not_finite (K →+* ℂ)
 have:Module.Finite ℚ K:=by
  apply Module.rank_lt_aleph0_iff.mp
  by_contra! h
  obtain ⟨g,_⟩:=qdq (L:=AlgebraicClosure K) K.subtype
  have he:Function.Injective (fun e:Field.Emb ℚ K=>g.comp e.toRingHom):=by
   intro e f hef
   exact AlgHom.ext (fun x=>g.injective (DFunLike.congr_fun hef x))
  have hc:=(mk_le_of_injective he).trans_lt mk_lt_aleph0
  rw [Field.Emb.cardinal_eq_two_pow_rank h] at hc
  exact (h.trans_lt (Cardinal.cantor _)).not_ge hc.le
 exact ⟨⟩
end qa
end
section
open Finset
namespace qa.Scale
open qb Real
open qa.qd
variable {ι:Type*} [Fintype ι]
lemma qbm {α:Type*} [DecidableEq α] (B:ι→ Finset α) {x:ℝ}
  (hb : ∀ i,((B i).card:ℝ)≤ x) :
  ((univ.biUnion B).card:ℝ)≤ Fintype.card ι*x:=by
 apply (Nat.cast_le.mpr card_biUnion_le).trans
 rw [Nat.cast_sum,←card_univ,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>hb i
end qa.Scale
namespace qa.Scale
open qb Real
open qa.qd
variable {ι:Type*} [Fintype ι] {i:ι}
lemma qdi (c t:ι→ℂ) : ‖c ⬝ᵥ t‖ ≤ Fintype.card ι * ‖c‖ * ‖t‖:=by
 rw [dotProduct,mul_assoc,←card_univ,←nsmul_eq_mul,←sum_const]
 apply (norm_sum_le ..).trans
 exact sum_le_sum fun i _=>by
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
end qa.Scale
namespace qa.Scale
open qb Real
open qa.qd
variable {ι:Type*} [Fintype ι] {i:ι}
variable {α:Type*}
lemma qcA {β:Type*} [DecidableEq β] (A:Finset α) (F:α→ Finset β)
  {r:ℝ} (h : ∀ i∈A,((F i).card:ℝ)≤ r) :
  ((A.biUnion F).card:ℝ)≤ A.card*r:=by
 apply (Nat.cast_le.mpr card_biUnion_le).trans
 rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
 exact sum_le_sum h
end qa.Scale
namespace qa.Scale
open qb Real
variable {P:Finset ℂ} {H:ℝ}
open qa.qd
variable {q y:ℝ}
variable {S U:Finset ℂ} {u v:ℝ}
variable {x y':ℂ}
variable {D:ℝ}
set_option maxHeartbeats 1800000 in
lemma qcS {x x' y y' z₁ z₂:ℂ} {D H u L n:ℝ}
  (hl:0 < L) (hL:L ≤ ‖x‖) (hn:0≤ n)
  (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
  (hx : ‖x-x'‖ ≤ u) (hy : ‖y-y'‖ ≤ u)
  (h₃ : ‖z₂‖ ≤ H) (h₄:1 ≤ ‖z₂‖*H)
  (hk:n*H*(D+u+D+H*u)≤ L) :
  n * ‖z₁/z₂ - 1‖ ≤ 1:=by
 have hp:0 < ‖z₂‖:=by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro he
  rw [←he,zero_mul] at h₄
  norm_num at h₄
 have hh:0≤ H:=hp.le.trans h₃
 have hd : ‖z₁-z₂‖*‖x‖ ≤ D+u+D+H*u:=by
  rw [←norm_mul,show (z₁-z₂)*x=((z₁*x-y)+(y-y'))+(y'-z₂*x') - z₂*(x-x') by ring]
  rw [norm_sub_rev] at h₁
  apply norm_sub_le_of_le (by exact (norm_add_le ..).trans (add_le_add
   ((norm_add_le ..).trans (add_le_add h₁ hy)) h₂))
  rw [norm_mul]
  exact mul_le_mul h₃ hx (norm_nonneg _) hh
 have ht:=(mul_le_mul_of_nonneg_left hd (mul_nonneg hn hh)).trans (hk.trans hL)
 have hu:n * ‖z₁-z₂‖ * H≤1:=by
  apply le_of_mul_le_mul_right _ (hl.trans_le hL)
  linarith only [ht]
 rw [div_sub_one (norm_ne_zero_iff.mp hp.ne'),norm_div,←mul_div_assoc,div_le_iff₀ hp,one_mul]
 apply le_of_mul_le_mul_right (hu.trans h₄)
 linarith
lemma qat {V:Finset ℂ} (hu:U⊆S) (hv:V⊆U)
  (h:((S \ U).card:ℝ)≤ u) (h':((U \ V).card:ℝ)≤ v) :
  ((S \ V).card:ℝ)≤ u+v:=by
 have he:(S \ V).card=(S \ U).card+(U \ V).card:=by
  have:=card_sdiff_add_card_eq_card hu
  have:=card_sdiff_add_card_eq_card hv
  have:=card_sdiff_add_card_eq_card (hv.trans hu)
  omega
 rw [he,Nat.cast_add];exact add_le_add h h'
lemma cropCost (q:ℝ) (P:Finset ℂ) (h:0≤ q) :
  exp (-11*q)*(P.card:ℝ)^2≤(exp (-5*q)*P.card)^2:=by
 rw [mul_pow,←Real.exp_nat_mul]
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 rw [exp_le_exp]
 push_cast
 linarith
end qa.Scale
namespace qa.Scale
open qb Real
variable {t:ℝ}
lemma qhj {α β:Type*} [DecidableEq β] (f:α→β) {X:Finset α} {b K:ℝ}
  (hb:0≤ b) (hc:((X.image f).card:ℝ)≤ K) (h:K*b < (X.card:ℝ)) :
  ∃ u,b < ((X.filter fun x=>f x=u).card:ℝ):=by
 by_contra! hn
 apply h.not_ge
 apply le_trans _ (mul_le_mul_of_nonneg_right hc hb)
 conv_lhs=>rw [card_eq_sum_card_fiberwise (f:=f) (t:=X.image f)
  (fun _ hx=>mem_image_of_mem _ hx),Nat.cast_sum]
 rw [←nsmul_eq_mul]
 exact sum_le_card_nsmul _ _ _ (fun u _=>hn u)
end qa.Scale
namespace qa.qE
open qa.qd
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {D:Module.End ℝ V} {u:V}
lemma qiU {r:ℝ} (h : ∀ x, ‖D x‖ ≤ r * ‖x‖) (hr:0≤ r)
  (j:ℕ) (u:V) : ‖(D^j) u‖ ≤ r^j * ‖u‖:=by
 induction j with
 | zero=>simp
 | succ j ih =>
  rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left ih hr)
end qa.qE
end
section
open Finset
open scoped ComplexConjugate
namespace qa.qE
variable {m:ℕ}
lemma qju {w:ℕ→ℂ} {z:ℂ}
  (h : ∑ j∈range (m+1),w j*z^j=0)
  (h' : ∑ j∈range (m+1),w j*(conj z)^j=0) :
  ∑ j∈range (m+1),((w j).re:ℂ)*z^j=0:=by
 have hh:=congrArg (starRingEnd ℂ) h'
 simp only [map_sum,map_mul,map_pow,Complex.conj_conj,map_zero] at hh
 have he:=congrArg₂ (·+ ·) h hh
 rw [←sum_add_distrib,zero_add] at he
 apply (mul_right_injective₀ (show (2:ℂ)≠0 by norm_num))
 dsimp only
 rw [mul_zero,←he,mul_sum]
 refine sum_congr rfl fun j _ => ?_
 rw [←add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc]
end qa.qE
end
section
open Finset qa.qd
open scoped Pointwise
namespace qa.qE
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L:ℝ} {K:Set V}
lemma separate {x:V} (hk:IsCompact K) (hc:Convex ℝ K)
  (hz:0∈K) (hn : ∀ y∈K, -y∈K) (hx:x ∉ K) :
  ∃ f:V→L[ℝ] ℝ, ‖f‖ = 1 ∧ ∀ y∈K, |f y| ≤ ‖x‖:=by
 obtain ⟨g,a,hg,ha⟩:=geometric_hahn_banach_closed_point hc hk.isClosed hx
 have he:g≠0:=by
  intro he
  have:=(hg 0 hz).trans ha
  simp [he] at this
 have hp:=norm_pos_iff.mpr he
 let f:V→L[ℝ] ℝ:=‖g‖⁻¹ • g
 have hf : ‖f‖ = 1:=by
  unfold f
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
 have ht (y) (hy:y∈K):f y ≤ ‖x‖:=by
  have hl:f y≤ f x:=
   mul_le_mul_of_nonneg_left ((hg _ hy).trans ha).le (inv_nonneg.mpr hp.le)
  apply hl.trans
  simpa only [hf,one_mul] using (le_abs_self (f x)).trans (f.le_opNorm x)
 refine ⟨f,hf,fun y hy=>abs_le.mpr ⟨?_,ht _ hy⟩⟩
 simpa using neg_le_neg (ht _ (hn _ hy))
end qa.qE
end
section
open Finset qa.qd Real
open scoped Pointwise
namespace qa.qE
variable {G:Type*} [AddCommGroup G] [DecidableEq G] {X:Finset G}
lemma qcw {z d e:G} (hz:z∈4 • X - 4 • X) (hd:d∈X-X) (he:e∈X-X) :
  z+(d-e)∈6 • X - 6 • X:=by
 obtain ⟨p,hp,q,hq,rfl⟩:=mem_sub.mp hz
 obtain ⟨u,hu,v,hv,rfl⟩:=mem_sub.mp hd
 obtain ⟨s,hs,t,ht,rfl⟩:=mem_sub.mp he
 rw [show (6:ℕ)=4+2 by rfl,add_nsmul,two_nsmul,
  show p-q+(u-v-(s-t))=p+(u+t) - (q+(v+s)) by abel]
 exact sub_mem_sub (add_mem_add hp (add_mem_add hu ht)) (add_mem_add hq (add_mem_add hv hs))
end qa.qE
end
section
open Finset qa.qd Real MeasureTheory Metric
open scoped Pointwise
namespace qa.qE
variable {ι:Type*} [Fintype ι] {R δ:ℝ}
lemma qbo (C:Finset (ι→ℝ)) (hR:0≤ R) (hδ:0≤δ)
  (hc : ∀ x∈closedBall (0:ι→ℝ) R, ∃ y∈C, ‖x-y‖ ≤ δ) :
  R^(Fintype.card ι)≤ C.card*δ^(Fintype.card ι):=by
 have hs:closedBall (0:ι→ℝ) R ⊆ ⋃ y∈C,closedBall y δ:=by
  intro x hx
  obtain ⟨y,hy,hh⟩:=hc _ hx
  exact Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (by rw [dist_eq_norm];exact hh)⟩
 have hh:=(measure_mono (μ:=volume) hs).trans
  (measure_biUnion_finset_le C fun y=>closedBall y δ)
 simp only [Real.volume_pi_closedBall _ hR,Real.volume_pi_closedBall _ hδ,sum_const,
  nsmul_eq_mul] at hh
 have he:(2*R)^(Fintype.card ι)≤(C.card:ℝ)*(2*δ)^(Fintype.card ι):=by
  rw [←ENNReal.ofReal_le_ofReal_iff (by positivity:0≤(C.card:ℝ)*(2*δ)^(Fintype.card ι)),
   ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact hh
 rw [mul_pow,mul_pow,mul_left_comm] at he
 exact le_of_mul_le_mul_left he (by positivity)
end qa.qE
end
section
open Finset qa.qd Real
namespace qa.Scale
open qb
variable {q v:ℝ} {ι:Type*} [Fintype ι] {b:ι→ℂ}
open scoped Pointwise
lemma qgu {V W:Type*} [AddCommGroup V] [DecidableEq V] [NormedAddCommGroup W]
  (φ:V →+ W) {X:Finset V} {B:ℝ} (h : ∀ x∈X, ∀ y∈X, ‖φ (x-y)‖ ≤ B)
  (n:ℕ) : ∀ x∈n • X - n • X, ‖φ x‖ ≤ n*B:=by
 induction n with
 | zero=>simp
 | succ n ih =>
  intro x hx
  rw [succ_nsmul] at hx
  obtain ⟨p,hp,q,hq,rfl⟩:=mem_sub.mp hx
  obtain ⟨u,hu,a,ha,rfl⟩:=mem_add.mp hp
  obtain ⟨v,hv,b,hb,rfl⟩:=mem_add.mp hq
  rw [add_sub_add_comm,map_add,Nat.cast_succ,add_mul,one_mul]
  exact norm_add_le_of_le (ih _ (sub_mem_sub hu hv)) (h a ha b hb)
end qa.Scale
end
section
open Finset Real
open scoped ComplexConjugate
namespace qa.Scale
open qb
variable {ι:Type*} [Fintype ι]
namespace qm
variable {β:Type*} [Fintype β] {j:β}
variable {x y:ι→ℂ} {H:ℝ}
lemma qbb {X:Type*} [NormedAddCommGroup X] {x y:β→ X}
  (hx : ‖x‖ ≤ H) (hy : ‖y‖ ≤ H) : ‖Sum.elim x y‖ ≤ H:=by
 apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr
 rintro (j|j)
 ·exact (norm_le_pi_norm x j).trans hx
 exact (norm_le_pi_norm y j).trans hy
end qm
namespace qm
variable {α:ℂ}
lemma qdC (hc:α≠0) :
  |‖α‖ - 1| ≤ |‖α‖ - ‖α⁻¹‖|:=by
 rw [norm_inv]
 rcases le_total 1 ‖α‖ with h|h
 ·rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (sub_le_sub_left (inv_le_one_of_one_le₀ h) _).trans (le_abs_self _)
 rw [abs_of_nonpos (sub_nonpos.mpr h)]
 have he:=(one_le_inv₀ (norm_pos_iff.mpr hc)).mpr h
 exact le_trans (by linarith : -(‖α‖-1) ≤ -(‖α‖-‖α‖⁻¹)) (neg_le_abs _)
end qm
end qa.Scale
end
section
open Finset Real
namespace qa.Scale
open qb
lemma qln {α:Type*} {t:Finset α} {p:α→ Prop}
  {d₁ d₂:DecidablePred p} {b:ℝ} (h:((@Finset.filter _ p d₁ t).card:ℝ)≤ b) :
  ((@Finset.filter _ p d₂ t).card:ℝ)≤ b:=by
 rw [Subsingleton.elim d₂ d₁]
 exact h
end qa.Scale
namespace qa.qb
variable {b v:ℝ} {N:ℕ}
lemma qlz (hb:0 < b) (hl:b≤ v) (hu:v≤ b*exp N) :
  ∃ i∈range (N+1),b*exp (i:ℝ)≤ v∧v≤3*(b*exp (i:ℝ)):=by
 induction N with
 | zero =>
  simp only [Nat.cast_zero,exp_zero,mul_one] at hu
  exact ⟨0,by simp,by simpa,by simp; linarith⟩
 | succ N ih =>
  by_cases he:v≤ b*exp N
  ·obtain ⟨i,hi,h⟩:=ih he
   exact ⟨i,range_mono (by omega:N+1≤ N+1+1) hi,h⟩
  refine ⟨N,mem_range.mpr (by omega),le_of_not_ge he,hu.trans ?_⟩
  rw [Nat.cast_succ,exp_add,←mul_assoc,mul_comm (3:ℝ)]
  gcongr
  linarith [Real.exp_one_lt_d9]
end qa.qb
end
section
open Finset Real MeasureTheory Filter Polynomial
open scoped Topology
namespace qa.qq
lemma qdL {P:ℝ[X]} (hd:0 < P.natDegree)
  (h : ∀ n:ℕ,0≤ P.eval (n:ℝ)):0≤ P.leadingCoeff:=by
 by_contra! hn
 have ht:=(-P).tendsto_atTop_of_leadingCoeff_nonneg
  (natDegree_pos_iff_degree_pos.mp (by simpa))
  (by rw [leadingCoeff_neg]; exact neg_nonneg.mpr hn.le)
 obtain ⟨n,hn⟩:=((ht.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
  (eventually_gt_atTop 0)).exists
 simp only [Function.comp_apply,eval_neg] at hn
 linarith [h n]
lemma qgp {P Q:ℝ[X]} (h : ∀ n:ℕ,0≤ P.eval (n:ℝ))
  (he : ∀ n:ℕ,P.eval (n:ℝ)≤ Q.eval (n:ℝ)):P.natDegree≤ Q.natDegree:=by
 by_contra! hd
 have hp:=lt_of_le_of_lt (Nat.zero_le _) hd
 have h₁:=qdL hp h
 have h₂:=qdL (P:= -(P-Q)) (by
   rw [natDegree_neg,natDegree_sub_eq_left_of_natDegree_lt hd]
   exact hp) (by intro n; simpa using he n)
 rw [leadingCoeff_neg,leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)] at h₂
 have h₀:=leadingCoeff_eq_zero.mp (le_antisymm (neg_nonneg.mp h₂) h₁)
 simp [h₀] at hp
lemma qdm {P:ℝ[X]} (h : ∀ n:ℤ,0 < P.eval (n:ℝ))
  (h₀ : ∃ n:ℤ,P.eval (n:ℝ)≠P.eval 0):2≤ P.natDegree:=by
 by_contra! hd
 have ht:=eq_X_add_C_of_natDegree_le_one (p:=P) (by omega)
 have hv (n:ℤ):0 < P.coeff 1*n+P.coeff 0:=by
  simpa using (show 0 < eval (n:ℝ) (C (P.coeff 1)*X+C (P.coeff 0)) from
   ht ▸ h n)
 have hz:P.coeff 1=0:=by
  rcases lt_trichotomy 0 (P.coeff 1) with ha|ha|ha
  ·obtain ⟨n,hn⟩:=exists_int_gt (P.coeff 0/P.coeff 1)
   have hu:=(div_lt_iff₀ ha).mp hn
   have hw:=hv (-n)
   push_cast at hw
   nlinarith
  ·exact ha.symm
  obtain ⟨n,hn⟩:=exists_int_gt (P.coeff 0/(-P.coeff 1))
  have hu:=(div_lt_iff₀ (by linarith:0 < - P.coeff 1)).mp hn
  nlinarith [hv n]
 obtain ⟨n,hn⟩:=h₀
 apply hn
 conv_lhs=>rw [ht]
 conv_rhs=>rw [ht]
 simp [hz]
lemma qlE {P Q S:ℝ[X]}
  (hp : ∀ n:ℤ,0 < P.eval (n:ℝ)) (hq : ∀ n:ℤ,0 < Q.eval (n:ℝ))
  (hp' : ∃ n:ℤ,P.eval (n:ℝ)≠P.eval 0)
  (hq' : ∃ n:ℤ,Q.eval (n:ℝ)≠Q.eval 0)
  (hs:S.natDegree≤3) (he : ∀ n:ℤ,P.eval (n:ℝ)*Q.eval (n:ℝ)≤ S.eval (n:ℝ)) :
  False:=by
 have hm:=qgp (P:=P*Q) (Q:=S)
  (by intro n; simpa using (mul_pos (hp n) (hq n)).le)
  (by intro n; simpa using he n)
 rw [natDegree_mul (by intro e; simpa [e] using hp 0) (by intro e; simpa [e] using hq 0)] at hm
 have hl:=qdm hp hp'
 have hr:=qdm hq hq'
 omega
end qa.qq
namespace qa.qq
section Translate
variable {E:Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ:Measure E} [μ.IsAddRightInvariant] {a:E}
lemma qcD {p:E→ Prop} (h : ∀ᵐ z ∂μ,p z) (a:E) :
  ∀ᵐ z ∂μ,p (z+a):=(measurePreserving_add_right μ a).quasiMeasurePreserving.ae h
lemma qls {p:E→ Prop} (h : ∀ᵐ z ∂μ,p z) (a:E) :
  ∀ᵐ z ∂μ, ∀ i:ℤ,p (z+i • a):=ae_all_iff.mpr (fun _=>qcD h _)
end Translate
end qa.qq
end
section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace qa.qq
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν:Measure Y}
lemma qii [SFinite ν] {p:X × Y→ Prop}
  (hp:MeasurableSet {x | p x}):MeasurableSet {x | ∀ᵐ y ∂ν,p (x,y)}:=by
 simp only [ae_iff]
 exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν:=ν) hp.compl) measurable_const
lemma qdS {p q:X→ Prop} (hp:MeasurableSet {x | p x})
  (hq:MeasurableSet {x | q x}):MeasurableSet {x | p x→ q x}:=by
 simp only [imp_iff_not_or]
 exact hp.compl.union hq
lemma qlp {p q:X→ Prop} (hp:MeasurableSet {x | p x})
  (hq:MeasurableSet {x | q x}):MeasurableSet {x | p x ↔ q x}:=by
 simp only [iff_iff_implies_and_implies,ofPred_and]
 exact (qdS hp hq).inter (qdS hq hp)
end qa.qq
namespace qa.qq
section Haar
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {m₀:Measure E} [m₀.IsAddHaarMeasure]
lemma qhL (e:E ≃ₗ[ℝ] E) {p:E→ Prop} :
  (∀ᵐ x ∂m₀,p (e x)) ↔ ∀ᵐ x ∂m₀,p x:=by
 rw [ae_iff,ae_iff]
 change m₀ (e ⁻¹' {x | ¬p x})=0 ↔ _
 rw [Measure.addHaar_preimage_linearEquiv,←LinearEquiv.coe_det,mul_eq_zero,
  or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (Units.ne_zero _)))]
end Haar
end qa.qq
namespace qa.qq
variable {K:Type} [RCLike K] {t u v r:K}
lemma qfe (u:K) : ∀ᵐ v ∂volume,v≠u:=by simp [ae_iff]
lemma qfx (a:K) {b:K} (hb:b≠0)
  {p:K→ Prop} (hp : ∀ᵐ t ∂volume,p t) : ∀ᵐ t ∂volume,p ((t+a)/b):=by
 let l:=(LinearEquiv.smulOfNeZero K K b⁻¹ (inv_ne_zero hb)).restrictScalars ℝ
 have he : ∀ᵐ x ∂volume,p (l x):=(qhL l).mpr hp
 filter_upwards [qcD he a] with t ht
 rw [div_eq_mul_inv,mul_comm]
 exact ht
lemma qlC (u:K) {p:K→ Prop} (hp : ∀ᵐ t ∂volume,p t) :
  ∀ᵐ v ∂volume, ∀ᵐ r ∂volume,p ((v+r*u)/(1+r)):=by
 obtain ⟨S,hs,hm,he⟩:=exists_measurable_superset_of_null (ae_iff.mp hp)
 have hu : ∀ᵐ t ∂volume,t ∉ S:=by simpa [ae_iff] using he
 have hm':MeasurableSet {x:K × K | (x.1+x.2*u)/(1+x.2) ∉ S}:=
  (show Measurable (fun x:K × K=>(x.1+x.2*u)/(1+x.2)) by fun_prop) hm.compl
 suffices hw : ∀ᵐ v ∂volume, ∀ᵐ r ∂volume,(v+r*u)/(1+r) ∉ S from
  hw.mono fun _ h=>h.mono fun _ hy=>by_contra fun hz=>hy (hs hz)
 apply (Measure.ae_ae_comm (p:=fun v r=>(v+r*u)/(1+r) ∉ S) hm').mpr
 filter_upwards [qfe (-1:K)] with r hr
 exact qfx _ (by simpa [add_comm] using sub_ne_zero.mpr hr) hu
lemma qlW (c:K) (hc : ‖c‖ = 1) :
  MeasurePreserving (fun x:K=>c*x) volume volume:=by
 let e:K ≃ₗᵢ[ℝ] K:=
  { (LinearEquiv.smulOfNeZero K K c (by intro h; simp [h] at hc)).restrictScalars ℝ with
   norm_map':=by
    intro x
    change ‖c*x‖ = _
    rw [norm_mul,hc,one_mul] }
 exact e.measurePreserving
end qa.qq
namespace qa.qq
lemma qlN {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ:Measure X} {ν:Measure Y} {g:X→ Y} (hg:MeasurePreserving g μ ν)
  {f:Y→ℝ≥0∞} (hf:Measurable f) :
  (μ.withDensity (f ∘ g)).map g=ν.withDensity f:=by
 ext s hs
 rw [Measure.map_apply hg.measurable hs,withDensity_apply _ (hg.measurable hs),
  withDensity_apply _ hs,←hg.map_eq,setLIntegral_map hs hf hg.measurable]
 rfl
end qa.qq
namespace qa.qq
open ProbabilityTheory
lemma qlq {X Y T:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace T] {μ:Measure X} {ν:Measure Y} {ρ:Measure T}
  [SFinite μ] [SFinite ν] [SFinite ρ] {p:X→ Y→ T→ Prop}
  (hp:MeasurableSet {z:X × Y × T | p z.1 z.2.1 z.2.2})
  (h : ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ, ∀ᵐ x ∂μ,p x y t) :
  ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ t ∂ρ,p x y t:=by
 refine Eventually.mono ((Measure.ae_ae_comm (ν:=ν.prod ρ)
  (p:=fun x z=>p x z.1 z.2) hp).mpr ?_) (fun x hx =>
   Measure.ae_ae_of_ae_prod (p:=fun z=>p x z.1 z.2) hx)
 apply (Measure.ae_prod_iff_ae_ae ?_).mpr h
 exact qii (p:=fun z:(Y × T) × X=>p z.2 z.1.1 z.1.2)
  (measurable_swap hp)
end qa.qq
namespace qa.qq
variable {Ω:Type*} [MeasurableSpace Ω] {m:Measure Ω}
lemma qlr {X:Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [FirstCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {f:Ω→ X} (hf:Measurable f) (m:Measure Ω) :
  ∀ᵐ t ∂m, ∀ S∈ae m, ∃ u:ℕ→Ω,(∀ i,u i∈S) ∧
   Tendsto (fun i=>f (u i)) atTop (𝓝 (f t)):=by
 have hs : ∀ᵐ y ∂m.map f,y∈(m.map f).support:=Measure.support_mem_ae
 filter_upwards [ae_of_ae_map hf.aemeasurable hs] with t ht S hS
 have hcl:f t∈closure (f '' S):=by
  apply _root_.mem_closure_iff.mpr
  intro U hU hu
  have hpos:=(Measure.mem_support_iff_forall _).mp ht U (hU.mem_nhds hu)
  rw [Measure.map_apply hf hU.measurableSet] at hpos
  by_contra h
  apply hpos.ne'
  exact measure_mono_null (fun a ha hsa=>h ⟨f a,ha,a,hsa,rfl⟩) hS
 obtain ⟨v,hv,hv'⟩:=mem_closure_iff_seq_limit.mp hcl
 choose u hu he using hv
 exact ⟨u,hu,by simpa only [he] using hv'⟩
end qa.qq
namespace qa.qq
lemma qlu {E:Type*} [MeasurableSpace E] {m n:Measure E}
  [SigmaFinite m] [SigmaFinite n] (h:m ≪ n) :
  n.withDensity (m.rnDeriv n)=m:=Measure.withDensity_rnDeriv_eq _ _ h
end qa.qq
namespace qa.qq
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X}
lemma qlH (h:IsProbabilityMeasure μ) {f:X→ Y} (hf:Measurable f) :
  IsProbabilityMeasure (μ.map f):=
 (ProbabilityMeasure.map (⟨μ,h⟩:ProbabilityMeasure X) hf.aemeasurable).2
end qa.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qq
lemma qlD {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  {s:Set X}
  (h : ∀ᵐ a ∂μ.prod μ,a.1∈s→ a.2∈s)
  (hs:0 < μ s) : ∀ᵐ x ∂μ,x∈s:=by
 by_contra h'
 have hm : ∀ᵐ x ∂μ,x ∉ s:=by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx hxs
  exact h' (hx.mono fun y hy=>hy hxs)
 apply hs.ne'
 simpa [ae_iff] using hm
end qa.qq
namespace qa.qq
set_option maxHeartbeats 1800000 in
lemma qlJ {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
  {m:Measure A} {μ η:Measure B} [SFinite m] [SFinite μ] [SFinite η]
  {f:A→ B→ B} {q:B × A→ℝ≥0∞}
  (hf:Measurable (Function.uncurry f)) (hq:Measurable q)
  (he : ∀ᵐ x ∂m,μ.map (f x)=η.withDensity (fun t=>q (t,x))) :
  (m.prod μ).map (fun z=>(f z.1 z.2,z.1))=(η.prod m).withDensity q:=by
 have ha:Measurable (fun z:A × B=>(f z.1 z.2,z.1)):=hf.prodMk measurable_fst
 ext s hs
 rw [Measure.map_apply ha hs,Measure.prod_apply (ha hs),withDensity_apply q hs,
  ←lintegral_indicator hs,lintegral_prod_symm _ (hq.indicator hs).aemeasurable]
 apply lintegral_congr_ae
 filter_upwards [he] with x hx
 have hm:Measurable (f x):=hf.comp measurable_prodMk_left
 have h:=congrArg (fun ν:Measure B=>ν ((fun y=>(y,x)) ⁻¹' s)) hx
 change (μ.map (f x)) _=(_:Measure B) _ at h
 rw [Measure.map_apply hm (measurable_prodMk_right hs),withDensity_apply _
  (measurable_prodMk_right hs),←lintegral_indicator (measurable_prodMk_right hs)] at h
 exact h
end qa.qq
end
section
open MeasureTheory Filter Set Metric Module
open scoped ENNReal Topology InnerProductSpace
namespace qa.qq
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
set_option maxHeartbeats 1800000 in
lemma qiA [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (A:E→ₗ[ℝ] F) (ha:Function.Surjective A) :
  ∃ (B:E→L[ℝ] F) (C:F→L[ℝ] E) (D:F→ₗ[ℝ] F),
   (∀ x,B x=D (A x))∧(∀ y,B (C y)=y) ∧ ‖B‖ ≤ 1 ∧ ‖C‖ ≤ 1:=by
 have hr:=A.finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr ha,finrank_top] at hr
 have hd:finrank ℝ A.kerᗮ=finrank ℝ F:=by
  have:=A.ker.finrank_add_finrank_orthogonal
  omega
 let f:=((stdOrthonormalBasis ℝ A.kerᗮ).reindex (finCongr hd)).repr.trans
  (stdOrthonormalBasis ℝ F).repr.symm
 let b:=f.toContinuousLinearEquiv.toContinuousLinearMap.comp A.kerᗮ.orthogonalProjectionOnto
 let c:=A.kerᗮ.subtypeL.comp f.symm.toContinuousLinearEquiv.toContinuousLinearMap
 obtain ⟨g,hg⟩:=A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha)
 refine ⟨b,c,b.toLinearMap.comp g,?_,?_,?_,?_⟩
 ·intro x
  have hm:x - g (A x)∈A.ker:=by
   rw [LinearMap.mem_ker,map_sub,←LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  have hh:=Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hm
  rw [map_sub,sub_eq_zero] at hh
  exact congrArg f hh
 ·intro y
  change f (A.kerᗮ.orthogonalProjectionOnto ↑(f.symm y))=_
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,f.apply_symm_apply]
 ·refine b.opNorm_le_bound zero_le_one fun x => ?_
  change ‖f _‖ ≤ _
  rw [f.norm_map,one_mul]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _
 ·refine c.opNorm_le_bound zero_le_one fun y => ?_
  change ‖f.symm y‖ ≤ _
  rw [f.symm.norm_map,one_mul]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
set_option maxHeartbeats 1800000 in
lemma qjL (E F:Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
  ∃ R:ℝ, ∀ A:E→ₗ[ℝ] F,Function.Surjective A →
   ∃ (B:E→L[ℝ] F) (C:F→L[ℝ] E) (D:F→ₗ[ℝ] F),
    (∀ x,B x=D (A x))∧(∀ y,B (C y)=y) ∧ ‖B‖ ≤ R ∧ ‖C‖ ≤ R:=by
 let u:E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)):=
  ContinuousLinearEquiv.ofFinrankEq (by simp)
 let v:F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)):=
  ContinuousLinearEquiv.ofFinrankEq (by simp)
 let U:=u.toContinuousLinearMap
 let V:=v.toContinuousLinearMap
 let X:=u.symm.toContinuousLinearMap
 let Y:=v.symm.toContinuousLinearMap
 refine ⟨max (‖Y‖ * ‖U‖) (‖X‖ * ‖V‖),fun A ha => ?_⟩
 obtain ⟨b,c,d,hb,hc,h₁,h₂⟩:=qiA
  (v.toLinearEquiv.toLinearMap.comp (A.comp u.symm.toLinearEquiv.toLinearMap))
  (v.surjective.comp (ha.comp u.symm.surjective))
 refine ⟨Y.comp (b.comp U),X.comp (c.comp V),
  v.symm.toLinearEquiv.toLinearMap.comp (d.comp v.toLinearEquiv.toLinearMap),?_,?_,?_,?_⟩
 ·intro x
  change v.symm (b (u x))=v.symm (d (v (A x)))
  rw [hb]
  simp
 ·intro y
  change v.symm (b (u (u.symm (c (v y)))))=y
  rw [u.apply_symm_apply,hc,v.symm_apply_apply]
 ·exact (Y.opNorm_comp_le _).trans (le_max_of_le_left (mul_le_mul_of_nonneg_left
   ((b.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₁)) (norm_nonneg _)))
 exact (X.opNorm_comp_le _).trans (le_max_of_le_right (mul_le_mul_of_nonneg_left
  ((c.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) h₂)) (norm_nonneg _)))
end qa.qq
namespace qa.qq
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
lemma qlP (A:ℕ→ E→ₗ[ℝ] F) (ha : ∀ i,Function.Surjective (A i)) :
  ∃ (φ:ℕ→ℕ) (T:E→L[ℝ] F) (B:ℕ→ E→L[ℝ] F) (D:ℕ→ F→ₗ[ℝ] F),
   StrictMono φ∧Function.Surjective T∧Tendsto B atTop (𝓝 T) ∧
   ∀ i x,B i x=D i (A (φ i) x):=by
 obtain ⟨R,hR⟩:=qjL E F
 choose B C D hB hC h₁ h₂ using fun i=>hR (A i) (ha i)
 let g:=fun i=>(B i,C i)
 have hb (i):g i∈closedBall 0 R:=by
  simpa only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,g] using
   And.intro (h₁ i) (h₂ i)
 obtain ⟨⟨T,S⟩,_,φ,hφ,ht⟩:=(isCompact_closedBall _ _).tendsto_subseq hb
 have hT:Tendsto (B ∘ φ) atTop (𝓝 T):=ht.fst_nhds
 have hc (y:F):Continuous (fun z:(E→L[ℝ] F) × (F→L[ℝ] E)=>z.1 (z.2 y)):=
  continuous_fst.clm_apply (continuous_snd.clm_apply continuous_const)
 refine ⟨φ,T,B ∘ φ,D ∘ φ,hφ,?_,hT,fun i=>hB _⟩
 exact fun y=>⟨S y,tendsto_nhds_unique (((hc y).tendsto _).comp ht)
  (tendsto_const_nhds.congr fun i=>(hC (φ i) y).symm)⟩
end qa.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qq
variable {K:Type} [RCLike K]
lemma qlF {X:Type*} [MeasurableSpace X] (μ:Measure X)
  [IsProbabilityMeasure μ] (f:X→ K) :
  ∃ r:ℝ,0 < r∧(7:ℝ≥0∞)/8≤μ {x | ‖f x‖ ≤ r}:=by
 let s:=fun n:ℕ => {x | ‖f x‖ ≤ (n:ℝ)+1}
 have hm:Monotone s:=fun i j hij x hx =>
  (show ‖f x‖ ≤ (i:ℝ)+1 from hx).trans (add_le_add_left (Nat.cast_le.mpr hij) _)
 have he : ⋃ n,s n=univ:=by
  ext x
  simp only [s,mem_iUnion,mem_ofPred_eq,mem_univ,iff_true]
  obtain ⟨n,hn⟩:=exists_nat_gt ‖f x‖
  exact ⟨n,by linarith⟩
 have ha:(7:ℝ≥0∞)/8 < μ (⋃ n,s n):=by
  rw [he,measure_univ,ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num
 rw [hm.measure_iUnion,lt_iSup_iff] at ha
 obtain ⟨n,hn⟩:=ha
 exact ⟨n+1,by positivity,hn.le⟩
lemma qlo (p:K→ K) (hp:Function.Injective p) :
  ∀ᵐ x ∂volume,p x≠0:=by
 by_cases he : ∃ c,p c=0
 ·obtain ⟨c,hc⟩:=he
  exact (qfe c).mono (fun x hx h=>hx (hp (h.trans hc.symm)))
 exact Eventually.of_forall fun x hx=>he ⟨x,hx⟩
end qa.qq
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qq
lemma qlU {s a:ℝ} (hs:0 < s) (ha:0 < a) :
  ∫⁻ t:ℝ in Ioi a,ENNReal.ofReal (s*t^(-s-1))=ENNReal.ofReal (a^(-s)):=by
 have hi:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) ha
 rw [←ofReal_integral_eq_lintegral_ofReal (hi.const_mul s) ?_,
  integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) ha,sub_add_cancel]
 ·congr 1
  field_simp
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':=ha.trans ht
 change 0≤ s*t^(-s-1)
 positivity
set_option maxHeartbeats 1800000 in
lemma oneLayer {s:ℝ} (h:1 < s) :
  ∫⁻ t:ℝ in Ioi 1,ENNReal.ofReal (s*t^(-s-1)*(t-1)^1) =
   ENNReal.ofReal (1/(s-1)):=by
 let f:=fun t:ℝ=>s*(t^(-s) - t^(-s-1))
 have he : ∀ᵐ t:ℝ ∂volume.restrict (Ioi 1),s*t^(-s-1)*(t-1)^1=f t:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0 < t:=lt_trans zero_lt_one ht
  have he:=Real.rpow_add_one hp.ne' (-s-1)
  rw [sub_add_cancel] at he
  unfold f
  rw [he]
  ring
 have h₁:=integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
 have h₂:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
 have hi:IntegrableOn f (Ioi 1):=(h₁.sub h₂).const_mul s
 refine (lintegral_congr_ae (he.mono fun t ht=>congrArg ENNReal.ofReal ht)).trans ?_
 rw [←ofReal_integral_eq_lintegral_ofReal hi ?_]
 ·unfold f
  rw [integral_const_mul,integral_sub h₁ h₂,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow,Real.one_rpow,sub_add_cancel]
  congr 1
  rw [show -s+1 = -(s-1) by ring]
  have hs:0 < s:=by linarith
  have hp:0 < s - 1:=by linarith
  field_simp
  ring
 filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
 have hp:0 < t:=lt_trans zero_lt_one h'
 have hm:0 < t-1:=sub_pos.mpr h'
 have hs:0 < s:=by linarith
 change 0≤ f t
 rw [←ht]
 positivity
set_option maxHeartbeats 1800000 in
lemma twoLayer {s:ℝ} (h:2 < s) :
  ∫⁻ t:ℝ in Ioi 1,ENNReal.ofReal (s*t^(-s-1)*(t-1)^2) =
   ENNReal.ofReal (2/((s-1)*(s-2))):=by
 let f:=fun t:ℝ=>s*(t^(-s+1) - 2*t^(-s)+t^(-s-1))
 have he : ∀ᵐ t:ℝ ∂volume.restrict (Ioi 1),s*t^(-s-1)*(t-1)^2=f t:=by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0 < t:=lt_trans zero_lt_one ht
  have he:=Real.rpow_add_one hp.ne' (-s-1)
  rw [sub_add_cancel] at he
  unfold f
  rw [Real.rpow_add_one hp.ne',he]
  ring
 have h₁:=integrableOn_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one
 have h₂:=integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
 have h₃:=integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
 have hi:IntegrableOn f (Ioi 1):=((h₁.sub (h₂.const_mul 2)).add h₃).const_mul s
 refine (lintegral_congr_ae (he.mono fun t ht=>congrArg ENNReal.ofReal ht)).trans ?_
 rw [←ofReal_integral_eq_lintegral_ofReal hi ?_]
 ·unfold f
  rw [integral_const_mul,integral_add (show IntegrableOn (fun t:ℝ=>t^(-s+1)-2*t^(-s)) (Ioi 1) volume from
   h₁.sub (h₂.const_mul 2)) h₃,
   integral_sub h₁ (h₂.const_mul 2),integral_const_mul]
  simp only [integral_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one,
   integral_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one,
   Real.one_rpow,sub_add_cancel]
  congr 1
  rw [show -s+1+1 = -(s-2) by ring,show -s+1 = -(s-1) by ring]
  have hs:0 < s:=by linarith
  have hp:0 < s - 1:=by linarith
  have hq:0 < s - 2:=by linarith
  field_simp
  ring
 filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
 have hp:0 < t:=lt_trans zero_lt_one h'
 have hs:0 < s:=by linarith
 change 0≤ f t
 rw [←ht]
 positivity
end qa.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qq
variable {K:Type} [RCLike K]
open scoped ComplexConjugate
section Pair
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace K E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [SFinite (volume:Measure E)] [(volume:Measure E).IsAddLeftInvariant]
lemma qjY (a:K) :
  MeasurePreserving (fun z:E × E=>(z.1,a • z.1+z.2)) volume volume:=by
 apply (MeasurePreserving.id (volume:Measure E)).skew_product
  (μc:=volume) (g:=fun x y=>a • x+y)
 ·unfold Function.uncurry
  fun_prop
 exact Eventually.of_forall fun x=>(measurePreserving_add_left _ _).map_eq
lemma shearTop (a:K) :
  MeasurePreserving (fun z:E × E=>(z.1+a • z.2,z.2)) volume volume:=by
 have hh:=Measure.measurePreserving_swap.comp
  ((qjY (E:=E) a).comp Measure.measurePreserving_swap)
 simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,add_comm] at hh
 exact hh
variable {n:ℕ} (hscale : ∀ r : K, r ≠ 0 →
    MeasurePreserving (fun x : E => r • x) (ENNReal.ofReal (‖r‖^n) • volume) volume)
include hscale
omit [SecondCountableTopology E] [BorelSpace E] [(volume:Measure E).IsAddLeftInvariant] in
lemma qlw {a b:K} (ha:a≠0) (hb:b≠0) :
  MeasurePreserving (fun z:E × E=>(a • z.1,b • z.2))
   (ENNReal.ofReal (‖a*b‖^n) • volume) volume:=by
 have h:=(hscale a ha).prod (hscale b hb)
 rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,←ENNReal.ofReal_mul
  (by positivity),←mul_pow,←norm_mul] at h
 exact h
end Pair
end qa.qq
end
end
section
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace qa.qq
open scoped ComplexConjugate
namespace qfm
theorem fourth_bound {a b t:ℝ} (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1)
  (ht:0 < t) (hle:t≤1) :
  (a+t*b)^4≤(1+11*t^2)+4*t*b:=by
 have hp:=mul_nonneg ht.le hb.1
 have hs:t*b≤ t:=mul_le_of_le_one_right ht.le hb.2
 have h₁:(t*b)^2≤ t^2:=pow_le_pow_left₀ hp hs _
 have h₂:(t*b)^3≤ t^2:=by
  rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg _) (hs.trans hle)).trans h₁
 have h₃:(t*b)^4≤ t^2:=by
  rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hp _) (hs.trans hle)).trans h₂
 have h:=pow_le_pow_left₀ (add_nonneg ha.1 hp) (add_le_add_left ha.2 (t*b)) 4
 linarith only [h,h₁,h₂,h₃]
end qfm
lemma qhQ {x s:ℝ} (hs : -(1:ℝ)/2≤ s) (hx:1+s≤ x) :
  s - 2*s^2≤ Real.log x:=by
 have hp:0 < 1+s:=by linarith only [hs]
 refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos hp).trans (Real.log_le_log hp hx))
 apply (mul_le_mul_iff_left₀ hp).mp
 rw [sub_mul,sub_mul,inv_mul_cancel₀ hp.ne']
 linarith only [mul_nonneg (sq_nonneg s) (show 0≤2*s+1 by linarith only [hs])]
lemma qlR {x m J t:ℝ} (hJ:0 < J) (hx:0 < x)
  (hm:m∈Icc (0:ℝ) J) (ht:0 < t) (hle:t≤1/4)
  (h:J-t^2*J+3*t*m≤ x) :
  3*t*(m/J) - 19*t^2≤ Real.log x - Real.log J:=by
 have hp:0≤ m/J:=div_nonneg hm.1 hJ.le
 have hq:m/J≤1:=(div_le_one hJ).mpr hm.2
 let s:=3*t*(m/J)-t^2
 have h₁ : -3*t≤ s:=by
  unfold s
  nlinarith [mul_nonneg ht.le hp]
 have h₂:s≤3*t:=by
  unfold s
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hq)]
 have h₃ : -(1:ℝ)/2≤ s:=by
  unfold s
  nlinarith [mul_nonneg ht.le hp]
 have h₄:1+s≤ x/J:=by
  rw [le_div_iff₀ hJ]
  unfold s
  field_simp
  linarith only [h]
 rw [←Real.log_div hx.ne' hJ.ne']
 refine le_trans ?_ (qhQ h₃ h₄)
 have ht₂:s^2≤9*t^2:=by
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
 unfold s at *
 linarith only [ht₂]
lemma qlI {x n J t:ℝ} (hJ:0 < J) (hx:0 < x)
  (h:x≤(1+11*t^2)*J+4*t*n) :
  Real.log x - Real.log J≤11*t^2+4*t*(n/J):=by
 rw [←Real.log_div hx.ne' hJ.ne']
 refine (Real.log_le_sub_one_of_pos (div_pos hx hJ)).trans ?_
 field_simp
 linarith only [h]
end qa.qq
namespace qa.qq
open scoped ComplexConjugate
open Real
theorem norm_shift {U:Type} [NormedAddCommGroup U] {a b:U}
  {η d:ℝ} (hη:0 < η) (hd : ‖a-b‖ ≤ d) :
  ‖a‖^2≤(1+η)*‖b‖^2+(1+η⁻¹)*d^2:=by
 have hp:=(norm_nonneg _).trans hd
 have hm:2*‖b‖*d≤η*‖b‖^2+η⁻¹*d^2:=by
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add,←mul_assoc η η⁻¹,mul_inv_cancel₀ hη.ne']
  linarith only [sq_nonneg (η*‖b‖-d)]
 have hb:=(norm_le_insert b a).trans (add_le_add_right
  ((norm_sub_rev b a).le.trans hd) ‖b‖)
 linarith only [pow_le_pow_left₀ (norm_nonneg _) hb 2,hm]
end qa.qq
namespace qa.qq
open scoped ComplexConjugate
open Real
variable {Ω γ α:Type}
set_option maxHeartbeats 1800000 in
lemma qlL [Fintype γ] [DecidableEq α] (F:Finset Ω) (o:γ→ℕ)
  (c:γ→Ω→α) (g:Ω→γ→ℝ) {B:ℝ} (hB:0≤ B)
  (hi : ∀ z∈F, ∀ w∈F,(∀ i,c i z=c i w)→ z=w)
  (hs : ∀ (i:γ) (z:Ω),z∈F → ∀ E:Finset Ω,E⊆F →
   (∀ w∈E, ∀ j,o j < o i→ c j w=c j z) →
   ∃ f:α→ℝ,(∀ w∈E,g w i=f (c i w)) ∧
    (∀ x∈E.image (c i),0≤ f x) ∧ ∑ x∈E.image (c i),f x≤ B) :
  ∑ z∈F, ∏ i,g z i≤ B^Fintype.card γ:=by
 suffices h : ∀ (s:Finset γ) (E:Finset Ω),E⊆F →
   (∀ z∈E, ∀ w∈E, ∀ j ∉ s,c j z=c j w) →
   ∑ z∈E, ∏ i∈s,g z i≤ B^s.card by
  exact h Finset.univ F (Finset.Subset.refl _)
   (fun _ _ _ _ _ h=>False.elim (h (Finset.mem_univ _)))
 intro s
 induction s using Finset.strongInductionOn with
 | _ s ih =>
  intro E hE h
  rcases s.eq_empty_or_nonempty with rfl|hne
  ·have hc:E.card≤1:=Finset.card_le_one.mpr (fun z hz w hw =>
    hi _ (hE hz) _ (hE hw) (fun j=>h z hz w hw j (Finset.notMem_empty _)))
   simpa using (show (E.card:ℝ)≤1 by exact_mod_cast hc)
  rcases E.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  ·rw [Finset.sum_empty]; exact pow_nonneg hB _
  obtain ⟨i,his,ho⟩:=Finset.exists_min_image s o hne
  obtain ⟨f,hf,hf₀,hf₁⟩:=hs i z (hE hz) E hE (fun w hw j hj =>
   h w hw z hz j (fun hm=>(ho j hm).not_gt hj))
  have hm (w) (hw:w∈E):=Finset.mem_image_of_mem (c i) hw
  rw [←Finset.sum_fiberwise_of_maps_to hm,←Finset.card_erase_add_one his,pow_succ']
  apply le_trans _ (mul_le_mul_of_nonneg_right hf₁ (pow_nonneg hB _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  let X:=E.filter (fun w=>c i w=x)
  have hw:X⊆E:=Finset.filter_subset _ _
  have h':=ih _ (Finset.erase_ssubset his) X (hw.trans hE) (by
   intro u hu v hv j hj
   by_cases he:j=i
   ·subst j; exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
   exact h _ (hw hu) _ (hw hv) j (fun hj'=>hj (Finset.mem_erase.mpr ⟨he,hj'⟩)))
  apply le_trans _ (mul_le_mul_of_nonneg_left h' (hf₀ _ hx))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw'
  rw [←Finset.mul_prod_erase _ _ his,hf w (hw hw'),(Finset.mem_filter.mp hw').2]
end qa.qq
namespace qa.qq
open scoped ComplexConjugate
open Real
variable {ι:Type} [Fintype ι]
variable {α:Type}
lemma qhq (F:Finset ℤ) {r:ℝ} (hr:0≤ r)
  (h : ∀ a∈F, ∀ b∈F,(a:ℝ)-b≤ r):(F.card:ℝ)≤ r+1:=by
 rcases F.eq_empty_or_nonempty with rfl|hn
 ·rw [Finset.card_empty,Nat.cast_zero]; linarith
 obtain ⟨a,ha,h₁⟩:=F.exists_min_image id hn
 obtain ⟨b,hb,h₂⟩:=F.exists_max_image id hn
 have hs:F⊆Finset.Icc a b:=fun x hx=>Finset.mem_Icc.mpr ⟨h₁ x hx,h₂ x hx⟩
 apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hs))
 have he:(((Finset.Icc a b).card:ℤ):ℝ)=((b+1-a:ℤ):ℝ):=
  congrArg (Int.cast:ℤ→ℝ) (Int.card_Icc_of_le a b ((h₁ _ hb).trans (by simp)))
 push_cast at he
 linarith only [he,h b hb a ha]
lemma qlG (F:Finset α) (p:α→ι→ℤ) (hi:Function.Injective p)
  {r:ℝ} (hr:0≤ r)
  (h : ∀ x∈F, ∀ y∈F, ∀ i,(p x i:ℝ)-p y i≤ r) :
  (F.card:ℝ)≤(r+1)^Fintype.card ι:=by
 let S:=fun i=>F.image fun z=>p z i
 have hc:F.card≤(Fintype.piFinset S).card:=
  Finset.card_le_card_of_injOn p
   (fun _ hz=>Fintype.mem_piFinset.mpr fun _=>Finset.mem_image_of_mem _ hz) hi.injOn
 apply le_trans (Nat.cast_le.mpr hc)
 rw [Fintype.card_piFinset,Nat.cast_prod,←Finset.card_univ,←Finset.prod_const]
 apply Finset.prod_le_prod (fun _ _=>Nat.cast_nonneg _)
 intro i _
 apply qhq _ hr
 intro a ha b hb
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
 obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
 exact h _ hx _ hy i
end qa.qq
end
section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ComplexConjugate
namespace qa.Scale
open Real qq qb
namespace qfn
open qm
lemma qlO {c:ℂ} :
  ‖c - (c.re:ℂ)‖ = |c.im|:=by
 rw [show c - (c.re:ℂ)=c.im*Complex.I by
  exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im c).symm,
  norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]
end qfn
end qa.Scale
end
end
end
end Build89
open Real Filter Finset EuclideanGeometry Module Function
open scoped Classical ComplexConjugate
namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
def H1 : Prop :=
  let K:=ℂ;let F:=ℝ;let S:=K×K;let B:=Bool;let e:=exp;∀ C:F,1≤ C→(∀ (P:Finset K) (E:Finset S),E⊆P ×ˢ P→∀ (G:Finset S) (t n:F),2≤ t→ t≤ n→ P.card≤ n*t→ E.card≤ n^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:F))→(G.card:F)*t^2≤ C*n*E.card)→∀ᶠ n:ℕ in atTop,∀ P:Finset K,P.card=n→let L:=log (2*(n:F));(distinctDistances P:F)*√L/n≤1→let w:=log L;let q:=w/100;(∃ D:Subfield K,NumberField D∧(∀ z∈D,conj z∈D)∧(finrank ℚ D:F)≤100*w^2∧∃ u v:K,u≠0∧∀ z∈P,u*z+v∈D)∨let l (i:F):=e (i*q/10000);let h:=e (e (8*q));∃ E⊆P,∃ A:Finset S,let a (g:S) (x:K):=g.1*x+g.2;(∀ g∈A,let m:F:=(P.filter fun x=>a g x∈P).card;‖g.1‖=1∧h^2≤ m∧m≤ n/h^2)∧(∃ R⊆E.offDiag ×ˢ E.offDiag,(n:F)^3<R.card∧∀ z∈R,let u:=(z.2.2-z.2.1)/(z.1.2-z.1.1);(u,z.2.1-u*z.1.1)∈A)∧∃ (γ:Type) (h:Fintype γ) (o:γ→ℕ) (c:γ→S→K),letI:=h;Injective o∧Fintype.card γ=⌈w^2⌉₊∧let j:=e (1000*(100*q)^3);(∀ i g,g∈A→‖c i g‖≤ j∧1≤‖c i g‖*j)∧let D (Y:Type) [Fintype Y] (T:F) (Q:γ→S→(Y→F)→Y→F):=let V:=γ×Y→F;let d:F:=Fintype.card (γ×Y);d≤ l 1∧∃ (z:K→V) (M:S→V→ₗ[F] V),(∀ x∈E,∀ y∈E,‖z x-z y‖≤ e (T/l 100))∧(∀ t:γ×Y→ℤ,((E.filter fun x=>(fun i=>⌊e T*z x i⌋)=t).card:F)≤ e (2*(T/l 60)-d*T)*n)∧∀ g∈A,(∀ x∈E,∀ y∈E,a g x∈E→a g y∈E→z (a g x)-z (a g y)=M g (z x-z y))∧let r (x:V) i y:=x (i,y);∀ i x,let v:=r (M g x) i-Q i g (r x i);‖v‖≤ e (-l 140)*‖x‖∧((∀ j,o j< o i→ r x j=0)→v=0);let X:=true;let Y:=false;let t:=l 450;let s:=e (-l 1000);let f (z:K) (x:B→F) (b:B):=if b then z.re*x X-z.im*x Y else z.im*x X+z.re*x Y;((∀ i g,(c i g).im=0)∧D (Unit⊕Unit) t fun i g x=>Sum.elim (fun _=>(c i g).re*x (.inl ())) (fun _=>((c i g)⁻¹).re*x (.inr ())))∨((∀ i g,g∈A→|‖c i g‖-1|≤ s)∧D B t fun i g=>f (c i g))∨D (B⊕B) (l 2300) (fun i g x=>Sum.elim (f (c i g) (x ∘ Sum.inl)) (f ((c i g)⁻¹) (x ∘ Sum.inr)))∨∃ b:B→γ→S→B→B→F,(∀ i g,g∈A→|(c i g).im|≤ s∧∀ r:B,let y:=b r i g;let v:=e (-l 800);(∀ a,‖(y a a:K)-(if r then c i g else (c i g)⁻¹)‖≤ v)∧|y X Y|≤ v∧|y Y X|≤ e (-l 115))∧D (B⊕B) t fun i g x=>Sum.elim (fun j=>∑ k,b X i g j k*x (.inl k)) (fun j=>∑ k,b Y i g j k*x (.inr k))

def H2 : Prop :=
  let K:=ℂ;let F:=ℝ;let S:=K×K;let B:=Bool;let e:=exp;∀ C:F,1≤ C→(∀ (P:Finset K) (E:Finset S),E⊆P ×ˢ P→∀ (G:Finset S) (t n:F),2≤ t→ t≤ n→ P.card≤ n*t→ E.card≤ n^2→(∀ g∈G,‖g.1‖=1)→(∀ g∈G,t≤((E.filter fun p=>g.1*p.1+g.2=p.2).card:F))→(G.card:F)*t^2≤ C*n*E.card)→∀ᶠ n:ℕ in atTop,∀ P:Finset K,P.card=n→let L:=log (2*(n:F));(distinctDistances P:F)*√L/n≤1→let w:=log L;let q:=w/100;¬(let l (i:F):=e (i*q/10000);let h:=e (e (8*q));∃ E⊆P,∃ A:Finset S,let a (g:S) (x:K):=g.1*x+g.2;(∀ g∈A,let m:F:=(P.filter fun x=>a g x∈P).card;‖g.1‖=1∧h^2≤ m∧m≤ n/h^2)∧(∃ R⊆E.offDiag ×ˢ E.offDiag,(n:F)^3<R.card∧∀ z∈R,let u:=(z.2.2-z.2.1)/(z.1.2-z.1.1);(u,z.2.1-u*z.1.1)∈A)∧∃ (γ:Type) (h:Fintype γ) (o:γ→ℕ) (c:γ→S→K),letI:=h;Injective o∧Fintype.card γ=⌈w^2⌉₊∧let j:=e (1000*(100*q)^3);(∀ i g,g∈A→‖c i g‖≤ j∧1≤‖c i g‖*j)∧let D (Y:Type) [Fintype Y] (T:F) (Q:γ→S→(Y→F)→Y→F):=let V:=γ×Y→F;let d:F:=Fintype.card (γ×Y);d≤ l 1∧∃ (z:K→V) (M:S→V→ₗ[F] V),(∀ x∈E,∀ y∈E,‖z x-z y‖≤ e (T/l 100))∧(∀ t:γ×Y→ℤ,((E.filter fun x=>(fun i=>⌊e T*z x i⌋)=t).card:F)≤ e (2*(T/l 60)-d*T)*n)∧∀ g∈A,(∀ x∈E,∀ y∈E,a g x∈E→a g y∈E→z (a g x)-z (a g y)=M g (z x-z y))∧let r (x:V) i y:=x (i,y);∀ i x,let v:=r (M g x) i-Q i g (r x i);‖v‖≤ e (-l 140)*‖x‖∧((∀ j,o j< o i→ r x j=0)→v=0);let X:=true;let Y:=false;let t:=l 450;let s:=e (-l 1000);let f (z:K) (x:B→F) (b:B):=if b then z.re*x X-z.im*x Y else z.im*x X+z.re*x Y;((∀ i g,(c i g).im=0)∧D (Unit⊕Unit) t fun i g x=>Sum.elim (fun _=>(c i g).re*x (.inl ())) (fun _=>((c i g)⁻¹).re*x (.inr ())))∨((∀ i g,g∈A→|‖c i g‖-1|≤ s)∧D B t fun i g=>f (c i g))∨D (B⊕B) (l 2300) (fun i g x=>Sum.elim (f (c i g) (x ∘ Sum.inl)) (f ((c i g)⁻¹) (x ∘ Sum.inr)))∨∃ b:B→γ→S→B→B→F,(∀ i g,g∈A→|(c i g).im|≤ s∧∀ r:B,let y:=b r i g;let v:=e (-l 800);(∀ a,‖(y a a:K)-(if r then c i g else (c i g)⁻¹)‖≤ v)∧|y X Y|≤ v∧|y Y X|≤ e (-l 115))∧D (B⊕B) t fun i g x=>Sum.elim (fun j=>∑ k,b X i g j k*x (.inl k)) (fun j=>∑ k,b Y i g j k*x (.inr k)))

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h k _ hs _
  obtain ⟨C,hc,hC⟩ := hs
  filter_upwards [h C hc hC,k C hc hC] with n hn hk
  rintro P rfl hp
  exact (hn P rfl hp).resolve_right (hk P rfl hp)
end OMA.R_Erdos89_erdos_89_R3_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
