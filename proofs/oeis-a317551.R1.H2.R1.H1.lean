import OMAReductions.R_oeis_a317551_R1_H2_R1

-- Step oeis-a317551.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a317551.R1.H2.R1
-- Credit: @PythonProgrammer77

/-!
# Three consecutive coefficients in the Catalan closure

Keep the estimates at every shift, together with positivity and a
single parity class supporting all odd coefficients. In a convolution
the two extreme terms use the two input estimates. Each interior term
is at most a product of adjacent terms in the previous convolution sum.
-/

namespace Fertility979
open Finset

def conv (f g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), f i * g (n-i)

structure Good (f : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < f j
  lower : ∀ j, 5*f (j+1) ≤ 2*f (j+2)
  upper : ∀ j, 4*f (j+2) ≤ 5*(f (j+1))^2
  support : ∃ t : ℕ, ∀ j, Odd (f j) → j%2 = t%2

lemma cat_step (n : ℕ) :
    (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom,← succ_mul_catalan_eq_centralBinom] at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < n+1 by omega)
  exact h.trans (by ring)

lemma cat_pos (n : ℕ) : 0 < catalan n := by
  have hp := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at hp
  exact Nat.pos_of_mul_pos_left hp

lemma cat_lower (j : ℕ) : 5*catalan (j+2) ≤ 2*catalan (j+3) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j+2+2 by omega)
  have he := cat_step (j+2)
  nlinarith [Nat.zero_le (j*catalan (j+2))]

lemma cat_upper (j : ℕ) : 4*catalan (j+3) ≤ 5*(catalan (j+2))^2 := by
  cases j with
  | zero => rw [zero_add,zero_add,catalan_three,catalan_two]; decide
  | succ j =>
    have hp : 5 ≤ catalan (j+1+2) := by
      induction j with
      | zero => exact catalan_three.ge
      | succ j ih =>
        have h := cat_lower (j+1)
        change 5 ≤ catalan (j+1+3)
        omega
    have hu : catalan (j+1+3) ≤ 4*catalan (j+1+2) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j+1+2+2 by omega)
      nlinarith [cat_step (j+1+2)]
    nlinarith

lemma initial : Good (fun n => catalan (n+1)) := by
  refine ⟨fun _ => cat_pos _,cat_lower,cat_upper,0,?_⟩
  intro j hj
  have h := Nat.two_dvd_centralBinom_succ j
  rw [← succ_mul_catalan_eq_centralBinom] at h
  have h2 := (Nat.coprime_two_left.mpr hj).dvd_of_dvd_mul_right h
  omega

lemma shifted {f : ℕ → ℕ} (h : Good f) : Good (fun n => f (n+1)) := by
  obtain ⟨t,ht⟩ := h.support
  refine ⟨fun _ => h.pos _,fun n => h.lower (n+1),fun n => h.upper (n+1),t+1,?_⟩
  intro n hn
  have := ht (n+1) hn
  omega

/-- The endpoint squares and consecutive products fit in the whole square. -/
lemma adjacent (w : ℕ → ℕ) (n : ℕ) :
    (w 0)^2 + (∑ i ∈ range (n+1), w i*w (i+1)) + (w (n+1))^2 ≤
      (∑ i ∈ range (n+2), w i)^2 := by
  induction n with
  | zero => simp [sum_range_succ]; nlinarith
  | succ n ih =>
    have hl : w (n+1) ≤ ∑ i ∈ range (n+2), w i :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+2)]
    nlinarith [Nat.mul_le_mul_right (w (n+2)) hl]

section
variable {f g : ℕ → ℕ}

lemma conv_lower (hf : Good f) (hg : Good g) (n : ℕ) :
    5 * conv f g (n+1) ≤ 2 * conv f g (n+2) := by
  unfold conv
  rw [sum_range_succ _ (n+1),sum_range_succ _ (n+2),sum_range_succ _ (n+1),
    mul_add,add_assoc,mul_add 2]
  apply Nat.add_le_add
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,show n+2-i=n-i+2 by omega,mul_left_comm 5,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (hg.lower _)
  · rw [Nat.sub_self,Nat.sub_self,mul_add 2]
    have hm := Nat.mul_le_mul_right (g 0) (hf.lower n)
    nlinarith [Nat.zero_le (f (n+1)*g (n+2-(n+1)))]

lemma endpoint {x y z : ℕ} (h : 4*y ≤ 5*x^2) :
    4 * (z*y) ≤ 5*(z*x)^2 := by
  calc
    _ = z * (4*y) := by ring
    _ ≤ z^2 * (5*x^2) := Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h
    _ = _ := by ring

lemma conv_upper (hf : Good f) (hg : Good g) (n : ℕ) :
    4 * conv f g (n+2) ≤ 5 * (conv f g (n+1))^2 := by
  let w := fun i => f i * g (n+1-i)
  have h0 : 4 * (f 0 * g (n+2)) ≤ 5 * (w 0)^2 :=
    endpoint (hg.upper n)
  have h1 : 4 * (f (n+2) * g 0) ≤ 5 * (w (n+1))^2 := by
    unfold w
    rw [Nat.sub_self,mul_comm (f (n+2)),mul_comm (f (n+1))]
    exact endpoint (hf.upper n)
  have hi : (∑ i ∈ range (n+1), f (i+1) * g (n+2-(i+1))) ≤
      ∑ i ∈ range (n+1), w i * w (i+1) := by
    refine sum_le_sum fun i _ => ?_
    unfold w
    rw [show n+2-(i+1)=n+1-i by omega]
    calc
      _ ≤ (f i * g (n+1-(i+1))) * (f (i+1) * g (n+1-i)) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos (hf.pos _) (hg.pos _))
      _ = _ := by ring
  change 4 * conv f g (n+2) ≤ 5 * (∑ i ∈ range (n+2), w i)^2
  unfold conv
  rw [sum_range_succ _ (n+2),sum_range_succ' _ (n+1),Nat.sub_self,Nat.sub_zero]
  have hh := adjacent w n
  omega

lemma product (hf : Good f) (hg : Good g) : Good (conv f g) := by
  obtain ⟨s,hs⟩ := hf.support
  obtain ⟨t,ht⟩ := hg.support
  refine ⟨?_,conv_lower hf hg,conv_upper hf hg,s+t,?_⟩
  · intro n
    exact (Nat.mul_pos (hf.pos 0) (hg.pos (n-0))).trans_le
      (single_le_sum (f:=fun i => f i * g (n-i)) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.succ_pos n)))
  intro n hn
  by_contra hne
  refine Nat.not_odd_iff_even.mpr (show Even (conv f g n) from ?_) hn
  apply Finset.even_sum
  intro i hi
  have hi' := mem_range.mp hi
  apply Nat.not_odd_iff_even.mp
  intro h
  obtain ⟨h1,h2⟩ := Nat.odd_mul.mp h
  have := hs i h1
  have := ht (n-i) h2
  omega

end

def grow (L : List (ℕ → ℕ)) :=
  L ++ (L.map fun f n => f (n+1)) ++
    L.flatMap (fun f => L.map (fun g => conv f g))

lemma closure (d : ℕ) : ∀ f ∈ grow^[d] [fun j => catalan (j+1)], Good f := by
  induction d with
  | zero =>
    intro f hf
    simp only [Function.iterate_zero_apply,List.mem_singleton] at hf
    exact hf.symm ▸ initial
  | succ d ih =>
    intro f hf
    rw [Function.iterate_succ_apply',grow] at hf
    rcases List.mem_append.mp hf with h|h
    · rcases List.mem_append.mp h with h'|h'
      · exact ih f h'
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h'
        exact shifted (ih g hg)
    · obtain ⟨g,hg,h'⟩ := List.mem_flatMap.mp h
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h'
      exact product (ih g hg) (ih k hk)

end Fertility979

theorem OMA.solution : OMA.R_oeis_a317551_R1_H2_R1.H1 := by
  intro d f hf
  have h := Fertility979.closure d f hf
  refine ⟨h.lower 0,h.upper 0,?_⟩
  intro h1
  obtain ⟨t,ht⟩ := h.support
  apply Nat.not_odd_iff_even.mp
  intro h0
  have := ht 1 h1
  have := ht 0 h0
  omega
