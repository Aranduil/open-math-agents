import OMAStatements.S_optimal_minimum_distance_nonbinary_linear_codes
-- Credit: @Qwert-ly
import Mathlib

/-
We split on weight 13. A word of this weight has a residual code of
dimension seven on ten coordinates. Its dual supplies a weight-six
word on those coordinates. The corresponding shortened code of
length 17 has a unique form up to monomial equivalence. An extension
would give a four-clique. We verify a proper coloring with three
colors for each candidate graph.

In the absence of weight 13, the ternary norm gives an extension to
a divisible code of length 24. The full words of that code give eight
or nine sign rows. Counting proportional columns on subsets of these
rows gives contradictions in both cases.

The common counting lemmas start with MacWilliams identities over
the integers. The function ch is the sum of the two nontrivial
ternary characters. Its value at zero is two.
-/
namespace Ternary23

open Finset

abbrev F := ZMod 3
abbrev Word (n : ℕ) := Fin n → F

def form {n : ℕ} (x y : Word n) : F := ∑ i, x i * y i

def ch (x : F) : ℤ := if x = 0 then 2 else -1

theorem ch_sum (a b : F) : ch (b + a) + ch (b - a) = ch a * ch b := by
  revert a b
  decide

def step (a : ℤ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  v j + a * (if j = 0 then 0 else v (j - 1))

theorem step_comm (a b : ℤ) : Function.Commute (step a) (step b) := by
  intro v
  funext j
  unfold step
  split_ifs <;> ring

def initRow (j : ℕ) : ℤ := if j = 0 then 2 else 0

def row (z w : ℕ) : ℕ → ℤ :=
  (step 2)^[z] ((step (-1))^[w] initRow)

theorem row_z (z w : ℕ) : row (z + 1) w = step 2 (row z w) := by
  unfold row
  rw [Function.iterate_succ_apply']

theorem row_w (z w : ℕ) : row z (w + 1) = step (-1) (row z w) := by
  unfold row
  rw [Function.iterate_succ_apply' (step (-1))]
  exact ((step_comm 2 (-1)).iterate_left z) _

variable {n : ℕ}

def moment (x : Word n) (j : ℕ) : ℤ :=
  ∑ y : Word n, if hammingNorm y = j then ch (form x y) else 0

theorem norm_sum (x : Word n) :
    hammingNorm x = ∑ i, if x i = 0 then 0 else 1 := by
  simp only [hammingNorm, Finset.card_filter, ne_eq, ite_not]

theorem norm_cons (a : F) (x : Word n) :
    hammingNorm (Fin.cons a x : Word (n+1)) =
      (if a = 0 then 0 else 1) + hammingNorm x := by
  rw [norm_sum, norm_sum, Fin.sum_univ_succ]
  simp

theorem form_cons (a b : F) (x y : Word n) :
    form (Fin.cons a x : Word (n+1)) (Fin.cons b y) = a * b + form x y := by
  simp [form, Fin.sum_univ_succ]

theorem ch_three (a b : F) (w j : ℕ) :
    (∑ t : F, if (if t = 0 then 0 else 1) + w = j then ch (a*t+b) else 0) =
      (if w = j then ch b else 0) +
        ch a * (if j = 0 then 0 else if w = j - 1 then ch b else 0) := by
  have h3 (f : F → ℤ) : (∑ t, f t) = f 0 + f 1 + f (-1) := by
    rw [show (univ : Finset F) = {0,1,-1} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rw [h3]
  simp only [ite_true, one_ne_zero, neg_eq_zero, ite_false, zero_add, mul_zero, mul_one,
    mul_neg, add_comm a b, neg_add_eq_sub]
  rw [add_assoc]
  cases j with
  | zero => simp
  | succ j =>
    by_cases hw : w = j
    · simp [hw, Nat.add_comm 1, ch_sum]
    · simp [hw, Nat.add_comm 1]

theorem moment_cons (a : F) (x : Word n) :
    moment (Fin.cons a x : Word (n+1)) = step (ch a) (moment x) := by
  funext j
  unfold moment step
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => F)), Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, norm_cons, form_cons, ch_three]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hj : j = 0 <;> simp [hj]

theorem moment_row (x : Word n) : moment x = row (n - hammingNorm x) (hammingNorm x) := by
  induction n with
  | zero =>
    funext j
    have hx : x = 0 := Subsingleton.elim _ _
    subst x
    change moment 0 j = _
    rw [hammingNorm_zero]
    change moment (0 : Word 0) j = initRow j
    rw [moment, Fintype.sum_unique]
    simp [initRow, form, ch, hammingNorm, eq_comm]
  | succ n ih =>
    let a := x 0
    let u : Word n := Fin.tail x
    have ex : x = (Fin.cons a u : Word (n+1)) := (Fin.cons_self_tail x).symm
    have le : hammingNorm u ≤ n := by simpa using (hammingNorm_le_card_fintype (x := u))
    rw [ex, moment_cons, ih, norm_cons]
    by_cases ha : a = 0
    · rw [if_pos ha, zero_add, show n + 1 - hammingNorm u = n - hammingNorm u + 1 by omega,
        row_z, show ch a = 2 by simp [ch, ha]]
    · rw [if_neg ha, Nat.add_comm 1, Nat.succ_sub_succ_eq_sub, row_w,
        show ch a = -1 by simp [ch, ha]]

def orth (C : Submodule F (Word n)) (y : Word n) : Prop :=
  ∀ x ∈ C, form x y = 0

theorem form_add (x z y : Word n) : form (x + z) y = form x y + form z y := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem form_sub (x z y : Word n) : form (x - z) y = form x y - form z y := by
  simp [form, sub_mul, Finset.sum_sub_distrib]

open scoped Classical in
theorem sum_ch (C : Submodule F (Word n)) [Fintype C] (y : Word n) :
    (∑ x : C, ch (form x.val y)) = if orth C y then 2 * (Fintype.card C : ℤ) else 0 := by
  split_ifs with h
  · simp [fun x : C => h x.val x.property, ch, mul_comm]
  unfold orth at h
  push Not at h
  obtain ⟨z, hz, hn⟩ := h
  let t : C := ⟨z,hz⟩
  let f (x : C) := ch (form x.val y)
  have hp := Equiv.sum_comp (Equiv.addRight t) f
  have hm := Equiv.sum_comp (Equiv.addRight (-t)) f
  have eq : (∑ x : C, (f (x+t) + f (x + -t))) = ch (form z y) * ∑ x : C, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_eq_add_neg]
    change ch (form (x.val + z) y) + ch (form (x.val - z) y) = _
    rw [form_add, form_sub, ch_sum]
  rw [Finset.sum_add_distrib, show ch (form z y) = -1 by simp [ch, hn]] at eq
  change (∑ x : C, f (x+t)) = _ at hp
  change (∑ x : C, f (x + -t)) = _ at hm
  rw [hp, hm] at eq
  change ∑ x : C, f x = 0
  omega

open scoped Classical in
noncomputable def dualCount (C : Submodule F (Word n)) (j : ℕ) : ℕ :=
  #{y : Word n | hammingNorm y = j ∧ orth C y}

theorem macwilliams (C : Submodule F (Word n)) [Fintype C] (j : ℕ) :
    (∑ x : C, row (n - hammingNorm x.val) (hammingNorm x.val) j) =
      2 * (Fintype.card C : ℤ) * dualCount C j := by
  classical
  simp_rw [← moment_row, moment]
  rw [Finset.sum_comm, dualCount, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hw : hammingNorm y = j
  · simp only [hw, ite_true, true_and, sum_ch]
    split <;> simp
  · simp [hw]

end Ternary23

namespace Ternary23
open Finset

def nz (x : F) : ℕ := if x = 0 then 0 else 1

theorem nz_shift : ∀ a b : F, b ≠ 0 → nz a + nz (a+b) + nz (a-b) = 2 := by
  decide

theorem nz_triple : ∀ a b : F, nz a + nz (a+b) + nz (a-b) =
    2 * nz b + 3 * (if b = 0 then nz a else 0) := by
  decide

variable {n : ℕ}

def wtOn (s : Finset (Fin n)) (x : Word n) : ℕ := ∑ i ∈ s, nz (x i)

theorem wtOn_univ (x : Word n) : wtOn univ x = hammingNorm x := by
  rw [norm_sum]
  rfl

theorem wtOn_of_support {s : Finset (Fin n)} {x : Word n}
    (h : ∀ i ∉ s, x i = 0) : wtOn s x = hammingNorm x := by
  rw [← wtOn_univ]
  exact Finset.sum_subset (subset_univ s) fun i _ hi => by simp [h i hi,nz]

theorem wtOn_three (s : Finset (Fin n)) (x u : Word n) :
    wtOn s x + wtOn s (x+u) + wtOn s (x-u) =
      2 * wtOn s u + 3 * wtOn (s.filter (fun i => u i = 0)) x := by
  simp only [wtOn, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => nz_triple (x i) (u i)

theorem coord_bound (C : Submodule F (Word n)) [Fintype C] (i : Fin n) :
    3 * (∑ x : C, nz (x.val i)) ≤ 2 * Fintype.card C := by
  by_cases h : ∀ u : C, u.val i = 0
  · simp [h,nz]
  push Not at h
  obtain ⟨u, hu⟩ := h
  let f : C → ℕ := fun x => nz (x.val i)
  have hp := Equiv.sum_comp (Equiv.addRight u) f
  have hm := Equiv.sum_comp (Equiv.addRight (-u)) f
  change (∑ x : C, f (x+u)) = _ at hp
  change (∑ x : C, f (x + -u)) = _ at hm
  have he : ∑ x : C, (f x + f (x+u) + f (x + -u)) = ∑ _ : C, 2 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← sub_eq_add_neg]
    exact nz_shift (x.val i) (u.val i) hu
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, hm, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at he
  change 3 * (∑ x : C, f x) ≤ _
  omega

theorem total_bound (C : Submodule F (Word n)) [Fintype C] (s : Finset (Fin n)) :
    3 * (∑ x : C, wtOn s x.val) ≤ s.card * (2 * Fintype.card C) := by
  unfold wtOn
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => coord_bound C i

/-
A subcode supported on at most 16 coordinates has dimension at most two.
The sum of the three weights in a coset of a line is used repeatedly.
-/
theorem small_support (C : Submodule F (Word n)) [Fintype C] (s : Finset (Fin n))
    (hs : s.card ≤ 16) (hc : ∀ x ∈ C, ∀ i ∉ s, x i = 0)
    (hw : ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x) :
    Fintype.card C < 27 := by
  classical
  by_contra! hN
  have eq (x : C) : wtOn s x.val = hammingNorm x.val := wtOn_of_support (hc _ x.property)
  have hmin : ∃ u : C, hammingNorm u.val = 11 := by
    by_contra! hn
    have low : ∑ _x : C, 12 ≤ ∑ x : C, (wtOn s x.val + (if x = 0 then 12 else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      have nzx : x.val ≠ 0 := fun e => hx (Subtype.ext e)
      rw [eq]
      have := hw _ x.property nzx
      have := hn x
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at low
    have upper := (total_bound C s).trans (Nat.mul_le_mul_right _ hs)
    omega
  obtain ⟨u, hu⟩ := hmin
  let t := s.filter (fun i => u.val i = 0)
  have ht : t.card ≤ 5 := by
    have p : (s.filter (fun i => ¬ u.val i = 0)).card = 11 := by
      rw [← hu, ← eq, wtOn]
      simp only [Finset.card_filter, ite_not, nz]
    have q := Finset.card_filter_add_card_filter_not (s := s) (fun i => u.val i = 0)
    unfold t
    omega
  have low : ∑ _x : C, 4 ≤ ∑ x : C, (wtOn t x.val +
      (if x = 0 then 4 else 0) + (if x = u then 4 else 0) + (if x = -u then 4 else 0)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h1 : x = 0
    · rw [if_pos h1]
      omega
    by_cases h2 : x = u
    · rw [if_pos h2]
      omega
    by_cases h3 : x = -u
    · rw [if_pos h3]
      omega
    have lower (z : C) (hz : z ≠ 0) : 11 ≤ wtOn s z.val := by
      rw [eq]
      exact hw _ z.property (fun e => hz (Subtype.ext e))
    have l1 := lower x h1
    have l2 := lower (x + u) (fun h => h3 (eq_neg_of_add_eq_zero_left h))
    have l3 := lower (x - u) (sub_ne_zero.mpr h2)
    change 11 ≤ wtOn s (x.val + u.val) at l2
    change 11 ≤ wtOn s (x.val - u.val) at l3
    have e := wtOn_three s x.val u.val
    rw [eq u, hu] at e
    unfold t
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at low
  have upper := (total_bound C t).trans (Nat.mul_le_mul_right _ ht)
  omega

theorem dim_small (C : Submodule F (Word n)) (s : Finset (Fin n)) (hs : s.card ≤ 16)
    (hc : ∀ x ∈ C, ∀ i ∉ s, x i = 0)
    (hw : ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x) : Module.finrank F C ≤ 2 := by
  classical
  let _ := Fintype.ofFinite C
  have h := small_support C s hs hc hw
  rw [Module.card_eq_pow_finrank (K := F), ZMod.card] at h
  by_contra! hx
  have h3 : 3 ^ 3 ≤ 3 ^ Module.finrank F C :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

def evalAt (C : Submodule F (Word n)) (i : Fin n) : C →ₗ[F] F :=
  (LinearMap.proj i).comp C.subtype

theorem dim_seventeen (D : Submodule F (Word 17))
    (hw : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x) : Module.finrank F D ≤ 3 := by
  let p := evalAt D 0
  let E := (LinearMap.ker p).map D.subtype
  have h : Module.finrank F E ≤ 2 := by
    apply dim_small E (univ.erase 0) (by decide)
    · rintro x ⟨z,hz,rfl⟩ i hi
      have he : i = 0 := by simpa using hi
      subst i
      exact LinearMap.mem_ker.mp hz
    · rintro x ⟨z,hz,rfl⟩ hn
      exact hw z.val z.property hn
  unfold E at h
  rw [Submodule.finrank_map_subtype_eq] at h
  have hp := p.finrank_range_add_finrank_ker
  have hq := (LinearMap.range p).finrank_le
  rw [Module.finrank_self] at hq
  omega

theorem full_seventeen (D : Submodule F (Word 17)) (hd : Module.finrank F D = 3)
    (hw : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x) (i : Fin 17) : ∃ x ∈ D, x i ≠ 0 := by
  by_contra! he
  have hs : (univ.erase i).card ≤ 16 := by simp
  have h := dim_small D (univ.erase i) hs (by
    intro x hx j hj
    have e : j = i := by simpa using hj
    exact e.symm ▸ he x hx) hw
  omega

end Ternary23

namespace Ternary23
open Finset

def total : Word 6 →ₗ[F] F where
  toFun x := ∑ i, x i
  map_add' a b := by simp [sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

def H := LinearMap.ker total

theorem dimH : Module.finrank F H = 5 := by
  have r : LinearMap.range total = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro x
    exact ⟨fun i => if i = 0 then x else 0, by simp [total]⟩
  have h := total.finrank_range_add_finrank_ker
  rw [r, finrank_top, Module.finrank_self, show Module.finrank F (Word 6) = 6 by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]] at h
  unfold H
  omega

def Base (D : Submodule F (Word 17)) : Prop :=
  Module.finrank F D = 3 ∧ ∀ d ∈ D, d ≠ 0 → 11 ≤ hammingNorm d

def Good (D : Submodule F (Word 17)) (T : H →ₗ[F] Word 17) : Prop :=
  ∀ h : H, h ≠ 0 → ∀ d ∈ D, 11 ≤ hammingNorm h.val + hammingNorm (T h + d)

abbrev Rearrange := (Fin 6 ⊕ Fin 17) ≃ Fin 23

theorem exists_rearrange (y : Word 23) (hy : hammingNorm y = 6) :
    ∃ e : Rearrange, (∀ i, y (e (Sum.inl i)) ≠ 0) ∧ ∀ i, y (e (Sum.inr i)) = 0 := by
  let p := fun i => y i ≠ 0
  have h₁ : Fintype.card {i // p i} = 6 := by
    rw [Fintype.card_subtype]
    exact hy
  have h₂ : Fintype.card {i // ¬p i} = 17 := by
    rw [Fintype.card_subtype_compl p, Fintype.card_fin, h₁]
  let a := (Fintype.equivFinOfCardEq h₁).symm
  let b := (Fintype.equivFinOfCardEq h₂).symm
  refine ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl p), fun i => (a i).property,
    fun i => not_not.mp (b i).property⟩

theorem split_sum {A : Type} [AddCommMonoid A] (e : Rearrange) (f : Fin 23 → A) :
    (∑ i, f i) = (∑ i, f (e (Sum.inl i))) + ∑ i, f (e (Sum.inr i)) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]

def front (e : Rearrange) (y : Word 23) : Word 23 →ₗ[F] Word 6 where
  toFun x i := x (e (Sum.inl i)) * y (e (Sum.inl i))
  map_add' x z := by ext i; simp [add_mul]
  map_smul' c x := by ext i; simp [mul_assoc]

def back (e : Rearrange) : Word 23 →ₗ[F] Word 17 where
  toFun x i := x (e (Sum.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_norm (e : Rearrange) (y : Word 23)
    (hy : ∀ i, y (e (Sum.inl i)) ≠ 0) (x : Word 23) :
    hammingNorm x = hammingNorm (front e y x) + hammingNorm (back e x) := by
  rw [norm_sum, norm_sum, norm_sum, split_sum e]
  simp [front, back, mul_eq_zero, hy]
  rfl

end Ternary23

namespace Ternary23
open Finset
open Module

variable {D : Submodule F (Word 17)}

/-- The evaluation functionals occurring in at least two positions up to sign. -/
def doubled (D : Submodule F (Word 17)) : Set (Dual F D) :=
  {f | ∃ i j : Fin 17, i ≠ j ∧ f = evalAt D i ∧
    (evalAt D j = f ∨ evalAt D j = -f)}

theorem signs : ∀ x : F, x ≠ 0 → x = 1 ∨ x = -1 := by decide

theorem dual_finite (D : Submodule F (Word 17)) : Finite (Dual F D) :=
  Finite.of_injective (fun f : Dual F D => (f : D → F)) DFunLike.coe_injective

theorem undo_scaling {V : Type} [AddCommGroup V] [Module F V]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) {f g : V}
    (h : u⁻¹ • f = v⁻¹ • g) : g = f ∨ g = -f := by
  have he : g = (v*u⁻¹) • f := by
    rw [mul_smul,h,smul_inv_smul₀ hv]
  rcases signs _ (mul_ne_zero hv (inv_ne_zero hu)) with h1|h1
  · left
    rw [he,h1,one_smul]
  · right
    rw [he,h1,neg_smul,one_smul]

theorem repeated_on (hD : Base D) (x : D) (hx : x ≠ 0) :
    ∃ f ∈ doubled D, f x ≠ 0 := by
  classical
  let S := {i : Fin 17 // x.val i ≠ 0}
  have hs : 11 ≤ Fintype.card S := by
    rw [Fintype.card_subtype]
    exact hD.2 x.val x.property (fun h => hx (Subtype.ext h))
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card S by omega)
  let a (i : S) : Dual F D := (x.val i.val)⁻¹ • evalAt D i.val
  have ha (i : S) : a i x = 1 := by
    change (x.val i.val)⁻¹ * x.val i.val = 1
    exact inv_mul_cancel₀ i.property
  let e := Dual.eval F D x
  have he : LinearMap.range e = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    refine ⟨t • a j, ?_⟩
    rw [map_smul, show e (a j) = 1 from ha j, smul_eq_mul, mul_one]
  let _ := dual_finite D
  let _ := Fintype.ofFinite (LinearMap.ker e)
  have hc : Fintype.card (LinearMap.ker e) = 9 := by
    have h := e.finrank_range_add_finrank_ker
    rw [he, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq, hD.1] at h
    rw [Module.card_eq_pow_finrank (K := F), ZMod.card,
      show Module.finrank F (LinearMap.ker e) = 2 by omega]
    decide
  let t : S → LinearMap.ker e := fun i => ⟨a i - a j, by
    rw [LinearMap.mem_ker, map_sub, show e (a i) = 1 from ha i,
      show e (a j) = 1 from ha j, sub_self]⟩
  obtain ⟨u,v,huv,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by omega)
  have ht : a u - a j = a v - a j := congrArg Subtype.val heq
  have h : a u = a v := sub_left_inj.mp ht
  refine ⟨evalAt D u.val, ⟨u.val,v.val,fun hh => huv (Subtype.ext hh),rfl,?_⟩,u.property⟩
  exact undo_scaling u.property v.property h

theorem doubled_basis (hD : Base D) : ∃ b : Module.Basis (Fin 3) F (Dual F D),
    ∀ i, b i ∈ doubled D := by
  classical
  have co : (Submodule.span F (doubled D)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x ∈ ((Submodule.span F (doubled D)).dualCoannihilator : Set D) at hx
    rw [Submodule.coe_dualCoannihilator_span] at hx
    rw [Submodule.mem_bot]
    by_contra hn
    obtain ⟨f,hf,hne⟩ := repeated_on hD x hn
    exact hne (hx f hf)
  have full : Submodule.span F (doubled D) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span F (doubled D)),
      co, Submodule.dualAnnihilator_bot]
  obtain ⟨s,hs,hsp,hl⟩ := exists_linearIndependent F (doubled D)
  rw [full] at hsp
  let b : Module.Basis s F (Dual F D) := Module.Basis.mk hl (by simpa using hsp.ge)
  let _ := dual_finite D
  let _ := Fintype.ofFinite s
  have hc : Fintype.card s = 3 := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq, hD.1]
  let i := Fintype.equivFinOfCardEq hc
  refine ⟨b.reindex i, fun j => ?_⟩
  rw [Module.Basis.reindex_apply]
  simpa [b] using hs (i.symm j).property

def pt : Fin 13 → Word 3 := ![
  ![1,0,0], ![0,1,0], ![0,0,1], ![1,1,1], ![0,1,1], ![0,1,2], ![1,0,1],
  ![1,0,2], ![1,1,0], ![1,1,2], ![1,2,0], ![1,2,1], ![1,2,2]]

def line : Fin 13 → Finset (Fin 13) := ![
  {1,2,4,5}, {0,2,6,7}, {0,1,8,10}, {3,5,7,10}, {0,5,9,11}, {0,3,4,12},
  {1,7,9,12}, {1,3,6,11}, {2,10,11,12}, {4,6,9,10}, {2,3,8,9}, {4,7,8,11}, {5,6,8,12}]

theorem pt_ne : ∀ i, pt i ≠ 0 := by decide +kernel

theorem pt_distinct : ∀ i j, pt i = pt j ∨ pt i = -pt j → i = j := by
  decide +kernel

theorem pt_all (v : Word 3) (h : v ≠ 0) : ∃ i, v = pt i ∨ v = -pt i := by
  have q : ∀ a b c : F, (![a,b,c] : Word 3) ≠ 0 →
      ∃ i, (![a,b,c] : Word 3) = pt i ∨ (![a,b,c] : Word 3) = -pt i := by
    decide +kernel
  have e : (![v 0,v 1,v 2] : Word 3) = v := by
    funext i
    fin_cases i <;> rfl
  exact e ▸ q (v 0) (v 1) (v 2) (by rw [e]; exact h)

theorem pt_basis : ∀ i : Fin 3, pt ⟨i.val, by omega⟩ = Pi.single i 1 := by
  decide +kernel

theorem line_mem : ∀ i j, j ∈ line i ↔ form (pt i) (pt j) = 0 := by
  decide +kernel

theorem line_count : ∀ i, (line i).card = 4 := by decide +kernel

theorem line_inter : ∀ p q, ((line p).filter (fun r => q ∈ line r)).card =
    1 + if q = p then 3 else 0 := by decide +kernel

def multiplicity (g : Fin 17 → Fin 13) (p : Fin 13) : ℕ := #{i | g i = p}

theorem mass (g : Fin 17 → Fin 13) : ∑ p, multiplicity g p = 17 := by
  unfold multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

theorem mult_le_two (g : Fin 17 → Fin 13) (hl : ∀ r, ∑ p ∈ line r, multiplicity g p ≤ 6)
    (p : Fin 13) : multiplicity g p ≤ 2 := by
  have upper : ∑ r ∈ line p, ∑ q ∈ line r, multiplicity g q ≤ 24 := by
    apply (Finset.sum_le_card_nsmul _ _ 6 (fun r _ => hl r)).trans
    simp [line_count]
  have e (r : Fin 13) : ∑ q ∈ line r, multiplicity g q =
      ∑ q, if q ∈ line r then multiplicity g q else 0 := by simp
  simp_rw [e] at upper
  rw [Finset.sum_comm] at upper
  have ee (q : Fin 13) : (∑ r ∈ line p, if q ∈ line r then multiplicity g q else 0) =
      multiplicity g q + if q = p then 3 * multiplicity g q else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, line_inter, smul_eq_mul]
    split <;> omega
  simp_rw [ee] at upper
  rw [Finset.sum_add_distrib, mass, Finset.sum_ite_eq'] at upper
  simp only [Finset.mem_univ, ite_true] at upper
  omega

def layout (D : Submodule F (Word 17)) (g : Fin 17 → Fin 13) : Prop :=
  ∃ (A : D ≃ₗ[F] Word 3) (s : Word 17), (∀ i, s i ≠ 0) ∧
    ∀ x : D, ∀ i, x.val i = s i * form (pt (g i)) (A x)

theorem layout_exists (hD : Base D) : ∃ g, layout D g ∧
    (∀ i : Fin 3, 2 ≤ multiplicity g ⟨i.val,by omega⟩) := by
  classical
  obtain ⟨b,hb⟩ := doubled_basis hD
  let A : D →ₗ[F] Word 3 := LinearMap.pi b
  have expands (x : D) (f : Dual F D) : form (b.equivFun f) (A x) = f x := by
    have h := congrArg (fun z : Dual F D => z x) (b.equivFun.symm_apply_apply f)
    rw [Module.Basis.equivFun_symm_apply] at h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact h
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    apply Subtype.ext
    funext i
    have h := expands x (evalAt D i)
    rw [hx] at h
    exact h.symm.trans (by simp [form])
  have sur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hD.1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])).mp inj
  have rep (i : Fin 17) : ∃ p, b.equivFun (evalAt D i) = pt p ∨
      b.equivFun (evalAt D i) = -pt p := by
    apply pt_all
    obtain ⟨x,hx,hn⟩ := full_seventeen D hD.1 hD.2 i
    intro h
    have h0 : evalAt D i = 0 := b.equivFun.injective (h.trans (map_zero b.equivFun).symm)
    exact hn (DFunLike.congr_fun h0 ⟨x,hx⟩)
  choose g hg using rep
  use g
  constructor
  · let s : Word 17 := fun i => if b.equivFun (evalAt D i) = pt (g i) then 1 else -1
    refine ⟨LinearEquiv.ofBijective A ⟨inj,sur⟩, s, ?_, ?_⟩
    · intro i
      unfold s
      split <;> simp
    intro x i
    change evalAt D i x = s i * form (pt (g i)) (A x)
    rw [← expands]
    unfold s
    split_ifs with he
    · rw [he,one_mul]
    · rw [(hg i).resolve_left he]
      simp [form,Finset.sum_neg_distrib]
  intro i
  obtain ⟨j,k,hjk,hj,hk⟩ := hb i
  let t : Fin 13 := ⟨i.val,by omega⟩
  have hh : b.equivFun (evalAt D j) = pt t := by
    rw [← hj, show pt t = _ from pt_basis i]
    funext z
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  have gj : g j = t := by
    apply pt_distinct
    rcases hg j with he|he
    · exact Or.inl (he.symm.trans hh)
    · exact Or.inr (by rw [← hh,he,neg_neg])
  have gk : g k = t := by
    apply pt_distinct
    have hh' : b.equivFun (evalAt D k) = pt t ∨ b.equivFun (evalAt D k) = -pt t := by
      rcases hk with he|he
      · left; rw [he,hj,hh]
      · right; rw [he,map_neg,hj,hh]
    rcases hg k with he|he <;> rcases hh' with ht|ht <;>
      simp only [he] at ht
    · exact Or.inl ht
    · exact Or.inr ht
    · exact Or.inr (neg_eq_iff_eq_neg.mp ht)
    · exact Or.inl (neg_injective ht)
  have hsub : ({j,k} : Finset (Fin 17)) ⊆ univ.filter (fun u => g u = t) := by
    intro u hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hu with h|h
    · exact h.symm ▸ gj
    · exact (Finset.mem_singleton.mp h).symm ▸ gk
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hjk] at hc
  exact hc

theorem layout_lines (hD : Base D) {g : Fin 17 → Fin 13} (hg : layout D g) (r : Fin 13) :
    ∑ p ∈ line r, multiplicity g p ≤ 6 := by
  obtain ⟨A,s,hs,he⟩ := hg
  let x := A.symm (pt r)
  have heq : A x = pt r := A.apply_symm_apply (pt r)
  have hn : x.val ≠ 0 := by
    intro hz
    have h : x = 0 := Subtype.ext hz
    rw [h,map_zero] at heq
    exact pt_ne r heq.symm
  have hmem (i : Fin 17) : g i ∈ line r ↔ x.val i = 0 := by
    rw [line_mem, he x i,heq,mul_eq_zero,or_iff_right (hs i)]
    simp [form,mul_comm]
  have hw := hD.2 x.val x.property hn
  unfold multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun i => x.val i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [hammingNorm, ne_eq] at hw
  omega

end Ternary23

namespace Ternary23
open Finset Module

variable {n m : ℕ}

theorem form_symm (x y : Word n) : form x y = form y x := by
  simp [form, mul_comm]

/-
Weights and the quadratic form agree modulo three. If 13 is absent,
the next lemmas rule out the remaining weights congruent to one.
-/
def norm3 (x : Word n) : F := form x x

theorem norm3_eq (x : Word n) : norm3 x = (hammingNorm x : F) := by
  have he : ∀ t : F, t*t = (nz t : F) := by decide
  rw [← wtOn_univ]
  simp only [norm3,form,wtOn, Nat.cast_sum, he]

theorem residue {x : Word n} {r : ℕ} (h : norm3 x = (r : F)) :
    hammingNorm x % 3 = r % 3 :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((norm3_eq _).symm.trans h)

theorem norm3_add (x y : Word n) :
    norm3 (x+y) = norm3 x + norm3 y + 2 * form x y := by
  unfold norm3
  rw [form_add, form_symm x, form_add, form_symm y (x+y), form_add, form_symm y x]
  ring

theorem norm3_sub (x y : Word n) :
    norm3 (x-y) = norm3 x + norm3 y - 2 * form x y := by
  unfold norm3
  rw [form_sub, form_symm x, form_sub, form_symm y (x-y), form_sub, form_symm y x]
  ring

def dotL (c : Word n) : Word n →ₗ[F] F where
  toFun y := form y c
  map_add' x y := form_add x y c
  map_smul' a x := by simp [form, Finset.mul_sum, mul_assoc]

theorem residual_proj (c : Word n) (hc : hammingNorm c + m = n) :
    ∃ p : Word n →ₗ[F] Word m, p c = 0 ∧
      ∀ x : Word n, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
        2 * hammingNorm c + 3 * hammingNorm (p x) := by
  let s := univ.filter fun i => c i = 0
  have h : s.card = m := by
    have he := Finset.card_filter_add_card_filter_not (s := univ) (fun i => c i = 0)
    rw [card_univ, Fintype.card_fin] at he
    exact Nat.add_left_cancel ((Nat.add_comm _ _).trans (he.trans hc.symm))
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = m by simpa using h)).symm
  let p : Word n →ₗ[F] Word m := LinearMap.pi fun i => LinearMap.proj (e i).val
  refine ⟨p,funext (fun i => (Finset.mem_filter.mp (e i).property).2),fun x => ?_⟩
  have hv : hammingNorm (p x) = wtOn s x := by
    rw [← wtOn_univ]
    change (∑ i, nz (x (e i).val)) = ∑ i ∈ s, nz (x i)
    rw [Equiv.sum_comp e (fun i => nz (x i.val))]
    exact Finset.sum_attach s (fun i => nz (x i))
  have he := wtOn_three univ x c
  simp only [wtOn_univ] at he
  rw [hv]
  exact he

def Min11 (C : Submodule F (Word n)) : Prop :=
  ∀ x ∈ C, x ≠ 0 → 11 ≤ hammingNorm x

theorem low_three {C : Submodule F (Word n)} (hw : Min11 C)
    {c x : Word n} (hc : c ∈ C) (hx : x ∈ C) (hn : x ≠ 0) (hp : x ≠ -c) (hm : x ≠ c) :
    11 ≤ hammingNorm x ∧ 11 ≤ hammingNorm (x+c) ∧ 11 ≤ hammingNorm (x-c) :=
  ⟨hw x hx hn, hw _ (C.add_mem hx hc) (fun h => hp (eq_neg_of_add_eq_zero_left h)),
    hw _ (C.sub_mem hx hc) (sub_ne_zero.mpr hm)⟩

theorem low_three_dot {C : Submodule F (Word n)} (hw : Min11 C)
    {c x : Word n} (hc : c ∈ C) (hq : norm3 c = 1)
    (hx : x ∈ C) (hn : x ≠ 0) (ho : form x c = 0) :
    11 ≤ hammingNorm x ∧ 11 ≤ hammingNorm (x+c) ∧ 11 ≤ hammingNorm (x-c) := by
  apply low_three hw hc hx hn
  · intro h
    have he : dotL c (-c) = -norm3 c := map_neg (dotL c) c
    rw [h, show form (-c) c = _ from he, hq] at ho
    exact neg_ne_zero.mpr one_ne_zero ho
  · rintro rfl
    exact one_ne_zero (hq.symm.trans ho)

variable {C : Submodule F (Word 23)}

def Missing (C : Submodule F (Word 23)) (w : ℕ) : Prop :=
  ∀ x ∈ C, hammingNorm x ≠ w

theorem low_norm_one (hw : Min11 C) (h13 : Missing C 13)
    {x : Word 23} (hx : x ∈ C) (hn : norm3 x = 1) : 16 ≤ hammingNorm x := by
  have h := residue (r := 1) hn
  have lo := hw x hx (by rintro rfl; simp [norm3_eq] at hn)
  have := h13 x hx
  omega

theorem lift_one (hw : Min11 C) (h13 : Missing C 13)
    {c : Word 23} (hc : c ∈ C) (hq : norm3 c = 1) {y : Word 23}
    (hy : y ∈ C) (hn : y ≠ 0) (ho : form y c = 0)
    (hs : hammingNorm y + hammingNorm (y+c) + hammingNorm (y-c) = 35) :
    norm3 y = 2 := by
  have ⟨h1,h2,h3⟩ := low_three_dot hw hc hq hy hn ho
  have h4 := h13 y hy
  have h5 := h13 _ (C.add_mem hy hc)
  have h6 := h13 _ (C.sub_mem hy hc)
  have he : norm3 (y+c) = norm3 (y-c) := by
    rw [norm3_add, norm3_sub, ho]
    ring
  have h7 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    (((norm3_eq _).symm.trans he).trans (norm3_eq _))
  have h8 : hammingNorm y = 11 := by omega
  rw [norm3_eq, h8]
  decide

theorem lift_small (hw : Min11 C) (h13 : Missing C 13)
    {c : Word 23} (hc : c ∈ C) (hq : norm3 c = 1) {y : Word 23}
    (hy : y ∈ C) (hn : y ≠ 0) (ho : form y c = 0)
    (hs : hammingNorm y + hammingNorm (y+c) + hammingNorm (y-c) ≤ 41) :
    norm3 y ≠ 0 := by
  intro hz
  have h1 := hw _ hy hn
  have h2 := low_norm_one hw h13 (C.add_mem hy hc) (by simp [norm3_add, hz, hq, ho])
  have h3 := low_norm_one hw h13 (C.sub_mem hy hc) (by simp [norm3_sub, hz, hq, ho])
  omega

theorem seven_sur (hd : finrank F C = 8) (hw : Min11 C)
    {c : Word 23} (hc : c ∈ C) (hc16 : hammingNorm c = 16) (hq : norm3 c = 1)
    (p : Word 23 →ₗ[F] Word 7)
    (ps : ∀ x, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
      2 * hammingNorm c + 3 * hammingNorm (p x)) :
    ∀ u : Word 7, ∃ x ∈ C, p x = u ∧ form x c = 0 := by
  let φ := (p.prod (dotL c)).comp C.subtype
  have hi : Function.Injective φ := by
    apply (injective_iff_map_eq_zero φ).mpr
    intro y he
    change (p y.val, form y.val c) = (0,0) at he
    obtain ⟨p0,h0⟩ := Prod.mk.inj he
    apply Subtype.ext
    change y.val = 0
    by_contra hn
    have hh := low_three_dot hw hc hq y.property hn h0
    have hu := ps y.val
    rw [p0, hammingNorm_zero] at hu
    omega
  have sur : Function.Surjective φ := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
    rw [hd, finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro u
  obtain ⟨x,hx⟩ := sur (u,0)
  change (p x.val, form x.val c) = (u,0) at hx
  exact ⟨x.val,x.property, Prod.mk.inj hx⟩

theorem no_sixteen (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    Missing C 16 := by
  intro c hc hc16
  have hq : norm3 c = 1 := by rw [norm3_eq, hc16]; decide
  obtain ⟨p,_,ps⟩ := residual_proj (m := 7) c (by omega)
  have hl := seven_sur hd hw hc hc16 hq p ps
  have lo (x : Word 23) (hx : x ∈ C) (ho : form x c = 0)
      (hn : hammingNorm (p x) = 1) : norm3 x = 2 := by
    have hs := ps x
    apply lift_one hw h13 hc hq hx _ ho (by omega)
    rintro rfl
    simp at hn
  have lb (x : Word 23) (hx : x ∈ C) (ho : form x c = 0)
      (hn : 1 ≤ hammingNorm (p x) ∧ hammingNorm (p x) ≤ 3) : norm3 x ≠ 0 := by
    have hs := ps x
    apply lift_small hw h13 hc hq hx _ ho (by omega)
    rintro rfl
    simp at hn
  let u : Fin 3 → Word 7 := ![![1,0,0,0,0,0,0],![0,1,0,0,0,0,0],![0,0,1,0,0,0,0]]
  choose x hx he ho using fun i => hl (u i)
  have h1 : ∀ i, hammingNorm (u i) = 1 := by decide +kernel
  have h2 : ∀ i j, i ≠ j → hammingNorm (u i + u j) = 2 ∧ hammingNorm (u i - u j) = 2 := by
    decide +kernel
  have h3 : hammingNorm (u 0 + u 1 + u 2) = 3 := by decide +kernel
  have hn (i) : norm3 (x i) = 2 := lo _ (hx i) (ho i) (by rw [he,h1])
  have hxy (i j) (hij : i ≠ j) : form (x i) (x j) = 0 := by
    have ha := lb _ (C.add_mem (hx i) (hx j)) (by simp [form_add,ho])
      (by rw [map_add,he,he,(h2 i j hij).1]; decide)
    have hb := lb _ (C.sub_mem (hx i) (hx j)) (by simp [form_sub,ho])
      (by rw [map_sub,he,he,(h2 i j hij).2]; decide)
    rw [norm3_add,hn,hn] at ha
    rw [norm3_sub,hn,hn] at hb
    exact (show ∀ a : F, 2+2+2*a ≠ 0 → 2+2-2*a ≠ 0 → a = 0 by decide) _ ha hb
  have bad := lb _ (C.add_mem (C.add_mem (hx 0) (hx 1)) (hx 2))
    (by simp [form_add,ho]) (by rw [map_add,map_add,he,he,he,h3]; decide)
  apply bad
  rw [norm3_add,norm3_add,form_add,hn,hn,hn,hxy 0 1 (by decide),
    hxy 0 2 (by decide),hxy 1 2 (by decide)]
  decide

end Ternary23

namespace Ternary23
open Finset Module
variable {n : ℕ}

theorem nonzero_ker {E G : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup G] [Module F G] [FiniteDimensional F G] (f : E →ₗ[F] G)
    (h : finrank F G < finrank F E) : ∃ x : E, x ≠ 0 ∧ f x = 0 := by
  have he := f.finrank_range_add_finrank_ker
  have hu := (LinearMap.range f).finrank_le
  have ht : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos
    (R := F) (by omega)
  obtain ⟨x,hx⟩ := exists_ne (0 : LinearMap.ker f)
  exact ⟨x.val, fun h => hx (Subtype.ext h), x.property⟩

theorem iso_three (K : Submodule F (Word n)) (hK : 3 ≤ finrank F K) :
    ∃ x ∈ K, x ≠ 0 ∧ norm3 x = 0 := by
  by_contra! h
  have hk : Nontrivial K := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have pick (u v : Word n) : ∃ x ∈ K, x ≠ 0 ∧ form x u = 0 ∧ form x v = 0 := by
    obtain ⟨x,hx,he⟩ := nonzero_ker (((dotL u).prod (dotL v)).comp K.subtype)
      (by rw [finrank_prod,finrank_self]; omega)
    exact ⟨x.val,x.property,fun h0 => hx (Subtype.ext h0),
      congrArg Prod.fst he,congrArg Prod.snd he⟩
  have same {x y : Word n} (hx : x ∈ K) (hy : y ∈ K)
      (hn : x ≠ 0) (hm : y ≠ 0) (ho : form y x = 0) :
      x+y ≠ 0 ∧ norm3 x = norm3 y := by
    have he : x+y ≠ 0 := by
      intro h0
      have e := form_add x y x
      rw [ho,add_zero,h0, show form (0 : Word n) x = 0 by simp [form]] at e
      exact h _ hx hn e.symm
    have ha := h _ (K.add_mem hx hy) he
    rw [norm3_add,form_symm x y,ho,mul_zero,add_zero] at ha
    exact ⟨he,(show ∀ a b : F, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a = b by decide)
      _ _ (h _ hx hn) (h _ hy hm) ha⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : K)
  have hn : x.val ≠ 0 := fun h0 => hx (Subtype.ext h0)
  obtain ⟨y,hy,hm,ho,_⟩ := pick x.val x.val
  obtain ⟨z,hz,hp,h1,h2⟩ := pick x.val y
  obtain ⟨he,ha⟩ := same x.property hy hn hm ho
  have hb := (same x.property hz hn hp h1).2
  have hc := (same (K.add_mem x.property hy) hz he hp
    (by rw [form_symm, form_add, form_symm _ z, form_symm y z, h1,h2,add_zero])).2
  rw [norm3_add,form_symm x.val y,ho,mul_zero,add_zero,← ha,← hb] at hc
  exact h _ x.property hn (add_left_cancel (hc.trans (add_zero _).symm))

variable {C : Submodule F (Word 23)}

theorem no_one (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13)
    (c : Word 23) (hc : c ∈ C) : norm3 c ≠ 1 := by
  have h16 := no_sixteen hd hw h13
  have high (x : Word 23) (hx : x ∈ C) (hq : norm3 x = 1) : 19 ≤ hammingNorm x := by
    have h := low_norm_one hw h13 hx hq
    have h1 := h16 x hx
    have h2 := residue (r := 1) hq
    omega
  intro hq
  have lo := high c hc hq
  have hi : hammingNorm c ≤ 23 := by simpa using hammingNorm_le_card_fintype (x := c)
  let m := 23 - hammingNorm c
  obtain ⟨p,_,hs⟩ := residual_proj (m := m) c (by unfold m; omega)
  let f := (p.prod (dotL c)).comp C.subtype
  let K := (LinearMap.ker f).map C.subtype
  have hK : 3 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have he := f.finrank_range_add_finrank_ker
    have hu := (LinearMap.range f).finrank_le
    rw [finrank_prod,finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin] at hu
    rw [hd] at he
    have hmm : m ≤ 4 := by unfold m; omega
    omega
  obtain ⟨y,⟨x,hx,rfl⟩,hn,h0⟩ := iso_three K hK
  have he : f x = 0 := hx
  change (p x.val, form x.val c) = (0,0) at he
  obtain ⟨hp,ho⟩ := Prod.mk.inj he
  have h1 := hw _ x.property hn
  change norm3 x.val = 0 at h0
  have h2 := high _ (C.add_mem x.property hc) (by rw [norm3_add,h0,hq,ho]; ring)
  have h3 := high _ (C.sub_mem x.property hc) (by rw [norm3_sub,h0,hq,ho]; ring)
  have hh := hs x.val
  rw [hp,hammingNorm_zero] at hh
  omega

theorem extra_coord (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    ∃ f : Word 23 →ₗ[F] F, ∀ x ∈ C, norm3 x + f x * f x = 0 := by
  have no := no_one hd hw h13
  by_cases hz : ∀ x ∈ C, norm3 x = 0
  · exact ⟨0, by intro x hx; simp [hz x hx]⟩
  push Not at hz
  obtain ⟨c,hc,hq⟩ := hz
  have he : norm3 c = 2 :=
    (show ∀ a : F, a ≠ 0 → a ≠ 1 → a = 2 by decide) _ hq (no _ hc)
  refine ⟨dotL c,fun x hx => ?_⟩
  have hp := no _ (C.add_mem hx hc)
  have hm := no _ (C.sub_mem hx hc)
  rw [norm3_add,he] at hp
  rw [norm3_sub,he] at hm
  exact (show ∀ a b : F, a ≠ 1 → a+2+2*b ≠ 1 → a+2-2*b ≠ 1 → a+b*b = 0 by decide)
    _ (form x c) (no x hx) hp hm

def DivCode (D : Submodule F (Word 24)) : Prop :=
  finrank F D = 8 ∧ ∀ x ∈ D, x ≠ 0 → 12 ≤ hammingNorm x ∧ hammingNorm x % 3 = 0

def extend24 (f : Word 23 →ₗ[F] F) : Word 23 →ₗ[F] Word 24 where
  toFun x := Fin.cons (f x) x
  map_add' a b := by funext i; cases i using Fin.cases <;> simp
  map_smul' r a := by funext i; cases i using Fin.cases <;> simp

theorem divisible_of_missing (hd : finrank F C = 8) (hw : Min11 C) (h13 : Missing C 13) :
    ∃ D, DivCode D := by
  obtain ⟨f,hf⟩ := extra_coord hd hw h13
  let g := (extend24 f).comp C.subtype
  have ht (x : C) : Fin.tail (g x) = x.val := by funext i; simp [g,extend24]
  have hi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rw [← ht x, ← ht y,h]
  refine ⟨LinearMap.range g, (LinearMap.finrank_range_of_inj hi).trans hd,?_⟩
  rintro _ ⟨x,rfl⟩ hn
  have hx : x.val ≠ 0 := fun h => hn ((congrArg g (show x = 0 from Subtype.ext h)).trans
    (map_zero _))
  have hlo := hw _ x.property hx
  have hq : norm3 (g x) = 0 := by
    change form (Fin.cons (f x.val) x.val : Word (23+1)) (Fin.cons (f x.val) x.val) = 0
    rw [form_cons, add_comm]
    exact hf _ x.property
  have hm := residue (r := 0) hq
  change 12 ≤ hammingNorm (Fin.cons (f x.val) x.val : Word (23+1)) ∧ _
  change hammingNorm (Fin.cons (f x.val) x.val : Word (23+1)) % 3 = 0 at hm
  refine ⟨?_,hm⟩
  rw [norm_cons] at hm ⊢
  omega

end Ternary23

namespace Ternary23
open Finset Module
variable {n : ℕ}
open scoped Classical

noncomputable def ds (C : Submodule F (Word n)) (j : ℕ) : Finset (Word n) :=
  {y : Word n | hammingNorm y = j ∧ orth C y}

theorem mem_ds {C : Submodule F (Word n)} {y : Word n} {j : ℕ} :
    y ∈ ds C j ↔ hammingNorm y = j ∧ orth C y := by simp [ds]

theorem hamming_neg (y : Word n) : hammingNorm (-y) = hammingNorm y := by
  simp [norm_sum]

theorem dual_neg {y : Word n} {C : Submodule F (Word n)} {j : ℕ}
    (h : y ∈ ds C j) : -y ∈ ds C j := by
  rw [mem_ds] at h ⊢
  refine ⟨(hamming_neg y).trans h.1,fun x hx => ?_⟩
  have he := h.2 x hx
  rw [form] at he
  simp [form, Finset.sum_neg_distrib, he]

theorem unequal_neg {y : Word n} (hn : y ≠ 0) : y ≠ -y := by
  intro h
  apply hn
  funext i
  exact (show ∀ a : F, a = -a → a = 0 by decide) _ (congrFun h i)

theorem dual_pos {C : Submodule F (Word n)} {j : ℕ} (hj : 0 < j)
    {y : Word n} (h : y ∈ ds C j) : 2 ≤ dualCount C j := by
  have hn : y ≠ 0 := by
    have he := (mem_ds.mp h).1
    rintro rfl
    rw [hammingNorm_zero] at he
    omega
  have he := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h,Finset.singleton_subset_iff.mpr (dual_neg h)⟩)
  rw [Finset.card_pair (unequal_neg hn)] at he
  exact he

def poly24 (w : ℕ) : ℤ :=
  let r := row (24-w) w
  203*r 1 + 82*r 2 + 30*r 3 + 8*r 4 + r 5

def polyFull (w : ℕ) : ℤ :=
  let r := row (24-w) w
  22*r 1 + 9*r 2 + 3*r 3 + r 4

def poly23 (w : ℕ) : ℤ :=
  let r := row (23-w) w
  40*r 1 + 15*r 2 + 5*r 3 + r 4

theorem table24 : ∀ t : Fin 5, poly24 (12+3*t.val) = -912 ∧
    polyFull (12+3*t.val) = (if 12+3*t.val = 24 then 13122 else 0) - 102 := by
  decide +kernel

theorem table23 : ∀ t : Fin 4, poly23 (12+3*t.val) = -190 := by decide +kernel

theorem mass24 {C : Submodule F (Word 24)} (hC : DivCode C) [Fintype C] :
    203*dualCount C 1 + 82*dualCount C 2 + 30*dualCount C 3 + 8*dualCount C 4 +
      dualCount C 5 = 48 ∧
    #{x : C | hammingNorm x.val = 24} =
      16 + 22*dualCount C 1 + 9*dualCount C 2 + 3*dualCount C 3 + dualCount C 4 := by
  have hc : Fintype.card C = 6561 := by
    rw [Module.card_eq_pow_finrank (K := F), hC.1,ZMod.card]
    decide
  have eq (x : C) :
      poly24 (hammingNorm x.val) = (if x = 0 then 6613488 else 0) - 912 ∧
      polyFull (hammingNorm x.val) = (if x = 0 then 459270 else 0) +
        13122 * (if hammingNorm x.val = 24 then 1 else 0) - 102 := by
    by_cases he : x = 0
    · simp only [if_pos he]
      rw [he]
      change poly24 (hammingNorm (0 : Word 24)) = _ ∧ polyFull (hammingNorm (0 : Word 24)) =
        _ + _ * (if hammingNorm (0 : Word 24) = 24 then _ else _) - _
      rw [hammingNorm_zero]
      decide +kernel
    have ⟨lo,hm⟩ := hC.2 _ x.property (fun h => he (Subtype.ext h))
    have hi : hammingNorm x.val ≤ 24 := by simpa using hammingNorm_le_card_fintype (x := x.val)
    let i : Fin 5 := ⟨(hammingNorm x.val-12)/3,by omega⟩
    have heq := table24 i
    rw [show 12+3*i.val = hammingNorm x.val by unfold i; simp; omega] at heq
    simp only [if_neg he,zero_add,zero_sub]
    by_cases hw : hammingNorm x.val = 24 <;> simpa only [hw, ite_true, ite_false,
      mul_one,mul_zero] using heq
  have h1 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => (eq i).1)
  have h2 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => (eq i).2)
  simp only [poly24,polyFull, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    macwilliams, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_boole] at h1 h2
  omega

theorem mass23 {C : Submodule F (Word 23)} (hd : finrank F C = 7)
    (hw : ∀ x ∈ C, x ≠ 0 → 12 ≤ hammingNorm x ∧ hammingNorm x % 3 = 0) :
    40*dualCount C 1 + 15*dualCount C 2 + 5*dualCount C 3 + dualCount C 4 = 10 := by
  let _ := Fintype.ofFinite C
  have hc : Fintype.card C = 2187 := by
    rw [Module.card_eq_pow_finrank (K := F), hd,ZMod.card]
    decide
  have eq (x : C) : poly23 (hammingNorm x.val) = (if x = 0 then 459270 else 0) - 190 := by
    by_cases he : x = 0
    · rw [if_pos he,he]
      change poly23 (hammingNorm (0 : Word 23)) = _
      rw [hammingNorm_zero]
      decide +kernel
    have ⟨lo,hm⟩ := hw _ x.property (fun h => he (Subtype.ext h))
    have hi : hammingNorm x.val ≤ 23 := by simpa using hammingNorm_le_card_fintype (x := x.val)
    let i : Fin 4 := ⟨(hammingNorm x.val-12)/3,by omega⟩
    have heq := table23 i
    rw [show 12+3*i.val = hammingNorm x.val by unfold i; simp; omega] at heq
    simpa only [if_neg he,zero_sub] using heq
  have h1 := Finset.sum_congr (s₁ := (univ : Finset C)) rfl (fun i _ => eq i)
  simp only [poly23, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    macwilliams, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  omega

variable {D : Submodule F (Word 24)}

theorem dual_min4 (hD : DivCode D) (y : Word 24) (hy : orth D y) (hn : y ≠ 0) :
    4 ≤ hammingNorm y := by
  let _ := Fintype.ofFinite D
  have ht := (mass24 hD).1
  have hw : 0 < hammingNorm y := Nat.pos_of_ne_zero (mt hammingNorm_eq_zero.mp hn)
  have hm : y ∈ ds D (hammingNorm y) := by rw [mem_ds]; exact ⟨rfl,hy⟩
  have he := dual_pos hw hm
  by_contra! h
  interval_cases hammingNorm y <;> omega

theorem eval_sur (hD : DivCode D) (i : Fin 24) : LinearMap.range (evalAt D i) = ⊤ := by
  have h : ∃ x ∈ D, x i ≠ 0 := by
    by_contra! hn
    let y := (Pi.single i (1 : F) : Word 24)
    have hy : orth D y := by
      intro x hx
      simp [form, y,Pi.single_apply,hn x hx]
    have hw : hammingNorm y = 1 := by simp [norm_sum,y,Pi.single_apply]
    have := dual_min4 hD y hy (by intro h; rw [h,hammingNorm_zero] at hw; omega)
    omega
  obtain ⟨x,hx,hn⟩ := h
  rw [LinearMap.range_eq_top]
  intro u
  refine ⟨(u * (x i)⁻¹) • (⟨x,hx⟩ : D),?_⟩
  change u * (x i)⁻¹ * x i = _
  rw [mul_assoc,inv_mul_cancel₀ hn,mul_one]

def punct (i : Fin 24) : Word 24 →ₗ[F] Word 23 where
  toFun x j := x (i.succAbove j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem punct_norm (i : Fin 24) (y : Word 24) :
    hammingNorm y = nz (y i) + hammingNorm (punct i y) := by
  rw [norm_sum,norm_sum,Fin.sum_univ_succAbove _ i]
  rfl

theorem punct_inj (hD : DivCode D) (i : Fin 24) {x y : Word 24}
    (hx : orth D x) (hy : orth D y) (he : punct i x = punct i y) : x = y := by
  by_contra hn
  have ho : orth D (x-y) := by
    intro u hu
    rw [form_symm,form_sub,form_symm x,form_symm y,hx _ hu,hy _ hu,sub_zero]
  have h := dual_min4 hD _ ho (sub_ne_zero.mpr hn)
  rw [punct_norm i,map_sub,he,sub_self,hammingNorm_zero,nz] at h
  split at h <;> omega

theorem shortened_mass (hD : DivCode D) (i : Fin 24) :
    ∃ S : Submodule F (Word 23), (∀ y, orth D y → orth S (punct i y)) ∧
      5*dualCount S 3 + dualCount S 4 ≤ 10 := by
  let p := evalAt D i
  let g := ((punct i).comp D.subtype).comp (LinearMap.ker p).subtype
  have hw (x : LinearMap.ker p) : hammingNorm x.val.val = hammingNorm (g x) := by
    rw [punct_norm i, show x.val.val i = 0 from x.property]
    exact zero_add _
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    have he := hw x
    rw [hx,hammingNorm_zero,hammingNorm_eq_zero] at he
    exact Subtype.ext (Subtype.ext he)
  have hd : finrank F (LinearMap.range g) = 7 := by
    have he := p.finrank_range_add_finrank_ker
    rw [show LinearMap.range p = ⊤ from eval_sur hD i,finrank_top,finrank_self,hD.1] at he
    rw [LinearMap.finrank_range_of_inj hi]
    omega
  have hlo : ∀ z ∈ LinearMap.range g, z ≠ 0 → 12 ≤ hammingNorm z ∧ hammingNorm z % 3 = 0 := by
    rintro _ ⟨x,rfl⟩ hn
    rw [← hw]
    apply hD.2 _ x.val.property
    intro h
    exact hn ((congrArg g (show x = 0 from Subtype.ext (Subtype.ext h))).trans (map_zero _))
  refine ⟨LinearMap.range g,?_,by have := mass23 hd hlo; omega⟩
  rintro y hy _ ⟨x,rfl⟩
  have he := hy x.val.val x.val.property
  rw [form,Fin.sum_univ_succAbove _ i, show x.val.val i = 0 from x.property,
    zero_mul, zero_add] at he
  exact he

theorem dual_four_bound (hD : DivCode D) : dualCount D 4 ≤ 2 := by
  by_cases he : (ds D 4).Nonempty
  · obtain ⟨y,hy⟩ := he
    obtain ⟨hw,ho⟩ := mem_ds.mp hy
    have hv : ∃ i, y i ≠ 0 := by
      by_contra! h
      rw [show y = 0 from funext h, hammingNorm_zero] at hw
      omega
    obtain ⟨i,hi⟩ := hv
    obtain ⟨S,hs,hb⟩ := shortened_mass hD i
    have h3 : punct i y ∈ ds S 3 := by
      rw [mem_ds]
      rw [punct_norm i, nz, if_neg hi] at hw
      exact ⟨by omega, hs _ ho⟩
    have hp := dual_pos (by decide) h3
    have hz : ds S 4 = ∅ := card_eq_zero.mp (show dualCount S 4 = 0 by omega)
    have ha : Set.MapsTo (punct i) (ds D 4) (ds S 3) := by
      intro z h
      obtain ⟨hz4,hzo⟩ := mem_ds.mp h
      rw [punct_norm i,nz] at hz4
      by_cases he : z i = 0
      · rw [if_pos he] at hz4
        have hh : punct i z ∈ ds S 4 := by
          rw [mem_ds]
          exact ⟨by omega,hs _ hzo⟩
        rw [hz] at hh
        exact False.elim (Finset.notMem_empty _ hh)
      · rw [if_neg he] at hz4
        change punct i z ∈ ds S 3
        rw [mem_ds]
        exact ⟨by omega, hs _ hzo⟩
    have hc : (ds D 4).card ≤ (ds S 3).card :=
      Finset.card_le_card_of_injOn (punct i) ha
        (fun _ hx _ hy he => punct_inj hD i (mem_ds.mp hx).2 (mem_ds.mp hy).2 he)
    exact hc.trans (show dualCount S 3 ≤ 2 by omega)
  · change (ds D 4).card ≤ 2
    rw [Finset.not_nonempty_iff_eq_empty.mp he, card_empty]
    decide

end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

abbrev W := Word 24
abbrev I := Fin 24
variable {D : Submodule F W}

theorem noSmall (hD : DivCode D) {j : ℕ} (hj : 0 < j) (hu : j < 4) :
    dualCount D j = 0 := by
  have he : ds D j = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨h1,h2⟩ := mem_ds.mp hx
    have hn : x ≠ 0 := by rintro rfl; rw [hammingNorm_zero] at h1; omega
    have := dual_min4 hD x h2 hn
    omega
  exact Finset.card_eq_zero.mpr he

theorem dual_pair_subset {n : ℕ} {C : Submodule F (Word n)} {j : ℕ}
    {y : Word n} (h : y ∈ ds C j) : ({y,-y} : Finset (Word n)) ⊆ ds C j :=
  Finset.insert_subset_iff.mpr ⟨h,Finset.singleton_subset_iff.mpr (dual_neg h)⟩

theorem shortUnique (hD : DivCode D) {x : W} (hx : x ∈ ds D 4) :
    ds D 4 = {x,-x} := by
  have hn : x ≠ 0 := by
    have h := (mem_ds.mp hx).1
    rintro rfl
    rw [hammingNorm_zero] at h
    omega
  symm
  have hh := @dual_pair_subset 24 D 4 x hx
  apply Finset.eq_of_subset_of_card_le hh
  rw [Finset.card_pair (unequal_neg hn)]
  exact dual_four_bound hD

theorem small_or_unique (hD : DivCode D) : dualCount D 4 = 0 ∨ dualCount D 4 = 2 := by
  by_cases h : (ds D 4).Nonempty
  · obtain ⟨x,hx⟩ := h
    have := dual_pos (by decide) hx
    have := dual_four_bound hD
    omega
  · left
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)

theorem full_at {v : W} (h : hammingNorm v = 24) (i : I) : v i ≠ 0 := by
  have he : univ.filter (fun j => v j ≠ 0) = univ := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_univ,Fintype.card_fin]
    exact h.ge
  exact (mem_filter.mp (he.symm ▸ mem_univ i : i ∈ univ.filter (fun j => v j ≠ 0))).2

def chosen (D : Submodule F W) : Finset W :=
  {x : W | x ∈ D ∧ hammingNorm x = 24 ∧ x 0 = 1}

theorem chosen_mem (x : W) : x ∈ chosen D ↔ x ∈ D ∧ hammingNorm x = 24 ∧ x 0 = 1 := by
  simp [chosen]

theorem chosen_card (hD : DivCode D) :
    2 * (chosen D).card = 16 + dualCount D 4 := by
  let _ := Fintype.ofFinite D
  let s := univ.filter (fun x : D => hammingNorm x.val = 24)
  have hv (x : D) : x ∈ s ↔ hammingNorm x.val = 24 := by simp [s]
  have hs : s.card = 16 + dualCount D 4 := by
    have := (mass24 hD).2
    rw [noSmall hD (j := 1) (by decide) (by decide),
      noSmall hD (j := 2) (by decide) (by decide),
      noSmall hD (j := 3) (by decide) (by decide)] at this
    simpa [s] using this
  let p := fun x : D => x.val 0 = 1
  have hp : (s.filter p).card = (chosen D).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact (chosen_mem _).mpr ⟨x.property, (hv x).mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro x hx
      obtain ⟨hm,hw,h1⟩ := (chosen_mem _).mp hx
      exact ⟨⟨x,hm⟩,mem_filter.mpr ⟨(hv _).mpr hw,h1⟩,rfl⟩
  have hn : (s.filter p).card = (s.filter fun x => ¬p x).card := by
    apply Finset.card_bij (fun x _ => -x)
    · intro x hx
      have h := mem_filter.mp hx
      have e : x.val 0 = 1 := h.2
      refine mem_filter.mpr ⟨(hv _).mpr ((hamming_neg _).trans ((hv _).mp h.1)),?_⟩
      change -x.val 0 ≠ 1
      rw [e]
      decide
    · exact fun _ _ _ _ he => neg_injective he
    · intro x hx
      have h := mem_filter.mp hx
      have hw := (hv _).mp h.1
      have he := (signs _ (full_at hw 0)).resolve_left h.2
      refine ⟨-x,mem_filter.mpr ⟨(hv _).mpr ((hamming_neg _).trans hw),?_⟩,neg_neg _⟩
      change -x.val 0 = 1
      rw [he,neg_neg]
  have := Finset.card_filter_add_card_filter_not (s := s) p
  omega

structure FullRows {ι : Type} (D : Submodule F W) (r : ι → W) : Prop where
  mem : ∀ i, r i ∈ D
  full : ∀ i j, r i j ≠ 0
  ne : ∀ i k, i ≠ k → r i ≠ r k
  opp : ∀ i k, i ≠ k → r i ≠ -r k

theorem take_full {m : ℕ} (hc : (chosen D).card = m) :
    ∃ r : Fin m → W, FullRows D r := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (chosen D) = m by simpa using hc)).symm
  let r := fun i => (e i).val
  have hr (i : Fin m) : r i ∈ D ∧ hammingNorm (r i) = 24 ∧ r i 0 = 1 :=
    (chosen_mem _).mp (e i).property
  refine ⟨r,fun i => (hr i).1,fun i => full_at (hr i).2.1,?_,?_⟩
  · exact fun i k hn h => hn (e.injective (Subtype.ext h))
  · intro i k _ h
    have he := congrFun h 0
    rw [(hr i).2.2,Pi.neg_apply,(hr k).2.2] at he
    exact (by decide : (1 : F) ≠ -1) he

def sg (x : F) : ℤ := if x = 1 then 1 else -1

theorem sg_square : ∀ x : F, sg x * sg x = 1 := by decide

theorem sg_cast : ∀ x : F, x ≠ 0 → (sg x : F) = x := by decide

theorem sg_neg : ∀ x : F, x ≠ 0 → sg (-x) = -sg x := by decide

theorem sg_pair : ∀ x y : F, x ≠ 0 → y ≠ 0 →
    nz (x+y) + nz (x-y) = 1 ∧ sg x * sg y = (nz (x+y) : ℤ) - nz (x-y) := by decide

theorem full_real {ι : Type} {r : ι → W} (hD : DivCode D) (hr : FullRows D r)
    {i k : ι} (hne : i ≠ k) : ∑ j, sg (r i j) * sg (r k j) = 0 := by
  have ha := (hD.2 _ (D.add_mem (hr.mem i) (hr.mem k))
    (fun h => hr.opp i k hne (eq_neg_of_add_eq_zero_left h))).1
  have hb := (hD.2 _ (D.sub_mem (hr.mem i) (hr.mem k)) (sub_ne_zero.mpr (hr.ne i k hne))).1
  have hm (j : I) := sg_pair _ _ (hr.full i j) (hr.full k j)
  have he : hammingNorm (r i + r k) + hammingNorm (r i - r k) = 24 := by
    rw [← wtOn_univ,← wtOn_univ,wtOn,wtOn,← Finset.sum_add_distrib]
    simp [(fun j => (hm j).1)]
  have eq : ∑ j, sg (r i j)*sg (r k j) =
      (hammingNorm (r i+r k) : ℤ) - hammingNorm (r i-r k) := by
    rw [← wtOn_univ,← wtOn_univ,wtOn,wtOn,Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (hm j).2
  omega

end
end Ternary23

namespace Ternary23.Grid
open Finset

/-
Bit sets are natural numbers. A center vector in F₃¹⁰ is indexed by
its little-endian base-three address. The masks select trits, and
rotate implements translation in this indexing.
-/
def low (n : ℕ) := (1 <<< n) - 1
def rep (w n : ℕ) := low (w*n) / low w
def digit (x j : ℕ) := x / 3^j % 3

theorem low_eq (n : ℕ) : low n = 2^n - 1 := by rw [low, Nat.one_shiftLeft]
theorem low_lt (n : ℕ) : low n < 2^n := by
  rw [low_eq]
  have := Nat.two_pow_pos n
  omega

theorem bit_low (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  rw [low_eq,Nat.testBit_two_pow_sub_one]

theorem low_step (w n : ℕ) :
    low (w*(n+1)) = low w + 2^w * low (w*n) := by
  rw [Nat.mul_succ, low_eq, pow_add, low_eq, low_eq, Nat.mul_sub, mul_one,
    mul_comm (2^(w*n)) (2^w)]
  have h1 := Nat.two_pow_pos w
  have h2 : 2^w ≤ 2^w * 2^(w*n) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega

theorem low_pos {w : ℕ} (hw : 0 < w) : 0 < low w := by
  rw [low_eq]
  have h : 2^1 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  omega

theorem low_prod {w : ℕ} (hw : 0 < w) (n : ℕ) :
    low (w*n) = low w * rep w n := by
  induction n with
  | zero => simp [rep,low_eq]
  | succ n ih =>
    have he : low (w*(n+1)) = low w * (2^w * rep w n + 1) := by
      rw [low_step,ih]
      ring
    rw [rep, he, Nat.mul_div_cancel_left _ (low_pos hw)]

theorem rep_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    rep w (n+1) = 2^w * rep w n + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (low_pos hw)
  rw [← low_prod hw,low_step,low_prod hw n]
  ring

theorem rep_bit {w n a k j : ℕ} (ha : a < 2^w) (hk : k < n) (hj : j < w) :
    (a * rep w n).testBit (w*k+j) = a.testBit j := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [rep_succ (by omega), show a * (2^w * rep w n + 1) = 2^w * (a * rep w n) + a by ring,
      Nat.testBit_two_pow_mul_add _ ha]
    cases k with
    | zero => simp [hj]
    | succ k =>
      rw [Nat.mul_succ, if_neg (by omega), show w*k+w+j-w = w*k+j by omega]
      exact ih (by omega)

theorem rep_width {w a n : ℕ} (ha : a < 2^w) (hw : 0 < w) :
    a * rep w n < 2^(w*n) := by
  have he : a ≤ low w := by rw [low_eq]; omega
  apply (Nat.mul_le_mul_right _ he).trans_lt
  rw [← low_prod hw]
  exact low_lt _

theorem rep_one {w n k j : ℕ} (hk : k < n) (hj : j < w) :
    (rep w n).testBit (w*k+j) = decide (j = 0) := by
  have he : 1 < 2^w := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 1 ≤ w by omega)
  have h := rep_bit he hk hj
  rw [one_mul] at h
  apply Bool.eq_iff_iff.mpr
  rw [h,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_iff]

theorem rep_bit_at {w a n i : ℕ} (ha : a < 2^w) (hw : 0 < w) (hi : i < w*n) :
    (a * rep w n).testBit i = a.testBit (i%w) := by
  have hk : i / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
  have h := rep_bit ha hk (Nat.mod_lt i hw)
  rwa [Nat.add_comm, Nat.mod_add_div] at h

def addr {n : ℕ} (v : Word n) : ℕ := ∑ i, 3^i.val * (v i).val

theorem digit_lt (x j : ℕ) : digit x j < 3 := Nat.mod_lt _ (by decide)

theorem val_lt (a : F) : a.val < 3 := ZMod.val_lt a

theorem addr_step {n : ℕ} (v : Word (n+1)) :
    addr v = (v 0).val + 3 * addr (Fin.tail v : Word n) := by
  rw [addr, Fin.sum_univ_succ, addr, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]
  rfl

theorem addr_lt {n : ℕ} (v : Word n) : addr v < 3^n := by
  induction n with
  | zero => simp [addr]
  | succ n ih =>
    rw [addr_step,pow_succ]
    have := ih (Fin.tail v)
    have := val_lt (v 0)
    omega

theorem digit_addr {n : ℕ} (v : Word n) (j : Fin n) :
    digit (addr v) j.val = (v j).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [addr_step]
    cases j using Fin.cases with
    | zero => simp [digit, Nat.mod_eq_of_lt (val_lt (v 0))]
    | succ j =>
      rw [digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (val_lt (v 0)),zero_add]
      exact ih (Fin.tail v) j

def mask (j t : ℕ) :=
  let w := 3^j
  (low w <<< (t*w)) * rep (3*w) (3^(9-j))

theorem mask_bit {j t x : ℕ} (hj : j < 10) (ht : t < 3) (hx : x < 59049) :
    (mask j t).testBit x = decide (digit x j = t) := by
  let w := 3^j
  have hw : 0 < w := by unfold w; positivity
  have hn : 3*w * 3^(9-j) = 59049 := by
    rw [mul_assoc, show w = 3^j from rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
    decide
  have htw : t*w+w ≤ 3*w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ ht
  have ha : (low w <<< (t*w)) < 2^(3*w) := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right (low_lt w) (Nat.two_pow_pos _)).trans_le
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hx' : x < 3*w*3^(9-j) := hn.symm ▸ hx
  change ((low w <<< (t*w)) * rep (3*w) (3^(9-j))).testBit x = _
  rw [rep_bit_at ha (by omega) hx',Nat.testBit_shiftLeft,bit_low]
  have he : digit x j = x % (3*w) / w := by
    rw [digit,Nat.mul_comm 3 w, Nat.mod_mul_right_div_self]
  rw [he]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff,
    Nat.div_eq_iff hw]
  omega

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

def shift (m j t : ℕ) :=
  let w := 3^j
  if t == 0 then m else
  if t == 1 then
    let h := m &&& mask j 2
    ((m ^^^ h) <<< w) ||| (h >>> (2*w))
  else
    let h := m &&& mask j 0
    ((m ^^^ h) >>> w) ||| (h <<< (2*w))

def rotate (m x s : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => shift (rotate m x s i) i (s * digit x i % 3)

theorem addr_split {n : ℕ} (v : Word n) (i : Fin n) :
    addr v = (∑ j ∈ univ.erase i, 3^j.val * (v j).val) + 3^i.val * (v i).val :=
  (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

theorem at_mask {v : Word 10} (i : Fin 10) {t : ℕ} (ht : t < 3) :
    (mask i.val t).testBit (addr v) = decide ((v i).val = t) := by
  rw [mask_bit i.isLt ht (show addr v < 59049 from addr_lt v),digit_addr]

theorem shift_one {m : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (hv : (u i).val = ((v i).val + 1)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val 1).testBit (addr u) := by
  let a := ∑ j ∈ univ.erase i, 3^j.val * (v j).val
  let w := 3^i.val
  have he : addr u = a + w * (u i).val := by
    rw [addr_split u i]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hs j (mem_erase.mp hj).1]
  have ht : addr v = a + w * (v i).val := addr_split v i
  have hl := val_lt (v i)
  change (((m ^^^ (m &&& mask i.val 2)) <<< w) ||| ((m &&& mask i.val 2) >>> (2*w))).testBit
    (addr u) = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hc : (v i).val = 2
  · right
    have hd : 2*w+addr u = addr v := by
      rw [he,ht,hv,hc]
      norm_num
      omega
    rw [Nat.testBit_shiftRight,hd,Nat.testBit_and,h,at_mask i (by decide),hc]
    decide
  · left
    have hd : addr u = addr v + w := by
      rw [he,ht,hv,Nat.mod_eq_of_lt (by omega),Nat.mul_succ,add_assoc]
    rw [Nat.testBit_shiftLeft,hd,Nat.add_sub_cancel,Nat.testBit_xor,Nat.testBit_and,h,
      at_mask i (by decide)]
    simp [hc]

theorem shift_two {m : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (hv : (u i).val = ((v i).val + 2)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val 2).testBit (addr u) := by
  let a := ∑ j ∈ univ.erase i, 3^j.val * (v j).val
  let w := 3^i.val
  have he : addr u = a + w * (u i).val := by
    rw [addr_split u i]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [hs j (mem_erase.mp hj).1]
  have ht : addr v = a + w * (v i).val := addr_split v i
  have hl := val_lt (v i)
  change (((m ^^^ (m &&& mask i.val 0)) >>> w) ||| ((m &&& mask i.val 0) <<< (2*w))).testBit
    (addr u) = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases hc : (v i).val = 0
  · right
    have hd : addr u = addr v + 2*w := by
      rw [he,ht,hv,hc]
      norm_num
      omega
    rw [Nat.testBit_shiftLeft,hd,Nat.add_sub_cancel,Nat.testBit_and,h,at_mask i (by decide),hc]
    simp
  · left
    have hd : w + addr u = addr v := by
      have hz : (v i).val = (u i).val + 1 := by omega
      rw [he,ht,hz,Nat.mul_succ]
      omega
    rw [Nat.testBit_shiftRight,hd,Nat.testBit_xor,Nat.testBit_and,h,at_mask i (by decide)]
    simp [hc]

theorem shift_bit {m t : ℕ} {v u : Word 10} (i : Fin 10) (h : m.testBit (addr v))
    (ht : t < 3) (hv : (u i).val = ((v i).val + t)%3)
    (hs : ∀ j, j ≠ i → u j = v j) : (shift m i.val t).testBit (addr u) := by
  interval_cases t
  · have he : u = v := by
      funext j
      by_cases hj : j = i
      · subst j
        apply ZMod.val_injective
        simpa [Nat.mod_eq_of_lt (val_lt (v i))] using hv
      · exact hs j hj
    rw [he]
    exact h
  · exact shift_one i h hv hs
  · exact shift_two i h hv hs

def upto (x : Word 10) (n : ℕ) : Word 10 := fun i => if i.val < n then x i else 0

theorem rotate_partial (x y : Word 10) (s m : ℕ) (hm : m.testBit (addr y)) {n : ℕ}
    (hn : n ≤ 10) :
    (rotate m (addr x) s n).testBit (addr (y + (s : F) • upto x n)) := by
  induction n with
  | zero =>
    have h0 : upto x 0 = 0 := by funext i; simp [upto]
    simpa only [h0,smul_zero,add_zero,rotate] using hm
  | succ n ih =>
    let i : Fin 10 := ⟨n,hn⟩
    rw [rotate]
    refine shift_bit i (ih (by omega)) (Nat.mod_lt _ (by decide)) ?_ ?_
    · have hi : digit (addr x) n = (x i).val := digit_addr x i
      rw [hi]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, upto,i,lt_add_one,
        ite_true,lt_self_iff_false,ite_false,mul_zero,add_zero,ZMod.val_add,ZMod.val_mul,
        ZMod.val_natCast]
      rw [Nat.mod_mul_mod]
    · intro j hj
      have hji : j.val ≠ n := fun e => hj (Fin.ext e)
      have he : j.val < n+1 ↔ j.val < n := by omega
      simp [upto,he]

theorem rotate_bit (x y : Word 10) (s m : ℕ) (hm : m.testBit (addr y)) :
    (rotate m (addr x) s 10).testBit (addr (y + (s : F) • x)) := by
  have ht : upto x 10 = x := by funext i; simp [upto,i.isLt]
  simpa only [ht] using rotate_partial x y s m hm (Nat.le_refl 10)

end Ternary23.Grid

namespace Ternary23.Grid
open Finset
def majority (u v w : Nat) := (u &&& v) ||| ((u ^^^ v) &&& w)

def pop7 (a b c d e f g : Nat) : Nat × Nat × Nat :=
  let x := a ^^^ b ^^^ c
  let y := d ^^^ e ^^^ f
  let z := majority x y g
  let u := majority a b c
  let v := majority d e f
  (x ^^^ y ^^^ g, u ^^^ v ^^^ z, majority u v z)

def countGE (a b : Nat × Nat × Nat) (k : Nat) :=
  let e := a.1 &&& b.1
  let f := majority a.2.1 b.2.1 e
  let x := a.1 ^^^ b.1
  let y := a.2.1 ^^^ b.2.1 ^^^ e
  let z := a.2.2 ^^^ b.2.2 ^^^ f
  let hi := majority a.2.2 b.2.2 f
  let m := if k % 2 == 1 then x else 0
  let n := if k % 4 == 0 then 0 else if k % 4 ≤ 2 then y ||| m else y &&& m
  let p := if k % 8 == 0 then 0 else if k % 8 ≤ 4 then z ||| n else z &&& n
  if k ≤ 8 then hi ||| p else hi &&& p

def mix (x y : Nat → Nat) (s a : Nat) :=
  (x 0 &&& y a) ||| (x 1 &&& y ((a+3-s)%3)) ||| (x 2 &&& y ((a+s)%3))

def phys (v : Nat → Nat → Nat) (j t : Nat) :=
  if j < 6 then v j t else
    let a := (j-6)/2
    mix (v (10+a)) (v (6+a)) (1+j%2) t

def base (a i : Nat) :=
  if i < 3 then digit a i else (9-digit a 0-digit a 1-digit a 2)%3

def edge (j : Nat) : Nat × Nat :=
  if j < 3 then (0,j+1) else if j < 5 then (1,j-1) else (2,3)

def ev (a j : Nat) :=
  if j < 6 then (base a (edge j).1+3-base a (edge j).2)%3
  else base a ((j-6)/2)

def cost (a : Nat) :=
  let f := fun j => if (base a 0+base a j)%3 == 0 then 0 else 1
  f 1 + f 2 + f 3

def pt (x b j : Nat) :=
  let i := (j-6)/2
  if j < 6 then digit x j else (digit x (i+6) + (1+j%2)*digit b i)%3

def breach (v : Nat → Nat → Nat) (k x b a : Nat) :=
  let f := fun j => v j ((ev a j + 3 - pt x b j)%3)
  countGE (pop7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6))
    (pop7 (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13)) (k+cost a)

def fail (v : Nat → Nat → Nat) (k x b : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => breach v k x b a ||| fail v k x b a


def value (q : ℕ × ℕ × ℕ) (i : ℕ) : ℕ :=
  (q.1.testBit i).toNat + 2*(q.2.1.testBit i).toNat + 4*(q.2.2.testBit i).toNat

def majB (x y z : Bool) := (x && y) || ((x ^^ y) && z)

theorem pop_boolean : ∀ a b c d e f g : Bool,
    let x := a ^^ b ^^ c
    let y := d ^^ e ^^ f
    let z := majB x y g
    let u := majB a b c
    let v := majB d e f
    (x ^^ y ^^ g).toNat + 2*(u ^^ v ^^ z).toNat + 4*(majB u v z).toNat =
      a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat := by
  decide +kernel

theorem pop_value (i a b c d e f g : ℕ) : value (pop7 a b c d e f g) i =
    (a.testBit i).toNat + (b.testBit i).toNat + (c.testBit i).toNat + (d.testBit i).toNat +
      (e.testBit i).toNat + (f.testBit i).toNat + (g.testBit i).toNat := by
  simp only [value,pop7,majority,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or]
  exact pop_boolean _ _ _ _ _ _ _

theorem count_boolean : ∀ a b c d e f : Bool, ∀ j : Fin 5,
    let k := 6+j.val
    let l := a && d
    let t := majB b e l
    let x := a ^^ d
    let y := b ^^ e ^^ l
    let z := c ^^ f ^^ t
    let hi := majB c f t
    let m := if k%2 == 1 then x else false
    let n := if k%4 == 0 then false else if k%4 ≤ 2 then y || m else y && m
    let p := if k%8 == 0 then false else if k%8 ≤ 4 then z || n else z && n
    (if k ≤ 8 then hi || p else hi && p) =
      decide (k ≤ a.toNat + 2*b.toNat + 4*c.toNat + (d.toNat + 2*e.toNat + 4*f.toNat)) := by
  decide +kernel

theorem count_bit (i : ℕ) (a b : ℕ × ℕ × ℕ) {k : ℕ} (hl : 6 ≤ k) (hu : k ≤ 10) :
    (countGE a b k).testBit i = decide (k ≤ value a i + value b i) := by
  let j : Fin 5 := ⟨k-6,by omega⟩
  have h := count_boolean (a.1.testBit i) (a.2.1.testBit i) (a.2.2.testBit i)
    (b.1.testBit i) (b.2.1.testBit i) (b.2.2.testBit i) j
  rw [show 6+j.val = k by unfold j; simp; omega] at h
  simp only [countGE,majority,apply_ite (Nat.testBit · i),Nat.testBit_and,Nat.testBit_xor,
    Nat.testBit_or,Nat.zero_testBit]
  exact h

def Shows (v : ℕ → ℕ) (i : ℕ) (x : F) : Prop :=
  ∀ t : ℕ, t < 3 → (v t).testBit i = decide (x.val = t)

theorem mix_boolean : ∀ x y : F, ∀ r a : Fin 3, 0 < r.val →
    ((decide (x.val = 0) && decide (y.val = a.val)) ||
      (decide (x.val = 1) && decide (y.val = (a.val+3-r.val)%3)) ||
      (decide (x.val = 2) && decide (y.val = (a.val+r.val)%3))) =
      decide ((y + (r.val : F)*x).val = a.val) := by decide +kernel

theorem mix_shows {u v : ℕ → ℕ} {i : ℕ} {x y : F} {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2)
    (hx : Shows u i x) (hy : Shows v i y) : Shows (mix u v s) i (y + (s : F)*x) := by
  intro t ht
  simp only [mix,Nat.testBit_and,Nat.testBit_or]
  rw [hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hy t ht,hy _ (Nat.mod_lt _ (by decide)),
    hy _ (Nat.mod_lt _ (by decide))]
  exact mix_boolean x y ⟨s,by omega⟩ ⟨t,ht⟩ hs.1

/-
The last fourteen physical coordinates consist of six single positions
and four pairs. Each pair is represented by its center and half difference.
For a ternary message a, nMatch counts the cancellations in those fourteen
positions, and cost counts the nonzero leading positions. Thus Fits 6 and
Fits 7 express the distance tests for differences and triple sums.
-/
abbrev V := Word 10 × Word 4

def atN {n : ℕ} (x : Word n) (j : ℕ) : F := if h : j < n then x ⟨j,h⟩ else 0

def lab (x : V) (j : ℕ) : F := if j < 10 then atN x.1 j else atN x.2 (j-10)

def coord (x : V) (j : ℕ) : F :=
  if j < 6 then lab x j else
    let a := (j-6)/2
    lab x (6+a) + ((1+j%2 : ℕ) : F) * lab x (10+a)

theorem coord_add (x y : V) (j : ℕ) : coord (x+y) j = coord x j + coord y j := by
  have he (t : ℕ) : lab (x+y) t = lab x t + lab y t := by
    simp only [lab,atN,Prod.fst_add,Prod.snd_add,Pi.add_apply]
    split_ifs <;> simp
  simp only [coord,he]
  split <;> ring

theorem coord_smul (x : V) (s : F) (j : ℕ) : coord (s • x) j = s * coord x j := by
  have he (t : ℕ) : lab (s • x) t = s * lab x t := by
    simp only [lab,atN,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  simp only [coord,he]
  split <;> ring

theorem coord_zero (j : ℕ) : coord 0 j = 0 := by
  have h := coord_smul 0 0 j
  simpa using h

theorem coord_sub (x y : V) (j : ℕ) : coord (x-y) j = coord x j - coord y j := by
  rw [sub_eq_add_neg,← neg_one_smul F y,coord_add,coord_smul]
  ring

theorem phys_shows {v : ℕ → ℕ → ℕ} {i : ℕ} {x : V}
    (h : ∀ j, j < 14 → Shows (v j) i (lab x j)) :
    ∀ j, j < 14 → Shows (phys v j) i (coord x j) := by
  intro j hj t ht
  by_cases hs : j < 6
  · rw [phys,if_pos hs,coord,if_pos hs]
    exact h j hj t ht
  · rw [phys,if_neg hs,coord,if_neg hs]
    exact mix_shows (s := 1+j%2) (by omega) (h (10+(j-6)/2) (by omega))
      (h (6+(j-6)/2) (by omega)) t ht

theorem pt_at (x : V) {j : ℕ} (hj : j < 14) :
    pt (addr x.1) (addr x.2) j = (coord x j).val := by
  have hc (n : ℕ) (hn : n < 10) : digit (addr x.1) n = (lab x n).val := by
    rw [lab,if_pos hn,atN,dif_pos hn]
    exact digit_addr x.1 ⟨n,hn⟩
  have hd (n : ℕ) (hn : n < 4) : digit (addr x.2) n = (lab x (10+n)).val := by
    rw [lab,if_neg (by omega),Nat.add_sub_cancel_left,atN,dif_pos hn]
    exact digit_addr x.2 ⟨n,hn⟩
  simp only [pt,coord]
  split
  · exact hc _ (by omega)
  · rw [hc _ (by omega),hd _ (by omega),Nat.add_comm ((j-6)/2) 6,
      ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod,Nat.add_mod_mod]

theorem ev_lt (a j : ℕ) : ev a j < 3 := by
  unfold ev base
  split_ifs <;> exact Nat.mod_lt _ (by decide)

theorem cost_le (a : ℕ) : cost a ≤ 3 := by
  simp only [cost]
  split_ifs <;> omega

def hit (x : V) (a j : ℕ) : ℕ := if (coord x j).val = ev a j then 1 else 0

def nMatch (x : V) (a : ℕ) : ℕ :=
  hit x a 0 + hit x a 1 + hit x a 2 + hit x a 3 + hit x a 4 + hit x a 5 + hit x a 6 +
    (hit x a 7 + hit x a 8 + hit x a 9 + hit x a 10 + hit x a 11 + hit x a 12 + hit x a 13)

def Fits (k : ℕ) (x : V) : Prop := ∀ a, a < 27 → nMatch x a < k + cost a

theorem hit_boolean : ∀ u v : F, ∀ t : Fin 3,
    (decide (u.val = (t.val+3-v.val)%3)).toNat =
      if (u+v).val = t.val then 1 else 0 := by decide +kernel

theorem breach_bit {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    (x : V) (a : ℕ) {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) :
    (breach v k (addr x.1) (addr x.2) a).testBit i =
      decide (k + cost a ≤ nMatch (y+x) a) := by
  have hm (j : ℕ) (hj : j < 14) :
      ((v j ((ev a j + 3 - pt (addr x.1) (addr x.2) j)%3)).testBit i).toNat =
        hit (y+x) a j := by
    rw [hv j hj _ (Nat.mod_lt _ (by decide)),pt_at x hj,hit,coord_add]
    exact hit_boolean _ _ ⟨_,ev_lt a j⟩
  have hc := cost_le a
  simp only [breach]
  rw [count_bit i _ _ (by omega) (by omega),pop_value,pop_value]
  simp only [nMatch,hm 0 (by decide),hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide),hm 5 (by decide),hm 6 (by decide),hm 7 (by decide),hm 8 (by decide),hm 9 (by decide),hm 10 (by decide),hm 11 (by decide),hm 12 (by decide),hm 13 (by decide)]
  rfl

theorem fail_bit {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    (x : V) {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) (h : Fits k (y+x)) {n : ℕ} (hn : n ≤ 27) :
    (fail v k (addr x.1) (addr x.2) n).testBit i = false := by
  induction n with
  | zero => simp [fail]
  | succ n ih =>
    rw [fail,Nat.testBit_or, breach_bit hv x n hk, ih (by omega),
      decide_eq_false (Nat.not_le.mpr (h n hn))]
    rfl

end Ternary23.Grid

namespace Ternary23
open Finset Module
variable {n : ℕ}

def annMap (R : Submodule F (Word n)) : Word n →ₗ[F] Dual F R where
  toFun y := (dotL y).comp R.subtype
  map_add' y z := by
    ext x
    change form x.val (y+z) = form x.val y + form x.val z
    simp [form, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    ext x
    change form x.val (a • y) = a * form x.val y
    simp [form, Finset.mul_sum,mul_left_comm a]

theorem avg_ten (R : Submodule F (Word 10)) (hd : finrank F R = 7) :
    ∃ y, orth R y ∧ y ≠ 0 ∧ hammingNorm y ≤ 6 := by
  classical
  let A := LinearMap.ker (annMap R)
  have ha : 3 ≤ finrank F A := by
    have hu := (LinearMap.range (annMap R)).finrank_le
    rw [Subspace.dual_finrank_eq,hd] at hu
    have he := (annMap R).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    unfold A
    omega
  let _ := Fintype.ofFinite A
  have hc : 27 ≤ Fintype.card A := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) ha
  by_contra! hn
  have hlo : ∑ _x : A, 7 ≤ ∑ x : A, (wtOn univ x.val + if x = 0 then 7 else 0) := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx]
    rw [if_neg hx,add_zero,wtOn_univ]
    have ho : orth R x.val := by
      intro z hz
      exact DFunLike.congr_fun (show annMap R x.val = 0 from x.property) (⟨z,hz⟩ : R)
    exact hn x.val ho (fun h => hx (Subtype.ext h))
  simp only [Finset.sum_add_distrib,Finset.sum_const,card_univ,smul_eq_mul,Finset.sum_ite_eq',
    mem_univ,ite_true] at hlo
  have hup := total_bound A univ
  rw [card_univ,Fintype.card_fin] at hup
  omega

theorem ham_sub (x y : Word n) : hammingNorm (x-y) ≤ hammingNorm x + hammingNorm y := by
  simp only [← wtOn_univ,wtOn,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (show ∀ a b : F, nz (a-b) ≤ nz a + nz b by decide) (x i) (y i)

abbrev Err (y : Word 10) := Option ({i : Fin 10 // y i = 0} × {a : F // a ≠ 0})

def err (y : Word 10) : Err y → Word 10
  | none => 0
  | some (i,a) => Pi.single i.val a.val

theorem err_injective (y : Word 10) : Function.Injective (err y) := by
  have ha (i : {i : Fin 10 // y i = 0}) (a : {a : F // a ≠ 0}) :
      err y (some (i,a)) i.val = a.val := by simp [err]
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) he
  · rfl
  · exact False.elim (b.property ((ha j b).symm.trans (congrFun he.symm j.val)))
  · exact False.elim (a.property ((ha i a).symm.trans (congrFun he i.val)))
  have h : i = j := by
    by_contra hn
    have hi : i.val ≠ j.val := fun e => hn (Subtype.ext e)
    have hx := congrFun he i.val
    simp [err,hi,a.property] at hx
  subst j
  have e : a.val = b.val := (ha i a).symm.trans ((congrFun he i.val).trans (ha i b))
  rw [show a = b from Subtype.ext e]

theorem err_low (y : Word 10) (e : Err y) :
    hammingNorm (err y e) ≤ 1 ∧ form (err y e) y = 0 := by
  rcases e with _|⟨i,a⟩
  · simp [err,form]
  · simp [err,form,norm_sum,Pi.single_apply,i.property,a.property]

theorem dual_ten_low (R : Submodule F (Word 10)) (hd : finrank F R = 7)
    (hw : ∀ x ∈ R, x ≠ 0 → 3 ≤ hammingNorm x)
    (y : Word 10) (hy : orth R y) (hn : y ≠ 0) : 6 ≤ hammingNorm y := by
  classical
  let K := LinearMap.ker (dotL y)
  have hs : LinearMap.range (dotL y) = ⊤ := by
    have hv : ∃ i, y i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    obtain ⟨i,hi⟩ := hv
    rw [LinearMap.range_eq_top]
    intro z
    exact ⟨Pi.single i (z*(y i)⁻¹),by simp [dotL, form, Pi.single_apply,hi]⟩
  have hk : finrank F K = 9 := by
    have he := (dotL y).finrank_range_add_finrank_ker
    rw [hs, finrank_top,finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    unfold K
    omega
  let f : R × Err y → K := fun v => ⟨v.1.val + err y v.2, by
    change form (v.1.val + err y v.2) y = 0
    rw [form_add,hy _ v.1.property,(err_low y _).2,add_zero]⟩
  have hi : Function.Injective f := by
    rintro ⟨x,e⟩ ⟨z,g⟩ he
    have he' : x.val + err y e = z.val + err y g := congrArg Subtype.val he
    have ht : x.val - z.val = err y g - err y e := by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (err y g)]
      exact he'
    have hx : x.val = z.val := by
      by_contra hnz
      have h1 := hw _ (R.sub_mem x.property z.property) (sub_ne_zero.mpr hnz)
      rw [ht] at h1
      have h2 := ham_sub (err y g) (err y e)
      have h3 := (err_low y g).1
      have h4 := (err_low y e).1
      omega
    rw [hx] at he'
    exact Prod.ext (Subtype.ext hx) (err_injective y (add_left_cancel he'))
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite K
  have h := Fintype.card_le_of_injective f hi
  have hy0 : Fintype.card {i : Fin 10 // y i = 0} + hammingNorm y = 10 := by
    rw [Fintype.card_subtype,hammingNorm,Finset.card_filter_add_card_filter_not,
      card_univ,Fintype.card_fin]
  have hf : Fintype.card {a : F // a ≠ 0} = 2 := by decide
  rw [Fintype.card_prod,Module.card_eq_pow_finrank (K := F) (V := R),
    Module.card_eq_pow_finrank (K := F) (V := K), ZMod.card,hd,hk, Fintype.card_option,
    Fintype.card_prod,hf] at h
  omega

abbrev Split13 := (Fin 10 ⊕ Fin 13) ≃ Fin 23

def project13 (e : Split13) : Word 23 →ₗ[F] Word 10 where
  toFun x i := x (e (Sum.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_thirteen (c : Word 23) (h : hammingNorm c = 13) :
    ∃ e : Split13, project13 e c = 0 ∧
      ∀ x : Word 23, hammingNorm x + hammingNorm (x+c) + hammingNorm (x-c) =
        26 + 3 * hammingNorm (project13 e x) := by
  let f := fun i => c i = 0
  have hm : Fintype.card {i // ¬f i} = 13 := by rw [Fintype.card_subtype]; exact h
  have hl : Fintype.card {i // f i} = 10 := by
    rw [Fintype.card_subtype_compl,Fintype.card_fin] at hm
    omega
  let a := (Fintype.equivFinOfCardEq hl).symm
  let b := (Fintype.equivFinOfCardEq hm).symm
  let e : Split13 := (Equiv.sumCongr a b).trans (Equiv.sumCompl f)
  refine ⟨e,funext (fun i => (a i).property),fun x => ?_⟩
  have hv : hammingNorm (project13 e x) = wtOn (univ.filter f) x := by
    rw [← wtOn_univ]
    change (∑ i, nz (x (a i).val)) = ∑ i ∈ univ.filter f, nz (x i)
    rw [Equiv.sum_comp a (fun i => nz (x i.val))]
    exact (Finset.sum_subtype (p := f) (univ.filter f) (by simp) (fun i => nz (x i))).symm
  have he := wtOn_three univ x c
  simp only [wtOn_univ,h] at he
  rw [hv]
  exact he

def lift13 (e : Split13) (y : Word 10) : Word 23 :=
  fun i => Sum.elim y 0 (e.symm i)

theorem lift13_form (e : Split13) (y : Word 10) (x : Word 23) :
    form x (lift13 e y) = form (project13 e x) y := by
  rw [form,← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp [lift13,form,project13]

theorem lift13_norm (e : Split13) (y : Word 10) :
    hammingNorm (lift13 e y) = hammingNorm y := by
  rw [norm_sum,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [lift13,norm_sum]

variable {C : Submodule F (Word 23)}
theorem residual_six (hd : finrank F C = 8) (hw : Min11 C)
    (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ u, hammingNorm u = 6 ∧ orth C u ∧ ∀ i, u i ≠ 0 → c i = 0 := by
  have hq : norm3 c = 1 := by rw [norm3_eq,hwc]; decide
  obtain ⟨e,pc,hs⟩ := split_thirteen c hwc
  let p := project13 e
  let g := (dotL c).comp C.subtype
  let K := LinearMap.ker g
  have hg : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨a • (⟨c,hc⟩ : C), by rw [map_smul,show g (⟨c,hc⟩ : C) = 1 from hq,
      smul_eq_mul,mul_one]⟩
  have hk : finrank F K = 7 := by
    have he := g.finrank_range_add_finrank_ker
    rw [hg,finrank_top,finrank_self,hd] at he
    unfold K
    omega
  let f : K →ₗ[F] Word 10 := (p.comp C.subtype).comp K.subtype
  let R := LinearMap.range f
  have hlo (x : K) (hn : x ≠ 0) : 3 ≤ hammingNorm (f x) := by
    have ht := low_three_dot hw hc hq x.val.property
      (fun h => hn (Subtype.ext (Subtype.ext h))) x.property
    have hu := hs x.val.val
    change 3 ≤ hammingNorm (project13 e x.val.val)
    omega
  have hi : Function.Injective f := by
    intro u v h
    by_contra hne
    have ht := hlo (u-v) (sub_ne_zero.mpr hne)
    rw [show f (u-v) = f u - f v from rfl,h,sub_self,hammingNorm_zero] at ht
    omega
  have hr : finrank F R = 7 := (LinearMap.finrank_range_of_inj hi).trans hk
  have hm : ∀ x ∈ R, x ≠ 0 → 3 ≤ hammingNorm x := by
    rintro _ ⟨x,rfl⟩ hn
    exact hlo _ (fun h => hn ((congrArg f h).trans f.map_zero))
  obtain ⟨y,hy,hy0,hy6⟩ := avg_ten R hr
  have hw6 := dual_ten_low R hr hm y hy hy0
  refine ⟨lift13 e y, (lift13_norm _ _).trans (hy6.antisymm hw6),?_,?_⟩
  · intro x hx
    rw [lift13_form]
    apply hy
    let z : C := ⟨x,hx⟩
    let v : C := ⟨c,hc⟩
    have h0 : z - g z • v ∈ K := by
      rw [show K = LinearMap.ker g from rfl,LinearMap.mem_ker,map_sub,map_smul,
        show g v = 1 from hq,smul_eq_mul,mul_one,sub_self]
    refine ⟨⟨_,h0⟩,?_⟩
    change project13 e (x - g z • c) = _
    rw [map_sub,map_smul,pc,smul_zero,sub_zero]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => exact fun _ => congrFun pc j
    | inr j => simp [lift13]

end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W}

def spike (w : W) (i : I) : W := Pi.single i (w i)

def pairWord (w : W) (p : I × I) : W := spike w p.1 - spike w p.2

def dir (D : Submodule F W) (w : W) (p : I × I) : Dual F D :=
  annMap D (pairWord w p)

theorem dir_value (w : W) (p : I × I) (x : D) :
    dir D w p x = x.val p.1 * w p.1 - x.val p.2 * w p.2 := by
  change form x.val (pairWord w p) = _
  simp [form,pairWord,spike,Pi.single_apply,mul_sub,Finset.sum_sub_distrib]

theorem pairWeight (w : W) (p : I × I) : hammingNorm (pairWord w p) ≤ 2 := by
  have hs (j : I) : hammingNorm (spike w j) ≤ 1 := by
    by_cases he : w j = 0 <;> simp [norm_sum,spike,Pi.single_apply,he]
  exact (ham_sub _ _).trans (Nat.add_le_add (hs _) (hs _))

theorem pair_first {w : W} {p : I × I} (hp : p.1 ≠ p.2) :
    pairWord w p p.1 = w p.1 := by
  simp [pairWord,spike,hp]

theorem pair_second {w : W} {p : I × I} (hp : p.1 ≠ p.2) :
    pairWord w p p.2 = -w p.2 := by
  simp [pairWord,spike,Ne.symm hp]

theorem pair_ne_zero (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0)
    {p : I × I} (hp : p.1 ≠ p.2) : dir D w p ≠ 0 := by
  intro h
  have ho : orth D (pairWord w p) := fun x hx =>
    DFunLike.congr_fun h (⟨x,hx⟩ : D)
  have hn : pairWord w p ≠ 0 := fun he =>
    hw _ ((pair_first hp).symm.trans (congrFun he p.1))
  have := dual_min4 hD _ ho hn
  have := pairWeight w p
  omega

theorem pair_injective {w : W} (hw : ∀ i, w i ≠ 0) {p q : I × I}
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (h : pairWord w p = pairWord w q) :
    p = q := by
  have h1 : p.1 = q.1 := by
    have he : w p.1 = pairWord w q p.1 := (pair_first hp).symm.trans (congrFun h _)
    by_contra hn
    by_cases h2 : p.1 = q.2
    · rw [h2,pair_second hq] at he
      exact hw _ ((show ∀ x : F, x = -x → x = 0 by decide) _ he)
    · simp [pairWord,spike,hn,h2,hw] at he
  have h2 : p.2 = q.2 := by
    have he : -w p.2 = pairWord w q p.2 := (pair_second hp).symm.trans (congrFun h _)
    by_contra hn
    have h3 : p.2 ≠ q.1 := by rw [← h1]; exact Ne.symm hp
    simp [pairWord,spike,hn,h3,hw] at he
  exact Prod.ext h1 h2

theorem dual_collision (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0)
    {p q : I × I} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hn : p ≠ q)
    (he : dir D w p = dir D w q) :
    pairWord w p - pairWord w q ∈ ds D 4 := by
  let v := pairWord w p - pairWord w q
  have hm : annMap D v = 0 := by
    unfold v
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have ho : orth D v := fun x hx => DFunLike.congr_fun hm (⟨x,hx⟩ : D)
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hn (pair_injective hw hp hq h)
  have lo := dual_min4 hD v ho hv
  have hi : hammingNorm v ≤ 2+2 :=
    (ham_sub _ _).trans (Nat.add_le_add (pairWeight _ _) (pairWeight _ _))
  rw [mem_ds]
  exact ⟨Nat.le_antisymm hi lo,ho⟩

theorem four_distinct (w : W) (p q : I × I)
    (h : hammingNorm (pairWord w p - pairWord w q) = 4) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  let s := ({p.1,p.2,q.1,q.2} : Finset I)
  have hs : 4 ≤ s.card := by
    rw [← h, hammingNorm]
    apply card_le_card
    intro t ht
    by_contra hn
    simp only [s,mem_insert,mem_singleton,not_or] at hn
    have h1 := hn.1
    have h2 := hn.2.1
    have h3 := hn.2.2.1
    have h4 := hn.2.2.2
    exact (mem_filter.mp ht).2 (by simp [pairWord,spike,h1,h2,h3,h4])
  have hu : ({q.1,q.2} : Finset I).card ≤ 2 := by
    simpa using (card_insert_le q.1 ({q.2} : Finset I))
  have hu' := card_insert_le p.2 ({q.1,q.2} : Finset I)
  have hs' := card_insert_le p.1 ({p.2,q.1,q.2} : Finset I)
  unfold s at hs
  have h1 : p.1 ∉ ({p.2,q.1,q.2} : Finset I) := by
    intro h0
    rw [insert_eq_of_mem h0] at hs
    omega
  have h2 : p.2 ∉ ({q.1,q.2} : Finset I) := by
    intro h0
    rw [insert_eq_of_mem h0] at hs hs'
    omega
  simp only [mem_insert,mem_singleton,not_or] at h1 h2
  exact ⟨h1.2.1,h1.2.2,h2⟩

def blocked (w t : W) : Finset (I × I) :=
  (univ.filter (fun j => w j * t j = 1)) ×ˢ (univ.filter fun j => w j * t j = -1)

theorem blocked_bound {w t : W} (ht : hammingNorm t = 4) :
    (blocked w t).card ≤ 4 := by
  let A := univ.filter fun j => w j * t j = 1
  let B := univ.filter fun j => w j * t j = -1
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb
    exact (by decide : (1 : F) ≠ -1) ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have hs : A.card + B.card ≤ 4 := by
    rw [← card_union_of_disjoint hd, ← ht]
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ i,fun he => ?_⟩
    rcases mem_union.mp hi with ha|hb
    · have h1 := (mem_filter.mp ha).2
      rw [he,mul_zero] at h1
      exact zero_ne_one h1
    · have h1 := (mem_filter.mp hb).2
      rw [he,mul_zero] at h1
      exact neg_ne_zero.mpr one_ne_zero h1.symm
  rw [blocked,card_product]
  change A.card * B.card ≤ 4
  have : A.card ≤ 4 := by omega
  interval_cases A.card <;> omega

theorem blocked_pair {w : W} (hw : ∀ i, w i ≠ 0) {p q : I × I}
    (hp : p.1 ≠ p.2) (ht : hammingNorm (pairWord w p - pairWord w q) = 4) :
    p ∈ blocked w (pairWord w p - pairWord w q) := by
  have ⟨e1,e2,e3,e4⟩ := four_distinct w p q ht
  have h0 (x : F) (hn : x ≠ 0) : x*x = 1 :=
    (show ∀ a : F, a ≠ 0 → a*a = 1 by decide) _ hn
  simp only [blocked,mem_product,mem_filter,mem_univ,true_and,Pi.sub_apply,
    pair_first hp,pair_second hp]
  simp [pairWord,spike,e1,e2,e3,e4,h0 _ (hw _)]

theorem remove_bad (hD : DivCode D) {w : W} (hw : ∀ i, w i ≠ 0) :
    ∃ B : Finset (I × I), B.card ≤ 4 ∧ (dualCount D 4 = 0 → B = ∅) ∧
      ∀ p q : I × I, p.1 ≠ p.2 → q.1 ≠ q.2 → p ∉ B → q ∉ B →
      dir D w p = dir D w q → p = q := by
  by_cases hd : dualCount D 4 = 0
  · refine ⟨∅,by simp,fun _ => rfl,?_⟩
    intro p q hp hq _ _ he
    by_contra hn
    have h := dual_collision hD hw hp hq hn he
    rw [show ds D 4 = ∅ from Finset.card_eq_zero.mp hd] at h
    exact Finset.notMem_empty _ h
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show (ds D 4).card > 0 from Nat.pos_of_ne_zero hd)
  refine ⟨blocked w t, blocked_bound (mem_ds.mp ht).1,fun h => (hd h).elim,?_⟩
  intro p q hp hq h1 h2 he
  by_contra hn
  have h := dual_collision hD hw hp hq hn he
  have hi := dual_collision hD hw hq hp (Ne.symm hn) he.symm
  have hz := (mem_ds.mp h).1
  rw [shortUnique hD ht,mem_insert,mem_singleton] at h
  rcases h with h|h
  · exact h1 (h ▸ blocked_pair hw hp hz)
  · have hv : pairWord w q - pairWord w p = t := by rw [← neg_sub,h,neg_neg]
    exact h2 (hv ▸ blocked_pair hw hq (mem_ds.mp hi).1)

end
end Ternary23

namespace Ternary23.Grid

/-
The lookup for the three possible values of each trit is checked directly.
The other lookups suggest a bit to process. Toggling it preserves every
other set bit. A nonempty remainder when fuel runs out causes failure.
-/
def clear (z : Nat) := z &&& (z-1)

def width := 1536

def spread (v : Nat) := ((v &&& low 42) * rep (width-1) 42) &&& rep width 42

def look : Nat := 0x1249249149219229244a488c90c9215242645248a29143225244948919119222a444c86490c5218642a485290a3213242548498a49148a290c5148a251446286450a8a13129225144a18929124a248c48c89151226232446288c3115222944518899112a224c32486450c8618a431286230c32185430985490a8a150c29485250a46146428a85130992131426184a9094a128c24c8495092549229225242a45148929115218a429484a8a45144a28544a28925122a231445288950c8a189430a85450a4a145426284a5092949129125214a289449288a50c4a14942525224a249429251249249149189229244a46448c4918522a245248a29131225244946488c89190a31446248c45186230a46128a9115122a145288a49148a28c45148a25132226244c28951129225144988929124992432446484c8a191232226430c85190931486288c50989431246244c46188a31126190c31186130a86148c28984c30946124a9215222a425450a8915112a185428a8494a429445284a4a149229225230a45148928c85188a30945428a45144a26144a28924c90991132126284c48988930c26144c2495212a225424a50949129125184a28944926424c4498492a125224a249309251249
def cod (v : Nat) := (look >>> (15*v)) &&& low 15

def bits15 (x d : Nat) := (cod (x%243) ||| (cod (x/243) <<< 15) ||| (cod d <<< 30))

def put (x d : Nat) := spread (bits15 x d)


def lg347 : Nat := 0x2b55d45579a28c745820cd263a3904eb0058829093e35430c908a408c851b3b04e02e3593ec162f42d327ed935a3a1a95328fa1210a48ec48a22189e381e3b9f0293581295c84a59d59f8df0611860f5433269abba00a9b434361651e518747d2cab332047e088508422f9a52307839129e947542231c50578e9fc3e8a3c314fac30a85e6d2b818654d2672ce096cd5a4b6ae717ec15c0d60686c8ef218aa1ed5143ca194d3a739d78eaa0ce8569e6d9346abf36b3cb45e482d8a4ed87cbe41144bd655944339cd0462203fc133d85c1c451a09389f42ea5b611a941e83c74a113074f73452126aade22bd190ba148ccb0508f2a90007103e116383cd4d8c563f22588c20b4a831259bb3258708235434f153d424ed2733a6729d262f99c5d5abb25d13ac50ce4617f4f20d19708b5ae9307280393324375e6b91913d52067b8dea455443065324659bda8f0a7b45d09c5e971d712a11827718162493f326e2e09c051b1518123373bda09b2dc44bf1748cc56e0429c89dc9a8845a600390a662a024c0040000
def lg349 : Nat := 0xae57b21608c64bc562e246b0d9461792996454718391d0b62029966a313f1e74053d2966dd2ab3dc92c079ed1e5a864dd8ac005be59934359b8c6817ea85e828a09c55039a5c95683f6f198ac24683adcad496a1021063e0b521162dc021a329c5698cef60a9018087d5219a799abdcd89f37c8cc8e9410adfd5851519eb2114d1284953925d52d81d1d29848932656b51202adbe5133b68af31128f1a313761d9cd1e6ad3a5d1b42928228883ca0fa201726d224d8badcb8bb80d4e1c141990a7219adab58e8b7838584605294c1b0a049a5f73fa4b719d2b3d1666cbf7c4ccda805009ce038920f8ca237534d070516455fe31acbb94607a39e1ec9e913a05557a2c8286944b35ce6474c54154506ccc077123ac769b1a24a1e4e1f4d1316cbaa904c821856229c05f29424d13e6dca8b0be991fc4c371e889a5048a0c1da063ba75cf568fa4dac46a793e5f118e4650c1e25ae424174497a113d94af4fc3610c0c5e054e555244527442301d5c058bb3c5e0d60404aa1121e1c0acec68032186e74020d0040000

def getI (v : Nat) :=
  let z := v ^^^ clear v
  let a := (lg347 >>> (9*(z%347))) &&& 511
  let b := (lg349 >>> (9*(z%349))) &&& 511
  a + 173 * ((a+348-b)%348)

theorem cod_lut : ∀ v : Fin 243, ∀ j : Fin 5, ∀ t : Fin 3,
    (cod v.val).testBit (3*j.val+t.val) = decide (digit v.val j.val = t.val) := by
  decide +kernel

theorem cod_bit {v j t : ℕ} (hv : v < 243) (hj : j < 5) (ht : t < 3) :
    (cod v).testBit (3*j+t) = decide (digit v j = t) :=
  cod_lut ⟨v,hv⟩ ⟨j,hj⟩ ⟨t,ht⟩

theorem cod_out (v : ℕ) {i : ℕ} (hi : 15 ≤ i) : (cod v).testBit i = false := by
  rw [cod,Nat.testBit_and,bit_low,decide_eq_false (Nat.not_lt.mpr hi),Bool.and_false]

theorem digit_mod {j : ℕ} (x : ℕ) (hj : j < 5) : digit (x%243) j = digit x j := by
  have he : 3^j*3 ∣ 243 := by
    rw [← pow_succ]
    exact pow_dvd_pow 3 (show j+1 ≤ 5 from hj)
  rw [digit,digit,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ he]

theorem digit_div {j : ℕ} (x : ℕ) (hj : 5 ≤ j) : digit (x/243) (j-5) = digit x j := by
  rw [digit,digit,Nat.div_div_eq_div_mul,show 243 = 3^5 by decide,← pow_add,Nat.add_sub_of_le hj]

theorem bits15_bit (y : V) {j t : ℕ} (hj : j < 14) (ht : t < 3) :
    (bits15 (addr y.1) (addr y.2)).testBit (3*j+t) = decide ((lab y j).val = t) := by
  have hx : addr y.1 < 59049 := addr_lt y.1
  have hd : addr y.2 < 81 := addr_lt y.2
  rw [bits15,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h1 : j < 5
  · have hj' : j < 10 := by omega
    have hv : digit (addr y.1) j = (lab y j).val := by
      rw [lab,if_pos hj',atN,dif_pos hj']
      exact digit_addr _ ⟨j,hj'⟩
    rw [cod_bit (Nat.mod_lt _ (by decide)) h1 ht,digit_mod _ h1,hv,
      decide_eq_false (show ¬15 ≤ 3*j+t by omega),decide_eq_false (show ¬30 ≤ 3*j+t by omega)]
    simp
  rw [cod_out _ (by omega),decide_eq_true (show 15 ≤ 3*j+t by omega),Bool.true_and,Bool.false_or]
  by_cases h2 : j < 10
  · have hv : digit (addr y.1) j = (lab y j).val := by
      rw [lab,if_pos h2,atN,dif_pos h2]
      exact digit_addr _ ⟨j,h2⟩
    rw [show 3*j+t-15 = 3*(j-5)+t by omega,cod_bit (by omega) (by omega) ht,
      digit_div _ (by omega),hv,decide_eq_false (show ¬30 ≤ 3*j+t by omega)]
    simp
  · have hv : digit (addr y.2) (j-10) = (lab y j).val := by
      rw [lab,if_neg h2,atN,dif_pos (show j-10 < 4 by omega)]
      exact digit_addr _ ⟨j-10,by omega⟩
    rw [cod_out _ (by omega),decide_eq_true (show 30 ≤ 3*j+t by omega),
      show 3*j+t-30 = 3*(j-10)+t by omega,cod_bit (by omega) (by omega) ht,hv]
    simp

theorem spread_bit (v : ℕ) {j : ℕ} (hj : j < 42) :
    (spread v).testBit (width*j) = v.testBit j := by
  have hv : v &&& low 42 < 2^(width-1) :=
    Nat.and_le_right.trans_lt ((low_lt 42).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide)))
  have h := rep_bit hv hj (show j < width-1 by unfold width; omega)
  rw [show (width-1)*j+j = width*j by unfold width; omega] at h
  have hm := rep_one hj (show 0 < width by decide)
  rw [add_zero] at hm
  rw [spread,Nat.testBit_and,h,hm,Nat.testBit_and,bit_low,decide_eq_true hj]
  simp

def raw (p : ℕ × ℕ) (j t : ℕ) := (p.2 >>> (width*(3*j+t))) &&& low p.1

theorem raw_bit (p : ℕ × ℕ) (j t : ℕ) {i : ℕ} (hi : i < p.1) :
    (raw p j t).testBit i = p.2.testBit (width*(3*j+t)+i) := by
  rw [raw,Nat.testBit_and,bit_low,decide_eq_true hi,Bool.and_true,Nat.testBit_shiftRight]

def toggle (v i : ℕ) := v ^^^ (1 <<< i)

theorem toggle_keep {i j v : ℕ} (h : v.testBit i) (hn : i ≠ j) : (toggle v j).testBit i := by
  have he : (1 <<< j : ℕ).testBit i = false := by
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow]
    simp [Ne.symm hn]
  rw [toggle,Nat.testBit_xor,h,he]
  rfl

theorem phys_width (p : ℕ × ℕ) (j t : ℕ) :
    phys (raw p) j t < 2^p.1 := by
  have h (j t : ℕ) : raw p j t < 2^p.1 := Nat.and_lt_two_pow _ (low_lt _)
  unfold phys
  split
  · exact h _ _
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (h _ _))
      (Nat.and_lt_two_pow _ (h _ _))) (Nat.and_lt_two_pow _ (h _ _))

def Represents (p : ℕ × ℕ) (i : ℕ) (x : V) : Prop :=
  i < p.1 ∧ ∀ j, j < 14 → Shows (raw p j) i (lab x j)

theorem fail_bit_zero {v : ℕ → ℕ → ℕ} {i : ℕ} {y : V}
    (hv : ∀ j, j < 14 → Shows (v j) i (coord y j))
    {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7) (h : Fits k y) :
    (fail v k 0 0 27).testBit i = false := by
  have hh : Fits k (y+0) := by simpa using h
  have ht := fail_bit hv 0 hk hh (Nat.le_refl 27)
  have h0 : addr (0 : Word 10) = 0 ∧ addr (0 : Word 4) = 0 := by simp [addr]
  change (fail _ k (addr (0 : Word 10)) (addr (0 : Word 4)) 27).testBit _ = false at ht
  rwa [h0.1,h0.2] at ht

def Link (x y z : V) := Fits 6 (y-z) ∧ Fits 7 (y+z) ∧ Fits 7 (y+z+x)

def bidx (x y s : Nat) :=
  let v := fun i => if (digit x i + s * digit y i) % 3 == 0 then 0 else 1
  v 0 + 2*v 1 + 4*v 2 + 8*v 3

def pop4 (v : Nat) := v%2 + v/2%2 + v/4%2 + v/8%2


def bits4 (d : Word 4) := nz (d 0) + 2*nz (d 1) + 4*nz (d 2) + 8*nz (d 3)

def pin (d : Word 4) : Word 4 := fun i => (nz (d i) : F)

theorem bits4_lt (d : Word 4) : bits4 d < 16 := by
  simp only [bits4,nz]
  split_ifs <;> omega

theorem pop_bits4 (d : Word 4) : pop4 (bits4 d) = hammingNorm d := by
  rw [norm_sum,Fin.sum_univ_four]
  simp only [pop4,bits4,nz]
  split_ifs <;> decide

theorem bits4_at (d : Word 4) (j : Fin 4) :
    bits4 d / 2^j.val % 2 = (pin d j).val := by
  have he : ∀ a : F, ((nz a : ℕ) : F).val = nz a := by decide
  rw [pin,he]
  fin_cases j
  · change _ / 2^0 % 2 = nz (d 0)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^1 % 2 = nz (d 1)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^2 % 2 = nz (d 2)
    simp only [bits4,nz]
    split_ifs <;> decide
  · change _ / 2^3 % 2 = nz (d 3)
    simp only [bits4,nz]
    split_ifs <;> decide

theorem bidx_add (d e : Word 4) (s : ℕ) :
    bidx (addr d) (addr e) s = bits4 (d + (s : F) • e) := by
  have he (i : Fin 4) : (if (digit (addr d) i.val + s * digit (addr e) i.val) % 3 == 0
      then 0 else 1) = nz ((d + (s : F) • e) i) := by
    rw [digit_addr,digit_addr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hv : (d i+(s : F)*e i).val = ((d i).val + s*(e i).val)%3 := by
      rw [ZMod.val_add,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod,Nat.add_mod_mod]
    rw [← hv]
    exact (show ∀ a : F, (if a.val == 0 then 0 else 1) = nz a by decide) _
  unfold bidx bits4
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (he 0) (congrArg (2*·) (he 1)))
    (congrArg (4*·) (he 2))) (congrArg (8*·) (he 3))

theorem bidx_zero (d : Word 4) : bidx (addr d) 0 0 = bits4 d := by
  have he := bidx_add d 0 0
  simpa [show addr (0 : Word 4) = 0 by simp [addr]] using he

theorem pair_hits : ∀ c d e z : F, (d = 0 ↔ e = 0) →
    (if c+d = z then 1 else 0 : ℕ) + (if c-d = z then 1 else 0) =
      (if c+e = z then 1 else 0) + (if c-e = z then 1 else 0) := by decide +kernel

theorem pair_hit_at (u : Word 10) (d e : Word 4) (a : ℕ) (i : Fin 4)
    (h : d i = 0 ↔ e i = 0) :
    hit (u,d) a (6+2*i.val) + hit (u,d) a (7+2*i.val) =
      hit (u,e) a (6+2*i.val) + hit (u,e) a (7+2*i.val) := by
  have hp (w : Word 4) :
      hit (u,w) a (6+2*i.val) + hit (u,w) a (7+2*i.val) =
        (if atN u (6+i.val) + w i = (base a i.val : F) then 1 else 0) +
        (if atN u (6+i.val) - w i = (base a i.val : F) then 1 else 0) := by
    have hb : base a i.val < 3 := by unfold base; split <;> first | exact digit_lt _ _ | exact Nat.mod_lt _ (by decide)
    have he (x : F) : x.val = base a i.val ↔ x = (base a i.val : F) := by
      rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt hb]
    have hf : lab (u,w) (6+i.val) = atN u (6+i.val) := by rw [lab,if_pos (by omega)]
    have hg : lab (u,w) (10+i.val) = w i := by
      rw [lab,if_neg (by omega),Nat.add_sub_cancel_left,atN,dif_pos i.isLt]
    have hm : (2 : F) = -1 := by decide
    simp only [hit,coord,ev,if_neg (show ¬6+2*i.val < 6 by omega),
      if_neg (show ¬7+2*i.val < 6 by omega),show (6+2*i.val-6)/2 = i.val by omega,
      show (7+2*i.val-6)/2 = i.val by omega,show (6+2*i.val)%2 = 0 by omega,
      show (7+2*i.val)%2 = 1 by omega,hf,hg,he,add_zero,Nat.cast_one,one_mul,
      show ((1+1 : ℕ) : F) = -1 by decide,neg_mul,← sub_eq_add_neg]
  rw [hp,hp]
  exact pair_hits _ _ _ _ h

theorem nMatch_diffs (u : Word 10) (d e : Word 4) (h : ∀ i, d i = 0 ↔ e i = 0) (a : ℕ) :
    nMatch (u,d) a = nMatch (u,e) a := by
  have p0 : hit (u,d) a 6 + hit (u,d) a 7 = hit (u,e) a 6 + hit (u,e) a 7 := pair_hit_at u d e a 0 (h _)
  have p1 : hit (u,d) a 8 + hit (u,d) a 9 = hit (u,e) a 8 + hit (u,e) a 9 := pair_hit_at u d e a 1 (h _)
  have p2 : hit (u,d) a 10 + hit (u,d) a 11 = hit (u,e) a 10 + hit (u,e) a 11 := pair_hit_at u d e a 2 (h _)
  have p3 : hit (u,d) a 12 + hit (u,d) a 13 = hit (u,e) a 12 + hit (u,e) a 13 := pair_hit_at u d e a 3 (h _)
  unfold nMatch
  rw [show hit (u,d) a 0 = hit (u,e) a 0 from rfl]
  rw [show hit (u,d) a 1 = hit (u,e) a 1 from rfl]
  rw [show hit (u,d) a 2 = hit (u,e) a 2 from rfl]
  rw [show hit (u,d) a 3 = hit (u,e) a 3 from rfl]
  rw [show hit (u,d) a 4 = hit (u,e) a 4 from rfl]
  rw [show hit (u,d) a 5 = hit (u,e) a 5 from rfl]
  omega

theorem fits_diffs {u : Word 10} {d e : Word 4} (h : ∀ i, d i = 0 ↔ e i = 0)
    {k : ℕ} (hg : Fits k (u,d)) : Fits k (u,e) := by
  intro a ha
  rw [← nMatch_diffs u d e h a]
  exact hg a ha

def qinput (m j t : ℕ) := if j < 10 then mask j t else
  if m / 2^(j-10) % 2 == t then low 59049 else 0

theorem qinput_ok (u : Word 10) (d : Word 4) (j : ℕ) (hj : j < 14) :
    Shows (qinput (bits4 d) j) (addr u) (lab (u,pin d) j) := by
  intro t ht
  have hx : addr u < 59049 := addr_lt u
  by_cases h : j < 10
  · rw [qinput, if_pos h,lab,if_pos h,atN,dif_pos h]
    exact at_mask ⟨j,h⟩ ht
  · rw [qinput,if_neg h,lab,if_neg h,atN,dif_pos (show j-10 < 4 by omega)]
    have he : bits4 d / 2^(j-10) % 2 = (pin d ⟨j-10,by omega⟩).val := bits4_at d ⟨j-10,by omega⟩
    rw [he]
    simp [apply_ite (Nat.testBit · (addr u)),bit_low,hx]

/-
For each support of the four half differences we can use values zero
and one, since swapping either pair preserves its number of matches.
We give one reference mask per support size and permute its bit positions.
The kernel checks all 32 resulting masks against the defining computation.
-/
def makeQ (k m : ℕ) := low 59049 ^^^ fail (phys (qinput m)) k 0 0 27

theorem makeQ_bit {u : Word 10} {d : Word 4} {k : ℕ} (hk : 6 ≤ k ∧ k ≤ 7)
    (h : Fits k (u,d)) : (makeQ k (bits4 d)).testBit (addr u) := by
  have hp := fits_diffs (e := pin d) (fun i =>
    (show ∀ z : F, z = 0 ↔ (nz z : F) = 0 by decide) (d i)) h
  have hv := phys_shows (x := (u,pin d)) (qinput_ok u d)
  have ht := fail_bit hv 0 hk (by simpa using hp) (Nat.le_refl 27)
  have hx : addr u < 59049 := addr_lt u
  have h0 : addr (0 : Word 10) = 0 ∧ addr (0 : Word 4) = 0 := by simp [addr]
  change (fail _ k (addr (0 : Word 10)) (addr (0 : Word 4)) 27).testBit _ = false at ht
  rw [h0.1,h0.2] at ht
  rw [makeQ,Nat.testBit_xor,bit_low,ht,decide_eq_true hx]
  rfl


def flipT (v i : ℕ) :=
  let d := 3^i
  let w := ((v >>> d) ^^^ v) &&& mask i 1
  v ^^^ w ^^^ (w <<< d)

def swapT (v i j : ℕ) :=
  let d := 3^j - 3^i
  let u := ((v >>> d) ^^^ v) &&& ((mask i 1 &&& mask j 0) ||| (mask i 2 &&& mask j 1))
  let w := ((v >>> (2*d)) ^^^ v) &&& mask i 2 &&& mask j 0
  v ^^^ u ^^^ (u <<< d) ^^^ w ^^^ (w <<< (2*d))

def q9m0 : ℕ := 0x0

def q9m1 : ℕ := (0x0 ||| ((0x0 ||| ((0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000012000000c00000000000000000000000000000000000000000000000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x0 ||| ((0x300000000000000000000000000000000000000000000001200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000001000000000000000003000000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x400000000000000000000000000000000000000000000000000000000000010080000100000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x100000000000000000000402000000000000000000000000000000000000000000000000000020000002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080002000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x4000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x0 ||| ((0x0 ||| ((0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000003000000000000000000010080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004020000000000000000000000000000000000000000000000000000000000000000 ||| ((0x0 ||| ((0x12000000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000002400000000000000000000040000000000000000000000000000000000000402000000000000000000000000000000000000000000000000000000000 ||| (0x10000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q9m3 : ℕ := (0x0 ||| ((0x112000000000000c00000000000000000000000000000a00000000000000000202000000000a04000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000040c0100000000000000000100800000000000000000000000000000000000000000000000000000000000000000000000000001000000000002000000000010600000000000000008000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000020c00004000000000000000000000000000000000000000000000000000000000000000000000000000000080c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000080000000804000000181000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x80000000000000000000000010000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000008000000000000000000000000000000000000000000000000000000000580000100000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100200080600000000000600000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000a000000000000000000000228000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300402000000000000000400000000000000000002000080000000000000000000b0000000000000000020000010000000000100000030000000406000205000804000002000003000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000004000000000000000000000000000000000000000004000000000000000 ||| ((0x800000e200000240000000000000000000000000000000000000000000000000400100006080000000000000000000000000800000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004080a00000000000a0000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000600000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000002000003000300800003010001 ||| ((0x80000001400000000000000000000000000000000800000000000000000008000300000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000004800000000000000000000000000010000038000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000c00000000000000000000000000000000000000000000000001004020000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000001400000500000000000000000000000000000000001600000040000000000000000000000000000000000000000000000000 ||| ((0x30040000000000000000000000000000000000000003000000000000000188000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c00000400000000001a00000600000000004800000c00000000000000000000002000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x80a00040200100000080002000206000604020000010000000000120000020000003900095000010400000080000000009000001c00000000000000000000000000000000000000000000000000000000000000000000028000000000000000000000004000000000000000000000000000000000000005000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000040005000000000000000000000180000008a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000800000000000000000000000000000000000000000000c000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x201000100 ||| ((0x40000140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020080800000000000000180000000000000000000000000000000000000000189000008000001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080c00000800100000000000000400000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0xd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800005000000000015000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000006400000000000000001000001a000000000018000009000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000080000000000000000000000000000000000000000000300000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040600000000000000000400000000000000000001000000000000000000000000000000000002100000300000000001300000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x0 ||| ((0x0 ||| ((0x800000c0000000000000000000000000000000000000000400000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120000123000000800080000090000015400000000188000009000000000020100010000030040020100610080000040200000004080a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000058000000000000000000000000000000030000000000000000000000000000000000000000203000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000181000000a00000000000000000000000000000000000000000000000000c0000800000000000000000014000000000000000000000000000000000000000000000000000000000000 ||| (0x6000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000040000000000000000000000000000000000000000280000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q9m7 : ℕ := (0x841e0000048000004000000000000000000000000000000000000000000064000009800000000000000000000000000000000008f0000024000004000400080152020032110000000000000000000000000000000000000000000000000000004000002000000000000000000000000000000000000000000000180000000000000000000000000000000000000000029c00000a00000001080a4200000001012000000000000000000000000020800000500000bc00001000443020000410000000000000000000000000400004480000c80000002012400000000400000000000000000000000000080600040240100a70000000001000000610000000000000000000400000020000000000005800000080000040000010000000148000205000080c000000000000000004000000120800008300020900004000000800000000000000400000008000040000000000000020000184006010000580000301000000010000000000001600082400001408002f04000000000000000000200000b00000240200241000000000000000000008000001000000200000000000000000000000000200000110000000010c0000000001040000001000140000000068200800000000000000000000000400000000008040000218000000000002000080800410000800010000004120000000006400000984422000 ||| ((0x180000056800004000000000000000000000000000000000000000000008e100002004002611000000800000000000008000000000002400000000000000000000000000000000000000000000000000000000000000000000000000041000014e00000000020800000500000bc008c0000008000026000000000000061041810600001a4000000080804040000000000100818040000000000000000000000000000000000000000000000000000000000000000000200000000000400000000000000000000000000000000000000000000000051c000104000884c0008200002ac00002000000000000000000000000000000000180000000000000000000000000000000000000000000000000000410000146060020000000000000000000000000000000000000000000000000200000000000020000000000000aa0000190000000000000000000000000190000026000000000000000000000000000000000000000000000000000081a00040000900020000600000240000a700000000000000000000000000000000030603105000000000c000000bc0000000000000000000000000000000000080490002000000450000002000013000000000000000000000002340000000000098000000000000100000040000000000000000000000000000000000 ||| ((0x1000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000002c000004000000000000000000000000000000000000000000000000006400808984002000005200000160000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032000004c00000000000000000000000000000000000000000000000000000000000000000000000000190000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ae000002800000400000000000000000000000001040000558000040000004220040180408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a00003200000000000000000000000000000000000000000000000200000000000040000000300000c2d00000100064000009800000000000000000000000000000 ||| ((0x184000016000004000000400164000009840020000000000000000000000000000000000000000000000c2000020c00002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000004000000202000008a9002219000240000000000000000000000000000000000000015c000005000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000a610800280000200000000000000001000008000001900000260000000000000000000000000000000055000000000001300000000000000000000000000000000000000000000000000000000000000000000000000000000000000800400410c0100200001242210000000144000040206000000000020000018000009000029c0000000005e00000480000000004000002a000006400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x100000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006400000980000000000000000000000000000000000000000000000000000000000000000000000000032000004c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221400100c8000000000047800001200000200000000000000000000000000c000002b40000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000002000000000000000000000000000000000000000000000000000000000000000000 ||| ((0xd0000000000000000000000000000000000000000000000000000000000000000000000000040000048000000000000000000000000000000000000000000000005a80000020000026000000000000000000000010040180000020100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b000001000000040000000001ca00000180000000000000000000000000028000302000080780000000000000000000000000000000000000000000000000000000000000000030800000000000430000000000000000000000000000000000000000000002c4000040000000200000000000000000000000004000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000402004a0100030080400000000000000000000000400000000000030000000000000000000000000000000000000000000000000000000000000000000000000020000024000000000000000000000000000000000000000000001200010300000211000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x2800002180000090000000000000000000000000100000080000002000000001000003c400000c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004008800904020000000000000000000000008000005800000100000000002400000e500000000000000000000000000000000016000000d000000000000000000000000000000000000000000000000000000000000000000100004104002116800000000000000000000000000000000000000000000020000016200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000010000000000000000000000000000000000000000000000020800000022110c01000000001400102611088004000200004000081a00000000000000000000000000000000000000000000000000000000000000000020000030800002d00034000010c00000480000000004000002c00000000000040000000800000020000006100084728000000000000000b00000000000000000000000000000000000000000000000000000000000000000000000004800000c20000000000000000000000000000000000000000000000004000002000045008000020000010000000040000000000040000 ||| ((0x4300000000002000003a80000180048000008000000b000000000000000000000000000000000000000000000000000000000000000000000002000201000008000402008011081000040002000001012000000000000000000000000000000000004000001a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000080000000120000000800000c00000000000000000000000000000000000000000000005000001d400000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008005a0400000100000004000000000000000000900000020000000000000000000000000000000000000000000000001a000001000000100000000000000000000000000000000000000000000000000000000000000000020000004300000100000000000000000000000040000020000000000000000000000000000000000000000000000000000000000200000160000000000000000000000000000000000000000000000000000000000000000000000000b00000100000000000000000000000000001200000300000000000000000032000004c000000000000000000000000000d0000014000000c000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x8060082010010000400100000030000002c000000000000000000000000008300004000000000000000000000000000000000000000000000000000000000040000020000000000000740000008000000000000000000000000000400000300000024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000f000001001000001aa0000208000001800000000000000000000000020000008000000000000000000000000000000000000000000000000000018000000000000200000000100c04040000d001000000000000000000000000160000010000003c00020200640000008442200000000000000000000001a00000680000018000000080002000004082180000000000000000000000000016000002000000000000040000000800000000000000000000000000000005800000c00000000b0000c10000001ca0000000000000000000000000000000000000000000000000610000000000000000000000000000000000000000000000000000000400022a000000008000000000000000000000000200000000000018000000800000400000001000000000000000000000000000000000000000000000020000000000010c000000000000000000000000000000000000000000000000025000 ||| ((0x100800a80401040201000000000001000000a0000000000000000000000000002000000000002080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000401930200268400000000010002c084421a0200030083008000000201000610c06000200008608000c0200c2110012000000040000810160400004000100000084404802010000830820020010000400002020000410000000000000000000000000000000000000000002100000001200020780010000000000000300000000000000140001820800423900000000000000004800000002d00020030010000000000000c000000000000000000000000000000000000480000030000000000018000e5000010c01000008000002000000000000000001a10800728040000200000004000000200000000000a0000004800000400000010000000000010400000000000018000000002400000600200000000006800000e000000000000000000000000000000100800000400002000003540000010000012 ||| ((0x8000068c0000828000000004010008a040200000000000000000000000000000000000000000000000200000340000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001a1000000800000000000040000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190880010000015600000000400000200000000000098000000000000000000000000000000000000000c80000480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010820a000000603010000800224000800011300100000000100086440000001300001820000208001900000800000344000000001a000001000000000000000000000000000000000000000000000000000000000000000000000000400000200000000800002005801000000004000004000000000001900000000000000000000000000040000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018008009004000140000000000000000000000000000000000000000000000000 ||| ((0x402206100800000002100c900801000000201124000800040200001040000808000000000000004000002000000080000225580000c80000400000c0000000000009000000004c00442ac0001000000a00001040000000000020000001000000000000000000012000000c00000080000400000000000000030000012000800000000000000000000000000080000098440015600000000000000000000000000000000000000000000000010000008000000000000c000004c0000000000000000000000000000000000000006400000000000000000000000000000000000000000000000000000208405060301000025000003200000a00000000000000000000000020040001000440059000100000098000035000000000000000000000000000020010800000134000000000800000d000000000000000000000000000000040000020000000080000000000000000000000000000000000000000000008000004002c0001000000000000200000140000000000000000000000000000000002000004c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000015600000000020100003088006a000000000000000000000000000000001900000260000000000000000000000000000000000000000000000000000000000 ||| ((0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d08000080000008000000000000000000000000000000000000000000000002000000000004000000000000000000000000000000000000000000000000002000031400000000030000001000004800000000000000000000000000000000000000000000000020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800004ac0000820000020104011008804000000000000000000000000000000188000019000000000000102000080800000000000000000000000000000c000000800001a000000400018200000000000000000000000000000000012000012b000000a00000800000040000000000000000000000000000000000000000000000000000000800008d40020000000000000000000000000000000000000000000000000000006000000800000090880018440015400000000000002200000000000090000000000000000000110000000000000000000000000000000000006a040002420000000000000000000060000000000061000344800000000000000000000000000001008a0880445000000000800000440c911001300130201000010804000000224c0890000004019000828804541402200000000004 ||| ((0x10500002820000000010800001900000500000000000000000000000000098000081000010400000400000200000080000000000000000000000000000000000000000000000000000000000000000000012a000001000000000000000000000000000000000000000000000000000080000480000180000000020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031600001000000a000000000009800009100000000004000004800001a0000880500402020100000004000100000080800000090100000080000000000000000000000000000000000000000000000000000000000000000000000000c580000c00000082000000000000000000000000000000000000000000000020000100000000000000168800004000200000024000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab0000090000000000980000000000032000000000000000000000000004844004020001a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035200001000000a080000000000000000000000000000000000000000000008005040000201008000001a000001000 ||| (0x340000020000000000000000000000000000000001000001a00000000001800000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000006400001000000000000000000000000000260000040000040000000008000004000000000000000000000000000000000000000000000000000000000000000000000000 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q9m15 : ℕ := (0x80002098000210000000400000000090140600050080001000000504000c10c064a6000c00c104000004020100021a05800000904000001a1124150082a090002001000008800020942060026041a80000180c85000309203280200044339400950004504000100c0000200001080801c1a060000db09a4c100205a6430030800410000000430000190806c10000c028200000028402000010000010024000030000000000100000006400000000010000101002500800180c02000080000000000000000000000080000020080000000041000000801121800020000000000000800000840160000020120800000040000020000000080000100080100000400c00000422000000000190000008000000800404090004000000800000000000000000400080180c0200000000000002110004c00000102400000082402000004030002012000000000100000020000000000100000050000001040800040028000001008140000800000800000205200004000002000000008000000000008000301a00000000000802004100904000100084000000086000004000902000180000000000000000000000000000000000200000000000000000000000000000200000000000000001000000000000000000000000000000000000000001000000000000000000000020000000000000000010000000000800000400000000 ||| ((0x800000a0406082090000400000006010d02c04000000805105d0b0282040080001002058300c534394012800421b160f07a0d000100005080001014248000a00008388002209000000000005800028340000000000906480d109940001040128040000868840008001209840360a08000000000200142010000400201002420800182402000000040002020110680000000001800012000400000000000400000000000000000010000002000000000000000009800040000000100000004020000000001004200b0180800000120100123808000a000800004901922d56260004041880002080889400000201200100020328400241006504b1098041000000005080b03c14068000000000000c848001300000340a0cb0cb2132d80000100c02130d80414000020000100008000000000100000d1812030502002100080302414020000000000400000080410800080000118480385ca2000000000080002c0400000000200201b01000201000340060204004029b08000000240b080680002000000000000004000000000402002a020041008140000004000000200008000000000000900140800000000008508000201000000000000000068040000000000000004000000800000004002002004c84000000020084034020900002032548002040402ac0000000400000080202400000413000000000008000096a1100 ||| ((0x17558f29d808004a00100f81a340a000000000090000008040000012000122004078110d000000000100004824000000004020012434020000006920c80820010902c0002000002612000000000000000082204814000000090508d959d5c60504800400090040410054020000000080000050810100000000100530024000000000000090000c000000000000000006022000000000100c04100080114800000004030906c04020000813abc401cde4a00d00000200410062180002000089c2c000080820040000224424004000800020000012000000c000000001406808200e0100000000000104005925808100001025020a0430400000000c300004848000000000040197620026e600000000010022c084781a02000b40a360d0386c1600000610c0b400200048608000c0200c21100120000001000008301605828040001a2536186416c160000048308b08000100a0400036120006c300000000000300cabd2013758280000142d432c00104c020300260d0b800000a0c80c00048080ca09e2130082400010000002000000000000400000c0300600008000000014192196426090004884090080000000080030802c121005828140000004008104c28c40ab000001000043c422080c800012848000a0804c3a000000004000000800830000002000010800000000008000084812020080400000000000020320000 ||| ((0x4430010100083430130c02c001b44368304008028000008000300000000300000064300004000000000000110032080000400000000000028400004010004000024110000000000000062daaad60208c64101800828401800000200000008080040008048101c000082020080006014402006000084000000000000012180d80000080402000000c4c0400c02000082000008010004030090a10000130c000000000064000609815840000855b2000285886580800980404004c5a170006814190f8000000404082024422c100041845a0000082502180010c86c000804804140008000400400000000000000001000000201400200091208000100402010001a9204048000005048000b04014b0000009ca800042000206800240e8b00004980824080100020000100006100000000100000584034000006000080000000200000000000000000180208000000200000000200000000000008000104000a80401040241002840001000000401000001000100000080641800000000100000800000800000010c000000004000004201a0000010080c000000300300821a21302800000a203433b6b0115c00184a32010104034030000000030000010000400000828040018002000000020000830040580004000000000000080c00030000006810136c96000500000020000c26000000000024040110400200000000840010 ||| ((0x60021809028200000000000000000000000000302010000080002000000080000000000010000000001001210080008000808012104000c1400000000008001009088340000000000000400000100000020180000010890c000000040000020001a00008045044022280000000040000222065a28009800981868000104020140001126350800010200c80041440aea0a01d400000031128d8301b1b0006800000080806490d00814000120db6122c16c001a0000c36000486c00000000000a00001040000000000020000124202820100000c408200c8504000000006041140400008040000031a20d658d01e2a2280004000403a040d02004000132820122404000000004d009a0020020020400012120000c30000000000000008000001000000000d48920a4041504820100220514000100004000000082882e8d8141028040105903b683807380088000000210c8b078280680000008001120a0804000004d84d20000102822180010906802180d0281400004043500048121900a0000000200000120001000000104800000000024001a1cd9f0005010101d4000009010404100800000032370b0003402000500002080802430530d02400120022c10000400010000486400000400000000000a00004600088000000000000100000180100000008186800080402000000eaac65d0200081cc020040008b4c00000c4 ||| ((0x4014a60a0482000010846c2ee8eb022800000000000008a42029000000000000130000004000006802104080026d3000000000040412000480001009428000804222540008000040000061103200000001000000000000000251f160004200111f8008b1b0688033040001400404602000040010020000000410084484030c00006416482420430502800010800000000000000000c509a08409180200040004000024800a05aa130010010c000000004048000038e83000210051adc00418503d53830819cb6000000000205400080c00002d96904ca0c20d06800196036420400006c300004060000908000000000000217010000080002000130324580000406408c0000041200000000001000016741e10b98a514ef0020d2a1b6000826010100000404000000586016000000101021029108b0c0009619640000201448600002219000000209090000000200000100000404000001000001020221140000061000000000004800000200400020002215000249c01860e40905040001094060005804261d000000000000090800006000002c02086082432530000000080000010004000000828000141000000000408000040c11068105002221040001008040a0000092802884000082504019d80106e70002bbdc800000021058b00a39168000000804114080804820002d844100001029361800109 ||| ((0x480590002000006412404102080010000080000010000000000000000402080621422c5000008100062b6c24437800108c200000808242400000000241000020449800011320215b60340005000610848260b030502800000000000000080000000000080020890404080000000000084000000000000989004a99140801000000408001353215339c00cc5210058bc60341a0000c011080800011aa640023b48400a4a05a373e0010800002f048986c2400000000002008480418000012280000000002090000610000082400000000000000010010b808000800086750608b992c54ef000421188000208088b40000000020c9302b1322400240406452710d8041000000004018b42e15068000000000000080c000100000000b0000820120580000000400110980c3000000018000014c0001040000800000c000058a0300020000000000000008000001801804101009b54000305105a39d17808a0000021190080a261809800000000000064200008000000b0006536c80836000000c0001010000000000010080080c0400000000004000042c0c00820100080000009028804020000004220902200020940002040080abec695ced60000000003029100404000000120004da28000200000b05100208100241a0000020000884c00000000000004000000200000000002020041021a0c060800000220000000 ||| ((0x880080400000008010a040020100000400000000000000000000010080000010002000004c42020048400000000004800120000000000000000000000400000000000010000826000000000000000000000000000000032200122244000000000000000064680100400032100004c040000000000100460000000068100008642100202c44201a0000000000880000000000000010000802000000000000880000020000000000000000000000000000000000804110a60804000000d1d410a45b4a821b800101440010001048040000000048220c6a808a800012508c02da4d400220000000804205130804800000000000012100000000000502000100000120000000000100800000000002002c80401130d004001080a200902808000400008000000000000000000019041081140400040000088e00100d4000000001808800000200000000000000000100000000000000100009044000000000000000000000000000001bc4f603e47a9028000008405101789b64340b0006426000080800000000032dd898408a020d02c001ccde242cdf21800140004040001909800000000004100009864000000000261900008200000000000000000000000000000000900f1c1804da9400a006a63ede24084f44037000300898000000000080000640a7b475b3f0119c0002b341441338280000002021010240a0600010000 ||| ((0x4000c20204884000000010190000002000000000000000002000000000000c00000000c000000000000000000000000000000310068012044000000000000000020029068040004004000000800000000010a34000000001001000100168850a0420806800000400000110000000000c8200013080000000000440000000000000000000000000000000000000008841d0000402010000004404b54000030080a20000030800000000000000106c387122a628a03380041c3a3881823100088000020000002804001800000800800820a0180400020482c800001008060000804000000000000000000020e00002400001400002020800024090c8d50000098400000000002000012000201000004a89000d4e68bc48280a080a000263b130001600080d80000000000400000002000010416400102984832000082000000480000000004060200201000000000021004000020540a041000c8d440000c000002000085920000800002804000577630e10800416ef1001010800160a020c068000064140040000040200001241a0000000004100004432000004000000000000001000008000000000008c1d040000201028000003200000000000040000090305041000301a000217d45780204632028000808400000d004323d000000000000014000000000000506000000020830002080c000000000060000000900064 ||| ((0x80002090080030802412100180414000c650083628201600440010000008000004c442002900020342014074580010000020080000190c000200000004000002200000000000a0000404800000690082418000453610010400200000000018000000002000000400200000082000540400820022001220000800000201000000800120000020320c0000000010310000410000000000000000000000000000000010000000400000000001004000309908000200000000000004000000000200000100b0000004402802201100800000000000001032c04004000480c00000000000000000093120000000100400020822c05011120004000080c80010010000000000000000030480000000000802000104c000000000000000000000000000001040000280000000000000200000281140200000020000000048000000000104888010000008000000020860010109040340000000000004800000000000300001000000000000000300000000000000000000000000000000000000001400002080000000042c4d040448e8140020010108800001000000000002c4c1216c8a0410800000e339c01b15b80100000008080205630000c000000020008205000000000048b4800004100024000006400000980000000002600500000600080400000000080002010000800000080000000000000000850080000040020100 ||| ((0x908002000001501040100200000001400040009843000080002041200546a18000000000000008000000000a4830106c248140a0004520080020020030c00000000000420000000000004144164625a28100200cec0183730211dde6400000014804000414814000000004612c065429a0000000020aa000882000000000000400012080000000000201b41348265200029004a01000021b2100000004022000982424000d8c7cb80010881e47e00020280028000241809000b0280800000000808000062a80000040000824000884400020100000000030090100008000100800028800040a0c205824000b4430410400000400000c84400010000000000007516b4e8101848a00100200044060000067a21800c080640a000986406000005000800020000c74003040010030000012000000000000020000400000196c24c20c00006c10000c20010000000010000002020000c000000000000334557694000635000800d10204c000001048040020000b00000000b0200020480190101002120880002000000800000000000000000080000800000000a2000182000116c86002180000000000002000010100480000000480000010ce80c217304aa9de000020400d00100c32120026290c000000a0d83c00068080480042000986000190000026000000000000400010503002030080000000141941848364b000288401 ||| ((0xc04800000000032080004010000000000120c000000000000000000000000000000000000027002de39004fc1000000d0550c1c40812040480158040c01000100c000004a90030862a8480418000240000018000000000008000001404010000000002002022c024824000000a2002004000000000006400000980000000000000081406c6b6565e37800002000090550002030008452100501000160300005000180114000120c000100800044220000000002800001e068080400000000000016410402080000010000120182010080002000004c2200000000010824302e8f1a728010000010000008210090d4005200000bc58321b01000240002440080207a1a00048000004a000806000000000001600008040000005001901240261304800001000000000001000001200000041000000000000a0011b3a2ab9d40080002080011081026180880250002014040007c1a00000000206a400c86010000400000010000000000000000003400000080000000000001000160b2000004000400000000000000000000020800c060000005a3a80810968da63700102000054c0a426f0780118040000000000c04000024802800800110cf4002541000431d024020800000000040040304808000000a0000d36980c360000b65101368324160b0000424000180800000000030a0820618cb4422000008100002af046173 ||| ((0x18960d148082a09000200b06118a0000008c2860036281e00000100c8700033a4026dce002577b100055000440000010080000200001050801c1b060000080080000020d06410000800030000000020000110006400000800c300000a0710106104416010000000000aa0300080080022000000800000000000004802400000002016000421200006380400000004000000800800000000000000000022000000000010c8000413000000000000000000000000000000250108003041000000000800000010a800080400100000026020000000000800020000004010000005000000025802020100000000004000000000000030000000030000000000004000000000000000000000000000000000000006808460dc126605000011d243005a252b1b8300084002002000000600000000002882181e8a404000100004094c0180002000000000280001000000000000020240a4c06010000920010000104020180000000000804000000000100202420004182c020000002000601204000100048000000000000000000108c00800004000004000000c0000012000000000480000000100000000000000000c00000000000000080000c00000000000000000000000000000000300612084090c02000000000000b00112020080020020004c04000000000184200c00000002002000201802004420400010000000 ||| ((0x923995778db99c080010680dc02c10ec4450000000000102819040000001440400480690080000002412600000000400000002000000400000000002908088140a420580400000000008100180816000004400000000000000005508400000000020080009094081800c00000000080c8000213000000000040000011000000000000401000080000000000000000000000000000000004808080e002100000000000020100004004000000012000480000000000008054000100000080400040c204208000020100000000000008000000000064100008000000000000200000000000000000000000000000000000000006c80d98d00118814000050108f40000104e0010018050c800000104804000c360972a60612338240060a10240200008000200000808060400208048001000000408010048000010400200000000000000040200000000000000000421834c2c54c41e8670000100201030050343d00048ec64000500024360008e904182100000fc5a001a1a81838808000808003b14818162e020582c0000000002240200241000080201200000000608000241000008600000000002d0c5a25840404220000000801000000825810800a45830050c048140a000576802c10800016e3000281002a01000043a210004000402a1001024240008a202000400000408000000010000000000000000210000000000 ||| (0x1bc4f603e47a9028000008405101789b64340b0006426000080800000000032dd898408a020d02c001ccde242cdf21800140004040001909800000000004100009864000000000261900008200000000000000000000000000000006602000660100000000042028801201a00200000100000044060000000000c0244020450102000000204032004804c200b00000000000040000000000220900008000000000000008000000000000000000000000000000000000023c12443580c880000002bab5e70840d663700800c024600a0208020000004 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q9 : ℕ → ℕ
  | 0 => q9m0
  | 1 => q9m1
  | 2 => (swapT (swapT (swapT (flipT q9m1 0) 1 3) 2 4) 6 7)
  | 3 => q9m3
  | 4 => (swapT (flipT (swapT (flipT (flipT (swapT q9m1 0 3) 0) 1) 2 5) 3) 6 8)
  | 5 => (swapT (swapT (flipT (swapT q9m3 0 1) 3) 4 5) 7 8)
  | 6 => (swapT (flipT (swapT (flipT (flipT (swapT q9m3 0 3) 0) 1) 2 5) 3) 6 8)
  | 7 => q9m7
  | 8 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q9m1 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 9 => (swapT (flipT (flipT (flipT (swapT (swapT q9m3 0 2) 3 5) 3) 4) 5) 7 9)
  | 10 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q9m3 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 11 => (swapT (flipT (swapT (swapT q9m7 1 2) 3 4) 5) 8 9)
  | 12 => (swapT (swapT (flipT (flipT (flipT (swapT (flipT (swapT q9m3 0 5) 1) 2 3) 2) 3) 4) 6 8) 7 9)
  | 13 => (swapT (flipT (flipT (flipT (swapT (swapT q9m7 0 2) 3 5) 3) 4) 5) 7 9)
  | 14 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q9m7 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 15 => q9m15
  | _ => 0


def q8m0 : ℕ := (0x140000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000002002080a4383479858006908840002010591088458858000010013088000040041024815287203200c0057800001200000208f3032024a94024190000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x10000000000000000000000001041b4804000515a1648006048e0200028a508260000000000000000000000010080430603185108800000c021002bc0000200000000000000000000000020002b00c90642200060472015a124c30130000000000000000000000000000000004000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080042af00000800410638000209040569847104101455a613048000040001030860c8830a200d018580004120b2ac3001000000c8b0c221900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000184c000000000000000000040000000000000000000000000000000004300008000000000000060000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d020000000000000000000000000000000000000a0000000000002000000102c00 ||| ((0x900c0000000000000000000000000000000000040000058000200000000400000001001000000000010040000000000000040000018000218000000682002400001000000000018010000000000000000000000200800000000028120001028000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000024020000000000800000000000000000000000000000000000000000000000344000000800000000000200000345000000000001000001a20000000000000040000000800000000000000008041000000001a28000004000000000000100a00000000000000008040000100800a20004580822224140800000190002002000c000000004c4c39400001010000800400120980004000000000000000000000000000080006412000980000000000000832c84b84000800c00190100026000000002590df06261fa580034043018001a090011288000000000430100184800030904002d5780000400001a0800000000016080004200000180000040000021570000c1400020300007abc00160a0000010000848200032ac000824000104800020300000000000000000002190000000000000000000984004100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000020 ||| ((0x90000d1a080300000000000000000000000000000002008001001000000000000080012040000000000000000000000000000000000000000000000000000000000000000000001100008260000000000000000000000000000001804000200000000000000241000008000000000000000000000000000000000000000000000006578000014000002021034840800022202c880000000000000000000000040600080b524017320002030086092c30ab8900000000000000000000020ab990a90a02190180008558480200000884c00000000000000000000000000000000000000000000000000000000000000000000000000000000000004000b00000000900000068001000000000000000000000000000000000000000000000000100000024000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106020000000004000082004180000006000104002088600000010182a0000000000000000002000000000000000001000080000000000000000040001000080000002000002000000000000000000000000001000000041002000000000000000000800800300b ||| ((0x8003403000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019040002009000000000090640002098000000000400600098080000000240c01818210240008000000004642c07c00080200040640018098000000098611ac000000800800864281fc98413ec00d02c0000001000000800000001a0080010000000000000400012000000000000000800000d004000000000000000000000000000001b0080010000000000000000000020000c00000000800000d80400000000004000102000080d000000021000000c0000200000000000402180100c2003008400ad030018080000080d000000000100b00041218000a0d000681400af53000241600040000047884001203001208000180c20057a8c00400000180800024100000000000000000000a41000100000000000000000000200000000000200040800008000000005000a4480014000000000000000100020000000000000000000000000000000500d104a208000000000000000010000000000000002050008000000000000000000200800000000000000100000000000000000001000000000000001205800300900000000b000041 ||| ((0x100400034000000000000000000000000000000016010000400000000000080480000000000000000000000000000000000002000000000000800000020000000000014000c000000101200008000000000000000000000000000a00060040000000000000000100a00068000000000000000000000a00068000004a09000000000100000000000004800000000000000a00020022100000000010c020040308000000000844300000000000000000000000348021304800029de2025298000064000002000040000000000000840000000000201b04001b25d0c34caa1809060009dee02024000000000010d840000091402000100680c2800000000008100001a20000b0400008000001600020001b00000001a00048000914820001a0686c2c0d0009034000800800000286c6c0a000480412000005a20028284c000b00000040000824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000c00c001200000000000000200008000000000000000000000000000040001000000000000000200000040000000000000900000060000000000020025c84501a180000003902480010000000000008a093401006e4000000000228000045000000000a23b141443320000000002000007206040000000288cc10511cca00000001a04 ||| ((0x110480004030000000000004c00000100000000000000000000000000000400000100000000000104004200000000100000000030504004300c000000000808200210060000800008000000008200218000000000008000001800000000000000000000000000000000000000000000000000000008200200000000100c00034020012810001a100303a56a08244a0000000101b079340000000805800060340009020003850800008000040a4001a17134325fa080000000000000000000000000008000000600000000000010200003458000040008000068221824a0000000004000d86800180500030410db60101800000048000000000021a0004000d00006832186cb0410532000c340000b0000004000006120000580006800102180180080000010180000080000000000000000000000000000000000000000000000000000000100000084000002020000d10800430440013000000000000000000000800000c200008b5000400000420000000000000400000000000000000000800000800000010800400000000203040008008000000000000000000000000200000080000002200000000019018000000000000000000000000000001001000402600000000000000018200018040000000000000000000000001000000682080418010000000000000000000000000000000000000000000000000000000 ||| ((0x2000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020020000000060820940000000000000000000000805800000000010070100100000000004a0400000000000000000000000c104128000000088180000000100000000000004000000000000000000000000004000000000000000000000000000000000100000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020d6c0101e3800068800ddfd1cad0c1209d4a000242c180002000000700006928146efe8e55728000bc10061e48009040000014000c0d0b0200302000000400018612400052000698410208008409200001010080208040000200104ab48a0371914000100020288108a198e00018040008048002203000000011341b404501080012010c881ba13401dc001005800000800000320000000 ||| ((0x40000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004021280c10000000802000182400000000000000080000010000000000000000000000000000000000000000000000000000000000000000000000040308001025000000021280c108920000000000000020000000000000000000000000000180006840001a011000640000000000060000001000000000000000000000000000000000000000000000000000000000000000000300000080000002160001010000003c4001000000010000100c000100104a00000000002008002609000000000000000025000240000000040000000000000000000000000000000000000000000000000000000000000000000100000004000002200080640002008000000000d05008020000012040000000000000000000000000022000000000010c000040300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308800000000004000001000000000000000000000000000 ||| ((0x80000000001805800240b000000000000016080020d00000000000000000000000000000010080000000000000000000000000000000000000000000000000000000000000000000000000000000000002010000000000000000000000000000000400000080000000000080000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000042000000100000000000000000000000006804001ca110000400000000000000000000000000000000000000000000000000000000000000000e5088010c02000040000000000000000000000301001084020080000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x8000000000000000000000000000002003011000208040001000008000000000000000000000000000000000000000002000000410000083003019000208000000000000000003010000044a090002c5a191a0000000000045a001289000250200032120008000010000800000006400020000408090000c50190a01000000980004340000042181906c00021a0000000108905a181b0904000120800010000000000000000000000000000000000168200000000000000020b00000048000000000000000000000000000000148200000000000240000800000040000101000000000000000000000000000148140000000000200124a00800040000940000000000000000000000000022130010182004060a001900800800000347000000000000000000000000000000000000000000000001100000800000200000000000000000000000000000000008800000200000000004004001108000000000000000000000080020000000032000004c001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040009000000000000000200000000000000000000b00000160000000000002809544105b200000002383420750694000000000a0b1310410aa000000000028000041000000000000100104550800000002b834a03506900000000280aa40 ||| ((0x88000044000000100001560080b2000400080000000000000000000000001300008ab00404020000008440404220800000000000000000000000000000000000000000000000000000000000000000000000000020c1400000000000000020c04000081000000000000832080002000081001418000000000000800004000001010000000020030304402041000000000000000000000000000000000000000000000000000000000000000000209400110c8004068200000000000000000000000011000000000000200004000002601000d4c000000100000088000020000080200000000011080000000000000000000000000000000000000000000000000000000000000000000000400100980000000000000000000000000000000080006000000000000000c80020100000000000000000000000000000000010000000000000800c004428c0000008004034000430422d4a9c0800000000010000004400000000032080004c22000000000110080004130000000000000000000000016010026782136bd0e041a01800000000a4f861300000000800800321300000004000000000030190006022000000000 ||| ((0x904006000580002c16184da0000000002000404c00080d800108109261a0000000002c300000000060b0006000480002404104ca0c30936000816030100000004c30006090000800006400082000000d000000200000301000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000081480020001000000000c08852000002000000000000080c0885200000009101000400032000000080004880000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000400000000000000 ||| ((0x34045f02200840a0000ab40a0b719041601000020200029000041000000000000100000828000000020000b0100104000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200000241800000000049108303404000000000000000000000000000001000200248841800000008001302000620000000000000000000000000000000001000000200000000000008000000089520040120000000801301000000000064220019994320b008007acd240084a110806800346e9202201000000000040640000000043409000e4da19000080000000000011000000000000000000000000401000000000098640000000000000020000904c00120880000040000a01000004000000000000140000000000904400020000004000000200000000000120980000148000a0000000000000000000000000000000000000000000000000000000 ||| (0x20d641101e2a00020000dd7d556d0c130140e6002625020003011080a00006928126ebeaab503b000bd10041e680080680200100000098900c15000000004822196090020820006580482000000510000020800810100404000001000000000000000000000002000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000820b8f40506d70000116100440b2202cb2080002000050400002000000001 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q8m1 : ℕ := (0x213048000195a000001000104c00130c8000401000000000000000000000000000000000000000000000000000000000000000000000000cad00000080008040000000000000000000000000220000008000000000050588800000001004000000400000000000040000048000000000000000000000000000000000000000000000000000000000000000000000000000000690e9c0004890584e800001a0000000000016000595c880004800104c0000d20d780008140b2b520000301800000000020100329130000a04020980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000006000000000000800400020100000000000000000000000000000010080004002000000000000c00000120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ||| ((0x80080032130000000000000000000000000000000000400214780080400000000002082d10400400000000000000000000000000000000000000000000000000000080000400000000000000000000000000400000110000000000000000000c000000000000000000000000000000000036010c1b4e6113a0000012088605af30a3d800000000000000000000000000000010c00006100000000000084420020100000000000000000000000030000c2ab44101900000104802141b2080c8000000000000000000000000000000800000200000000000014860442008000000000048000000000000000000000000000000004000002b84200201000040000011000000000000000000000000000000000000000000000000000000000000000000000000020000015c210032080000008100145526120c80020080004c32000000000040000001800004400000a4302202cab082619000641000098440000000000000000000000000000000000000000000000000000000000000000000000000000021000848000200800060024875eae30920c000200b042c864100000000000430000184000010400820690cbc4e610410400005698510c82000000000000000000000000000000000000000000000000000000000000000023cc2400a0b11098640000021000000800002200088640002098000000000469819004 ||| ((0xa0000002e50612102a608000000058b90800000000000000000000001020000000000140800000040000000000004000140000000000024020020c000200000008300000428300000000044200002c10c12000000001420034305730000000d0c118c00d02c000000000340900100800000000020080021c180a0000000a400000008601000000040a90208600008000000a900809820041800000060800066020aa40000001a1829863f9c41b5db80b448000184800056b2042c000001dbef309b17aa53ab41008f4c0182c100024000006400000980000000000018590af56a602c480024036cf43a7f7e162bb41008f641842c985786000c027bfd903d7fa6010580028b45005168a00000000043410001b4620d12000061f34814bf7d1089440010e9805068a0014480000859021032600c80002000020100875c0630b010087fbe882db3810894400036ac4200010082c9040085dcc0032ed20002800105a20028344000000000a760080289051200000030f9945245aa8340800010580a253a4004800000000006000000900000000000018042c853900008001b1d0516d9a8b04800001930a70000024100020003ee7381376b713b41004105a215a1608321300000800108d092619018000000000000000000000000001000000c0000220000000800428f00101900000000000000000000000101900044260000000 ||| ((0x1200000000005200040a4000000000000091d0105b3880000000000008000040000000000065200110800000000000581a0300430000000000020100008800000000000d0000638082000000001a4a33a349423400000003690410e0000000000025000a44a000480000000001a05800340300000000003402048e008000000090511c1a4a32004000000000000800000000000000000000000000000000000000000000020c24880000000800800156060000800000804000000000000000000000000c00000000000000000022000000800000000000000000000000000000000ab0300004000026020001080000020000110000000000000000000000000082aa640000480602600061571010612443213000000000000000000000003213000400400000000019088002602000000000000000000000000000000030000c000000020000801a0000000000016000000000000000000000000001836bc0400092ac2c1810c1a5e02800504e160400000000000000000000016064c04800104c040008f0b2202800002602000000000000000000000000100100000000004024005889824000000162e4280016010000000000580000000000000000000000012040000000001408000000480000000002050000080000000000010000054c040400000017283080b042000000000084400008028000000000804800a8c180 ||| ((0x20001804800240000000300008048000000000000300060040009000000022825dc4501bb800000033010b07306160000000030000004800100000000ec092c0cc025800000005804000b0080000000006408442980301800080418043001681a0308068015a069081000040c058100f10c122406800201a0006c36000d86c000000001fe5d0d1ec5a080d02800020000a3c430624184104fb0c04ff2b868340a006788490bd03060a0000000190000026000000000080610032156210012000c85718530165780120484c2b80c100b0000018001bcdd019f8ee090806801dcb4172fd7d162c1d810c830abd30ab0b001801877baec2bb618acb073043fdccc87facd30d04000000002400000180000000481780430120680010004c0185e0000050001004120c00d0c0bc0800040001a0c80034130000000006e120327a1686c2018000000082c8108bc00400413cc30d9d80c1308048019e20b7af4053f2c09c10000000002008000403000000000000000000000000000000040000010000000000002d190185b38820000000032000104800000000008e820819ca42000000000002c02000580000000000003000090400000000016060002110000000000011040080600000000000000000000000000000008200003008000000000115a4107394860000000000900004 ||| ((0xd0110812182197aa18261909800000000000000000000002800041e28409864220020001838400219aa020900000000000000000000280804a60000867a218212078e130080003d42686005820100c0002c0f5424020000000000084420037248f8b400080fdb61e568b43d6e2d0413b5f212b0002018000001e960400d333b699b4304be7d6c251fdfa096e7063e7f960b4b06000d8000041600034021ca7108208120000000d140101c608680cb92c0008041000007a0010168005a0a000683e410e8b4002d029205c6fa687e0000000b00020068004827a68fe0a4a1723f0614028b05f00000120b0e930340024024b04002020002d4008403000000300002c060c201008003a8450d0000000000000210000094002c17120601fa0872da0006012d80086d340440000004000000b00000034046d44a71830fc32e616d82ea00020105a753b480010002400007430600000008000001000000000004080c0185800000001004000b00800000000021024b00000900000000280ec50411cca00000001a05800300b0000000000580400080080000000004816000d02c000000000000000000000000000000000000000000000000000000000000004000000000000000800000000000000000800000000000000600c2c10812580000000480000080080000000000400000000000000000004010000c000000000000000 ||| ((0x490080218010400810008400610000000008000400000c00000210000000c804000c02d6c0f50c9a06800106cc0db5df8d979991a4a1a133fc3e97db0804800000c240308f5306546828c3619eae75b861839da460beff46b7f9600000002010000180c00090000018400401e984101224000786124010580012a101421804e5018000014000d30c00c32dc04a64185339d3437d9bc12502012b400021a088609b910604cae180186eba19ec00003010584eb309a990a0000018400401e80010610010000000008600601818480218018008200004800001e200300240000ca812418200611ee0272b052b486800be2db09bb080400061109606a844d0c1c21030c004231d0c110010080c3c275586d56e0000000800000060000020000000000000c2000004080003000080351092000000000020180000804000000000000000000000000000002c000001a0000020020c0d10c8203200000000000000000000000009008343d420080c00000002050100d4243002000000000000000000000001000160c22c0409000000000000000c000000200000000000000000000000000000000b00000020001005160401d4d0110c00000000000000000000001201058308b4343d02000005020000c218000b00000000000000000000000201208000301204000000002418000f5040003200000000000000000000001004040402 ||| ((0x34104030000000000000000000000100d000000000040040e206008000000098080000000000000000000000682002600000002002006000000000000082000000000000000000000000080002000000000000002800020800000030000020000000000000000000000000c00000000400010504000100000000180000000000000000000000006000004000000082000080000000000000000000000000000000000000000000000000000000000002000080000000080000000000000000000000000000002000000000000000410000000000000400000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000015feda2bafcf450091400fddaf3de786f382dcc450c9a1ca1078a08000900af6d1ed7bfc6de0b76115fb607ebdf08f70d2c01408001a032607a8001009082d450134339400030084d08f5010010c000100c00000c8000013000000045a00008b0400000000072c028a86004100204000200040008008a0000000d000a03960145009000060005810800c2004004500000000000180000000004004501000080000000000042000000000000000000000000000000000082d000141820000000007960145c1002084582000d000a0302010000900012800503cb00a29168000b0000c18400211c80000000000030002c00800100 ||| ((0x201a0004010000000034100642008000000000100004000000200000004000140900008000000028000201200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804000140000000900008028000200000000000000000000000000004000100800000000000028000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000800000000000000000000000000000000000110800000000002012106a130001004020980208203a00000040309020000000000000000000000000000000000000000000000000000000000000001840000000000021800867a8400006010082400c258160000200100300000000840000000000000b08206a80008824304425000058000008221000b0000000000000000000000000000000000000000000000000000000000000000006100000000000080c2581e000c02010cf40840001200040301801000108007a80000060100026f5340640c250984c3200b0000d00400094ea080c0000000000000000000000000000000000000000000000000000000000000020804000022010c11082d4c0194100020130880240003441040707a1a02040c01c400 ||| ((0x200000000000000000000000000000005704940ea0c28000000001000208208b40000000340300068160000000001404468080004000000000000200000040000000040340008020000000000340b00068120000000001001000201a00000000000000000000000000000001416ee2082ddc00000000004820000b4000000014057680806ad000000000010608002050000000000000000000000000000001040000281000000000044768208ead00000000004120000a000000000040340008068000000000000190000026000000000000000000000000000000402000100880000000000000000000000000000000000000000000000000000000000000000000000804400020100000000000000000000000000000032000004c0000000000060300650884098402000000000000000000000001a00008788002218000000000000000000000000000000000000000000000000000000000000000002d400114300004120000000000000000000000000600000108000000400000c0000012000000000000000000000000000000001000000400000000000000000000000000000000000000000000000000000000000000000000000002000000080000000000000000000000000000000000000000000000000000000000024812a341402400000025490010c8200000000024000000a00000000000000000000000 ||| ((0x3fbac000c000004c04131aa100c020004c00021ab4c0884030006a5203282eac4c00000002010000884400cea0c2dfb686ebfdcad04a32a34b8e0b6decf36c06006002634430d040000984180800d84432197010466460006826081eb5580020000000000004c000040200221303280e2c4c000300001a3110000a000000000000800000220000800024c30f378b61e3b12830b10305b3a0f1d5c1001000009008223143000000000000000000000081318b040018101645006498d12400080d53220000000000000000000000000011000000000000200000098000000000002000000000000000000000000080c800000c00111a0000406010002404090000000000000000000000025288a08200040a090001ab644009000205008000000000000000000000000200088000000040001013000000000000640000000000000000000000000100625400000205048800c931a0040000120400000000000000000000000026d5c145248a0c168200116a60a00604020341000000000000000000000000088d5800004800102822004080100040405910000000000000000000000000642600020520495c100030130803122136aa0104116828088d0000000000000000000400000000400400000480000000000000080000000000000000000000000000000000000400000000000000000003000080200000000000000000 ||| ((0x201000000000000000000000000000000004020020300000000000004140000a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020800005000000000000100000008000000000000000000000000000000000100000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080024400ca57011341000000000000220000008000004800104c00045a0180004098196a35426800000000000006400000802000180002090400c000000000000000000000000000000000000000000000000000000000000000004000260c4505828100000000000400110100004000000480096290406800180004d589a0104020000000000c80000130000002000013032d060040000000000000000000000000000000000000000000000000000000000000000830341591aba0d060a00000000c00116ac0004828000483002619040c5d00002480223474180c140002000810002404044d004004b10004832191aa80021839900361b0c8edfa8010894001b0d8207a5d0004c0400000000019090c4a0024c80006282c8554031224203215600208000012000013010006a840000020930c0ed62985908430738c8e9fea81ce50261041000321208080002519912361b1abf4bae08009408091f1dcda ||| ((0xd040000001b0886429040985f01110c9300804002032b640c85b3b04000112b16da800341900a6690026bd5600d4a200048000008200024a37323149620b6d7500000000004000001900000100000000000022000001804020080008a54900000000000000000000000000000000000000000000000000000000000000000c02000000000090000004030000000000900400000000000000000000000900400000000030080000024000000000100c00000000000000000000000000000000000000000000000000000000000000000000000000000000002448c02000000081410024005230000000c0c11040090000000000003000080c15040000001020000400030400000010000800010080000000000001000000000000000000000000000000000000000000000000000000000000000018000000000000200000080400000000002000000000000000000000000002000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022114151088a0c020000006a60200641000140000000000000000000000000026020034701004100000110000088000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000828000141000000000004060 ||| ((0xd024105d86c240b0004832000c04c0000000002028080019018040040000000000022190000802000982410410400401000000022000011000000040000000000000000000000000000012010000c00000000000180080024020000000000000000000000000000002012000c00400000000000180004024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c48040905000000000104a20a04800000000000000000000000000000006008c48925005000000020004a04000800000000000000000000000000000006000000900000000000020100000004000000000000000000000000000000900000020000000000004000000000000000000000000000000000000000100800020000000000000004000000000000000000000000000000000000000000000000000000000000000000000006c360109666269feb84c000948c4018828995432124f80000144a85930000d86c008160809a7530104cab8048d8000028004d3ddf4084b72825b94000000000032080004c30000c820000c00001aa400004c30190a02020800006c36d5e0a66c0d3abe8032000412010006ac6488df8d3757314963fd2ed001b6bb3006090186fbf8b46304c2012000a0ead9195947e305716879bd9b0000c820004800065aa4004020000000000884400065a848240900 ||| (0x110c800884c000020b082ac360064060100100000008800000000000000002609041561b01004001205800300b00000000000004160020020000000000000000000440000000000401000020b000000000000000000000000000196bf5e98f5faf4144226e75edf6c78df6ea2282d1141d580080c8200008236d6aff67eb3fab88a0b5fbb436fb7386c1601006a600246450556410000400041308a0bab020000a2682aaf4700600140001000020a000050400000000064220026110005500020bb0d801a0180c02c00004426000000000080080 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q8m3 : ℕ := (0x30080004832000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190400026090000000000906400020980000000000000000000000000000032080004c22000000000110c8000413000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061001015e2164120000057185901657a6120480032000004c000000000000c200202bcc2886010000a730b202caf4c20180002010000884400000000000000000000000000000000000000000000000000000000000000000000003000080af30a21904000290c0400b2bd1098640019040002611000000000061000015a2000320800057185901656a6120c80032080004c3200000000000000000000000000000000000000000000000000000000000000000000002b8c2c80b2b530982400008ae000002c000826000986400020980000000005798510141604130c8000595e880005020104c00110c80004130000000000000000000000000000000000000000000000000000000000000000000000043003081a43af57985800690ebc00068b0595e9857985901457a6130c8000860061034875eaf30b200d21d78000d160b2bc30af303202caf4c26190000000000000000000000000000000000000000000000000000000000000000 ||| ((0x841ffeb57ae706127fb6130ed77a6058b908161b00053ede05148940144a2803bf9721dce0c05f7f9a88c3efd38b1731472bdd00008340000000001a2c0010eac0d02810015e980b00041000040a0021578015fab8b04a04005bacc00abe1aac0400012ed869030bad10a94184090d800397cfa2922c601a051001dbfb73ca182b1fab41446076f96002812191eaa010ebc0d04890014e900118590af54a0024c800040006010c815204b0b214ecfb0e9f7383097dfc6a255f0df7000020d76c079987d7ef1430572ed7db4190400026110000000000886400020980000000000000000000000000000032080004c12000000000120c80004130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000982400020180000000000022000000800000000000000000000000000000110c80004010000000000004c000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057985901617a603008000595e880005820100c00110880004020000000000af30b202cad4c2409000032bd30000b0400090000019000002600000000000000000000000000000000000000000000000000000000000000000000001000000640000000000010040002611000000000000000000000000000000200000088 ||| ((0x55fdbd3b9dae8000104806157a0080c00000043000041a002153800004110887560630b21000000000002100000800030bbd00af5d84180d00008596c80120d30886c0000040000019000000000061f3e8bcbb7d168b440030f3dcfadddbdfced0510004361100134a6153a00006110c875e06b0b0144002018442c85790000c000000000010884004020107dfe657fef6ee77ba0043eb7780b06bb57b61a0003090042ab64101900056e3e2c040a4017abf08336368f1626628fd6fa60c08d440000800242600000834000000000182c0010e3c0c04890015e98080004200000100000440015e210005004004c22000ef65a61728308361b0002032000084c0000000000871f060244a00a75b800830b47aa7061277b6d20002080040a900101900000002000000000000600000030000408002155800000000000000000000002155800040200221300030b0d10830000190c000000800000200000000000c3efd3cb17314f2bdf4461e5fbed0815cfb7f6f700086c200000b0c0ad6000043008040a0021d7818006110c870602b0b205e0000000002180000c20030d875ca9c1849deeb4818786eb4080106eb61b6000612018102882032000bdd7c1a0814802d76e0276f3c432c5c813fad8539b1fbad000b0086c7ea400d060000000000b04000af4c018281000260001010ebc0c040a0015a980823e43060a40a00bf57 ||| ((0xe7f0418148c85585930c84c001beef643ed7e986c36000ef779017ebb64361b000642600098080000000002600caf080002c00080615e0690c5800068c0581a0600018000000040001067abaffbb0b4feb03f069be7d0d9fc5a1b0d06c0041041701a001617858100b00f3d3e06dfb615e586febedebf894f4fe3f0423c0c980b00020980800002018023c0d21e42bcc20000000430080184430000c020004800015e060002d9d01cdefe0d5f3fc348360801be5f0186c3400ced21817f16979fc7c0800004021b47e3c36cf24004830047ebec24f37800168e2027c2c886c24000403000190af10801904000000002110c0080610018040005781a42c8571019ca4106ed7d06ec3f85e60900015fee90dbcdd015200040feda2b9fcb42402d9d414fbff5ed87fb2003608001b572157bbc80ce521017ebe64361a0000423882980b2bc00982010441005781a4348178051c04104500006cc0585e1a4213bbebe9fd60fc0d27490013f9f4361a0c0021000245f4507d7e1a03000000586d1fdf8c33cbe0b675062dbb97c7cff0d0d2119c9f8b6fdbebe2c3bfbfa75eefe2cf77ba019f0b20bf73eaf7fb61806147b2058144c321300010ebc0c068b0015e980818590af57a602cc8002600061000855e002032000cf77a617ebf08361b00077b7d90bf7da61b0d800101900064260000000000c3c7d129f6f025128800418590 ||| ((0x6c2e984d82c1600034065eaf509a18320001800c060b0211086808846c060c260108007a8450dfd243f7fef17bbfc321b3418032754204c1211005a00020fad8108fd340433ac1efddd0df77f84dfd60c23d40800031d50c12fed03e977c261bfcf458008020002800011e0600000000000400002100000000000000000000000000b475050612d5b6d7e4820c8200ab83484de2f00238080009000009808000000b0006c2c880c2600001008011e060032110000400000100000000000010441005581a42c8579000000000860100308840020000000c0000220000065690c0c35d6adf6fe64182400055ebac2ef771004000002a8288864240000b6710136bf64361b0000098000065780110c80032100004c040000000000160680c580006cc0594e01804000d00006bc0d21034000000000002c000002928cecdc5b7fdf5f5fd9da4306fe2d2fbfcf81a00002900d000b2b8281800028161b0b67c369f6c02d1d410b45b5a9f5f92014144405800104c040008f034842400032602c0810c020006800005e0600018000000000001000001b7af97a0c25123d8fc106f97c047716868341a005785810120004030100002c02c84d81930d8440019eaf202fc2c082c0600098000002000000000000642bcc2980b2bc00986418443005781a42c8579015e060005800004c04000eb7f6bd06bb89361fe1877fbac2fbdfcbcf ||| ((0x2400003f410fd7b865ee0b0006bda687edbdeaf722824156800583ea60c23b010b05f865f87f09bd83400085f5ebfe1281aec6e092c3f868d85d9e980580400000041a0c0197a020001000000000030180000800000d120b03d3002008002c0dd7e611e6f672068200034020c0f50c0001000b47f161f4ff2c140b0005218190fa35b60b00800001401058308b0102c00120c800361b000000000000000100000060000000000000000000c000000000008101a020b00000000600cbf108137b040001000180d160423d0d010085a0d1b0fa3d360b008000d010583d004b0080000000004820000c00800000902c001b04000000000002000190c80026000000000003418000f50400030680cbd1e2134306000107e865fef709bfc16000d1a1ea1972a18260101803fa685e7fdeaf67706020dd01b71ee027b0680010b0211e90400219c802087f1a9b0fb21b60b0080000048b0581e38434065e80000000016000000d000005820100c2002c0f4405a3b2fdf8b61e6fd7d8680068041a1e211040640168b43d3ebf1433f1f81084307b9fde9fdbf8de580028068b0611e8687a042d1dcd87d3ed80586c00000041a0d0117a820000800000000000580000034000d160b03d708680c2c2d068fefc5a1fb7e865fc00b01a2c1807a9a1ea18b400251fdb07d3f868585a1abfcbaa0becfc092c00100b00000104b02116168b ||| ((0xc20000000000000000000000000c00020000000010400427e7efed6860ac6ebf3916c1847aa00008278a1806d8f8fec008068061e6ebfffd4fb7383095fef705bd5081341000041301001f3607eb4300730dbd436b5c258104008204d0ce54200108000000004000104d08f50000104000104bcb84a2e08010422810010000610000000210000478c03ca8000608068422fd601658300008e7c211708004200000004300004400058100008204400e54300308000000004000200000000000000000000000004200000000000005e3c25150000805040800c00010c000000104000034201e10000100c0c0107eb0072e08000673a100284000000000000080000a0000c08000201e20000e10010000000008600010000000000000000000008000610000000008008634065e8f509a18300008000d160b03d708680c2c2c0f4c06110c005804001f57cffb04d0f939834b0b47f5f9e5fdbd888ee007f2d1b0fb7c301a05800378ded87d9f5b0580400168fe6c2f9f6d86816000d86c001b0d80000000000200018088002400000000008341a022f4040002068042c1e8104004000007a821f882083c82400085a0d1fcbabc7fcec0c2c2d000907d0d1b05800000fc0c2c0ec12580400000b43d36024034c06010006c04000982c000000000032000984c00020000000680cbd4ea134302400127a8010886000 ||| ((0xf7f6bbddf45de8db7bf3c37ddffb777bef7bfd6c7cfe61b7fbbbebfdb461bef757bffddbffdabf7ef867bbfdec1b6eda3faf3faffc36fd7f0a2c0007ae12c0197a9a1eb84b0218018409a19e8197a9a026867a0002410f7a968be7435148a01006d409a7c30030ce743515bb20f6bcf09e705b9489d5b07b70d84b3b9dcb45eac03eb8600619ef847390001486ac03ea19303b1eb84b0218018401a18888600610000000008008608801e802002180000007b5cb40f1a1a8a4500803ef84f2e080186f3a188bd9b07b5a180f1badcb45eed82d1f7c2797dee522f5600f5c30010cf74200c8000a474601f56ed81db20800030800803950940c20020000000010c0042356016041003081342393f3b5b43430571fdbdddb20022d50000413c50c136c6cff20040341b1f37d7d7ea68814184af77b865ea8608a0800020980801dbfabf5a18239bedee1ab0400018000401eb8430610000000000008600001e384b020001800921961f54379704008339c04458000308000000308004374709f74000304f34379baf84bac180004fba18cf8400218000000218000260c03ab8200419af847b6100100000000086006100000000000000000000086006100000000080080f8a12c08000601c60222e00008400000008200009a180f8800008068209c7d5c21830400023dd0c014300000000000004000030600d54000104d34204e ||| ((0x65a8440086010082600088440002010000000002d4d018431d424120400308607a8010886430442660300650884098442200b0000d184b03d5ea680c0000000000000000000000000000000000000000000000000000000000000c2581ea00c22190cf5093d4001143000041300002c0003461200f47a18020b5340650c750984832000c8000013000000000001a00008388803219040000000000000000000000000000000000000000000000000000000000000000d0401943210261308800220000008000000000002800021ea000886400001a0a032867a84c2619000201000088440000000005000043c4d0110c8200000000000000000000000000000000000000000000000000000000000000000020080196a130906400100000026000000000001000010b5300643208004800048c2581eaf4340249000003d400110c800000000002c000341a00008000000000000000000000000000000000000000000000000000000000000020000a309007aad4c019100000084000002200000000000b0000c068000204000042d4c0190c02000080000022000000000000000000680000010000000000000000000000000000000000000000000000000000000000000000000000000340004420000000000000000000000000000000008000000400001fddeda3e7 ||| ((0x4adb1fa827ab4032cd6c130d8d86834000d4b2202c8001028240005a373adbcb63d7edf5d1373bb13361b1aaf57aa0098000000000003200000d4a6064480026282c8d50c820004c00021aa4c0806498d506000c8d5322013dfdef85250bd5bbf5a0df6e8617a6c6c361a00008b17054432283012080353ffd7923f7eba0fbe8a98dd88800d840323d7001126044880022202c880c175626a0b235600a0814443000221303280eac4c00010186498d589b17041367f7e29b9dfe0beff70cb3e360c7ef75aaff68009204a8020886433d42695240050c750984c3200900009104101d5ea680c0000000000000000000000000000000000000000000000000000000000000000806800c22180cb5090d05019433d426130c800400014612c0f45a1a02100005000000c221000e5a00008184b0355ea680c800000080002c160001a00000000000000000000000000000000000000000000000000000000000000000120004030984303d240002461200f17a9803000000020000b01800020100005184303d56a08048a000087a98032190400000000058000603400010000000000000000000000000000000000000000000000000000000000000000001001240b51a0a03220000216a00088640000000000120001a0500004211ea130001804020980000190000026000000000f53406404250984c3200000000000000000000 ||| ((0x15500ff6eb41fa6c68340a0002200088000000040000028288d510000c80010201aa4c0c19000484010000192634018002034080004bb75b0141626100d000361b0004c1200000000002655c1756c8a0814020082ebfdf41f5fbc0045a26afffae647efc540774000088d580000c8001028000a0c140040a0800000082ea44d41646a801408000024261126354045540009afd7016d76a005120026df6c255fad84034000d4e6ffcc86c7ea80ead040049ac206afd4008240191bad8001b090006800101646a88000640008100004060800205000000004035420203234000800000c82c86a9b1b0806000104c768281ead00020000d06400080d80000000007f577aefdb63d4ee050025034de7a777fea22bb41b8df0c1b1fad86816000d5a6064c80026280c8d04175626a0b235400a04004c32006a930308068001beed6c3f4d8d86816000f66fb616ef96c201a0006c36000d86c000000000356dfd7b21f7eb2082c8941d7ebc81ebf58008b44446ec64006c26080ead04171626a0b23560020c1001050200283050000000001300001ab1100208000320f3dabedffa08ced04179faea0f9fd400a2403559e18323f5b08068000304c6ad3000646ad9140946e7fac86c7ee83ebf7263f7ba00361a0c8fd68000004c0000000000019101646ac8000640008040d5a6064c80026280c8d000000120800130224c680499bdf ||| ((0x58b0024090c8d5d03562682b030541a0c140032000990000c168c0d044c0cb54004030191a2800000000000000000000000000000000000000000000000000000000000000446ae82006010081410022065ab002018040d19040098440000000003208000d1c0400802000282004800b4600002018182a080120c8000000000601000000000000000000000000000000000000000000000000000000000000000035701001200000a08013032d58012048646a882004c32000000000190400008800004000001010004065ab002018088d1d0400984400000000032080000000000000000000000000000000000000000000000000000000000000203010010080000000001ab134158182a0d060a00646a60200601008141000020a0000400000000003460682a000100a0c100088d1d0400802010282000000000000000000000000000000000000000000000000000000000000000008080000400000000004468e8200401008140000019000000000000200000000000000000000000000c140400000000200000020000000000000400008931aa440019100644020a22d750511ea0040201aadd6c190d8d840340000000110000000000000000001400000080000000200c8d01000080000000000080c00000480010000026ab4100646800100000836000d02400000000035688a032000402000001ad196bad698f551 ||| ((0xb020020800000000022000000800000d00c10ddaac44af008004020000611000d480400000000060260009000001004064bd0d8083200000004010942e46028048000000000000000000000000000006410000980400000000020190000826000000000000000000000000000000000000000000000000000000000000022114151088a0c060200110004c88196ae022682a6065ab0026190c8d5d000026020035701004140032000993032d5eac4d04080cb54004c32111aa800000000000000000000000000000000000000000000000000000000000000828000141000000000000180004d588a0b0502001060482b235741a0c1400040200203010000000001300009a3034060a040062c4d046468e8040820000000000000000000000000000000000000000000000000000000000000000020a0000504000000003162682b234741a0c100080c4d0400c8201028200000100000808000000000884d054060a83018280001ab808018040005040000000000000000000000000000000000000000000000000000000000000013032958003008646ae8200000c800100c00044ab0004130000000000986404065a9002409088d5d002000190000090440cb540008260000000001108000000000000000000000000000000000000000000000000000000000000018b13414912300d060a00090004c900148f562682a002 ||| ((0x180880024020004030116e530045682c0000100c251b9124a15a00000000000000000000000000000080000032000000000000c020001208800361b04277bb196bd5e321b27d313b7daad5e1b084af7600041611141750006c36016cd6e265786c4cbf0da8dfe1b0082c0032d6afd216b7daac8a0a000000000130c80004130004c32196ad30260282800041300203aa000000036dfebf67fff5ebbdf45df8db37fbddb63ffaf75eef5bff6c5aff7eba2fb86dbddfe1be7f3dbfbddfbfdebefe7fb6c3bdde1bdeda37bf3f6fefdf45770004c32196ad302682ea865ab4c2618000d5d05902682eab5741644100100000d84c109deac45af028cb7ebb4c5edb0ab7f82c2139dd80010584c5add6001a0d865bf5d8997e0b132f436ab7d860020b000c250bd4c5e5f6ab7686c000000000641000098440019040209000089561800090641095a604505550000000000c8440013010001601043769b192bc16001004800084c00202ab000000000080c80022010006812192ec36020580000201a04352bb110141600000000000000000000000000000130c800040100000000000044000001000240208b5705024140016cea0f77ffe5ebfde45184a31a98f4faf5745a28004024192635626d481469284eefff2fb5fbb41620004a37368feeb680ed0000000001108800040200048121968d302682aac00001208a0ba ||| (0x32130004c040005804329fe6c4dbf478006816080a6763297eb80000000002032000c84c001a0584dbb5d8115e0b0008068329cefc4dad5f0000000000000000000000000000006410000986400000000026190000820000900826d5c040905000582883ddeed91afd7d046928c6eeefbebd7fb68800100900490d189b53051a4a333b3fcb635ffd758800128dada3f3bdb47b00000000006400000980000180402098000cb5688000806032d4a604d04d00000000000980000020000034010ca7688136bc02001009020299588a5b050 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q8m7 : ℕ := (0x8b4017ebf083bfff2f5fefe2c7f3f820c2af442b42c106426000cf30a217eaf0836190007fbbd90ff5da61b0d80032110004c040000000001deffd7afd7f166c3fd20efe7d85ffbbd7bfdfec830abd90ad0b2619098000875f060145a00af5f840c3efd7abf771677bfc30003000042af00101900077bbd30bf5d841b0d8003bdf6c85db0d30d86c00080c80032130000000000ef57fff7a16dff617ef777effdfbd896fffebfbf8860daf0200028ad0b260c3efd7ebf7f16f7bfe7e61f7dbfdfbb9fdbefe0d00082c221836bcc2af2433ec3ef7feaf7eff77b61dfebffaef06fb7fbecb06157b215a124c321300067fbe43bddfc1bfeffd3986c30076ebe43eff7985dbafb08b029ad7eafd909fd7c1a2d16802ff7e1677fbc43bfdf81afe5806bbffdaf5eefe2cff7f8601641c7a7f5f166fbbd30cff7d857ffbd7bfdfe486fbbd90fd5fa61b0d8003bddf21dfafe0dd07ba88c361802bfd721f7bbec2eff7585fbbfd7bfdfec057efa0d168b4017ebf8b3bfdd21dfeee0dffff8bcc1a4572bf7d1677bf930dff7ebd7fbb8b3fdfe9057faec212c1aad7efb643bdfcc85fbed30d86c001beeff3ff57fb7e83dd44eff7d877bbbf7ffdfe67f6efbdf2c0a6f7fabffbb3fddbfdfefe2dff7f8dfdffe37efff63fbf9601a60d23bbdbbedffbffc7f059079f9ff5effbeeffba7fd7ef8960d77bffd9fd9feeffaf777ff7fbfdb0 ||| ((0x11e61200595e884c32000c820001308800000000077bbec2bf7febdb0ff60082c300036be42af77901deee202fd7ec86c36000fff76bd7fbd8b3fdfe9857fbac216dfebd7eff243b968c85fbf930d86c0011e61640595e984c32000065780000120004130004c32000104c00000000033cc3efdfabfffd877bdd5fefb0c5b7fafdfbfedeffd77bd7b16dfbfd7ed867d83dfbff7efffeefbfaffdd6f8b6fe7f3fbf835dda47f2ff7dff7fbf8b001001040d21d7a3cc2c8034875e00014582caf0c23cc0c80b2bd3098640019fafb0afe2daf7fafd806180c015f0690bbd5e405781800140000130100033fffaf5defe2cff7fa61dfef30bff7eaf7fb609061573215e164c32130000db3d90df5fa61b0d80033dde405fafd90d86c00190980026020000000000eff7d85ffbfd3bddee8030d0600afd7d85deef201855c405785910c84c000c3eed7aaf7f1677bfd2061f75855fffd7bbdfec80008080615722080c80033dfec85fbfd30d86c0015eef2005976884c360004064001109800000000067effcfbf8b6dfeeb7d13bf5f61dfc5b5fffdfb9c4306d78120016578592041f77bfdfbfdffbffef730fb9dfafdfbffded83f800406010c1b5e615732016cfefa7f7fff6fbfda08ffffbc2dbbdfafdfed820ab990af0b2619098003ff5faf5ec5a2cff5fa61df8fb0af62daf7fafc90ad0b220080008260200057ebe2c12 ||| ((0xcaf002219000642200098080000000003bdfcc85dbf530d86c0015eee200597e884c36000404000110980000000004c32000104c00000000000110000004000000000000000000000000000000dfd7fbd7f16dfbfc7ed057ebec2168b6bd7ebf642bc2c880b0002098080019feeffaff7fff7fbfdb0afff7bc2dbfdfaddfe583029190af0b26190980002c82c80b2bd3098640002caf440002c100826000884400020100000000007788590bf03261b088003b95e405f85910d84c00130000004000000000000ef30a2176af0836190007fbbc90ff5f860a0580032110004c04000000000080000032000000000000c8200013088000000000000000000000000000003fddec87fafd30d82c001dcef202fd7ec86c36000c84c001301000000000077bbd30bb5f841b0d8003bdfec85fbfd30d86c00080c80032130000000000c82000130c80000000004c32000104c000000000000000000000000000001de21f7afc0dbf6c0bdb0ffd7fbd7f16dfbfd7e58578193014000413010003bec3ef7febf7eff77961dfefbfaff7f7f3b9fc1061573215e164c32130002080080af10b219040002bcc2c80b2ad30986400190000026000000000000cfb0d85ffafd7bfddec83058600afd7d85deef203bd5e405e85910d84c0019f61d7aff5b167fbbc30eff7d857fff979fcfe087fbb990ff5fa61b0d80000400404798510c820 ||| ((0xd8000008000002200000000019040002611000000000088640002080000000000000000000000000000003bec3ef7eebf7eff37b41dfefffaf777ff7fbfdb06157b2058144c321300030d875eafd7c59deef4c187dfef57fef7ee77f9600061201855e88203200061001015e6144320800057985901241a6130c800100800044220000000001df61d7af75f167fbbd20eef7d857bffd7bfdfec87ebbd906c5ea61b0d8002be43060b41200bf57841ffef57aff7e167fb6030ef77a617abf08361b0002080000af108019040002bcc2c80b2ad30986400190400026190000000000fff7e9d7fbf8b3ddee80577bec216ddebd7eff603bdfec85ebfd30d86c0015faf8b05a29005fafc20afffebc2dbb8b2fdfe9830bb910af5f84190d8002bcc2880b2ac2098640002cab44000041008260008864000209800000000077d87cfbdf7edfeee7d12ffdfef8a6ef7fbfffbdddbefff8b17bfd7ebfda0efb0ebf7faf8b7ffdeb757fbdff16ddaff7ed83f987ddef56fff7eef7fb6003003081a43af57985800690ebc000209059569857985901455a6130c80033d5e405f85910d84c000c221002bc0c006422000880000020000000000006fbbd90fb5ea61b0d8003bdde405fafd90d06c00190980026020000000000082000130880000000004432000104c000000000000000000000000000001deef202fd7ec86c16000213080 ||| ((0x5810800c204400f4ded81dbf3c239ddee500bd4001141000041300002d0003434200f17c980122800021ea000886400000000000000000000000000000003000000080000069005ae1800865ba10068400000000000008000090000c18000211ea0008ffbbd90ff5fa61b0d8003bd9e405fafd90d86c00190980026020000000000ef77a617ebd08361b00077bfd90bf7fa61a0d8001019000642600000000019040002619000000000098640002098000000000000000000000000000003bdfec05fbfd20d0280015ecf200597e884c360004064001109800000000030bbd10af5e84190d800085dec8032fd30886c000004000001900000000008864000209800000000000260000008000000000000000000000000000001dfeffbaff7ff77b9dd00affffbc2dbfdfafdfed030abd90ad0b261909800187dfef57fff7eef7fb4043ef7781b7ebf53b61b0003010042af64101900047985901657a6130c8000195e980004820104c00000c80000130000000000ef30a217aaf0836190007f33d90fd5fa61b0d8003211000040400000000015e21000580c004c22000ef77a617ebf08341b0002032000884c000000000100000044000000000001904000261900000000000000000000000000000077bbd30bf5f841b058003b9bec85fbed30d86c00080c8003213000000000021578000c1600221300030bbd10af5d8419 ||| ((0xd7fa6876c800068c2581eaf534024d000043d400110c800000000002c000341a000081a48251b7c27d77ef576ed600f5c30010cf74204e5000b47d601f57ed81f9f5ffbf705f77bbddfe1b342d432f14304c3213007e7faff685cdf6fb7f8690cf5088010c020104c00110880004020000000007a9a032827a84c2619006d7ea68c3619eaf77b861ea8608a1800020980801fffabf3e7867b3f9ec10fabd7ff86437ddee1377d8308f5c20010cf54304ffb60fefcf09f7ffbd5fd84b03d4018403219ea137a8002286000082600005000068c2401eaf530063ef84fae180186fba19ed84002180000002180002fac03e98600619ed84587fdeafdf9a19eeff0982dea8409a0800020980801f9b03f5a10079bedea1b7a98032864204c2611000440000010000000000009000043c400110c80001b5c21830c00423dd0c11430000000000000400007d600f5c10010cf74204b7bfd7ffcfeeff7fbfc16687a865e286098642600fcda1fad8f8bcdf6fd0dad4d019433d426130c80032000004c000000000006800021e2600c86410001b6d57bb7c33dd7ef70dad50813430000413010017b607ebcf08f70dbd435fdb07b7ef84f3fbdca45b0401ab8400219ea8401da00168f8c03eafdb03b6c0003461200757a980126000001080000044000000000016000180d000046d601f5c30030cf7c239f08004200000004300004600 ||| ((0x7ed57efdd0cf77f84c34f54204d0c000104c0400fed81f9f7c23d9fcf4084a3fafdfaffdeefd7f86c0068041a1ea11040640168b43d7e3f5433f5fa125a9a032867884c261900020100008844000000000d000043d4d0110c8200034ceaff6ff77fafdfe1a143d432f54304c3213006f6d0fcfffd5ecfe7e042d068fefd5ebff7e865de00b0122c1847a9a1ea19b4002d1fdb07d7fa687e5800068c2581eaf534064d000043d400110c800000000002c000341a00008ded83fbf7c27dffef57f58200f5820010cf54204ad000b47d601f47e58161bd343f7fef57bbfc320b3418032f54204c3211005a00060f8d8108fd340445000043d4c0190c8200008000002200000000000000000068000001000000d200bddbe11eebf7a86d6a00088180002098000128001a3eb007abf4c018dbff7fb86fbfdfeeff77ff77adffbfddfeff7f86ffb68fefcefbf77fff5fd84b03d4018443219ea137a9a032867a84c2619005800068c2581eaf53406069bd9461beff55bffdf9bffabf7ef867bbfdee1a5eda3f8f7faff834fc587d4d1edc33d7cee704917fb20eefdf09f7ffbd5df68005a3eb60febf4d1ec80002c00080613086072d800068c2401eaf530064000000400016030000d1b5b07f70d84fbbddebeefac03eb8600619ef847b1a001687ac03e818302c37a68f6fddebef778248bfdb03f7ef847bbfdea0bb4002d1f9b07 ||| ((0xf7fbbdc36feb47f5bbf5ffbddfaff0d7f6d1f4fbdd70dfe7e2c309607a8030086433d424f5340650cf50980c3200b0000d184b03d1e868080db7bbcc37dfedb67f2c37bfd7f7dfeefe7f3f821bcb46c3edfcd82c360007a821fa8608bdc2600055a0d1ddfabd7fefd0cbfad000b47d4d1f47e0216100005800000c221000f4b0000d184b03d5ea680c000000080002c160000836a68fe619ebf67b06161fdb07f2ef84fb7f9e8b0b400241f4b06c16020002f410fd7b865ee1b0002ffa687effdeaf77f864376800583ea60c23f410f490000d184303d5ea080c9a000087a9803209040000000005800060340001034146f76ef5ffafc32feded81fb77c23ddfef50d4a00168fed83e9fc342c2c0fd7ee11eef77a86c340034020c0f50c8203200b47f5f9f1bfbd9f8fe08211ea130021804020980000190000026000000000f5340610cf5090483000daf7df986fbbd9ecfe081a1ea187aa18241809003f9fc587dbecb0582c000600cbf508137b844001a00180d160423d4d0110c5a0d1fcfabd7fcfc0c2c308607a8010886430442460300650884098442200b0000d184b03d1e868087d5ebfec321becf6092c2c1847a61000867a21821fcb06c3ed84d86c160007e865fef709bfc36000d9a1ea197aa18261909803fa687efeceaf77f86434f5340650cf50984c32000c8000013000000000001a000087a980321904003 ||| ((0xd1a1ea197aa18260909803fbfd7f7cfeefe7f3f821fdeada3ef86fa7f9ecb0b0611e98400219e886087f3edb0f961b60b0d8000d0117ebd404f70c8001400005820000c218000f4b43d7f9f1437d9f812587d5ebffc321aeef709bfac1847ae1000867aa1825ddb07f3ef84fb7f9e8b0faa1be98600619ec0258400018400000018400203e984d861801805820000fd09bf5e6027b86c000bb0211eb8000219ea0209fe5ebff6820be6fb09bfbfef57efdd0cf77f84c36f54204d0c000100c0400eed81fbf3c23ddfef50d7d50960c300308f7013d308004200000004300005f7c27d30400c37d90cb0b47f7fbf9fbfdffaff77802c068b0611ea687a866d1fdfab43e7827cffdedfdfebffeff33fbfdfe1b343d432f54304c3213007f6d0fdfdfd5eeff7e86b7bd7fefdf0df77ffddfd60c23d70800433d50c127efd7fcf3c37d834f6585a1ebedfaa1bceed019140100b04000184b0211cb68b07f7e384fbbf5ebeefed83fbf7c05dffef577d8200f5c20010cf54204ed000b47d601f57ed81f9f5c27df0c00c33dd0de6800030800000010800433d601f4430030c12422c3faf5f7fcd0de77780c8b60c23d70000433d50c03fcd83ead0c060bf6f573ff6c0fdfbe11eeff7a82dea0008a180002098000168001a3e3007abf4c019dbe13eb860061bee8673e1000860000000860000beb00fae0801867be11edb57efff0c ||| ((0x4367bb196bd5e00110c800884c00203aa004140000a08000000006ac4d056468e83418280111a9a08019040205040026d4c1756c8a0c168200dfef7dffbf9fbfdfef22ee6d1ad6c7e7d7ebf6d1400260208b4705024140036dbebf6786f1ebfcf45196b75e98f1faf5745a200000000000000000000001ab808018040005040000440000000000008000000900800d5c040105000cb7aaf4c7cdd6ab778042128d4801b0c8447a48200000000022000000800000d84c10c168c45a7028006022002411000d5c07fafffefddfff77f86ddd68deff7fbf7fbff5fefefeff7edf3fbe19fcfed87dffbfdc37cfeff77fbfbfbfd7ffdfeeff77bfc35fdb47f3effdfb3fbf8b0deff6d1f7fbff1fcfed87f7effcfbe1becfefb2c1fdfcd83fbedb0082c000fd0cbbdee137782c0000b42d7fbf5437ddfa13777f4d1fcffbd7ecfe0c283ea68fee19e3f77b865ddfdb07f7ef84fbffdeafea4002d1f5b07f1f868d87fdebfcfba1becfe09283eb84fb41801867b21b60fcb06c1ed84d804160007f865daff09b9c160000ff5ebfffba1beeff09bbffa68fafcdeb867f865cdfd347f7eef5ffbfc32effed81fbf7c23dddef50dd200168fed83ebfd343f37af5b47dd0df57f84dd9f7c27d60c00c37dd0cf6fed83f9f7c27d9fcf4d85a1fbfdf8bdffefd0dbf801203458308f5343d43168feff1b1f3f97e1fcb0faffdfb86fb9ddeeff ||| ((0x40800d58920ac8d5d0683050009b5305d1b228305a08037e34d7fff77ebf7ebe8b9d947b7f7f9f7fbfdb44000980826d5c040905000d86dabddecd91afd7d006dbdd76efffead77ba00000200001010000000001109a0a88d5d060305000035301001208000a080000240208b5705024140026deebf57fff5c17de45084a35a98fcfaf57eda28000000000980000020000036110cb6688136be02001a09821bbd588b5f04080cb56004c32111aba08400032000413088192ac00104c0000000002219032dfefd21fbbdeaffeefd58d97ec8ddbec82af05a6377fb00361b0c8f5be800361b04377bb196bf5c321b6fd31b3fdeaf5efe086af7400643611140d06ac4d05646ae83418280064001326065abd589a0a98196ac0098643235740dfeffdff3fddbfdfefa2efc6dbffdedff7efdfbbfb7bddfb63f7fbfdfbfdc36dfebf77f7f5ebfdf44df8db77f3c1343ffa7f56ef5ffe6c78ff5eaa268001ab808019040005040098196ac00906432356410026190000000000c8200cb7faf4c7efd7abf791757bf7fb23e6fb20bbc1698fceec00d86c323f6eb000d84c10d9eac45af828cb6fbb48609a1abfbbac21bbdd801a0d84c7afd400110000088000020200080cb16004c32111ab20801308800000000064100003213041312b116ac0a32dfafd31fb7daadfe0b086e776006c36131eb758000000000c844001301000361b ||| ((0xa36fdfef7deef76c06dbfdf6fff7fadf7bb41bfdffebf7f36c7bbddb0df7bb61faf76c34100000cb7faf4c7efd7ab77d1757bfffb23f7fba0fbdde98fdeec00586c323f7ea136ff7fabfdffe0bef77c17deafa0fbdd6002280757bd1b323f7bba0fbd5c000b0d865bfdd89b7fae136ff77abf9b620bef750cb7fbe4c7eff5aaf76c000321304131ab116ae0a30dfe7d31fbfdeaffeef086ef76006c36131ebf500020320800130224c2ac4dbb5feadb0fb02bac1632dcefd30d8fdeafd6fe000000000080c80022130006c36196ef7e26d7af800261b04357ba114134026d5c1756c8a0c168200deeff9ffbfdfbfdfefa2eeffbaf6c7efd7ebf7d106498d5a6000c8d5b2283bffcefff6d8fdfbff6efdeca069fb6c6efffe9d70006426192635626d5c106dbfdfcffe7fbdffbfdc36d6efb77ebff6ba89a0000980800d5c040105000cb7faf4c7efd7abf791421b9d5801b0c8447ae8200180986498d589b5605136f57fabfdbfc0aef058c250344c7e777abfeabc00000000064260009808001b0d865b7dd89b7eaf000d06c10ddeec65afd70004c04006ae02008280064000326065abd589a0a10196ac0018642235740000c84c324c6ac4dab828986dbfd5eefff05d7bbc65bddfa63f7fbd5fffdc00000000032130004c04000d86c32dfeec4dbfd70006c36086ef7432d7680080400406020000000002600013562680c1 ||| ((0xaf57ba0000808000040000000000446ae82006010081410000190000000000002000045ab82a21914180d0401abffebd91f3f5d07de454c6e444006c22191eb808000c040068e02008280065b7d784305e3d5f9e8a10ddeac00d064223d740000c84c324c6ac4dab820986d9fd5eefff05d7fb865bfdf262f7fad57fb4000080c800004c00111aa026af5f01647ac01412209b73bed5b63f504f56800000000002032000c840001b0d84dbbdd0135da0000d86032dd6c041a00009b5705d5b228305208037e36c7fff77ebf7ebe89bfdefbbf7fbf77bbdd001926356900032356c8a06bf73fff5b63f745f5fbb7b68de7edb1faf77e34000190986498d509b55001b6ff753bfdb635dfed00db79b0df7eb61b0d000000260208b5705020140026dfebf57fff5c17df45196f75e98bdfaf57efa20006026112635604d5c1409add7c17d7eb005148a24946f757f9ffc17dbee000000000190880026020006c32116ed3004d7ea800341b0cb7fba136fb4032dfefd31fbfdeafffeed48db7ec8ddfee83af7726377fa00161b0c8f56c04dbbdfe8db1fb82faddd05d7bbe83eb778008a00d5fff7cc8fdfea81ee500002c36196ef7c26d76c04dbfdf6affffa827b94032d76c131ead86820000dfeffdffbfdfbfdeefa26f46dbffdefff7efdffbbf7bfdf363f7fafd7bb41bffdeffe6d8fdfbff7eef7eff7feffdfee8bef776ff7 ||| ((0x36ae0bab645060b41004175fefa0fafde00a2d1717fdd7b23f7eba0fbe88001301045ab828120a00136ff5f2bfbfae0befa20cb7fae4c7efd5aaf74013032d580130c8646ae8000000c800104c00045aa000413000000000098406af77ff64362f741f5fba0226d790357eb0041488c8ddee800d86c103d5a01967f7c98fdfeb55fed06ac6dbe646cff540d768131bad8001b0904068001ab1341591aba0d040a00180004c98196af56268226065aa0026190c8d5403ffbbd7fedb16bf7fae89af1b6ffd7b3ffd175feecdefc6cd8fdeebd5fed06ff7feefdfcfddeef74037e36df7cf0df2f76db41fadf6c1b1f2d86c34000446ae82006410080410022065ab002419040d5d0400984400000000032081abffebd91fbf5d07df45a0ebf5e40f1fac014522a237632003613040f5ea8659fd7a63e7ebd5fbe89abdbffd8182f9d07cfee4c7ef74006836191fad00035701003208000a08013032d580130c8646ae82004c32000000000190401926356980012356c8a0eaf77ff64363f741f5bbd31fbdd801b0d8647efd400090982098d588b5704196ff7e98f9fef57fff704377ba00361b098f568203010010080000000001a91341591a3a0d060a00646ae0200641008141006ad910164000814120003ffbbd7feda1ebf7fae8bbbdc899b0d8d5fafd704136ae0bab605060b41006ff6fefb9e0bcfeff3d1377ffd7363e7e ||| (0x22114151088a0c060200110004c88196ae02268226065aa0026190c8d54004498d5a2000c880b228105116be8288f58020344d5eeffcc86c7ea81ead00006426192635426d54004c36df6af77fe826bb4032df6c131fad86836000828000141000000000000980004d588a0b05020035626823235740a041001ab445059000205048000d78cb5feb4c7ae8baba277f73aefdb63d5eef54004dab826ad91408250001bf1b6baffb3f57bb5d00df6fb41fafd68341a0000020a0000504000000003562682b235741a0c140088d5d0400c82010282001 <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q8m15 : ℕ := (0x7dceef77f86dfebf0dbcdee1b0586c01fbfebfda1fb7dbedfe1a1b6ff7bb3fbfff7fff7f6ff6efff9e19eeff7b86b77ffff363e7fafd7b961ffdffbfe7f7f7fbddf45de8db7ff3c37dfffb777fef7bff6c7cff7fbfffbbeffdffe1bef77fbffddfffdabffef867bbfdee1beeda3fbf3faffffffd7f6ffeffffbe1beffffbfbbef86fbe180182fbe19edfffaffbe786fb7fbcdb0ddfffded8f9fafd6ef22fef6eff68609e6fb7b82db1f9fd800a0d86c7edd7bffebffe7f77fbfdfe0b7fbd436f34304c161300766d0fd6c7c5f6fb7e86c6db7deecf0df7dffdddfb7c33df0400413dd0c13ddfd7fed0c17cff7f77f0cb7faf4c7efd7abf791773bf6fb63e6fb7dbfc1698fcfec00d86c363f6eb1b6f57fb3fd9fd7eff05afdfa1b7dbdc361b0d80373687eb63f2fb7dbf436001b0d865b7df8db7eaf1b6dd7fb3c33dd7ef70d8cb7bbf4c7cff6bbf7bfb5feda2fafcf45a2d1401fddaf3fe786f3fbfce45fcda3dad8f8fafd7eda2ef6d1edfbfc6dfeff6917fb607efdf08f77fbd41768005a3f360feff6d0ed1b6d75fb7c379f5fe7a2edf09f7c30030df7c339f7b60fefcf09f77ff97dc22d6c1511e3a0c068a00ddfd5ded0c138dd6e700a62d1e90034190c8f4904692856eefeaef57bb402bd30065e6840986c220094000d0d8b03e5f2680480068261961b4e26d38146d845be0800865ba180630906f52180f9eefeaef ||| ((0xd7c34dfaff7ff77fafdfe1a1b6f77dbbffffb7dee586f7fbeffffefdfef77d16d1fdeeff7effffeffddffdb47f7f7fdffffffbeededa3fbf36c7effff977ff6d0fdfffc5feff7e86ed000947f6d1fdfeda1f836deeff7ff3ffeffffeedefd7ff77c37dffff77f6f6d1fcfffd7fdfef66c06dbdd7eefffefd7bbc8bbdfebfff7f77fbfdfe0bdcda3fad8fcfcff7fd778d250bddffe5febf7e82d7a680cbfdea1b058640128000a3f3687ebf4d019000506c36dbefc6dbf578db6abf9be19eebf7b86c6928deeefebffdfff5fc36dfebf67fff7ebfdf45df8db3ffbdffffffbf77eef7bff6c5eff7fbfffb86dbddfe1be7f7dbffddfbfdebffefff7fbbdfe1bdeda3fbf3feffffffd7f0006c341b6ff7e36dfeb86dbfdfeffefffdfffdfc36deefb77ffff2fbfdb0d7eb68be7f7d168a45006fc698fffedfdfefd7d17fb28f6feffbeff7fb689b5b47b70df1f3f9fdb45feca3fbf7faffffffd77d200168fada3fbfdb47b06dbdd7edfefefd7fbe89bfdafffef86f9fffefeededa3f9fffaff9fdfcd009b5b05d5fbe8b05228037fbdf7fefefeff7fbc8bb9b47b5b179f5fafdb451a4a35bb7fefbf5fed22ef6d0fdfffd5feef7e82e1000b47e6d1fdfeda1da001a0906db7d789b5f051b6d77fb7c37cf7ff7778d251bdddfd7ffbffefbb77bfffb43f7fbfdffddfb91b2fdb1b37dbed7e1b6c6eff6002c361b1fb7d6dffeffc1 ||| ((0xfffffffffefff77f6d1fcffff7fdfe7e6836b68fee09a1f3fbbe7ddfdb47f7eff9fffbffafeb4002d1f5b47f3f968d80db7bbedbfeffdbe7f6837ffdff5ffeffaff7fb61bcb46c3fdfcd86c360001b2f75fbf7ffbd5e0b22efffbfffffffffef7fbbf7b68fefeefbf7ffbf7dc34946f76ff9ffebdfaefd6da1fbeffebfc8aed05ca00168feda3fbedb43f000341b0db7fbf1b2ff5c36deefe7ff7fdebffefe1a4a379bffeffb7dfcd86f7fffff9fffffff7fbfad1bd7efe7feff76bfc35f9ffff9b17bfd7ebfcb0dbffdff86f9bddceff0d3b5fe1b73bfc360105803fffd7f7cffefe773f82036cfefb6fffff6fbfcb0deffdfdfffbbf9dcfe086fbfdb0fd7fb61b0d0003fafffffddffff7f86ddd68deff7fbf7ffff5fefefeff7fdfbffffbfcfed87dffbffc37cfeff77fbfbfbfd7ffdfeeff77bfc35fdb46f3effdff7fbf8b0dfffffdf7fbffbfcfed87f7effefbe1be5fefb2c3fdfcd87fbedb0d868001bf7fffff6ffffbfc36effeffdfffbfbbfddeff0dfeffbff6c5eff7fb7fbfb7ffd7ffdffeff77bfc36ef7e86ddef70d8041600feda17bfbfebfddefd0d0db3fbfdffdfffbf7fbfb7ff77ffdf0cf377bdc35bffeffbf7f7ff7fbfcb01a6ff7fbbfdfff7fff77ca3faddfcffdfefd7f86f73fdffb63f7f3fdffdfc36dcaff66d87dafdf61b5ebf436ff7d86c161b006f6d0fdfdfe5feff7e86800161b0db77bf1b6f ||| ((0xffbbfbbffddf7efeffeff7fb61fffbffbef86fb7f9eda0fae1bed860061bed86d87fbedb0f961b61b0d8003f6fff7b61e7eb7582c8bf9dbffda182f9fadeeef6c7eff60068361b0fbf57fffffffdfdfffef7fbbfdff77ff8f0cf722b9c17dbfeefdb1f3fdfaffefedff5ffbf3c37dffef7f77df0df7c10030de7c33dbf7f7ff34305f2fd7db61b9fffbdb1fbf5fafdf45b46f7fad8f9feff3ff77b63f7fb00361a0d8fdfab7ffbfffedb17bfffeddffdffbfff7f37fbbdfe1bfdff7fed8fdfeff7ff7f0db3fbfddfcfffbffffbb7bf7fffcf0df7fffddfdbbffff9b1f3fd3ebfdb0f6fbe8bebf1d168a45005a36bedf8e1bcfedf3d17f3fdf7b63e7ebf5fbe89fffcfbff6d0b5fbfd745fefd7fff7c17dffff777ff6d1bdfdfc7fffffefbb7ff7f7fdf05e7f7f9e89f5c37de0c00c37df0de6fffd7fdf3c37d9fdf6d06afdf456478e834122803f3f7f7b4305e3f5f9c8ad8fcfac00d060323d741dfff7dffbf9fbfdfef22fffeafff9e19eeef7b82ff368deb63e3fbfdff5de36cbebf6786f3ebfcf45dbe1bef020061bef8673eefebff6860be7fbfbfb86dbfdfedff7ffdfbffddbddff7ffffffffbffefedfff7fdfbbffdbfdfed80db73bfc1343e7a7fdbfb5ffd7ff9ff6ff22bbc15bdb47f3eff9ff7bbf8b0000d86c36ddef86dbed80db7fbedfffffdaeff2c06dbcd86fbfdb0d86c001bf7efbfeefbf7bbc1644feef7b ||| ((0xeffbf7f7ff7fbdda0116be0a88f5d060145006efffcf6c7cfd7ebf791531f9f5800b0c8647ae8236deebf77ffb7ebfde45dfff5fffbfbbfdfefe05e66d1fd6c7e7f7fbfebbc0016130cb6faf136be0a36dbefe6786fbeffeeef196f77e98f9fef77fff76ff7feffdfefdfef77d137a36dffef7ffff7effddfbdfff9b1fbf97ebfda0dffeffff36c7efdffbf77bf7ffff7fefff45f7bbbfffdff7eff7fef77fb6036dfef37ffbff6fbfda0dfefffdfffbffbddfed86fbfdb0fd7fb60b0d8003deafa2fbdd7452280401bd1b6bfffb7f7fbd5f44ffef7ddfbfffbbdcee807fff3eff9b63d7ef75d13ffbdfffffe7fff7fffddddb47f3fff9ff7fbf9a0dffffddfff9fbbdcee807ff6ffebbe1bedfefb683fdfcd87fbedb0586c001af77d17d6efa29140200ffeffdffbfbfbfdeefa2feffbef6c7efc7eb77d137ffdf7ffff7eff7bbe8beffefffdff7ffd17deefeeda3fbfbfefffdffdf70db7faddffdfdfaf77d137ff7ffddf0df7f7fdfddbffeffbf7f7ff7fbfda0fcefffed8fdfeff6fff74a069bd6c6cff7e9dfbf9b1bbfd001b0d86c7eb61fffffffe7fbbffbffefef6efdffebfbbfc8aef057effffe6c7eff5eaff2c37fdffe7efeffeff7fb61fddbffbe786fb7bbecb0fd7fb60d8f96c361b0007f57feffdbdfdeef059125034defc70df7feadfddf9dfff9b1f3fd7e9fda0ffffffff7f9dfffefff77f76ffffbe1befe ||| ((0xafd76fa205b7bafdffffdfaff7d173ffdffffffffff7ff9de81a4777b77dfff7ffbee000d84c36dfebc4daf820db7fbf9ffdff7bffffb82dbddf6eefffedf7fb41bbdfffdb17bbdfefffeedd8db3ed89dfeff7bf7f36277fa00020b0d8bd6c37fffbfdcefe2dffffcfdffdfbfff7ff3fbbdfe1aedffffcd8bddebf5fe580db3fbeddffefdbeff6c37fbfff7efeffeff7f961baff6c1b17ad86c34000ffeffdffbffdbfddefa26fc6d9ffdedfffffdffbbb7bfff362f7fafd7fb41dfffdfeef7f16fffff6eefefffffffbdffffff7f30fbbdeedffefddeff6c37fffff7ffef7eff7fb41ffdbffbef86f97fbedb0ef7fb61fafb6c361a0006efffef6c5efd7eaf7d17f7bfffb62e7fbfdffdded8bdfec00082c362f7eacfffffffbffdffffff77f7ffefffdfddfeef7f86d87ddefb62f7fbedffdfc36cfeff77f7ffeffffeedffdffff3c37cffff77f66ffffe6c5cff5faff6c065bfc7a63f76bd5fbe8b9bcfb0db1fbedfeffecf4c7efb6002c361b1fbf50db7f3f9ddec5bbfff9bf7fff6ffeffe7f7fbf837bbfeffdb1fbbdfeffefe000586c32dfcfc6dbfd70db7f9fddfdfffbfffbf865bfdf263f7fadd7bb61aff7d17d7efa2d128a00efe7d87fbfbf3fdfefa2feffbcf6c7efd7ebf7d137ffdb7dfef62df7fbe8bfffef7ffff7bfffffeefeeda3fbfbfedfffffdf70db7fafdffdedfaff7d137ff7efddf0df7fffdfddbff ||| ((0x2c83cf6ffbffedf77b61bfefffafff7fd7bbfcb0df77b61fabf6c361b0000db3f9fddfefffbffffbb3bdf61fefffdfffffdbdbbfff79b17bfd7ebfdb01b66f7fbb6c5ef7ffb7f6fffedffffedfeef7f86b7ffdff7eff7feff7f96000010586d9bdf0db3db01b67f3d3fffffb7dfe580db3db0dd7fb61b0d00037fffe7ffff7eff77be89ddefb0effffeffffffceffff7bdfbffffbfdfed06fff3fffdb62f7fffdfbbfffdefdfff7ffffffdfdfdb46f3fff9ff7fbf9b01b67f7d3ffdffb7dfed04ffffde16ddefd7eff6c37dfcd85fbfdb0d86800036cfebf77fff7ebbdf45dffffbf7bfffffffff77eeffbff6c5eff7fbfffb86d9ddfefff7ffdfffddfbffebfeffff7fbbdfe1bdeda37bfbfeffffffd7f00004161b67f7e36cfeb86d9fdf8b6ef7f9fffdfc36ceefa77ffff6fbfdb01b6ff1fbbbffbf5fefa267c2c83fdcffbfffdff3b773fef160537afd5fb4036dfeff6ffbbfeffffeedfeffbffffffffdffe7f67ffbfefddfffdfeff6c000361b0db7fbe1b6fb4036dfe7b7fffff6fbfdb01b6fb61babf6c361b0006bf5f45f7fbe8b45a28033e1641fff7fcff7ebe89dfdef3bf77ff77bbdd00cfff7dff7fddbfdfefa277f7bdfffffffffffffb98348ee77ffbfeef7f34036dfebb7ffff76bbdd00dfeffbd7ffbfebfdfed067bf9b0ff7fb61b0d80004daf82eaedf4582d1401bfdff3ff77ff7fbfdf45cddf7de5814d ||| ((0x7bff6fbfda0cfe7d85ffbff7bddfec86fafd90bd0b261b0980006dbbdf6cdb1fad77eb61affff7bdffbff513dca0df7f361febd6c341b0000002c301b6eb6030d80006dbec84fbfdb0d06c00030d80036130000000000dffff9dfffdfbbdcee8077f3ec2bffffbdfeff603fdfcc87fafdb0d86c001bffcffbe6d8fd7fbf5a0ffff7bd7ffdffbddfed8772d1b0ff7e361b0d80006dbed84fbf5b0d86c0013eff640597e984c36000d86c00130d80000000000db7fafdfdffdfaf77d137fffefdfefffff7fffddbfbeffaf62dbf7fafda01b6f77fbffdfff5ffff76bffbffb7fffff45f7bbb3b68fe7fefbfef77f360000b0d86dbfdf0db7da01b6ff7c2dbfdea5dfed80db79b09f5fb61b0d80037fdfff7eefffeff7fb61fddff7bf77fff7bbfcb0fd5fb6058144c36130006ffbffefbfeefdeeff2c3dfff7f7bffefe223b801feff6c3f57ed868360000b20b21beef6c36190006fbbdb0ff7fb61a0d80036190006c260000000001ffffffbffffff7f9fda0feeffbdffffffbfdfed87fbfdb0fd5fb61b0d8003ffffff7dff77eff7fb61ffffffbffffff7bbfcb0ef7f361feff6c361b0006fbbdb0ff7fb61b0d8003fdfed85fbedb0d86c001b0d800361b0000000000dff7ffffbbfffffcfff77fffffffddffffefffbfbf77fff160537afd5fb61bfefffffffffffbffefef7ffdffefffbfc8aef0577ffbbefddfffdeeff2c0 ||| ((0x987bf7ffef5ffefd44f7283b5fed8363f530d06c0019e61643f5de986c32000ff67b61fafb6c341b0006c32000486c0000000003ffbff77efff6ef73ba01bd1b6fbf7b7ff7fb7da0ed6fb60d8fd6c361b00077fff7ebfdec59feff483bfbfff7ffef7ef77fb60c2ef643b5fe986436000ff77b61fefb4c361b0007fb6db0bb61b61b0d800321b0006c360000000001fbeffbdb1fbf5faddf44fdefffed8f9fefd7fff7363f7fa00161b0d8fd683bfdffffefff7ff7fffddcffffffd7f7ffd17deee61f7f3cd8fdfeb95fed867d87defdf5ffdfeef683ffd7ff5cf0df6f77db61daef6c1b1f2d86c36000ddf7fded8fddafd7efa27e77fdf6c7eff7fbfffb9b1fbfd001b0d86c7eb41bfeddfef65814ffff76effffffffbfddffdffe7f7effffe6c7eef5faff6c02c83cf6efb77edf77b41bfefffaf7f7ff7fbfdb0dd77b60d8fd6c361b0007bfdf45f5fae8b45a2803fbbfe7defefeff7fbe89fbfffb9b1fbf57abdd00fffeedf7b2c0a7dfeba27ffffffbffcefffffffbbbffddf7eff77eff7fb41bfeffbafff3b77bbdd00bffdffc25835dafdf6d07fbfdb0bd7db61b0d800357cfa2b23d741a0d1401fbfffbcb1f3f5fafdf456c7efd6006c32191eba06ffbfeffdfeedfeff7d17ffffffdefeffff7ff9dfdbfeefdb1fbfdfefffee0b20f1f3bebfbf5fcfa24ffafff10c1aef7ffbfbb77dfff163e7fafd7fb4036dfe7b7f ||| ((0xfdf0cf77fbdc35bffeffbf7f7ff3fbfcb0ffff79ffffbdbfddefa2f77aac3fbe1baffffbb3ffb68eefefebffffff7ddfdb45f6ef7516ffffa6ffed81bbf7c21ddfef50dd200168fed82fbfdb43f37ff5fffdf0d77fffdfddf7c275e0c00c37df0cf6fed83f9f7c27d9fdf4d86fffbeffdfdfdfeef7917fff56ffcf0cf77fbdc17f9b47f5b171fdfeffaefdeda1fbfffa9fdfefd05bf4c0197ba10261b080029000347e6c0fd7e9a03236caeff6f86fbeffeeefdbe11ef0600219ee8609ef6c1fdf9e13effffabfb7fbff77eff7eef77ba01bf1b67bf7bfff7bb7da0fd6fb60d8bd6c361b0006fff7fefdb62f5eefd683dfbfff7bff7fea27bb41deff6c3f5fad868360001b67b61befd6c361b0006fb7db0bf7fb61a0d800361b0006c360000000001efd7d13dfeba25108800df8db1d7fdffbbddae8077b7da0fd7fb41a0d0003bffbf77edb16af77aa01dfdfffafffbff7bbfda06177321defd6c321b0006fbfda0bf7eb41a0d0002fdbed80b2ed30986c00190d800261b0000000000d7fbe8bebf7d168a45007ff7fefbdfffdfeff7d13b7fff7362f7eaf57ba019ffffbffffbf7fbfdf44e7fffff6fffffe8beef730fbbdeedffffdceff6806d9fd74ffffeed77ba013fffff85b77bf5bbfda0cf7fb617aff6c361b0007ef3ffe6c7eef5faff6837236df36377faf56fb60d8dd6c00058482436000fff7efd7bbd8b3ddfe ||| ((0xfffceeeda3b9ffbeffbfdfcd0756d1fdc37d6eff7fefbbbb68eefdfebffffff5fc4000523ab68fe772d1b0dfff7fdf7fbffbfdfed07ffebdebbe1bedfefb6c3b968d87fbe9b0586c001bffefbfff7ff7fbddf45ffff7bfffbbfffffff77f76d1fdbd8b6ffffbefbb3b68fefdffbffffff5dfddb43f7fff57fbfdf81b2000291ddb47f7bb687e0db7bbddffdfffbffffbb7ff5ffddf0df7fffddfd9db47f3ff75ff7fbf9b0ffffffff3bfdffffff7f7f77edffddddfeff7f86bf77fff160537afd5f961f7ff9fe0d7712bddfe1a7fbfc36f77b86c361b0077ffafef9dfcfcfe7f0437fdffe7dfef7eff7f961fffbbfbef867b3f9ec10ff7fb61fabb6c361b0007fffffffbfdefffe7ffbbfbb7effdf0df7fffddfddffeffbf777ff7fbfdb0ebff6ff06bb897efff3f77feafffbe18eeff7b8698348ee75feb7eef7f161fffbffbef86bb7fbedb0fbe1bed860061bed865877be9b0fb61b61b0d8003fffffffeeefffff3fddffffbbffe7067bbfdee1beddf7fe5810deff77f7f77ffafffbfdcfeff7f86dbef50dbdd0c130d84c00c1a4377b7757fb7dfa1adff5ffbf7c37dffff77f7df0cf7c30010cf74304bbff5ff7ce0df6ff7d961bffff7ff7ffbfffffeefeef7d87fbfbb7dfeff0dfeffbdf6c5eff7fbffbfb7ffd3fddefe2d7fbfc36ff7e86dfef70d86c3400feda1fbfbfe9fdfefd0d0db3fbfdffdeffbfffbfb7ff76f ||| ((0x1b0fb7f361b0d8003fdded87dbedb0d82c001fcfb6c2ed86d86c36000d86c001b0d80000000007fdbfffff9fffefe0dbfbfbff7fffeeeff7fbfc35ffbeffaf62dbf7f8fcb0fff75fff7ffbfdfeff0d3fdfa1b7fbdc360b0d803bb687e7fefafe7f3f0219f61f7bffd7ff7f9bcb0fff5dfd77c33d9fcf6087fbb9b0ff5db61b0d80037bdfeffffffffffffdfd48eeb07fbff6fbf5fe1afeff7bdfbbffdbfdfe586ffbafffbfecfeff7f869fafd0dbfdfe1b0d86c01fdb43f3fffd7f3f9f8100b20f3dbfefffb7dde586f7bedebffddfcfe7f0437ddcd87fbfdb0d86c001fdfef7fffffffff9ffeea4775837dfbf7ffbff6f7f6d1dcffff7fdfefe6c3fb68fefdff37fffff5fdfdb4376fff57fbfdfa1ab4002d1fdb47f3f968586ffbbfebffdffdfeff6c2fbf5ef0960d76bf7d961fcb46c2fdf4d86c36000dff77ffffffffffcff77ff7fadfbffddfeff7f86ffb68fefeefbf7ffff5fdbda43f7fffd7fbfdfa1b7e9a0327f7a86c3619005a00068feda1fafd340602c81cfcffafffdff7dfd3feabfc4b063b9fdee1aded23f97ffaffbfdfc586ffffdffbdfffffffffbbbf9f61ffeffdfffffdbdffbef7af62dbf7fafdb0dbff7ff86fbddfefff7f7fffadffbffdfeff7f06bbb68fe7defbfeff7f16036dfef36fffff6fbfdb0dffffbdfffbffbfdfe586fbf9b0ff5fb60b0d8003fffde7fdfffeff7bbe89dfceb0ffff7efff ||| ((0x586c001ffeffbff7f7f7fbddf45fefdfff73c37dffff777feffbff6c7cfe7fbfffbbffddfffffef7fffffddffffabfeef867bbfdec1beeda3fbfbfaffffffd7f67d87dfbbe1befffebfbaef86fb8100106bbe19edffeaffae786fb7fbedb0dffffbdf7bfffbfcfed8777bec2ffdffbdfeff243fd7cc85f85930d84c001b7feffb0df3fb7dbfcb0ffff5bdf7ffbf9dcfe087f2d1b0fb5f361b0d80006d9ed86dbfdb0d86c001beff642fdfed86c36000d86c001b0980000000007fdfbdefbbfffcfe0d283bbdd615ffffdeff3fb21fcb4643fd7cd86c16000fada3f986f8fdbecfcd87f6d1dcbbff7fdfefe2c29000907d2d1b0d848001befe6c2edfed86c16000bf7f3202cbb4c261b0006c24000986c00000000037efdffffcffff7f86dddfffef7eff7fffffdfefefeda3f97f16ddbfc7cd86f6d1fdfbff7ffff7ebfbfb687edfffaff77bf43548005a3fb68fe7f2d0b01b6777d3fffffb7cfed84fffbfe16ddefd7eff2c37968d85faf9b0d86c001fdefffbef7fff7f9fcb0b47f5b9fdbfbf9f8fe087f2fdb0bd0b261b098003efdf7f61bee767b3f820fd7f869eeff0d0283400ff7f161f6bf2c160b0006798590fb77b61b0c8003f9de587fbecb0582c001b0c80036130000000000febfffdf77fff9fc1a585a3fbdcfefdffdfc7f2c3f9fcd87fafdb0d82c001f7feffb0df7bb7d9fcb0feff5fdf7fbbf9fcfe08772d ||| ((0xfff7ffffffffffefff777ffbffbffdfffefff3f98348ee77ffbfeef7f361bfefff2fff7ff7f9fda0bffdffc25835dafdf6d877bf9b0bf7db61b0d8003fbdfff7efff7eff3fb6168deff3f3f7ff7f3fcb0fc7fb60d8bd6c361b0007ffbf7ebbdfc59feff0c3fbff7f7ffee7e773f821deff6c3f5fe986c36000ef30b21feeb4c36190007f3adb0fb61b61b0d80036190006c360000000001fd7fffbfef7bf3f834a0b46d7f9f5c37dbf8f6d8773fdb0fd7db61b058003bfffbf5deee2cff3fa61ddfbffbef86bb7fbecb06177321defb4c321b0007fbadb0fb61a61b058003e986d84180180d86000190d80036180000000000ffb7ffffb7bffdfe1b777f7effff9e1befff7bbfbb7ffff362e7fafd3fb61dfefffffff7bfffdfefeeffddfff7c33dddef70d30fbbdeedfdffddeff2c3bec3ee7df0df6ff35b61f7c37da0c00c37db0cb0ef75b61f2c36c361b0007f7bffffdffefffffffbad1fdeefe7effffeffdfdf9ffff9b1fbf97ebfdb0fff7eff7fbd8b7ffff3f7f7fefffffdcfeff7f06bfffdff7efff7eff7f9619f61f7bffd7bf7fbbdb0fef5ffd77c37dbfdf6587fbbdb0fd7db60b0d8003fbfff7fffef6ff7bbe8968faf76eb86fbff7efeefeff7fdfbfbffbfdfed07fffb7fbfdcc5bffffdbbfbf5ffddf0d77fffddfdddb47f3fff5bf7fbf9b0fff5ffd77c35dbfdf6d05d70df6020020d76c36c3fdf4d85db0db ||| (0x1ffffffbffffff7f9fda0feeffbdffffffbfdfed87fbfdb0fd5fb61b0d8003ffffff7dff77eff7fb61ffffffbffffff7bbfcb0ef7f361feff6c361b0006fbbdb0ff7fb61b0d8003fdfed85fbedb0d86c001b0d800361b0000000000ffbffddff7ffb9dc0a007f77fdebffdffdfe7f683bdfcd87fbfdb0d82c001dffeffbeffbbf7f9fda0efff7fd7ffbffbfdfed83029190ef7f36190d8003fdfed85fbedb0d82c0017efb6c04906984c36000c86c00130d80000000007fdffefffbffdeef05913ffffffdffefffffbffdddffeffbf77ffb7f9fda0e <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096)) <<< 4096))

def q8 : ℕ → ℕ
  | 0 => q8m0
  | 1 => q8m1
  | 2 => (swapT (swapT (swapT (flipT q8m1 0) 1 3) 2 4) 6 7)
  | 3 => q8m3
  | 4 => (swapT (flipT (swapT (flipT (flipT (swapT q8m1 0 3) 0) 1) 2 5) 3) 6 8)
  | 5 => (swapT (swapT (flipT (swapT q8m3 0 1) 3) 4 5) 7 8)
  | 6 => (swapT (flipT (swapT (flipT (flipT (swapT q8m3 0 3) 0) 1) 2 5) 3) 6 8)
  | 7 => q8m7
  | 8 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q8m1 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 9 => (swapT (flipT (flipT (flipT (swapT (swapT q8m3 0 2) 3 5) 3) 4) 5) 7 9)
  | 10 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q8m3 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 11 => (swapT (flipT (swapT (swapT q8m7 1 2) 3 4) 5) 8 9)
  | 12 => (swapT (swapT (flipT (flipT (flipT (swapT (flipT (swapT q8m3 0 5) 1) 2 3) 2) 3) 4) 6 8) 7 9)
  | 13 => (swapT (flipT (flipT (flipT (swapT (swapT q8m7 0 2) 3 5) 3) 4) 5) 7 9)
  | 14 => (swapT (flipT (flipT (flipT (flipT (swapT (flipT (swapT q8m7 0 4) 0) 1 5) 1) 2) 4) 5) 6 9)
  | 15 => q8m15
  | _ => 0

theorem q9_ok (m : ℕ) (hm : m < 16) : q9 m = makeQ 6 m := by
  have h : ∀ j : Fin 16, q9 j.val = makeQ 6 j.val := by decide +kernel
  exact h ⟨m,hm⟩

theorem q8_ok (m : ℕ) (hm : m < 16) : q8 m = makeQ 7 m := by
  have h : ∀ j : Fin 16, q8 j.val = makeQ 7 j.val := by decide +kernel
  exact h ⟨m,hm⟩

def sel3 (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | _ => 0

def sel16 (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | 5 => f 5
  | 6 => f 6
  | 7 => f 7
  | 8 => f 8
  | 9 => f 9
  | 10 => f 10
  | 11 => f 11
  | 12 => f 12
  | 13 => f 13
  | 14 => f 14
  | 15 => f 15
  | _ => 0

theorem sel3_eq (f : ℕ → ℕ) {t : ℕ} (ht : t < 3) : sel3 f t = f t := by
  interval_cases t <;> rfl

theorem sel16_eq (f : ℕ → ℕ) {t : ℕ} (ht : t < 16) : sel16 f t = f t := by
  interval_cases t <;> rfl

def zcount (x : ℕ) : ℕ :=
  let f := fun j => (decide (digit x j = 0)).toNat
  f 6 + f 7 + f 8 + f 9

theorem zcount_le (x : ℕ) : zcount x ≤ 4 := by
  have ht (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)) (ht _)

def mid (u : Word 10) (i : Fin 4) := u ⟨6+i.val,by omega⟩

theorem zcount_at (u : Word 10) :
    zcount (addr u) = ∑ j, (decide (mid u j = 0)).toNat := by
  have he (i : Fin 4) : digit (addr u) (6+i.val) = 0 ↔ mid u i = 0 := by
    rw [show digit (addr u) (6+i.val) = (mid u i).val from digit_addr u ⟨6+i.val,by omega⟩]
    exact (show ∀ a : F, a.val = 0 ↔ a = 0 by decide) _
  have hz (i : Fin 4) : (decide (digit (addr u) (6+i.val) = 0)).toNat =
      (decide (mid u i = 0)).toNat := by simp only [he]
  rw [Fin.sum_univ_four]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (hz 0) (hz 1))
    (hz 2)) (hz 3)

def score (x : V) := 5 * hammingNorm x.2 + zcount (addr x.1)

def zfilter (a : ℕ) :=
  let h := low 59049
  h ^^^ countGE (pop7 (mask 6 0) (mask 7 0) (mask 8 0) (mask 9 0) 0 0 0)
    (pop7 h h h h h 0 0) (6+a)

theorem zfilter_bit {v a : ℕ} (hv : v < 59049) (ha : a ≤ 4) (h : zcount v ≤ a) :
    (zfilter a).testBit v := by
  have he : ¬ 6+a ≤ zcount v + 5 := by omega
  rw [zfilter,Nat.testBit_xor,bit_low,decide_eq_true hv,
    count_bit _ _ _ (by omega) (by omega),pop_value,pop_value]
  simp only [mask_bit (by decide : 6 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 7 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 8 < 10) (by decide : 0 < 3) hv,
    mask_bit (by decide : 9 < 10) (by decide : 0 < 3) hv,bit_low,decide_eq_true hv,
    Nat.zero_testBit,Bool.toNat_false,add_zero]
  change (true ^^ decide (6+a ≤ zcount v + 5)) = true
  rw [decide_eq_false he]
  rfl

def atMost (f k a : ℕ) := if pop4 f == k then q9 f &&& zfilter a else q9 f

def ys (x b d : ℕ) :=
  let f := bidx d 0 0
  let g := bidx d b 2
  let h := bidx d b 1
  let k := pop4 (bidx b 0 0)
  let a := zcount x
  if pop4 f > k || pop4 g > k then 0 else
  sel16 (fun j => atMost j k a) f &&&
    sel16 (fun j => rotate (atMost j k a) x 1 10) g &&&
    sel16 (fun j => rotate (q8 j) x 2 10) h

/-
Translate the six vertices to include zero. The second vertex x is chosen
on an edge of maximum score. Each remaining vertex passes Candidate,
and every two of them satisfy Link with the same x.
-/
def Candidate (x y : V) : Prop :=
  Fits 6 y ∧ Fits 6 (y-x) ∧ Fits 7 (y+x) ∧ score y ≤ score x ∧ score (y-x) ≤ score x

def Star (x : V) : Prop :=
  Fits 6 x ∧ ∃ y : Fin 4 → V, (∀ i, Candidate x (y i)) ∧
    ∀ i j, i ≠ j → Link x (y i) (y j)

theorem atMost_bit {x y : V} (hf : Fits 6 y) (hs : score y ≤ score x) :
    (atMost (bits4 y.2) (hammingNorm x.2) (zcount (addr x.1))).testBit (addr y.1) := by
  have hq : (q9 (bits4 y.2)).testBit (addr y.1) := by
    rw [q9_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) hf
  rw [atMost,pop_bits4]
  split
  · rename_i h
    have he := eq_of_beq h
    unfold score at hs
    rw [Nat.testBit_and,hq,
      zfilter_bit (addr_lt y.1) (zcount_le _) (by omega)]
    rfl
  · exact hq

theorem score_implies {x y : V} (hs : score y ≤ score x) : hammingNorm y.2 ≤ hammingNorm x.2 := by
  have hu := zcount_le (addr x.1)
  unfold score at hs
  omega

theorem ys_bit {x y : V} (h : Candidate x y) :
    (ys (addr x.1) (addr x.2) (addr y.2)).testBit (addr y.1) := by
  obtain ⟨hy,hm,hp,h1,h2⟩ := h
  have f := atMost_bit hy h1
  have g := rotate_bit x.1 (y-x).1 1 _ (atMost_bit hm h2)
  have hq : (q8 (bits4 (y+x).2)).testBit (addr (y+x).1) := by
    rw [q8_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) hp
  have t := rotate_bit x.1 (y+x).1 2 _ hq
  have hneg : ((2 : ℕ) : F) = -1 := by decide
  rw [Nat.cast_one,one_smul,Prod.fst_sub,sub_add_cancel] at g
  rw [hneg,neg_one_smul,Prod.fst_add,add_neg_cancel_right] at t
  have l1 := score_implies h1
  have l2 := score_implies h2
  rw [ys,bidx_zero,bidx_zero,bidx_add,bidx_add,hneg,neg_one_smul,← sub_eq_add_neg,
    Nat.cast_one,one_smul,pop_bits4,pop_bits4,pop_bits4,
    sel16_eq _ (bits4_lt _),sel16_eq _ (bits4_lt _),sel16_eq _ (bits4_lt _)]
  simp only [Prod.snd_sub] at l2 g
  simp only [Prod.snd_add] at t
  simp only [gt_iff_lt,decide_eq_false (not_lt.mpr l1),decide_eq_false (not_lt.mpr l2),
    Bool.false_or,Bool.false_eq_true,if_false,Nat.testBit_and,f,g,t,Bool.and_self]


/-
Each candidate receives a color in the certificate. The packed data uses
slots congruent to the color modulo three. A failed insertion sets a
reserved bit. Any conflicting assignments to a slot are detected by proper.
-/
def issue := 1 <<< (width*42)

def col (v : Nat) := (v >>> 33) &&& 3

def pos (v : Nat) := 3*((v >>> (11*col v)) &&& 2047) + col v

def nextCol (v : Nat) := ((v &&& low 33) + (1 <<< (11*col v))) ||| ((v >>> 35) <<< 33)

def insertC (m v d : Nat) (p : Nat × Nat) :=
  (nextCol p.1, p.2 ||| (if pos p.1 < 3*m then put v d <<< pos p.1 else issue))

def place (m d : Nat) : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, v, p => if v == 0 then p else (0,issue)
  | t+1, v, p => if v == 0 then p else
    place m d t (toggle v (getI v)) (insertC m (getI v) d p)

def collectSlots (step : ℕ → ℕ × ℕ → ℕ × ℕ) (start : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => start
  | d+1 => step d (collectSlots step start d)

def fill (x b m c t : ℕ) :=
  collectSlots (fun d => place m d t (ys x b d)) (c <<< 33,0)

def proper (p : Nat) :=
  let u := p >>> width
  let w := p >>> (2*width)
  p >>> (width*42) == 0 && ((p &&& u) ||| (p &&& w) ||| (u &&& w)) &&& (low width * rep (3*width) 14) == 0

def Alive (p : ℕ) := p.testBit (width*42) = false

def Stored (m p : ℕ) (x : V) : Prop :=
  ∃ i, i < 3*m ∧ ∀ j, j < 14 → p.testBit (width*(3*j+(lab x j).val)+i)

theorem issue_bad : ¬Alive issue := by
  rw [Alive,issue,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true rfl]
  decide

theorem place_keeps (m d t v : ℕ) (p : ℕ × ℕ) (hp : Alive (place m d t v p).2) :
    Alive p.2 ∧ (∀ y, Stored m p.2 y → Stored m (place m d t v p).2 y) ∧
    ∀ y : V, addr y.2 = d → v.testBit (addr y.1) → Stored m (place m d t v p).2 y := by
  induction t generalizing v p with
  | zero =>
    by_cases h : v = 0
    · simp [h,place] at hp
      simp [h,place,hp]
    · simp only [place,beq_iff_eq,if_neg h] at hp
      exact (issue_bad hp).elim
  | succ t ih =>
    by_cases h : v = 0
    · simp [h,place] at hp
      simp [h,place,hp]
    simp only [place,beq_iff_eq,if_neg h] at hp ⊢
    obtain ⟨hl,hmem,hrest⟩ := ih _ _ hp
    have hpos : pos p.1 < 3*m := by
      by_contra hn
      simp only [Alive,insertC,if_neg hn,Nat.testBit_or,Bool.or_eq_false_iff] at hl
      exact issue_bad hl.2
    simp only [Alive,insertC,if_pos hpos,Nat.testBit_or,Bool.or_eq_false_iff] at hl
    refine ⟨hl.1,?_,?_⟩
    · rintro y ⟨i,hi,h⟩
      apply hmem
      refine ⟨i,hi,fun j hj => ?_⟩
      simp only [insertC,Nat.testBit_or,h _ hj,Bool.true_or]
    · intro y hd hy
      by_cases he : addr y.1 = getI v
      · apply hmem
        refine ⟨pos p.1,hpos,fun j hj => ?_⟩
        have hr : 3*j+(lab y j).val < 42 := by have := val_lt (lab y j); omega
        simp only [insertC,if_pos hpos,← he,← hd,Nat.testBit_or,Nat.testBit_shiftLeft,
          Nat.add_sub_cancel,put,spread_bit _ hr,bits15_bit y hj (val_lt _),
          decide_eq_true (Nat.le_add_left _ _)]
        simp
      · exact hrest y hd (toggle_keep hy he)

theorem collect_stores (step : ℕ → ℕ × ℕ → ℕ × ℕ) (start : ℕ × ℕ)
    (P : V → Prop) (m n : ℕ)
    (ok : ∀ d p, Alive (step d p).2 →
      Alive p.2 ∧ (∀ y, Stored m p.2 y → Stored m (step d p).2 y) ∧
        ∀ y : V, addr y.2 = d → P y → Stored m (step d p).2 y)
    (h : Alive (collectSlots step start n).2) :
    ∀ y, P y → addr y.2 < n → Stored m (collectSlots step start n).2 y := by
  induction n with
  | zero => exact fun _ _ ha => (Nat.not_lt_zero _ ha).elim
  | succ n ih =>
    obtain ⟨hl,hmem,hnew⟩ := ok n (collectSlots step start n) h
    intro y hy ha
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with he|hlt
    · exact hnew y he hy
    · exact hmem _ (ih hl _ hy hlt)

theorem fill_stores (x : V) (m c t n : ℕ)
    (h : Alive (fill (addr x.1) (addr x.2) m c t n).2) :
    ∀ y, Candidate x y → addr y.2 < n → Stored m (fill (addr x.1) (addr x.2) m c t n).2 y := by
  refine collect_stores (fun d => place m d t (ys (addr x.1) (addr x.2) d))
    (c <<< 33,0) (Candidate x) m n ?_ h
  intro d p ha
  obtain ⟨hl,hmem,hnew⟩ := place_keeps m d t (ys (addr x.1) (addr x.2) d) p ha
  exact ⟨hl,hmem,fun y he hy => hnew y he (he ▸ ys_bit hy)⟩

theorem live_of_proper {p : ℕ} (h : proper p) : Alive p := by
  simp only [proper,Bool.and_eq_true,beq_iff_eq] at h
  have hh := h.1
  have ht := congrArg (fun v : ℕ => v.testBit 0) hh
  simpa only [Alive,Nat.testBit_shiftRight,Nat.add_zero,Nat.zero_testBit] using ht

theorem only_one {p i j : ℕ} (h : proper p) (hi : i < width) (hj : j < 14) :
    ∀ a b : ℕ, a < 3 → b < 3 → p.testBit (width*(3*j+a)+i) →
      p.testBit (width*(3*j+b)+i) → a = b := by
  simp only [proper,Bool.and_eq_true,beq_iff_eq] at h
  have hh := h.2
  have hw : low width < 2^(3*width) :=
    (low_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he := congrArg (fun v : ℕ => v.testBit (3*width*j+i)) hh
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,
    rep_bit hw hj (show i < 3*width by omega),bit_low,
    decide_eq_true hi,Bool.and_true,Nat.zero_testBit] at he
  rw [show 3*width*j+i = width*(3*j+0)+i by ring,
      show width+(width*(3*j+0)+i) = width*(3*j+1)+i by ring,
      show 2*width+(width*(3*j+0)+i) = width*(3*j+2)+i by ring] at he
  have hu : ∀ a b c : Bool,
      ((a && b) || (a && c) || (b && c)) = false →
      ∀ k l : Fin 3, ![a,b,c] k → ![a,b,c] l → k = l := by decide +kernel
  let f : Fin 3 → Bool := fun t => p.testBit (width*(3*j+t.val)+i)
  have he' : ![f 0,f 1,f 2] = f := by funext t; fin_cases t <;> rfl
  have res := hu (f 0) (f 1) (f 2) he
  rw [he'] at res
  intro a b ha hb h1 h2
  exact congrArg Fin.val (res ⟨a,ha⟩ ⟨b,hb⟩ h1 h2)

theorem rep_of_stored {m p : ℕ} {y : V} (hm : 3*m ≤ width) (hp : proper p)
    (hy : Stored m p y) : ∃ i, Represents (3*m,p) i y := by
  obtain ⟨i,hi,h⟩ := hy
  refine ⟨i,hi,fun j hj t ht => ?_⟩
  rw [raw_bit _ _ _ hi]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact ⟨only_one hp (hi.trans_le hm) hj _ _ (val_lt _) ht (h j hj),
    fun he => he ▸ h j hj⟩

/-
Three slots occupy a cell. Broadcasting by multiplication compares all
pairs of slots of the same color. A bit at grid m i j compares positions
i and j if their residues modulo three agree.
-/
theorem short_slice {v w : ℕ} (hz : ∀ r, r < w → 3 ≤ r → v.testBit r = false) :
    v % (2^w) < 2^3 := by
  have hh : v % (2^w) = v % (2^w) % (2^3) := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow _ 3]
    by_cases h : r < 3
    · rw [decide_eq_true h,Bool.true_and]
    rw [decide_eq_false h,Bool.false_and,Nat.testBit_mod_two_pow]
    by_cases he : r < w
    · rw [hz r he (by omega),Bool.and_false]
    · rw [decide_eq_false he,Bool.false_and]
  rw [hh]
  exact Nat.mod_lt _ (by decide)

theorem repeat_low3 {v n i j : ℕ} (hj : j < 3*n)
    (hz : ∀ k, k ≤ i → ∀ r, r < 3*n → 3 ≤ r → v.testBit (3*n*k+r) = false) :
    (v * rep 3 n).testBit (3*n*i+j) = v.testBit (3*n*i+j%3) := by
  induction i generalizing v with
  | zero =>
    have hv := short_slice (w := 3*n) (v := v)
      (fun r hr hn => by simpa using hz 0 le_rfl r hr hn)
    have hlo : v % 2^(3*n) * rep 3 n < 2^(3*n) := rep_width hv (by decide)
    have he : v * rep 3 n =
        2^(3*n)*(v/2^(3*n)*rep 3 n) + v%2^(3*n)*rep 3 n := by
      rw [← mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    rw [he,mul_zero,zero_add,zero_add,Nat.testBit_two_pow_mul_add _ hlo,if_pos hj,
      rep_bit_at hv (by decide) hj,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]
  | succ i ih =>
    have hv := short_slice (w := 3*n) (v := v)
      (fun r hr hn => by simpa using hz 0 (by omega) r hr hn)
    have hlo : v % 2^(3*n) * rep 3 n < 2^(3*n) := rep_width hv (by decide)
    have he : v * rep 3 n =
        2^(3*n)*(v/2^(3*n)*rep 3 n) + v%2^(3*n)*rep 3 n := by
      rw [← mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    have hq (k : ℕ) (hk : k ≤ i) (r : ℕ) (hr : r < 3*n) (hn : 3 ≤ r) :
        (v / 2^(3*n)).testBit (3*n*k+r) = false := by
      rw [Nat.testBit_div_two_pow,show 3*n*k+r+3*n = 3*n*(k+1)+r by ring]
      exact hz _ (by omega) r hr hn
    rw [he,Nat.mul_succ,Nat.testBit_two_pow_mul_add _ hlo,if_neg (by omega),
      show 3*n*i+3*n+j-3*n = 3*n*i+j by omega,ih hq,Nat.testBit_div_two_pow]
    congr 1
    omega

def spreadRows (m v : ℕ) :=
  ((v * rep (3*m) (m+1)) &&& (low 3 * rep (3*(m+1)) m)) * rep 3 (m+1)

def grid (m i j : ℕ) := 3*(m+1)*(i/3)+j

theorem rows_at {v m i j : ℕ} (h : v < 2^(3*m)) (hi : i < 3*m) (hj : j < 3*m)
    (he : i%3 = j%3) : (spreadRows m v).testBit (grid m i j) = v.testBit i := by
  have hdiv : i/3 < m := by omega
  have h3 : low 3 < 2^(3*(m+1)) :=
    (low_lt 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [spreadRows,grid,repeat_low3 (by omega)]
  · rw [Nat.testBit_and,rep_bit h3 hdiv (by omega),bit_low,decide_eq_true (by omega),
      Bool.and_true,show 3*(m+1)*(i/3)+j%3 = 3*m*(i/3)+i by
        rw [show 3*(m+1)*(i/3) = 3*m*(i/3)+3*(i/3) by ring]; omega,
      rep_bit h (Nat.lt_succ_of_lt hdiv) hi]
  · intro k hk r hr hn
    rw [Nat.testBit_and,rep_bit h3 (hk.trans_lt hdiv) hr,bit_low,
      decide_eq_false (not_lt.mpr hn),Bool.and_false]

theorem cols_at {v m i j : ℕ} (h : v < 2^(3*m)) (hi : i < 3*m) (hj : j < 3*m) :
    (v * rep (3*(m+1)) m).testBit (grid m i j) = v.testBit j := by
  have h' := h.trans_le (Nat.pow_le_pow_right (by decide) (show 3*m ≤ 3*(m+1) by omega))
  exact rep_bit h' (by omega : i/3 < m) (by omega : j < 3*(m+1))

def tab (m p j t : ℕ) := phys (raw (3*m,p)) j t

def across (m p j t : ℕ) := tab m p j t * rep (3*(m+1)) m

def down (m p j t : ℕ) := spreadRows m (tab m p j t)

def both (m p s j : ℕ) :=
  sel3 (mix (sel3 (across m p j)) (sel3 (down m p j)) s)

def used (m p : ℕ) := tab m p 0 0 ||| tab m p 0 1 ||| tab m p 0 2

def occupied (m p : ℕ) :=
  (used m p * rep (3*(m+1)) m) &&& spreadRows m (used m p)

/-
For any two of the four remaining vertices the difference must have
coset weight at least nine. Their sum and the sum with x must both have
coset weight at least eight. For every pair sharing a color, the check
proves that at least one of these conditions fails.
-/
def crossBad (m p x b : ℕ) :=
  fail (both m p 2) 6 0 0 27 ||| fail (both m p 1) 7 0 0 27 ||| fail (both m p 1) 7 x b 27

def testC (x b m c : ℕ) :=
  let p := (fill x b m c 192 81).2
  let u := occupied m p
  (3*m ≤ width) && proper p && (crossBad m p x b &&& u == u)

theorem tab_lt (m p j t : ℕ) : tab m p j t < 2^(3*m) :=
  phys_width (3*m,p) j t

theorem used_lt (m p : ℕ) : used m p < 2^(3*m) :=
  Nat.or_lt_two_pow (Nat.or_lt_two_pow (tab_lt _ _ _ _) (tab_lt _ _ _ _)) (tab_lt _ _ _ _)

theorem used_bit {m p i : ℕ} {y : V} (h : Represents (3*m,p) i y) :
    (used m p).testBit i := by
  have hp := phys_shows h.2 0 (by decide)
  have hn := val_lt (coord y 0)
  have hx := hp _ hn
  rw [decide_eq_true rfl] at hx
  unfold used tab
  rw [Nat.testBit_or,Nat.testBit_or]
  generalize (coord y 0).val = t at hx hn
  interval_cases t <;> simp [hx]

theorem pair_shows {m p i l : ℕ} {y z : V}
    (hy : Represents (3*m,p) i y) (hz : Represents (3*m,p) l z) (he : i%3 = l%3)
    {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2) (j : ℕ) (hj : j < 14) :
    Shows (both m p s j) (grid m i l) (coord (y+(s:F) • z) j) := by
  rw [coord_add,coord_smul]
  intro t ht
  rw [both,sel3_eq _ ht]
  refine mix_shows hs ?_ ?_ t ht
  · intro u hu
    rw [sel3_eq _ hu,across,cols_at (tab_lt _ _ _ _) hy.1 hz.1]
    exact phys_shows hz.2 j hj u hu
  · intro u hu
    rw [sel3_eq _ hu,down,rows_at (tab_lt _ _ _ _) hy.1 hz.1 he]
    exact phys_shows hy.2 j hj u hu

theorem distinct_colors {m p i l : ℕ} {x y z : V}
    (hy : Represents (3*m,p) i y) (hz : Represents (3*m,p) l z) (h : Link x y z)
    (hg : crossBad m p (addr x.1) (addr x.2) &&& occupied m p = occupied m p) :
    i%3 ≠ l%3 := by
  intro he
  have hm : ∀ j, j < 14 → Shows (both m p 2 j) (grid m i l) (coord (y-z) j) := by
    have hq := pair_shows (s := 2) hy hz he (by decide)
    rw [show ((2 : ℕ) : F) = -1 by decide,neg_one_smul,← sub_eq_add_neg] at hq
    exact hq
  have hp : ∀ j, j < 14 → Shows (both m p 1 j) (grid m i l) (coord (y+z) j) := by
    have hq := pair_shows (s := 1) hy hz he (by decide)
    rw [Nat.cast_one,one_smul] at hq
    exact hq
  have hc : (occupied m p).testBit (grid m i l) := by
    rw [occupied,Nat.testBit_and,cols_at (used_lt _ _) hy.1 hz.1,
      rows_at (used_lt _ _) hy.1 hz.1 he,used_bit hy,used_bit hz]
    rfl
  have hh := congrArg (fun v : ℕ => v.testBit (grid m i l)) hg
  simp only [Nat.testBit_and,hc,Bool.and_true,crossBad,Nat.testBit_or,
    fail_bit_zero hm (by decide) h.1,fail_bit_zero hp (by decide) h.2.1,
    fail_bit hp x (by decide) h.2.2 (by decide : 27 ≤ 27)] at hh
  contradiction

theorem no_small_star {x : V} {m c : ℕ} (h : testC (addr x.1) (addr x.2) m c) :
    ¬Star x := by
  rintro ⟨_,y,hy,hl⟩
  let p := (fill (addr x.1) (addr x.2) m c 192 81).2
  have hc : (3*m ≤ width ∧ proper p) ∧
      crossBad m p (addr x.1) (addr x.2) &&& occupied m p = occupied m p := by
    simpa only [testC,p,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h
  have hrep (j : Fin 4) : ∃ i, Represents (3*m,p) i (y j) := by
    apply rep_of_stored hc.1.1 hc.1.2
    exact fill_stores x m c 192 81 (live_of_proper hc.1.2) _ (hy j) (addr_lt _)
  choose f hf using hrep
  let color : Fin 4 → Fin 3 := fun i => ⟨f i%3,Nat.mod_lt _ (by decide)⟩
  have hi : Function.Injective color := by
    intro i j he
    by_contra hn
    exact distinct_colors (hf i) (hf j) (hl i j hn) hc.2 (congrArg Fin.val he)
  have := Fintype.card_le_of_injective color hi
  simp at this

end Ternary23.Grid

namespace Ternary23
open Finset Module

def lineTotal (m : Fin 13 → ℕ) (i : Fin 13) := ∑ j ∈ line i, m j

theorem lineTotal0 (m : Fin 13 → ℕ) : lineTotal m 0 = m 1+m 2+m 4+m 5 := by
  rw [lineTotal,show line 0 = {1,2,4,5} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal1 (m : Fin 13 → ℕ) : lineTotal m 1 = m 0+m 2+m 6+m 7 := by
  rw [lineTotal,show line 1 = {0,2,6,7} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal2 (m : Fin 13 → ℕ) : lineTotal m 2 = m 0+m 1+m 8+m 10 := by
  rw [lineTotal,show line 2 = {0,1,8,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal3 (m : Fin 13 → ℕ) : lineTotal m 3 = m 3+m 5+m 7+m 10 := by
  rw [lineTotal,show line 3 = {3,5,7,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal4 (m : Fin 13 → ℕ) : lineTotal m 4 = m 0+m 5+m 9+m 11 := by
  rw [lineTotal,show line 4 = {0,5,9,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal5 (m : Fin 13 → ℕ) : lineTotal m 5 = m 0+m 3+m 4+m 12 := by
  rw [lineTotal,show line 5 = {0,3,4,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal6 (m : Fin 13 → ℕ) : lineTotal m 6 = m 1+m 7+m 9+m 12 := by
  rw [lineTotal,show line 6 = {1,7,9,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal7 (m : Fin 13 → ℕ) : lineTotal m 7 = m 1+m 3+m 6+m 11 := by
  rw [lineTotal,show line 7 = {1,3,6,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal8 (m : Fin 13 → ℕ) : lineTotal m 8 = m 2+m 10+m 11+m 12 := by
  rw [lineTotal,show line 8 = {2,10,11,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal9 (m : Fin 13 → ℕ) : lineTotal m 9 = m 4+m 6+m 9+m 10 := by
  rw [lineTotal,show line 9 = {4,6,9,10} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal10 (m : Fin 13 → ℕ) : lineTotal m 10 = m 2+m 3+m 8+m 9 := by
  rw [lineTotal,show line 10 = {2,3,8,9} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal11 (m : Fin 13 → ℕ) : lineTotal m 11 = m 4+m 7+m 8+m 11 := by
  rw [lineTotal,show line 11 = {4,7,8,11} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega
theorem lineTotal12 (m : Fin 13 → ℕ) : lineTotal m 12 = m 5+m 6+m 8+m 12 := by
  rw [lineTotal,show line 12 = {5,6,8,12} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  omega

/-
The columns of the shortened code define a multiset in PG(2,3).
Three independent doubled points have been chosen as coordinate points.
After these six copies, the ten multiplicities below sum to eleven.
A word of weight 13 gives a line of total multiplicity four.
-/
def setupPlane (a b c d e f g h i j : ℕ) : Prop :=
  a + b + c + d + e + f + g + h + i + j = 11 ∧
  2+2+b+c ≤ 6 ∧
  2+2+d+e ≤ 6 ∧
  2+2+f+h ≤ 6 ∧
  a+c+e+h ≤ 6 ∧
  2+c+g+i ≤ 6 ∧
  2+a+b+j ≤ 6 ∧
  2+e+g+j ≤ 6 ∧
  2+a+d+i ≤ 6 ∧
  2+h+i+j ≤ 6 ∧
  b+d+g+h ≤ 6 ∧
  2+a+f+g ≤ 6 ∧
  b+e+f+i ≤ 6 ∧
  c+d+f+j ≤ 6

def shape13 (a b c d e f g h i j : ℕ) : Prop :=
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 1 ∧ j = 2) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 2 ∧ j = 1) ∨
    (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 2 ∧ h = 1 ∧ i = 1 ∧ j = 1) ∨
    (a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ g = 1 ∧ h = 1 ∧ i = 1 ∧ j = 1)

variable {a b c d e f g h i j : ℕ}

theorem forceShape (hs : a+b+c+d+e+f+g+h+i+j = 11)
    (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he : e ≤ 1)
    (hf : f ≤ 1) (hh : h ≤ 1) (ha : 1 ≤ a) (hg : 1 ≤ g)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (ht : a+g+i+j = 5) : shape13 a b c d e f g h i j := by
  have h2 : j = 2 ∨ i = 2 ∨ g = 2 ∨ a = 2 := by omega
  unfold shape13
  rcases h2 with h2|h2|h2|h2
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · right; right; right; omega


theorem lineSingle {u : ℕ} (h : 3*u ≤ 5) : u ≤ 1 := by omega

theorem lineOnes {a b c d : ℕ} (he : a + b + c + d = 4)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega

theorem lineTri {a b c : ℕ} (hl : 4 ≤ a+b+c)
    (hab : a+b ≤ 3) (hac : a+c ≤ 3) (hbc : b+c ≤ 3) :
    1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a+b+c = 4 := by omega

theorem shapeLine3 (hp : setupPlane a b c d e f g h i j) (h4 : a+c+e+h = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low3 : a ≤ 1 := by
    have hh0 : 3*a ≤ 5 := by linarith only [hs,h4,w5,w7,w10]
    exact lineSingle hh0
  have low5 : c ≤ 1 := by
    have hh0 : 3*c ≤ 5 := by linarith only [hs,h4,w0,w4,w12]
    exact lineSingle hh0
  have low7 : e ≤ 1 := by
    have hh0 : 3*e ≤ 5 := by linarith only [hs,h4,w1,w6,w11]
    exact lineSingle hh0
  have low10 : h ≤ 1 := by
    have hh0 : 3*h ≤ 5 := by linarith only [hs,h4,w2,w8,w9]
    exact lineSingle hh0
  obtain ⟨one3,one5,one7,one10⟩ := lineOnes h4 low3 low5 low7 low10
  have ub4 : b ≤ 1 := by linarith only [w0,one5]
  have ub6 : d ≤ 1 := by linarith only [w1,one7]
  have ub8 : f ≤ 1 := by linarith only [w2,one10]
  have hlo : 4 ≤ g+i+j := by
    linarith only [hs,one3,ub4,low5,ub6,low7,ub8,low10]
  obtain ⟨pos9,pos11,pos12,heq⟩ := lineTri hlo
    (by linarith only [w4,one5])
    (by linarith only [w6,one7])
    (by linarith only [w8,one10])
  exact forceShape hs ub4 low5 ub6 low7 ub8 low10 one3.ge pos9 pos11 pos12
    (by linarith only [heq,one3])

theorem shapeLine9 (hp : setupPlane a b c d e f g h i j) (h4 : b+d+g+h = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low4 : b ≤ 1 := by
    have hh0 : 3*b ≤ 5 := by linarith only [hs,h4,w0,w5,w11]
    exact lineSingle hh0
  have low6 : d ≤ 1 := by
    have hh0 : 3*d ≤ 5 := by linarith only [hs,h4,w1,w7,w12]
    exact lineSingle hh0
  have low9 : g ≤ 1 := by
    have hh0 : 3*g ≤ 5 := by linarith only [hs,h4,w4,w6,w10]
    exact lineSingle hh0
  have low10 : h ≤ 1 := by
    have hh0 : 3*h ≤ 5 := by linarith only [hs,h4,w2,w3,w8]
    exact lineSingle hh0
  obtain ⟨one4,one6,one9,one10⟩ := lineOnes h4 low4 low6 low9 low10
  have ub5 : c ≤ 1 := by linarith only [w0,one4]
  have ub7 : e ≤ 1 := by linarith only [w1,one6]
  have ub8 : f ≤ 1 := by linarith only [w2,one10]
  have hlo : 4 ≤ a+i+j := by
    linarith only [hs,one9,low4,ub5,low6,ub7,ub8,low10]
  obtain ⟨pos3,pos11,pos12,heq⟩ := lineTri hlo
    (by linarith only [w7,one6])
    (by linarith only [w5,one4])
    (by linarith only [w8,one10])
  exact forceShape hs low4 ub5 low6 ub7 ub8 low10 pos3 one9.ge pos11 pos12
    (by linarith only [heq,one9])

theorem shapeLine11 (hp : setupPlane a b c d e f g h i j) (h4 : b+e+f+i = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low4 : b ≤ 1 := by
    have hh0 : 3*b ≤ 5 := by linarith only [hs,h4,w0,w5,w9]
    exact lineSingle hh0
  have low7 : e ≤ 1 := by
    have hh0 : 3*e ≤ 5 := by linarith only [hs,h4,w1,w3,w6]
    exact lineSingle hh0
  have low8 : f ≤ 1 := by
    have hh0 : 3*f ≤ 5 := by linarith only [hs,h4,w2,w10,w12]
    exact lineSingle hh0
  have low11 : i ≤ 1 := by
    have hh0 : 3*i ≤ 5 := by linarith only [hs,h4,w4,w7,w8]
    exact lineSingle hh0
  obtain ⟨one4,one7,one8,one11⟩ := lineOnes h4 low4 low7 low8 low11
  have ub5 : c ≤ 1 := by linarith only [w0,one4]
  have ub6 : d ≤ 1 := by linarith only [w1,one7]
  have ub10 : h ≤ 1 := by linarith only [w2,one8]
  have hlo : 4 ≤ a+g+j := by
    linarith only [hs,one11,low4,ub5,ub6,low7,low8,ub10]
  obtain ⟨pos3,pos9,pos12,heq⟩ := lineTri hlo
    (by linarith only [w10,one8])
    (by linarith only [w5,one4])
    (by linarith only [w6,one7])
  exact forceShape hs low4 ub5 ub6 low7 low8 ub10 pos3 pos9 one11.ge pos12
    (by linarith only [heq,one11])

theorem shapeLine12 (hp : setupPlane a b c d e f g h i j) (h4 : c+d+f+j = 4) :
    shape13 a b c d e f g h i j := by
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := hp
  have low5 : c ≤ 1 := by
    have hh0 : 3*c ≤ 5 := by linarith only [hs,h4,w0,w3,w4]
    exact lineSingle hh0
  have low6 : d ≤ 1 := by
    have hh0 : 3*d ≤ 5 := by linarith only [hs,h4,w1,w7,w9]
    exact lineSingle hh0
  have low8 : f ≤ 1 := by
    have hh0 : 3*f ≤ 5 := by linarith only [hs,h4,w2,w10,w11]
    exact lineSingle hh0
  have low12 : j ≤ 1 := by
    have hh0 : 3*j ≤ 5 := by linarith only [hs,h4,w5,w6,w8]
    exact lineSingle hh0
  obtain ⟨one5,one6,one8,one12⟩ := lineOnes h4 low5 low6 low8 low12
  have ub4 : b ≤ 1 := by linarith only [w0,one5]
  have ub7 : e ≤ 1 := by linarith only [w1,one6]
  have ub10 : h ≤ 1 := by linarith only [w2,one8]
  have hlo : 4 ≤ a+g+i := by
    linarith only [hs,one12,ub4,low5,low6,ub7,low8,ub10]
  obtain ⟨pos3,pos9,pos11,heq⟩ := lineTri hlo
    (by linarith only [w10,one8])
    (by linarith only [w7,one6])
    (by linarith only [w4,one5])
  exact forceShape hs ub4 low5 low6 ub7 low8 ub10 pos3 pos9 pos11 one12.ge
    (by linarith only [heq,one12])

theorem shapeFromLines (hp : setupPlane a b c d e f g h i j)
    (hx : 2+2+b+c = 4 ∨
      2+2+d+e = 4 ∨
      2+2+f+h = 4 ∨
      a+c+e+h = 4 ∨
      2+c+g+i = 4 ∨
      2+a+b+j = 4 ∨
      2+e+g+j = 4 ∨
      2+a+d+i = 4 ∨
      2+h+i+j = 4 ∨
      b+d+g+h = 4 ∨
      2+a+f+g = 4 ∨
      b+e+f+i = 4 ∨
      c+d+f+j = 4) :
    shape13 a b c d e f g h i j := by
  have aux := hp
  obtain ⟨hs,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12⟩ := aux
  rcases hx with hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx|hx
  · exfalso; linarith only [hs,hx,w2,w6,w7]
  · exfalso; linarith only [hs,hx,w2,w4,w5]
  · exfalso; linarith only [hs,hx,w1,w4,w5]
  · exact shapeLine3 hp hx
  · exfalso; linarith only [hs,hx,w1,w2,w5]
  · exfalso; linarith only [hs,hx,w1,w2,w4]
  · exfalso; linarith only [hs,hx,w0,w2,w7]
  · exfalso; linarith only [hs,hx,w0,w2,w6]
  · exfalso; linarith only [hs,hx,w0,w1,w10]
  · exact shapeLine9 hp hx
  · exfalso; linarith only [hs,hx,w0,w1,w8]
  · exact shapeLine11 hp hx
  · exact shapeLine12 hp hx

theorem plane13 (m : Fin 13 → ℕ) (h0 : m 0 = 2) (h1 : m 1 = 2) (h2 : m 2 = 2)
    (hs : ∑ i, m i = 17) (hl : ∀ i, lineTotal m i ≤ 6) (hx : ∃ i, lineTotal m i = 4) :
    shape13 (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) (m 10) (m 11) (m 12) := by
  have ht : m 3 + m 4 + m 5 + m 6 + m 7 + m 8 + m 9 + m 10 + m 11 + m 12 = 11 := by
    rw [show (univ : Finset (Fin 13)) = {0,1,2,3,4,5,6,7,8,9,10,11,12} by decide +kernel,
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_insert (by decide),Finset.sum_insert (by decide),
      Finset.sum_singleton,h0,h1,h2] at hs
    omega
  apply shapeFromLines
  · refine ⟨ht, ?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simpa only [lineTotal0,h0,h1,h2] using hl 0
    · simpa only [lineTotal1,h0,h1,h2] using hl 1
    · simpa only [lineTotal2,h0,h1,h2] using hl 2
    · simpa only [lineTotal3,h0,h1,h2] using hl 3
    · simpa only [lineTotal4,h0,h1,h2] using hl 4
    · simpa only [lineTotal5,h0,h1,h2] using hl 5
    · simpa only [lineTotal6,h0,h1,h2] using hl 6
    · simpa only [lineTotal7,h0,h1,h2] using hl 7
    · simpa only [lineTotal8,h0,h1,h2] using hl 8
    · simpa only [lineTotal9,h0,h1,h2] using hl 9
    · simpa only [lineTotal10,h0,h1,h2] using hl 10
    · simpa only [lineTotal11,h0,h1,h2] using hl 11
    · simpa only [lineTotal12,h0,h1,h2] using hl 12
  · obtain ⟨i,hi⟩ := hx
    fin_cases i
    · change lineTotal m 0 = 4 at hi
      rw [lineTotal0] at hi
      left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 1 = 4 at hi
      rw [lineTotal1] at hi
      right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 2 = 4 at hi
      rw [lineTotal2] at hi
      right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 3 = 4 at hi
      rw [lineTotal3] at hi
      right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 4 = 4 at hi
      rw [lineTotal4] at hi
      right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 5 = 4 at hi
      rw [lineTotal5] at hi
      right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 6 = 4 at hi
      rw [lineTotal6] at hi
      right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 7 = 4 at hi
      rw [lineTotal7] at hi
      right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 8 = 4 at hi
      rw [lineTotal8] at hi
      right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 9 = 4 at hi
      rw [lineTotal9] at hi
      right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 10 = 4 at hi
      rw [lineTotal10] at hi
      right; right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 11 = 4 at hi
      rw [lineTotal11] at hi
      right; right; right; right; right; right; right; right; right; right; right; left; simpa only [h0,h1,h2] using hi
    · change lineTotal m 12 = 4 at hi
      rw [lineTotal12] at hi
      right; right; right; right; right; right; right; right; right; right; right; right; simpa only [h0,h1,h2] using hi

/-
Change basis so the doubled points are represented by the four sign
vectors with coordinate product one. The single positions are the three
axes and the six differences of these four vectors, up to sign.
-/
def seed13 : Fin 17 → Fin 13 := ![0,1,2,4,6,8,10,7,5,3,3,12,12,11,11,9,9]
def arc : Fin 17 → Word 3 := ![![1,0,0],![0,1,0],![0,0,1],![0,2,2],![2,0,2],![2,2,0],![2,1,0],![2,0,1],![0,2,1],![1,1,1],![1,1,1],![1,2,2],![1,2,2],![2,1,2],![2,1,2],![2,2,1],![2,2,1]]
theorem arc_sign : ∀ i, arc i = pt (seed13 i) ∨ arc i = -pt (seed13 i) := by decide +kernel
def counts13 : Fin 13 → ℕ := ![1,1,1,2,1,1,1,1,1,2,1,2,2]
theorem counts13_ok : ∀ i, counts13 i = multiplicity seed13 i := by decide +kernel

structure Route where
  mat : Fin 3 → Word 3
  perm : Fin 13 → Fin 13
  inv : Fin 13 → Fin 13

def push13 (B : Fin 3 → Word 3) (v : Word 3) : Word 3 :=
  fun i => v 0 * B 0 i + v 1 * B 1 i + v 2 * B 2 i

def Checked (m : Fin 13 → ℕ) (r : Route) : Prop :=
  (∀ i, r.perm (r.inv i) = i) ∧ ∀ i, m i = counts13 (r.perm i) ∧
    (push13 r.mat (pt i) = pt (r.perm i) ∨ push13 r.mat (pt i) = -pt (r.perm i))

instance (m : Fin 13 → ℕ) (r : Route) : Decidable (Checked m r) := by
  unfold Checked
  infer_instance

def route0 : Route := ⟨![![1,1,1],![2,1,1],![1,2,1]],![3,12,11,8,2,10,6,1,4,7,0,5,9],![10,7,4,0,8,11,6,9,3,12,5,2,1]⟩
theorem route_ok0 : Checked ![2,2,2,1,1,1,1,1,1,1,1,1,2] route0 := by decide +kernel

def route1 : Route := ⟨![![1,1,1],![2,1,1],![2,1,2]],![3,12,11,7,10,2,1,6,4,8,0,9,5],![10,6,5,0,8,12,7,3,9,11,4,2,1]⟩
theorem route_ok1 : Checked ![2,2,2,1,1,1,1,1,1,1,1,2,1] route1 := by decide +kernel

def route2 : Route := ⟨![![1,1,1],![1,2,2],![1,2,1]],![3,12,11,5,10,2,6,1,0,9,4,8,7],![8,7,5,0,10,3,6,12,11,9,4,2,1]⟩
theorem route_ok2 : Checked ![2,2,2,1,1,1,1,1,1,2,1,1,1] route2 := by decide +kernel

def route3 : Route := ⟨![![1,1,1],![1,2,2],![2,1,2]],![3,12,11,9,2,10,1,6,0,5,4,7,8],![8,6,4,0,10,9,7,11,12,3,5,2,1]⟩
theorem route_ok3 : Checked ![2,2,2,2,1,1,1,1,1,1,1,1,1] route3 := by decide +kernel

theorem checked_of_plane (m : Fin 13 → ℕ) (h0 : m 0 = 2) (h1 : m 1 = 2) (h2 : m 2 = 2)
    (hp : shape13 (m 3) (m 4) (m 5) (m 6) (m 7) (m 8) (m 9) (m 10) (m 11) (m 12)) : ∃ r, Checked m r := by
  have hm : m = ![2,2,2,m 3,m 4,m 5,m 6,m 7,m 8,m 9,m 10,m 11,m 12] := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    all_goals rfl
  rw [hm]
  unfold shape13 at hp
  rcases hp with h|h|h|h
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok0⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok1⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok2⟩
  · obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
    rw [h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    exact ⟨_,route_ok3⟩
end Ternary23

namespace Ternary23
open Finset

theorem exists_extension13 (C : Submodule F (Word 23)) (hd : Module.finrank F C = 8)
    (hw : Min11 C) (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ D : Submodule F (Word 17), Base D ∧ (∃ d ∈ D, hammingNorm d = 13) ∧
      ∃ T : H →ₗ[F] Word 17, Good D T := by
  obtain ⟨y,hy,horth,hdis⟩ := residual_six hd hw c hc hwc
  obtain ⟨e,hl,hr⟩ := exists_rearrange y hy
  have hH (x : C) : front e y x.val ∈ H := by
    change (∑ i, x.val (e (Sum.inl i)) * y (e (Sum.inl i))) = 0
    have he := horth x.val x.property
    rw [form, split_sum e] at he
    simpa [hr] using he
  let p : C →ₗ[F] H := ((front e y).comp C.subtype).codRestrict H hH
  let r : C →ₗ[F] Word 17 := (back e).comp C.subtype
  have cut (x : C) : hammingNorm x.val = hammingNorm (p x).val + hammingNorm (r x) :=
    split_norm e y hl x.val
  let K := LinearMap.ker p
  let f : K →ₗ[F] Word 17 := r.comp K.subtype
  let D := LinearMap.range f
  have keep (x : K) : hammingNorm x.val.val = hammingNorm (f x) := by
    have hx : p x.val = 0 := LinearMap.mem_ker.mp x.property
    rw [cut, hx]
    change hammingNorm (0 : Word 6) + _ = _
    rw [hammingNorm_zero, zero_add]
    rfl
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hz := keep x
    rw [hx, hammingNorm_zero, hammingNorm_eq_zero] at hz
    exact Subtype.ext (Subtype.ext hz)
  have dmin : ∀ x ∈ D, x ≠ 0 → 11 ≤ hammingNorm x := by
    rintro x ⟨z,rfl⟩ hz
    rw [← keep]
    apply hw _ z.val.property
    intro h
    exact hz ((congrArg f (show z = 0 from Subtype.ext (Subtype.ext h))).trans (map_zero f))
  have hkd : Module.finrank F D = Module.finrank F K := LinearMap.finrank_range_of_inj inj
  have hd3 := dim_seventeen D dmin
  have hr5 := (LinearMap.range p).finrank_le
  have hpk := p.finrank_range_add_finrank_ker
  change Module.finrank F (LinearMap.range p) + Module.finrank F K = _ at hpk
  rw [dimH] at hr5
  have hp : LinearMap.range p = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [dimH]
    omega
  obtain ⟨g,hg⟩ := p.exists_rightInverse_of_surjective hp
  have hpg (h : H) : p (g h) = h := DFunLike.congr_fun hg h
  have h13 : ∃ d ∈ D, hammingNorm d = 13 := by
    let v : C := ⟨c,hc⟩
    have hv : v ∈ K := by
      apply Subtype.ext
      funext i
      change c (e (Sum.inl i)) * y (e (Sum.inl i)) = 0
      rw [hdis _ (hl i), zero_mul]
    let z : K := ⟨v,hv⟩
    exact ⟨f z,⟨z,rfl⟩,(keep z).symm.trans hwc⟩
  refine ⟨D, ⟨by omega, dmin⟩,h13,r.comp g, ?_⟩
  rintro h hn _ ⟨z,rfl⟩
  have pz : p z.val = 0 := LinearMap.mem_ker.mp z.property
  have he : p (g h + z.val) = h := by rw [map_add, hpg, pz, add_zero]
  have hnz : (g h + z.val).val ≠ 0 := by
    intro e0
    have h0 : g h + z.val = 0 := Subtype.ext e0
    rw [h0,map_zero] at he
    exact hn he.symm
  have h0 := hw _ (g h + z.val).property hnz
  rw [cut, he, map_add] at h0
  exact h0


theorem layout_four {D : Submodule F (Word 17)} {g : Fin 17 → Fin 13}
    (hg : layout D g) (hh : ∃ d ∈ D, hammingNorm d = 13) :
    ∃ i, lineTotal (multiplicity g) i = 4 := by
  obtain ⟨A,s,hs,he⟩ := hg
  obtain ⟨d,hd,hw⟩ := hh
  let x : D := ⟨d,hd⟩
  have hn : A x ≠ 0 := by
    intro h
    have hm : x = 0 := A.injective (h.trans (map_zero A).symm)
    have hc : d = 0 := congrArg Subtype.val hm
    rw [hc,hammingNorm_zero] at hw
    omega
  obtain ⟨i,hi⟩ := pt_all _ hn
  have hmem (j : Fin 17) : g j ∈ line i ↔ d j = 0 := by
    change _ ↔ x.val j = 0
    rw [line_mem, he x j,mul_eq_zero,or_iff_right (hs j)]
    rcases hi with h|h
    · rw [h]; simp [form,mul_comm]
    · rw [h]; simp [form,mul_comm,Finset.sum_neg_distrib]
  refine ⟨i,?_⟩
  unfold lineTotal multiplicity
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp_rw [hmem]
  have h := Finset.card_filter_add_card_filter_not (s := univ) (fun j => d j = 0)
  rw [Finset.card_univ,Fintype.card_fin] at h
  have hh : (univ.filter fun j => d j = 0).card + hammingNorm d = 17 := h
  rw [hw] at hh
  exact Nat.add_right_cancel (show (univ.filter fun j => d j = 0).card + 13 = 4+13 from hh)

def sys : Word 3 →ₗ[F] Word 17 where
  toFun x i := form (arc i) x
  map_add' x y := by
    funext i
    simp [form, mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    funext i
    simp [form, Finset.mul_sum, mul_left_comm a]

def takeThree : Word 17 →ₗ[F] Word 3 where
  toFun v j := v ⟨j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem arc_first : ∀ i : Fin 3, arc ⟨i.val, by omega⟩ = Pi.single i 1 := by decide +kernel

theorem systematic (x : Word 3) : takeThree (sys x) = x := by
  funext i
  change form (arc ⟨i.val,by omega⟩) x = x i
  rw [arc_first,form]
  simp [Pi.single_apply]

theorem push_form (B : Fin 3 → Word 3) (u x : Word 3) :
    form u (fun j => form (B j) x) = form (push13 B u) x := by
  have hp : push13 B u = fun i => ∑ j, u j * B j i := by
    funext i
    rw [Fin.sum_univ_three]
    rfl
  rw [hp]
  simp only [form, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem permutation_of_check (g : Fin 17 → Fin 13) (r : Route)
    (hc : Checked (multiplicity g) r) :
    ∃ e : Equiv.Perm (Fin 17), ∀ i, r.perm (g (e i)) = seed13 i := by
  unfold Checked at hc
  have sur : Function.Surjective r.perm := fun i => ⟨r.inv i,hc.1 i⟩
  have inj : Function.Injective r.perm := (Finite.injective_iff_surjective).mpr sur
  let f : Fin 17 → Fin 13 := r.perm ∘ g
  have eq (p : Fin 13) : multiplicity (seed13) p = multiplicity f p := by
    obtain ⟨j,rfl⟩ := sur p
    rw [← counts13_ok, ← (hc.2 j).1]
    simp only [multiplicity, f, Function.comp_apply, inj.eq_iff]
  have ce (p : Fin 13) : Fintype.card {i // seed13 i = p} = Fintype.card {i // f i = p} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact eq p
  let a (p : Fin 13) := Fintype.equivOfCardEq (ce p)
  exact ⟨Equiv.ofFiberEquiv a, Equiv.ofFiberEquiv_map a⟩

def monomial (e : Equiv.Perm (Fin 17)) (s : Word 17) : Word 17 →ₗ[F] Word 17 where
  toFun x i := s i * x (e i)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem norm_monomial (e : Equiv.Perm (Fin 17)) (s : Word 17) (hs : ∀ i, s i ≠ 0)
    (x : Word 17) : hammingNorm (monomial e s x) = hammingNorm x := by
  rw [norm_sum,norm_sum]
  simp only [monomial, LinearMap.coe_mk, AddHom.coe_mk, mul_eq_zero, hs, false_or]
  exact Equiv.sum_comp e (fun i => if x i = 0 then (0 : ℕ) else 1)

theorem canonical13 {D : Submodule F (Word 17)} (hD : Base D)
    (h13 : ∃ d ∈ D, hammingNorm d = 13) :
    ∃ (e : Equiv.Perm (Fin 17)) (s : Word 17), (∀ i, s i ≠ 0) ∧
      ∀ x : Word 3, ∃ d ∈ D, monomial e s d = sys x := by
  obtain ⟨g,hg,h2⟩ := layout_exists hD
  have hl := layout_lines hD hg
  have hu := mult_le_two g hl
  have h0 (i : Fin 3) : multiplicity g ⟨i.val,by omega⟩ = 2 := (hu _).antisymm (h2 i)
  have ht := plane13 (multiplicity g) (h0 0) (h0 1) (h0 2) (mass g) hl (layout_four hg h13)
  obtain ⟨r,hr⟩ := checked_of_plane (multiplicity g) (h0 0) (h0 1) (h0 2) ht
  obtain ⟨e,he⟩ := permutation_of_check g r hr
  unfold Checked at hr
  obtain ⟨A,w,hw,hA⟩ := hg
  have signs' (i : Fin 17) : ∃ c : F, c ≠ 0 ∧
      push13 r.mat (pt (g (e i))) = c • arc i := by
    have hs := (hr.2 (g (e i))).2
    rw [he] at hs
    have hv : push13 r.mat (pt (g (e i))) = arc i ∨
        push13 r.mat (pt (g (e i))) = -arc i := by
      rcases arc_sign i with h|h
      · rwa [h]
      · rw [h,neg_neg]
        exact hs.symm
    rcases hv with h|h
    · exact ⟨1,one_ne_zero,by rw [h,one_smul]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by rw [h,neg_smul,one_smul]⟩
  choose c hc hm using signs'
  let s : Word 17 := fun i => (w (e i)*c i)⁻¹
  refine ⟨e,s,fun i => inv_ne_zero (mul_ne_zero (hw _) (hc _)),?_⟩
  intro x
  let y : Word 3 := fun j => form (r.mat j) x
  let z := A.symm y
  refine ⟨z.val,z.property,?_⟩
  funext i
  change s i * z.val (e i) = form (arc i) x
  rw [hA, show A z = y from A.apply_symm_apply y]
  unfold y
  rw [push_form,hm]
  have hmul (p : Word 3) : form (c i • p) x = c i * form p x := by
    simp [form,Finset.mul_sum,mul_assoc]
  rw [hmul,← mul_assoc (w (e i)),inv_mul_cancel_left₀ (mul_ne_zero (hw _) (hc _))]

def normalized (U : H →ₗ[F] Word 17) : Prop :=
  (∀ h, takeThree (U h) = 0) ∧
  ∀ h : H, h ≠ 0 → ∀ x : Word 3, 11 ≤ hammingNorm h.val + hammingNorm (U h + sys x)

theorem norm13map {C : Submodule F (Word 23)} (hd : Module.finrank F C = 8)
    (hw : Min11 C) (c : Word 23) (hc : c ∈ C) (hwc : hammingNorm c = 13) :
    ∃ U : H →ₗ[F] Word 17, normalized U := by
  obtain ⟨D,hD,h13,T,hT⟩ := exists_extension13 C hd hw c hc hwc
  obtain ⟨e,s,hs,hg⟩ := canonical13 hD h13
  let W' := (monomial e s).comp T
  let U := W' - sys.comp (takeThree.comp W')
  refine ⟨U,?_,?_⟩
  · intro u
    change takeThree (W' u - sys (takeThree (W' u))) = 0
    rw [map_sub, systematic, sub_self]
  · intro u hu x
    obtain ⟨d,hd',hv⟩ := hg (x - takeThree (W' u))
    have bound := hT u hu d hd'
    rw [← norm_monomial e s hs, map_add, hv, map_sub] at bound
    change 11 ≤ hammingNorm u.val + hammingNorm (W' u - sys (takeThree (W' u)) + sys x)
    rw [sub_add_eq_add_sub, add_sub_assoc]
    exact bound

end Ternary23

namespace Ternary23.Grid
open Finset

theorem nMatch_sum (x : V) (a : ℕ) : nMatch x a = ∑ j : Fin 14, hit x a j.val := by
  rw [show (univ : Finset (Fin 14)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13} by decide +kernel,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [nMatch,add_assoc]
  rfl

def msg (a : ℕ) : Word 3 := fun i => (base a 0 + base a (i.val+1) : ℕ)

theorem msg_cost : ∀ a : Fin 27, hammingNorm (msg a.val) = cost a.val := by
  decide +kernel

theorem msg_tail : ∀ a : Fin 27, ∀ j : Fin 14,
    sys (msg a.val) (Fin.natAdd 3 j) = -(ev a.val j.val : F) := by
  decide +kernel

def Reads (w : Word 17) (x : V) := ∀ j : Fin 14, w (Fin.natAdd 3 j) = coord x j.val

theorem Reads.add {w u : Word 17} {x y : V} (h : Reads w x) (k : Reads u y) :
    Reads (w+u) (x+y) := by
  intro j
  rw [Pi.add_apply,h j,k j,coord_add]

theorem Reads.sub {w u : Word 17} {x y : V} (h : Reads w x) (k : Reads u y) :
    Reads (w-u) (x-y) := by
  intro j
  rw [Pi.sub_apply,h j,k j,coord_sub]

theorem reads_exists (w : Word 17) : ∃ x : V, Reads w x := by
  let u : Word 10 := ![w 3,w 4,w 5,w 6,w 7,w 8,-(w 9+w 10),-(w 11+w 12),
    -(w 13+w 14),-(w 15+w 16)]
  let d : Word 4 := ![w 10-w 9,w 12-w 11,w 14-w 13,w 16-w 15]
  have h1 : ∀ a b : F, a = -(a+b) + ((1 : ℕ):F)*(b-a) := by decide
  have h2 : ∀ a b : F, b = -(a+b) + ((2 : ℕ):F)*(b-a) := by decide
  refine ⟨(u,d),fun j => ?_⟩
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h1 (w 9) (w 10)
  · exact h2 (w 9) (w 10)
  · exact h1 (w 11) (w 12)
  · exact h2 (w 11) (w 12)
  · exact h1 (w 13) (w 14)
  · exact h2 (w 13) (w 14)
  · exact h1 (w 15) (w 16)
  · exact h2 (w 15) (w 16)

theorem hit_nz {w : Word 17} {x : V} (h : Reads w x) (a : Fin 27) (j : Fin 14) :
    nz ((w + sys (msg a.val)) (Fin.natAdd 3 j)) + hit x a.val j.val = 1 := by
  rw [Pi.add_apply,h j,msg_tail,← sub_eq_add_neg,nz,hit]
  have he : coord x j.val = (ev a.val j.val : F) ↔ (coord x j.val).val = ev a.val j.val := by
    rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt (ev_lt _ _)]
  simp only [sub_eq_zero,he]
  split <;> rfl

theorem reads_weight {w : Word 17} {x : V} (h : Reads w x) (hw : takeThree w = 0)
    (a : Fin 27) :
    hammingNorm (w + sys (msg a.val)) + nMatch x a.val = cost a.val + 14 := by
  have ht : takeThree (w + sys (msg a.val)) = msg a.val := by
    rw [map_add,hw,zero_add,systematic]
  let z := w + sys (msg a.val)
  have he : hammingNorm z = hammingNorm (takeThree z) + ∑ j : Fin 14, nz (z (Fin.natAdd 3 j)) := by
    rw [norm_sum, Fin.sum_univ_add (a := 3) (b := 14), norm_sum]
    rfl
  rw [he,ht,msg_cost,add_assoc,nMatch_sum,← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin 14, nz (z (Fin.natAdd 3 j)) + hit x a.val j.val = 1 := hit_nz h a
  simp [h1]

theorem fits_reads {U : H →ₗ[F] Word 17} (hu : normalized U)
    {t : H} {x : V} (hr : Reads (U t) x) {k : ℕ} (ht : hammingNorm t.val + 4 = k)
    (hk : 4 < k) : Fits k x := by
  intro a ha
  have hn : t ≠ 0 := by
    rintro rfl
    change hammingNorm (0 : Word 6) + _ = _ at ht
    rw [hammingNorm_zero] at ht
    omega
  have h := hu.2 t hn (msg a)
  have hm : hammingNorm (U t + sys (msg a)) + nMatch x a = cost a + 14 :=
    reads_weight hr (hu.1 _) ⟨a,ha⟩
  omega

def point (i : Fin 6) : H := ⟨Pi.single i 1 - Pi.single 0 1, by
  change total _ = 0
  rw [map_sub]
  simp [total,Pi.single_apply]⟩

theorem pair_norm : ∀ i j : Fin 6, i ≠ j →
    hammingNorm (point i - point j).val = 2 := by decide +kernel

theorem triple_norm : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    hammingNorm (point i + point j + point k).val = 3 := by decide +kernel

theorem six_from_map {U : H →ₗ[F] Word 17} (hu : normalized U) :
    ∃ p : Fin 6 → V, (∀ i j, i ≠ j → Fits 6 (p i - p j)) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Fits 7 (p i+p j+p k) := by
  choose p hp using fun i => reads_exists (U (point i))
  refine ⟨p,fun i j hn => ?_,fun i j k hij hik hjk => ?_⟩
  · exact fits_reads hu (t := point i - point j) (by rw [map_sub]; exact (hp i).sub (hp j))
      (by rw [pair_norm i j hn]) (by decide)
  · exact fits_reads hu (t := point i + point j + point k)
      (by rw [map_add,map_add]; exact ((hp i).add (hp j)).add (hp k))
      (by rw [triple_norm i j k hij hik hjk]) (by decide)

theorem translated (x y z : V) : (x-z)+(y-z) = x+y+z := by
  have h : z+z = -z := by
    rw [← two_smul F z,show (2 : F) = -1 by decide,neg_one_smul]
  rw [show x-z+(y-z) = x+y-(z+z) by abel,h,sub_neg_eq_add]

theorem four_left (i j : Fin 6) (hij : i ≠ j) :
    ∃ f : Fin 4 → Fin 6, Function.Injective f ∧ ∀ k, f k ≠ i ∧ f k ≠ j := by
  let s := ({i,j} : Finset (Fin 6))ᶜ
  have hs : Fintype.card s = 4 := by
    rw [Fintype.card_coe,show s = ({i,j} : Finset (Fin 6))ᶜ from rfl,Finset.card_compl,Finset.card_pair hij,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun k => (e k).val,fun k l he => e.injective (Subtype.ext he),fun k => ?_⟩
  simpa [s] using (e k).property

theorem has_star {U : H →ₗ[F] Word 17} (hu : normalized U) : ∃ x, Star x := by
  obtain ⟨p,h2,h3⟩ := six_from_map hu
  let s := univ.filter fun a : Fin 6 × Fin 6 => a.1 ≠ a.2
  have hs : s.Nonempty := ⟨(0,1),mem_filter.mpr ⟨mem_univ _,by decide⟩⟩
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := s.exists_max_image (fun a => score (p a.1-p a.2)) hs
  have hn : i ≠ j := (mem_filter.mp hij).2
  have hm (l m : Fin 6) (hlm : l ≠ m) : score (p l-p m) ≤ score (p i-p j) :=
    hmax (l,m) (mem_filter.mpr ⟨mem_univ _,hlm⟩)
  obtain ⟨f,hf,hk⟩ := four_left i j hn
  refine ⟨p i-p j,h2 i j hn,fun k => p (f k)-p j,?_,?_⟩
  · intro k
    have ⟨ha,hb⟩ := hk k
    unfold Candidate
    rw [sub_sub_sub_cancel_right,translated]
    exact ⟨h2 _ _ hb,h2 _ _ ha,h3 _ _ _ ha hb hn,hm _ _ hb,hm _ _ ha⟩
  · intro k l hkl
    have hne := hf.ne hkl
    unfold Link
    rw [sub_sub_sub_cancel_right,translated]
    rw [add_assoc (p (f k)+p (f l)),show p j + (p i-p j) = p i by abel]
    exact ⟨h2 _ _ hne,h3 _ _ _ hne (hk k).2 (hk l).2,h3 _ _ _ hne (hk k).1 (hk l).1⟩

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

structure Safe (f : V → V) : Prop where
  add : ∀ x y, f (x+y) = f x + f y
  sub : ∀ x y, f (x-y) = f x - f y
  rank : ∀ x, score (f x) = score x
  fit : ∀ x k, Fits k x → Fits k (f x)

theorem Safe.star {f : V → V} (hf : Safe f) {x : V} (h : Star x) : Star (f x) := by
  obtain ⟨hx,y,hy,hl⟩ := h
  refine ⟨hf.fit _ _ hx,fun i => f (y i),?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d,e⟩ := hy i
    unfold Candidate
    rw [← hf.sub,← hf.add,hf.rank,hf.rank,hf.rank]
    exact ⟨hf.fit _ _ a,hf.fit _ _ b,hf.fit _ _ c,d,e⟩
  · intro i j hij
    have hm := hl i j hij
    unfold Link
    rw [← hf.sub,← hf.add,← hf.add]
    exact ⟨hf.fit _ _ hm.1,hf.fit _ _ hm.2.1,hf.fit _ _ hm.2.2⟩

def flipD (d : Word 4) (x : V) : V :=
  (x.1,fun j => (if d j = 0 then 1 else d j)*x.2 j)

theorem flip_safe (d : Word 4) : Safe (flipD d) := by
  have he (x : V) (j : Fin 4) : x.2 j = 0 ↔ (flipD d x).2 j = 0 := by
    simp only [flipD]
    split <;> simp_all
  constructor
  · intro x y
    exact Prod.ext rfl (funext fun j => mul_add _ _ _)
  · intro x y
    exact Prod.ext rfl (funext fun j => mul_sub _ _ _)
  · intro x
    rw [score,score,norm_sum,norm_sum]
    simp only [← he]
    rfl
  · intro x k h
    exact fits_diffs (he x) h

theorem star_pin {x : V} (h : Star x) : Star (x.1,pin x.2) := by
  have he : flipD x.2 x = (x.1,pin x.2) := by
    refine Prod.ext rfl ?_
    funext j
    exact (show ∀ a : F, (if a = 0 then 1 else a)*a = (nz a : F) by decide) _
  rw [← he]
  exact (flip_safe _).star h

def key (x : V) := 59049 * bits4 x.2 + addr x.1
def Best (x : V) := Star x ∧ ∀ y, Star y → key x ≤ key y

theorem best_ex (h : ∃ x, Star x) : ∃ x, Best x := by
  classical
  have ha : ∃ k : ℕ, ∃ x, Star x ∧ key x = k := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ha
  exact ⟨x,hx,fun y hy => he ▸ Nat.find_min' ha (show ∃ z, Star z ∧ key z = key y from ⟨_,hy,rfl⟩)⟩

theorem best_le {x : V} (h : Best x) {f : V → V} (hf : Safe f) :
    bits4 x.2 ≤ bits4 (f x).2 ∧
    (bits4 x.2 = bits4 (f x).2 → addr x.1 ≤ addr (f x).1) := by
  have hm := h.2 _ (hf.star h.1)
  have hi : addr (f x).1 < 59049 := addr_lt _
  unfold key at hm
  omega

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

/-
Each permutation of the four doubled points and each global sign induces
a signed permutation of the centers. A packed record c describes the
source indices, signs and message permutation. Certified checks the
coordinate identities for every message.
-/
def idx (c i : ℕ) := ((c >>> (5*i)) &&& 15)%10
def mulN (c i : ℕ) := 1 + ((c >>> (5*i+4)) &&& 1)
def mlt (c i : ℕ) : F := mulN c i
def subIdx (c i : ℕ) := (idx c (6+i)-6)%4
def induced (c : ℕ) (i : Fin 4) : Fin 4 := ⟨subIdx c i.val,Nat.mod_lt _ (by decide)⟩

def source (c j : ℕ) :=
  if j < 6 then idx c j % 6 else 6 + 2*subIdx c ((j-6)/2) + j%2

def which (j : ℕ) := if j < 6 then j else 6+(j-6)/2

theorem source_lt (c j : ℕ) : source c j < 14 := by
  unfold source subIdx
  split <;> omega

def perm14 (c : ℕ) (j : Fin 14) : Fin 14 := ⟨source c j.val,source_lt _ _⟩

def remap (c a : ℕ) :=
  let t := fun i => mulN c 6 * base a ((c >>> (50+2*i)) &&& 3) % 3
  t 0 + 3*t 1 + 9*t 2

def Certified (c : ℕ) : Prop :=
  (∀ i : Fin 10, mulN c i.val = 1 ∨ mulN c i.val = 2) ∧
  (∀ i : Fin 6, idx c i.val < 6) ∧
  (∀ i : Fin 4, idx c (6+i.val) = 6+subIdx c i.val) ∧
  (∀ i : Fin 4, ∃ j : Fin 4, induced c j = i) ∧
  (∀ i : Fin 14, ∃ j : Fin 14, perm14 c j = i) ∧
  (∀ a : Fin 27, remap c a.val < 27 ∧ cost (remap c a.val) = cost a.val ∧
    ∀ j : Fin 14, ev a.val j.val = mulN c (which j.val) * ev (remap c a.val) (source c j.val) % 3)

instance (c : ℕ) : Decidable (Certified c) := by
  unfold Certified
  infer_instance

def reindex (c : ℕ) (x : V) : V :=
  (fun i => mlt c i.val * x.1 ⟨idx c i.val,Nat.mod_lt _ (by decide)⟩,
    fun i => mlt c (6+i.val) * x.2 (induced c i))

variable {c : ℕ}

theorem mlt_ne (hc : Certified c) {i : ℕ} (hi : i < 10) : mlt c i ≠ 0 := by
  have hv : mulN c i = 1 ∨ mulN c i = 2 := hc.1 ⟨i,hi⟩
  unfold mlt
  rcases hv with hv|hv <;> rw [hv] <;> decide

theorem reindex_mid (hc : Certified c) (x : V) (i : Fin 4) :
    mid (reindex c x).1 i = mlt c (6+i.val) * mid x.1 (induced c i) := by
  have he : (⟨idx c (6+i.val), Nat.mod_lt _ (by decide)⟩ : Fin 10) =
      ⟨6+(induced c i).val,by omega⟩ := Fin.ext (hc.2.2.1 i)
  change mlt c (6+i.val) * x.1 ⟨idx c (6+i.val),_⟩ = _
  rw [he]
  rfl

theorem reindex_score (hc : Certified c) (x : V) : score (reindex c x) = score x := by
  have hs : Function.Surjective (induced c) := hc.2.2.2.1
  let e := Equiv.ofBijective _ ((Finite.surjective_iff_bijective).mp hs)
  rw [score,score,norm_sum,norm_sum,zcount_at,zcount_at]
  congr 1
  · congr 1
    rw [← Equiv.sum_comp e (fun i => if x.2 i = 0 then (0 : ℕ) else 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if mlt c (6+j.val) * x.2 (induced c j) = 0 then (0 : ℕ) else 1) = _
    simp only [mul_eq_zero,mlt_ne hc (show 6+j.val < 10 by omega),false_or]
    rfl
  · rw [← Equiv.sum_comp e (fun i => (decide (mid x.1 i = 0)).toNat)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [reindex_mid hc,mul_eq_zero,mlt_ne hc (show 6+j.val < 10 by omega),false_or]
    rfl

theorem coord_pair (x : V) {j : ℕ} (h1 : 6 ≤ j) (h2 : j < 14) :
    coord x j = mid x.1 ⟨(j-6)/2,by omega⟩ + ((1+j%2 : ℕ):F) * x.2 ⟨(j-6)/2,by omega⟩ := by
  rw [coord,if_neg (by omega)]
  simp only [lab,if_pos (show 6+(j-6)/2 < 10 by omega),
    if_neg (show ¬10+(j-6)/2 < 10 by omega),Nat.add_sub_cancel_left,atN,
    dif_pos (show 6+(j-6)/2 < 10 by omega),dif_pos (show (j-6)/2 < 4 by omega)]
  rfl

theorem reindex_coord (hc : Certified c) (x : V) (j : Fin 14) :
    coord (reindex c x) j.val = mlt c (which j.val) * coord x (source c j.val) := by
  by_cases hj : j.val < 6
  · have hi : idx c j.val < 6 := hc.2.1 ⟨j.val,hj⟩
    rw [source,if_pos hj,Nat.mod_eq_of_lt hi,which,if_pos hj]
    simp only [coord, if_pos hj,if_pos hi,lab,atN,if_pos (show j.val < 10 by omega),
      if_pos (show idx c j.val < 10 by omega),dif_pos (show j.val < 10 by omega),
      dif_pos (show idx c j.val < 10 by omega)]
    rfl
  · let i : Fin 4 := ⟨(j.val-6)/2,by omega⟩
    have he : source c j.val = 6+2*(induced c i).val+j.val%2 := if_neg hj
    have hl : 6 ≤ source c j.val := by rw [he]; omega
    have hp : source c j.val % 2 = j.val % 2 := by rw [he]; omega
    have hidx : (⟨(source c j.val-6)/2,by have := source_lt c j.val; omega⟩ : Fin 4)
        = induced c i := by apply Fin.ext; simp only [he]; omega
    rw [coord_pair _ (by omega) j.isLt,coord_pair _ hl (source_lt _ _),hp,hidx,
      reindex_mid hc,which,if_neg hj]
    change mlt c (6+i.val) * mid x.1 (induced c i) +
      ((1+j.val%2 : ℕ):F) * (mlt c (6+i.val) * x.2 (induced c i)) =
      mlt c (6+i.val) * _
    ring

theorem reindex_hit (hc : Certified c) (x : V) (a : Fin 27) (j : Fin 14) :
    hit (reindex c x) a.val j.val = hit x (remap c a.val) (perm14 c j).val := by
  have he (z : F) (u v : ℕ) : z.val = ev u v ↔ z = (ev u v : F) := by
    rw [← (ZMod.val_injective 3).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt (ev_lt _ _)]
  have hg : (ev a.val j.val : F) =
      mlt c (which j.val) * (ev (remap c a.val) (source c j.val) : F) := by
    rw [(hc.2.2.2.2.2 a).2.2 j, ZMod.natCast_mod,Nat.cast_mul]
    rfl
  have hi : which j.val < 10 := by unfold which; split <;> omega
  simp only [hit,he,reindex_coord hc,hg,mul_right_inj' (mlt_ne hc hi)]
  rfl

theorem reindex_safe (hc : Certified c) : Safe (reindex c) := by
  constructor
  · intro x y
    exact Prod.ext (funext fun _ => mul_add _ _ _) (funext fun _ => mul_add _ _ _)
  · intro x y
    exact Prod.ext (funext fun _ => mul_sub _ _ _) (funext fun _ => mul_sub _ _ _)
  · exact reindex_score hc
  · intro x k h a ha
    have hs : Function.Surjective (perm14 c) := hc.2.2.2.2.1
    let e := Equiv.ofBijective _ ((Finite.surjective_iff_bijective).mp hs)
    have hm := hc.2.2.2.2.2 ⟨a,ha⟩
    have he : nMatch (reindex c x) a = nMatch x (remap c a) := by
      rw [nMatch_sum,nMatch_sum,← Equiv.sum_comp e (fun i => hit x (remap c a) i.val)]
      exact Finset.sum_congr rfl fun j _ => reindex_hit hc x ⟨a,ha⟩ j
    rw [he,← show cost (remap c a) = cost a from hm.2.1]
    exact h _ hm.1

end Ternary23.Grid

namespace Ternary23.Grid
open Finset

def outMask (c j t : ℕ) := mask (idx c j) (mulN c j*t%3)

theorem mulN_flip : ∀ x : F, ∀ u t : Fin 3, u.val ≠ 0 →
    (x.val = u.val * t.val % 3 ↔ ((u.val : F) * x).val = t.val) := by decide +kernel

theorem outMask_bit {c : ℕ} (hc : Certified c) (x : V) (j : Fin 10) {t : ℕ} (ht : t < 3) :
    (outMask c j.val t).testBit (addr x.1) = decide (((reindex c x).1 j).val = t) := by
  have he : 0 < mulN c j.val ∧ mulN c j.val < 3 := by
    rcases hc.1 j with h|h <;> rw [h] <;> decide
  rw [outMask,mask_bit (show idx c j.val < 10 from Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (addr_lt x.1)]
  let k : Fin 10 := ⟨idx c j.val,Nat.mod_lt _ (by decide)⟩
  rw [show digit (addr x.1) (idx c j.val) = (x.1 k).val from digit_addr x.1 k]
  exact decide_eq_decide.mpr (mulN_flip _ ⟨_,he.2⟩ ⟨_,ht⟩ he.1.ne')

def eqMask (c j : ℕ) :=
  (mask j 0 &&& outMask c j 0) ||| (mask j 1 &&& outMask c j 1) |||
    (mask j 2 &&& outMask c j 2)

def ltMask (c j : ℕ) :=
  (mask j 0 &&& (outMask c j 1 ||| outMask c j 2)) ||| (mask j 1 &&& outMask c j 2)

def lexMask (c : ℕ) : ℕ → ℕ
  | 0 => low 59049
  | j+1 => ltMask c j ||| (eqMask c j &&& lexMask c j)

theorem compare_digits : ∀ u v : F,
    ((decide (u.val=0) && decide (v.val=0)) || (decide (u.val=1) && decide (v.val=1)) ||
      (decide (u.val=2) && decide (v.val=2))) = decide (u.val = v.val) ∧
    ((decide (u.val=0) && (decide (v.val=1) || decide (v.val=2))) ||
      (decide (u.val=1) && decide (v.val=2))) = decide (u.val < v.val) := by decide +kernel

theorem compare_at {c : ℕ} (hc : Certified c) (x : V) {j : ℕ} (hj : j < 10) :
    (eqMask c j).testBit (addr x.1) =
      decide (digit (addr x.1) j = digit (addr (reindex c x).1) j) ∧
    (ltMask c j).testBit (addr x.1) =
      decide (digit (addr x.1) j < digit (addr (reindex c x).1) j) := by
  let i := (⟨j,hj⟩ : Fin 10)
  have he (t : ℕ) (ht : t < 3) : (mask j t).testBit (addr x.1) = decide ((x.1 i).val = t) :=
    at_mask i ht
  have hq (t : ℕ) (ht : t < 3) : (outMask c j t).testBit (addr x.1) =
      decide (((reindex c x).1 i).val = t) := outMask_bit hc x i ht
  have hx (u : Word 10) : digit (addr u) j = (u i).val := digit_addr u i
  simp only [eqMask,ltMask,Nat.testBit_or,Nat.testBit_and,he 0 (by decide),he 1 (by decide),
    he 2 (by decide),hq 0 (by decide),hq 1 (by decide),hq 2 (by decide),hx]
  exact compare_digits _ _

theorem lex_bit {c : ℕ} (hc : Certified c) (x : V) {j : ℕ} (hj : j ≤ 10)
    (ha : addr x.1 % 3^j ≤ addr (reindex c x).1 % 3^j) :
    (lexMask c j).testBit (addr x.1) := by
  induction j with
  | zero =>
    rw [lexMask,bit_low,decide_eq_true (show addr x.1 < 59049 from addr_lt _)]
  | succ j ih =>
    have ht := compare_at hc x (show j < 10 by omega)
    rw [lexMask,Nat.testBit_or,Nat.testBit_and,ht.1,ht.2,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff]
    rw [pow_succ] at ha
    have h := Nat.div_le_div_right (c := 3^j) ha
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h
    rcases h.eq_or_lt with he|hl
    · right
      refine ⟨he,ih (by omega) ?_⟩
      rw [Nat.mod_mul,Nat.mod_mul,he] at ha
      exact Nat.le_of_add_le_add_right ha
    · exact Or.inl hl

def newBits (c m : ℕ) :=
  let t := fun i => m / 2^(subIdx c i) % 2
  t 0 + 2*t 1 + 4*t 2 + 8*t 3

theorem newBits_eq {c : ℕ} (hc : Certified c) (x : V) :
    newBits c (bits4 x.2) = bits4 (reindex c x).2 := by
  have he (i : Fin 4) : bits4 x.2 / 2^(subIdx c i.val) % 2 = nz ((reindex c x).2 i) := by
    have hd := bits4_at x.2 (induced c i)
    change bits4 x.2 / 2^(induced c i).val % 2 =
      nz (mlt c (6+i.val)*x.2 (induced c i))
    rw [hd,pin,show ∀ a : F, ((nz a : ℕ) : F).val = nz a by decide]
    simp only [nz,mul_eq_zero,mlt_ne hc (show 6+i.val < 10 by omega),false_or]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (he 0) (congrArg (2*·) (he 1)))
    (congrArg (4*·) (he 2))) (congrArg (8*·) (he 3))

def reduced (m : ℕ) : List ℕ → ℕ
  | [] => q9 m
  | c :: cs =>
    let k := newBits c m
    if k < m then 0 else if k == m then lexMask c 10 &&& reduced m cs else reduced m cs

theorem reduced_bit {x : V} (h : Best x) (l : List ℕ) (hgood : ∀ c ∈ l, Certified c) :
    (reduced (bits4 x.2) l).testBit (addr x.1) := by
  induction l with
  | nil =>
    rw [reduced,q9_ok _ (bits4_lt _)]
    exact makeQ_bit (by decide) h.1.1
  | cons c l ih =>
    have hc := hgood c List.mem_cons_self
    have hl := ih (fun c hc => hgood c (List.mem_cons_of_mem _ hc))
    have hm := best_le h (reindex_safe hc)
    rw [reduced,newBits_eq hc,if_neg (not_lt.mpr hm.1)]
    split
    · rename_i he
      rw [Nat.testBit_and,hl,Bool.and_true]
      apply lex_bit hc _ le_rfl
      rw [Nat.mod_eq_of_lt (addr_lt _),Nat.mod_eq_of_lt (addr_lt _)]
      exact hm.2 (eq_of_beq he).symm
    · exact hl

def listed : List ℕ → ℕ
  | [] => 0
  | x::xs => (1 <<< x) ||| listed xs

theorem listed_mem {x : ℕ} {l : List ℕ} (hx : (listed l).testBit x) : x ∈ l := by
  induction l with
  | nil => simp [listed] at hx
  | cons y l ih =>
    rw [listed,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_iff] at hx
    exact List.mem_cons.mpr (hx.imp Eq.symm ih)

def asBase3 (m : ℕ) := m%2 + 3*(m/2%2) + 9*(m/4%2) + 27*(m/8%2)

theorem pinAddr (d : Word 4) : addr (pin d) = asBase3 (bits4 d) := by
  rw [addr,Fin.sum_univ_four]
  have he (i : Fin 4) : 3^i.val * (pin d i).val = 3^i.val * (bits4 d / 2^i.val % 2) :=
    congrArg _ (bits4_at d i).symm
  rw [he 0,he 1,he 2,he 3]
  simp [asBase3]

end Ternary23.Grid

namespace Ternary23.Grid

/-
The bit set reduced retains all possible least representatives. The
containment in centers is checked for every support mask. Each of the
403 surviving cases has a separate kernel check. A Coloring records the
row count, proposed colors in two-bit fields with low bits first, and
a proof that the check succeeds. Keeping these proofs in the data records
allows each large check to finish as its record is elaborated.
-/
def moves : List ℕ :=
  [257030881334626336,257611990963964464,202953601481573440,203534710037169744,
   243519017268643841,244100126896933393,175896853688254529,176477962210296401,
   135397476182656002,135978585777391122,121852592975937570,122433701496930866,
   253653148325941360,254234257955279456,199575868472888464,200156977028484736,
   236762519322530307,237343628950818835,165728571159134339,166309679681143443,
   128640978236542468,129222087831276564,111684310446817380,112265418967777908,
   226630452090246769,227211561719583841,159008288493620401,159589397049183905,
   223251687153342003,223832796781630499,152217738989946035,152798847511955107,
   88073398257274405,88654507851975733,84661614211122789,85242722732082293,
   64465682171975314,65046791801279618,50920798965256882,51501907520819362,
   61086917235070548,61668026863326276,44130249461582516,44711357983590564,
   34030169441751637,34611279036452933,30618385395600021,31199493916559493]

theorem moves_cert : ∀ c ∈ moves, Certified c := by decide +kernel

def centers : ℕ → List ℕ
  | 1 => [9704,9710,10246,10247,10418,30321]
  | 3 => [6577,6578,6631,6749,7107,7116,7198,7206,7793,7874,7881,7883,7921,7929,8001,8003,8122,8123,8173,8176,8180,8571,8572,8742,10786,10787,10795,12518,12985,12986,13008,13009,13033,13067,13089,28125,28126,28179,28183,28184,29584,30154,30210,30211,32350,32352,32379,32419,32446,32452,32472,32474,32476,32479]
  | 7 => [13,17,31,101,104,346,773,827,908,914,917,929,938,941,964,965,967,1066,1072,1073,1075,1091,1098,1100,1145,1146,1148,1200,1394,1415,3067,3253,3496,3500,3505,3508,3509,3529,3532,3534,3536,3562,3775,3776,3779,3802,3982,4007,4010,4033,4034,4035,4036,4042,4047,9841,10174,10580,20383,21080,21089,21112,21113,21322,21325,21349,21798,21807,21816,21817,21832,21841,22780,22786,22840,23107,23108,23109,23110,23119,23137,23145,23163,23165,23350,23380,23404,23405,23407,23827,23836,23845,23871,23872,23882,23892,23985,23986,23989,24013,24039,24041,24043,24044,24046,25546,25549,25615,25618,25642,25643,25648,25670,25672,25673,26013,26015,26016,26023,26042,26061,26078,26091,26095,26100,26104,26134,26182,26188,29212,29213,29941,30064,30088,30089,30094,30121,32117,32120,32128,32153,32170,32200,32204,32234,32584,32585,32587,32615,32639,32642,32655,32656,32683,32685,38680,38686,38734,38765,38788,38795,38821,38851,39004,39008,39013,39061,39067,39121,39337]
  | 15 => [34,763,764,781,866,871,884,947,1105,1161,1187,2933,2941,2950,2951,2968,2977,2987,2992,2995,2996,3076,3077,3173,3174,3181,3183,3184,3190,3192,3203,3211,3237,3258,3259,3286,3292,3312,3314,3316,3319,3340,3346,3400,3670,3676,3679,3703,3704,3713,3715,3716,3721,3778,3802,3803,3874,3900,3919,3928,3930,3945,3946,3954,3956,3964,3967,4036,4063,4117,4118,9520,9521,9526,9527,9529,9530,9574,9581,9583,9611,9628,9635,9638,9661,9662,9664,9691,9692,9844,9848,9853,9901,9907,9961,10177,10247,10250,10255,10258,10318,10324,10325,10330,10337,10339,10345,10352,10354,10357,10364,10384,10391,10399,10400,10402,10405,10408,10411,10412,10414,10426,10432,10566,10567,10621,10639,10654,10666,10669,10674,10678,10681,10685,10864,10867,10877,10882,10885,10886,10887,10888,10890,10891,10894,10895,10896,10906,29285,29311,29317,29321,29524,29527,29534,30010,30014,30023,30040,30250,30252,30254,30255,30264,30326,30334,30347,32197,32201,32369,32372,32453,32474]
  | _ => []

theorem reduced_cert : ∀ m : Fin 16, (reduced m.val moves &&& listed (centers m.val)) =
    reduced m.val moves := by decide +kernel

theorem best_mem {x : V} (h : Best x) : addr x.1 ∈ centers (bits4 x.2) := by
  have he : reduced (bits4 x.2) moves &&& listed (centers (bits4 x.2)) =
      reduced (bits4 x.2) moves := reduced_cert ⟨_,bits4_lt _⟩
  have ht := congrArg (fun v : ℕ => v.testBit (addr x.1)) he
  simp only [Nat.testBit_and,reduced_bit h moves moves_cert,Bool.true_and] at ht
  exact listed_mem ht

structure Coloring (x b : ℕ) where
  rows : ℕ
  labels : ℕ
  valid : testC x b rows labels

def Checks (b : ℕ) (l : List ℕ) := ∀ x ∈ l, ∃ m c, testC x b m c

theorem nilC {b : ℕ} : Checks b [] := by simp [Checks]

theorem addC {b x : ℕ} {l : List ℕ} (hx : Coloring x b) (hl : Checks b l) : Checks b (x::l) := by
  intro y hy
  rcases List.mem_cons.mp hy with h|h
  · subst y
    exact ⟨hx.rows,hx.labels,hx.valid⟩
  · exact hl _ h

theorem bothC {b : ℕ} {u v : List ℕ} (hu : Checks b u) (hv : Checks b v) : Checks b (u++v) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (hu _) (hv _)

theorem impossible_of_checks (good : ∀ m : Fin 16, Checks (asBase3 m.val) (centers m.val))
    (h : ∃ x, Star x) : False := by
  obtain ⟨x,hx⟩ := best_ex h
  have ht : Checks (asBase3 (bits4 x.2)) (centers (bits4 x.2)) :=
    good ⟨_,bits4_lt _⟩
  obtain ⟨m,c,hm⟩ := ht _ (best_mem hx)
  rw [← pinAddr] at hm
  exact no_small_star (x := (x.1,pin x.2)) hm (star_pin hx.1)
noncomputable def ok0 : Coloring 9704 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok1 : Coloring 9710 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok2 : Coloring 10246 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok3 : Coloring 10247 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok4 : Coloring 10418 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok5 : Coloring 30321 1 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok6 : Coloring 6577 4 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok7 : Coloring 6578 4 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok8 : Coloring 6631 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok9 : Coloring 6749 4 := ⟨12,0x186186186126186189,by decide +kernel⟩
noncomputable def ok10 : Coloring 7107 4 := ⟨6,0x18948642,by decide +kernel⟩
noncomputable def ok11 : Coloring 7116 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok12 : Coloring 7198 4 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok13 : Coloring 7206 4 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok14 : Coloring 7793 4 := ⟨11,0x1861864861861891,by decide +kernel⟩
noncomputable def ok15 : Coloring 7874 4 := ⟨8,0x186186186186,by decide +kernel⟩
noncomputable def ok16 : Coloring 7881 4 := ⟨8,0xa68a48141161,by decide +kernel⟩
noncomputable def ok17 : Coloring 7883 4 := ⟨8,0x186186186186,by decide +kernel⟩
noncomputable def ok18 : Coloring 7921 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok19 : Coloring 7929 4 := ⟨7,0x1861861861,by decide +kernel⟩
noncomputable def ok20 : Coloring 8001 4 := ⟨4,0x186186,by decide +kernel⟩
noncomputable def ok21 : Coloring 8003 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok22 : Coloring 8122 4 := ⟨8,0x11848126a1a5,by decide +kernel⟩
noncomputable def ok23 : Coloring 8123 4 := ⟨4,0x186186,by decide +kernel⟩
noncomputable def ok24 : Coloring 8173 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok25 : Coloring 8176 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok26 : Coloring 8180 4 := ⟨4,0x192192,by decide +kernel⟩
noncomputable def ok27 : Coloring 8571 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok28 : Coloring 8572 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok29 : Coloring 8742 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok30 : Coloring 10786 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok31 : Coloring 10787 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok32 : Coloring 10795 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok33 : Coloring 12518 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok34 : Coloring 12985 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok35 : Coloring 12986 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok36 : Coloring 13008 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok37 : Coloring 13009 4 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok38 : Coloring 13033 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok39 : Coloring 13067 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok40 : Coloring 13089 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok41 : Coloring 28125 4 := ⟨4,0x186186,by decide +kernel⟩
noncomputable def ok42 : Coloring 28126 4 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok43 : Coloring 28179 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok44 : Coloring 28183 4 := ⟨4,0x186186,by decide +kernel⟩
noncomputable def ok45 : Coloring 28184 4 := ⟨2,0x18,by decide +kernel⟩
noncomputable def ok46 : Coloring 29584 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok47 : Coloring 30154 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok48 : Coloring 30210 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok49 : Coloring 30211 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok50 : Coloring 32350 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok51 : Coloring 32352 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok52 : Coloring 32379 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok53 : Coloring 32419 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok54 : Coloring 32446 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok55 : Coloring 32452 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok56 : Coloring 32472 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok57 : Coloring 32474 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok58 : Coloring 32476 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok59 : Coloring 32479 4 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok60 : Coloring 13 13 := ⟨123,0x646252186024868524a1920598618648624498648a4919246261619061491a0921468618618991841a205869a18612190586a11264858688646406606186186184a256058684981a606686049819920a5426186542611a181920a409,by decide +kernel⟩
noncomputable def ok61 : Coloring 17 13 := ⟨75,0x6184918626181861a291866091861261861920616066186492486192192158648186861219890a4684619218618616181a11885262491981,by decide +kernel⟩
noncomputable def ok62 : Coloring 31 13 := ⟨139,0x12184aa146818115069861861a62409a186106660481916a18624465898586186186a0251166126061184a520649461626962249a1a9224a14261614918491a1a81191824189184992109890621849866848184804a52264a50658891862466061861a2618592194,by decide +kernel⟩
noncomputable def ok63 : Coloring 101 13 := ⟨227,0xaa16860585601508658568618485818982a990068680619688a201a1824a48aa644a49a0a825421a20008a8214449162419642294125892459055561a6902065169951505668842064091a6180661a10596069261261a140964198a824419a195a88a424818605865a06480aa1a215248a80020a8a54542512912644925261491485065559aa90202516455112551828054489620429a44a5419098069194681a908a1a468a22216666a,by decide +kernel⟩
noncomputable def ok64 : Coloring 104 13 := ⟨205,0x892a11861685861844984686121602518619092a459821a68162526484649619224609261860904a98909149a460a14899064256206109a1960149989864a0505498990619a119252851a18461804a11226011a5819092a4a54029a8562466584649619226405981860859818909141a524a5692a0854160281064995029960986182a00089091215922498098598986940aa24666a48526285,by decide +kernel⟩
noncomputable def ok65 : Coloring 346 13 := ⟨102,0x1858619089461a18684a058584990a18618611a492186486192189a249521892446921862461860612916149858616198868606814a11261864261864861205a686094096819221498611a18,by decide +kernel⟩
noncomputable def ok66 : Coloring 773 13 := ⟨125,0x12109811a25581818916162186186114861605861262161a186185291891912906284461898421189902452985a2469248986186186184a9191a2499a81a411921868918649298121815a129106a8a850912519891851a218612096658,by decide +kernel⟩
noncomputable def ok67 : Coloring 827 13 := ⟨129,0x6815118611605861686a1a8a58924619485a80691924a96018609188984210689061845a01089a50606511869a0491898a68489982a26486162265598426186249251a186241a8126486869585021505464a98185601840a194060986461a624,by decide +kernel⟩
noncomputable def ok68 : Coloring 908 13 := ⟨108,0x1861918612191861848618618648618618618498618924986192186485a121268462984618918618648906192490698610690989189186189846492125a441a486112998450a86488946261862521860,by decide +kernel⟩
noncomputable def ok69 : Coloring 914 13 := ⟨164,0x592298618624606186268612912920164889041268299901a521815848106a295a121906884498249a06484a421a129851602205096118a81652184866061825406096169121a18560a194914886525246808689a12698912a986458498248654a44a951896a24265845684898906615628818591a192258458105,by decide +kernel⟩
noncomputable def ok70 : Coloring 917 13 := ⟨165,0x186519421862246181a18616286862468648548992619844992129185a652a186251498109822526486121981959041a999026246225521892846142618618585862452244a48685212604896121686a6a2a18604989918982842284561198191a0418a88658120615a60492486124201865285609a029654118125,by decide +kernel⟩
noncomputable def ok71 : Coloring 929 13 := ⟨87,0x64858498612498618646186261a1868612986486121218481862609412612921a186262491891861891a1921a1858906189461981858524248619a142091158a49,by decide +kernel⟩
noncomputable def ok72 : Coloring 938 13 := ⟨139,0xa22025115659a1658902804a122498480669084a18646611a154a692464948a5a462a592449481aa1820496406a200911649992658602504a2244984806a9204a198461a01154a6904a6854969462a492441681aa54204566186685111246162462101a666220,by decide +kernel⟩
noncomputable def ok73 : Coloring 941 13 := ⟨196,0x192158619261899218105a6412860619a90921a45a62696198016812058686486061221186605a9109868862a4112698249850a19052819608561a014186a8149616a251215960a05529062610685620868619a82581945a219465640248914985866064042a11822596811a21096226626248185890619191252982549a011489a254961020049a922196628825962286514,by decide +kernel⟩
noncomputable def ok74 : Coloring 964 13 := ⟨135,0x18586124961211286121892458191a186a18a5044a498619099021a866058619488648491a1628996818586184962054286122492462191a186a0a815498498499219061a85185846a418684498605981a6818618626189861261861068184998841416590,by decide +kernel⟩
noncomputable def ok75 : Coloring 965 13 := ⟨88,0xa19022918461861862618618618912986186186129261861891294619196825185618606629186486186148861924864292618919212940618666185098148860,by decide +kernel⟩
noncomputable def ok76 : Coloring 967 13 := ⟨100,0x98498248586184891585861861891981861860586185261891861a86186186186861681a18918662189618186126188466186184218618486188526488618618618261486186184868956,by decide +kernel⟩
noncomputable def ok77 : Coloring 1066 13 := ⟨153,0x965158498841112925a81a5562051826198651818462119186061a1948624a52046112a11962460152aa24096046921612161861522161091a21928464a84a5842129061a80584429852998162416161294a20619a85806192089298589aa18605a45205a86109296252266061a424a6a016,by decide +kernel⟩
noncomputable def ok78 : Coloring 1072 13 := ⟨141,0xa664614844a59088260548660860606184964264909892188586a0916906859921861961a540a11861a95890624984928449864846a1a18589864941690218606209949425619098681660284291216860612a6611a06645285940688964861a8686218461584204085,by decide +kernel⟩
noncomputable def ok79 : Coloring 1073 13 := ⟨127,0x186190862458184986891868692246182464861249a29646846121861621a605868111a261948921684192486121249a1498618926129918618666086186246114218618a4618681656049994068198261a150684981818618618581861099,by decide +kernel⟩
noncomputable def ok80 : Coloring 1075 13 := ⟨102,0x186121249258648660189a19224484989060504989129921918496a899518960a446a11821619650a0991264859242464550a6905221626891908a8861868849692186061909225248621521,by decide +kernel⟩
noncomputable def ok81 : Coloring 1091 13 := ⟨155,0x56194618618601486186261860601602618924a992251245826186126158648498852245864421849a1161854a12904a4a4861242a89554524a09849a061624a8061891906629225989126242682994886054a164290a99126055a8586461a09262449624626252126a112648609205029460,by decide +kernel⟩
noncomputable def ok82 : Coloring 1098 13 := ⟨149,0x58198458918619184a46246425861861a86126116a9245852216060509292418648618691608526246188414a86524a4a46186258589486844aa18642642192249160618a6590a1981892a462184992a111a1891a102646196029119805a40246a420118648616486258218612461a1,by decide +kernel⟩
noncomputable def ok83 : Coloring 1100 13 := ⟨164,0x906186125848a169058606108188419990918914a2486846a05295192840a0562624185868642561a85885a46858a94814a5904a4192426422921246524821669842816509906498a995092a2519248165804a41a4648949492628566421862189a9088609611615804261899a10086266484a489194986600a50,by decide +kernel⟩
noncomputable def ok84 : Coloring 1145 13 := ⟨149,0x61861864861264861861819861a1861848486818664818618499261861a18618862426462461291860686a186184986246846162186189244819861a18181a4846264862452846186062494284a4891a18621624481186185861618616525509451686484a246485588894a61259824,by decide +kernel⟩
noncomputable def ok85 : Coloring 1146 13 := ⟨205,0x49684621628468051862182199189a1889612585489899a580946254186561a81628654486164129186266061242520421a62156192a022444a0256a11212a448966529425a082582618a06a444a684a518662451a886666024981646158005562a95a48625898919416612180245a121a2252445080a04604496221a18aa15960a618091986819221152a0065591a9481952924660a4000812,by decide +kernel⟩
noncomputable def ok86 : Coloring 1148 13 := ⟨142,0x6124861861a18618618424a261948624246864885861868518a62146485a1a11860618498619285211a92181a11618619086186184a9118184a61924616486186186186688186611a05858861918649212a552848449aa150891269241498581920481981962186846162,by decide +kernel⟩
noncomputable def ok87 : Coloring 1200 13 := ⟨206,0xa12521125a06606198606451689448561621855492994a246182a511a186640921848645858688162065502a42626186868501986249086424692a80a4680564212a1218581a28619462645261a40885129286a1640611a642582a11a184540a648686825a924514a2694210a4625189898426489249289a24426122849489942124958806111a6181952190949942285a45a109a41188160496,by decide +kernel⟩
noncomputable def ok88 : Coloring 1394 13 := ⟨91,0x61861191218624491186191299a1a21618621218618618948496a46182216186486618611a88686198a48861864804849981861586491261864122419218659448920962,by decide +kernel⟩
noncomputable def ok89 : Coloring 1415 13 := ⟨116,0x98626184a4842241860644206194a16622616185849261585821285892649062686481a549861824906066851268619a22a16061818a246622106a1546246481881660124626611862056a591921688212509689055426,by decide +kernel⟩
noncomputable def ok90 : Coloring 3067 13 := ⟨129,0x261868906180618660490a458618a518986a1188619209186525186189160a4606192249918a44a618689621866186606909848618a0589858619461921618612406618906194619205948906624986189864a646184a904624409a1181188581,by decide +kernel⟩
noncomputable def ok91 : Coloring 3253 13 := ⟨96,0x1858618649086186186186181218618618618618648619248612648618618618618646a1161921861618619218a446428624618621621918618619212648864618918621618498,by decide +kernel⟩
noncomputable def ok92 : Coloring 3496 13 := ⟨118,0x186066186186066186189186181986184a24562186192186186186186069852186492186486192186181618589185a12184986186252246409266186099249186184984986252486186490986425826246185a4218921862,by decide +kernel⟩
noncomputable def ok93 : Coloring 3500 13 := ⟨114,0x6186181864a18618618618619821618640986184989862461a18664248618618919246186126186409858641a1a186181861861a448618a416486205261849858625818126198601a4618199249249124926518892,by decide +kernel⟩
noncomputable def ok94 : Coloring 3505 13 := ⟨105,0x6184861861861892648619186186246299218a690618618918184a98645a048612618186126192164862462648918859029261484a16612161849842196405a18409698618524129621a0114a2645,by decide +kernel⟩
noncomputable def ok95 : Coloring 3508 13 := ⟨82,0x18618624612186186185861851a948618586186184a2586908926246190a62461861219201858612612186186186521a69046241092186249a4a1864646,by decide +kernel⟩
noncomputable def ok96 : Coloring 3509 13 := ⟨116,0x606184a464921818498618a46449865218492185261a186189861858648489181a61a1844a612664286246246611820612126245805968945289061860924626498825861861258620a50949614a18a44648198618198,by decide +kernel⟩
noncomputable def ok97 : Coloring 3529 13 := ⟨86,0xa1861982461a1861a18918499218649126219219186105a16186119862162449218629609184992186406262126085921859444a8586189146828462910962246,by decide +kernel⟩
noncomputable def ok98 : Coloring 3532 13 := ⟨127,0x2425861624615848686161a251285a486604a521169811a8512a41a124a112692618918242528948526188686421260841895826251a12918429186606254a2485851a48109608622149918652a0868651962205a40585a21904912862815,by decide +kernel⟩
noncomputable def ok99 : Coloring 3534 13 := ⟨168,0x4865109616421211a18460521a46189121a466192a8449206189a2151a1921826858124016419a48626851089424681844610a9821a442854982445852689524906622a866201a498466a466141921269218a6884861211aaa058456241846618689484524112a61585246180691845211a8509a046a01664aa16162a4a,by decide +kernel⟩
noncomputable def ok100 : Coloring 3536 13 := ⟨114,0x861468604861854a1a0648618918648604a498618a6586186246186861849619218642a680918612646191612604982094498648619212689461866909189426186421258299188816a85294460861946108158625,by decide +kernel⟩
noncomputable def ok101 : Coloring 3562 13 := ⟨111,0x18618618186186186161861861921a24619219249242648246189861860926192581812611a249449861891a186246184990099861858498a50661218686246a6091918925212186184986846184a09521215,by decide +kernel⟩
noncomputable def ok102 : Coloring 3775 13 := ⟨98,0x219824650a40986186241891258561a0612490989186181206466988426186249186464621891898912165619861841a18918619162506a29261a186461861414628921261a09112a86,by decide +kernel⟩
noncomputable def ok103 : Coloring 3776 13 := ⟨114,0x6446a246a1242442129868690618624428619250606044a862619841894860660619948a885821844a60612189a2586184926486184486819281868660865222458196660618616186069246161a84494259458651,by decide +kernel⟩
noncomputable def ok104 : Coloring 3779 13 := ⟨88,0x861918616185864a186489161862918619849848606190861219849861921860618484a9194a21861848618686192a48648245861982651218924652a02524618461,by decide +kernel⟩
noncomputable def ok105 : Coloring 3802 13 := ⟨54,0x186186186186186186186190992186186186186186186246186192246186186186486186186184a4,by decide +kernel⟩
noncomputable def ok106 : Coloring 3982 13 := ⟨120,0x851868618618618618649061909862118619209461849861264858664a1206252486192192261a18612648681618905099981868648618489258892461859225242246509294249862458086814a4425a8529891a19209a5116,by decide +kernel⟩
noncomputable def ok107 : Coloring 4007 13 := ⟨126,0x61a18681891a988616218618186125921991860851262459186186509818850906a41a0954a0648906181a126256486486189291891a2526114688658921a6248499a4218909850a109989148a58184858618152205a16a0a155059a104,by decide +kernel⟩
noncomputable def ok108 : Coloring 4010 13 := ⟨101,0x586486186521862492461842618618948498918612184a1861864866121899186849868461924218498906618466186189184986246122582186186249192129198684986190618948640a5,by decide +kernel⟩
noncomputable def ok109 : Coloring 4033 13 := ⟨148,0x18a602a6164646a901a464094aa6192185a148681121122681868191684a1864861865498484515869468190926811942999018a4440a6052121a51825860589818465084a528692482422558226186126644a29a065259688614216081661818294628644948918652096868648,by decide +kernel⟩
noncomputable def ok110 : Coloring 4034 13 := ⟨128,0x864468062686852246604a06192185224618468164921858858641a42611958952045a1a5486186244989192606064292468446a94921902986129912619224a15024a449261a1890268661608246252215681a186521aa180605285069149a2,by decide +kernel⟩
noncomputable def ok111 : Coloring 4035 13 := ⟨135,0xa186184861210894862461849681861646891891861868618499a1861184991891909981a2a46484861a48a6186426091a18661261861849589849810962614981861219225148588062458499224424985624426424846a461818266219905a4152685029,by decide +kernel⟩
noncomputable def ok112 : Coloring 4036 13 := ⟨143,0x589181a18585861a186185858621918688611a22518612049a85561028252852061218618198562a05a50a50994a804689182058685849a12648581a901918482581a225186120640a944568a281196621212618198961485a6591a15206281921a1586225862114896086,by decide +kernel⟩
noncomputable def ok113 : Coloring 4042 13 := ⟨94,0x6186186186486186186186186186186186019861921921861849a186189186118992186186186186186126186185884a492161865068468911a19218460684984a161921a118,by decide +kernel⟩
noncomputable def ok114 : Coloring 4047 13 := ⟨148,0x64898586864a161618186261a0618a44986189a862184949921a11a205498626150611a42618128612186164929211492605869425a0849849a1898989069186149294494861a1262521a0590488489621168444292244a4448664a01910198612125891885a462189619a18598052,by decide +kernel⟩
noncomputable def ok115 : Coloring 9841 13 := ⟨71,0x86186186186186186161864861261864861868618619218618618618466486186492189181921868464861861861864861861251a0,by decide +kernel⟩
noncomputable def ok116 : Coloring 10174 13 := ⟨79,0x9219218618618618618618612121861861861849986184989186186186186186189498618618918921161861918688618191864862642190658892,by decide +kernel⟩
noncomputable def ok117 : Coloring 10580 13 := ⟨100,0x61921861862618618498699084a624581a1861861919106a11a486118848918618618686126409989181a1446689a118918911a948296490890498186184861644986481861485a189418,by decide +kernel⟩
noncomputable def ok118 : Coloring 20383 13 := ⟨188,0x9a4a1148891864a1a86152604864612a6106865816988658112169aa1884628198621186414a841016524660a145a2a5121a262659024a50a1848519a262005a1015a14460a2494a12006461861a12918586024498a5490864a5149851a4482a1a09951268812926181864950568258925821519082a254096626892995210190812a69405886a052959094816,by decide +kernel⟩
noncomputable def ok119 : Coloring 21080 13 := ⟨141,0x509261866241a1851a11861584264a29a08512a010984581506625864868618520868466488a4998181950a861a1486184a44a61a686168651891841906a6250a821689452188458821861619204954992428592a025896118586862461a15209921486601961801229,by decide +kernel⟩
noncomputable def ok120 : Coloring 21089 13 := ⟨118,0x1921861918686126186861261918618192461861219181861861a19642214949219184249824618652186861849861848616486486161891848612984921861898585861861a24424698242685a062918a5218624184a618,by decide +kernel⟩
noncomputable def ok121 : Coloring 21112 13 := ⟨162,0x1685618a46184266240a446160198491a06184a1206892159266841a1a14824989490929a88542811a984221858590619a916099219092949212269524884a511846844a48a112918195246416128158624988499a44619146a046a06456088618451a09482066529119958809a14241990969a86181220a69,by decide +kernel⟩
noncomputable def ok122 : Coloring 21113 13 := ⟨96,0x86186192486126186184896186185906186186186184a461892511a4086186126186186126148986186186126a4648498425a18825612625142a9851921891860612166240a6062,by decide +kernel⟩
noncomputable def ok123 : Coloring 21322 13 := ⟨125,0xa1486161918624522461866248952486a46215286814852185860618601861606246246109260981986a1604a9198162462189184964895884a54a16098689429a18589061842246261605a246421a2198066488486861650618a158512,by decide +kernel⟩
noncomputable def ok124 : Coloring 21325 13 := ⟨146,0x918486061258606161816212268611861860664868618498424a52606862691889192186192122588124a468618a19286861898644a01a1615864091a66189246606468461125a052686458419089186126254822442985a406192292521a15248624548a12469119921258618,by decide +kernel⟩
noncomputable def ok125 : Coloring 21349 13 := ⟨156,0x40986192001a616609421895a46a584a021a2522844986858a60614a26542a5288450a861095854a6490924846816129465459429861896a10260129628846661418aa0518944815a252102981495a2621204892261a14985856821108692562914926400669104990a19a261189865281856009,by decide +kernel⟩
noncomputable def ok126 : Coloring 21798 13 := ⟨86,0x8618612618618624484a586246192184890642a05858619218918616625822149861924864861849919881849862464912589466482186246612186811a1a418,by decide +kernel⟩
noncomputable def ok127 : Coloring 21807 13 := ⟨88,0x124186189a181a690290626161a1061899249185862592156248616241981062921924498246924542224499189849098a4612a46092a6044a918642592461920589,by decide +kernel⟩
noncomputable def ok128 : Coloring 21816 13 := ⟨122,0x6646249a4a186486606190262651618618449a49856186126181a104a18481861a01806504860624594248618498a4602915626186185a52498a91861291125a25619189252a20805916861819885861948218405884a821984a1a,by decide +kernel⟩
noncomputable def ok129 : Coloring 21817 13 := ⟨140,0x65458624926860469246861862521261a84a161861099210894618126216246186606185885858655218621895a125885a184606892986184986486819098498616246819189161849849861861864861a161229149846185224084259285848606108a1a121a84a,by decide +kernel⟩
noncomputable def ok130 : Coloring 21832 13 := ⟨71,0x6186186864864861a1861861861866124624618618619218900666186189464861924618619218612614898186246486192181a16,by decide +kernel⟩
noncomputable def ok131 : Coloring 21841 13 := ⟨133,0x615848610614626206216184861924921a11aa186918586886486189186186486182984246225012185849942864891980986a1919098658848584886191861891891916861848109896a118612498618918614686648449a646211962481219862168,by decide +kernel⟩
noncomputable def ok132 : Coloring 22780 13 := ⟨62,0x61861861a186186186421861861261861261a04612618646486252609612186246189192189186845a81186149886,by decide +kernel⟩
noncomputable def ok133 : Coloring 22786 13 := ⟨46,0x2461861861861861261861a1489189186189186192186186291818618249861894586,by decide +kernel⟩
noncomputable def ok134 : Coloring 22840 13 := ⟨52,0x4a1861861861864861861861906246192186426185886494889186185886186188586186186486,by decide +kernel⟩
noncomputable def ok135 : Coloring 23107 13 := ⟨76,0x461861862461848618486185a1261891861619090618618618618618624686185849892124989186261a846618618948640266521528a0496,by decide +kernel⟩
noncomputable def ok136 : Coloring 23108 13 := ⟨53,0x224618618618624648461861864982252192186246186184926211a1849846a51a5064864864861,by decide +kernel⟩
noncomputable def ok137 : Coloring 23109 13 := ⟨56,0x618618618618618199486186252109864849861861861861809698618619220166486186186108685626,by decide +kernel⟩
noncomputable def ok138 : Coloring 23110 13 := ⟨46,0x1861861861861861862461861861891861861861861861862521846260a5486186186,by decide +kernel⟩
noncomputable def ok139 : Coloring 23119 13 := ⟨57,0x186186186186186186186186186186246186186186186189184686186186186484686189186186126190,by decide +kernel⟩
noncomputable def ok140 : Coloring 23137 13 := ⟨80,0x6186186186a1861861864869094868846192125219186186186186498806648624618521258991861842586249861861a850211861861861a118606,by decide +kernel⟩
noncomputable def ok141 : Coloring 23145 13 := ⟨37,0x186186186186186186186486186186186186186184986192486484,by decide +kernel⟩
noncomputable def ok142 : Coloring 23163 13 := ⟨76,0x258618686186186184986186246186186186246186184269861818618618624498612618618648610a592426216484985a152248610a18950,by decide +kernel⟩
noncomputable def ok143 : Coloring 23165 13 := ⟨79,0x1a86206891884626186184986861526186498186189868642518549026119848618611a481869816126126186421529186042668461845a8164a28,by decide +kernel⟩
noncomputable def ok144 : Coloring 23350 13 := ⟨83,0x98858619218618618618616186186186246185886921861885861921861849861861211a1861862461849849098618619098618618618648618529246190,by decide +kernel⟩
noncomputable def ok145 : Coloring 23380 13 := ⟨90,0x6186246161849848618618649218649186186186126186192126286461a12458618616426214a4614a2508611a184929852844626192a06818588589a11260616218186,by decide +kernel⟩
noncomputable def ok146 : Coloring 23404 13 := ⟨82,0xa18494986186521861861858618586124a11188690926246862441a1861858618684910924a518606246508a192186189848644a2164589129912186a09,by decide +kernel⟩
noncomputable def ok147 : Coloring 23405 13 := ⟨95,0x48618686186486192185861891891a18646186189186186161911a10961860618648619219826186186184a1862162461861861818614a22052126649a1610268189a25509449,by decide +kernel⟩
noncomputable def ok148 : Coloring 23407 13 := ⟨61,0x61861861861861849861861861891264861891261861a1126186486606126186192291186486186186241468942,by decide +kernel⟩
noncomputable def ok149 : Coloring 23827 13 := ⟨39,0x618618618648618592186186189181861861849261860498618618646a,by decide +kernel⟩
noncomputable def ok150 : Coloring 23836 13 := ⟨68,0x86186189186186186246191611a184986192186186484648618648918649211a186186486218885612588918629144a8186186,by decide +kernel⟩
noncomputable def ok151 : Coloring 23845 13 := ⟨71,0x6624648619192181862461218686261254a1861926062461a19249186192421860606129861981892462162164921849498625081,by decide +kernel⟩
noncomputable def ok152 : Coloring 23871 13 := ⟨56,0x8619218918612686184921861a18186192189186184262449218646065861849268498465826841a161,by decide +kernel⟩
noncomputable def ok153 : Coloring 23872 13 := ⟨60,0x1646618612681868618618618621618919a04a618612641860619218618621619819218618612618586016122,by decide +kernel⟩
noncomputable def ok154 : Coloring 23882 13 := ⟨55,0x61861861861861861861a1861861861861861218612649218618612618618486186186486186186461,by decide +kernel⟩
noncomputable def ok155 : Coloring 23892 13 := ⟨80,0x64861861861861861268618618618062448918618468624616641a2582468618618618918618618986186186048610629186199091a05688650a1649,by decide +kernel⟩
noncomputable def ok156 : Coloring 23985 13 := ⟨48,0x5461861861a1a19218606184861261861868686186124894818618618618685885818616,by decide +kernel⟩
noncomputable def ok157 : Coloring 23986 13 := ⟨47,0x861861861921921861861891861891861861861861819861861861861618186019948,by decide +kernel⟩
noncomputable def ok158 : Coloring 23989 13 := ⟨50,0x861861861864618618618618618a461861861869218618618618618066186518844864860,by decide +kernel⟩
noncomputable def ok159 : Coloring 24013 13 := ⟨82,0x686189486186186061862461a192186184a461861861619189486184986186186261868461219218618625218648668198611819818161a18521858929,by decide +kernel⟩
noncomputable def ok160 : Coloring 24039 13 := ⟨45,0x861861861861861861861861861861921921861861861861861861261a118586250,by decide +kernel⟩
noncomputable def ok161 : Coloring 24041 13 := ⟨44,0x186486186186186186186186186186484986126186184986186186186192186186,by decide +kernel⟩
noncomputable def ok162 : Coloring 24043 13 := ⟨76,0x49261864922460641618618694861912918912499210682549246864942868949250648609898518648162588610a92991842605a1898060a6,by decide +kernel⟩
noncomputable def ok163 : Coloring 24044 13 := ⟨46,0x61861861861924861861891861861864861865281849896061862419861861582188,by decide +kernel⟩
noncomputable def ok164 : Coloring 24046 13 := ⟨80,0x4986186161861861860662642618618846486186109948614a24a46246261861861862462641a18918814989186109948614a066186492091861261,by decide +kernel⟩
noncomputable def ok165 : Coloring 25546 13 := ⟨54,0x186186186186186161861861861a186246188586186184a618618624642184989186185621841a19,by decide +kernel⟩
noncomputable def ok166 : Coloring 25549 13 := ⟨83,0x6928486189261851989186186186186858619218618618586924119819848618061261a118618661121921860661861a1848489618624606582066846528,by decide +kernel⟩
noncomputable def ok167 : Coloring 25615 13 := ⟨51,0x61861861868618618618624918612186186186122461861921928521856188618618a4452861,by decide +kernel⟩
noncomputable def ok168 : Coloring 25618 13 := ⟨60,0x51861862461a261891a18498618606124618618624618261861818498498616210648618618619286861849916,by decide +kernel⟩
noncomputable def ok169 : Coloring 25642 13 := ⟨49,0x1861861861861861861861861862449861861861861861861861861862449861861861861,by decide +kernel⟩
noncomputable def ok170 : Coloring 25643 13 := ⟨62,0x861861861619211a186186186421a118618618618618646186522186186186862461861261861608684616188624,by decide +kernel⟩
noncomputable def ok171 : Coloring 25648 13 := ⟨54,0x618618618618649218624618618618618618618618618649218624618618618618618486161a18486,by decide +kernel⟩
noncomputable def ok172 : Coloring 25670 13 := ⟨44,0x86186186186184986186186486186186186198184986186846486185818618618,by decide +kernel⟩
noncomputable def ok173 : Coloring 25672 13 := ⟨50,0x861861861864861864861861264861852842961922462449921862485261861861861618912,by decide +kernel⟩
noncomputable def ok174 : Coloring 25673 13 := ⟨52,0x89486612186186181862461861618618662148618611984a46192261861861852606986806118,by decide +kernel⟩
noncomputable def ok175 : Coloring 26013 13 := ⟨50,0x861861861a18426186185861921618618618610991861861a486188460661681868521849a1,by decide +kernel⟩
noncomputable def ok176 : Coloring 26015 13 := ⟨40,0x861864862508612618618a4618618924586126189182468458861910a64,by decide +kernel⟩
noncomputable def ok177 : Coloring 26016 13 := ⟨69,0x8618618618612486186124261861858919286186186186185849862458618498614686164a1186190622528648061862461988a,by decide +kernel⟩
noncomputable def ok178 : Coloring 26023 13 := ⟨48,0x89186192184859098618618586126186252061861861864814a462461862648918589229,by decide +kernel⟩
noncomputable def ok179 : Coloring 26042 13 := ⟨55,0x6186186186186486186186186192192186186186186186186186186184986186185a11a18612185281,by decide +kernel⟩
noncomputable def ok180 : Coloring 26061 13 := ⟨66,0x6186186186186186186186186186162648924912644861861861861861861861861861861861868584924926189818618,by decide +kernel⟩
noncomputable def ok181 : Coloring 26078 13 := ⟨79,0x2186246184986161861a42610a04985861861261a189109861a29a18692486486186190885849152a45814685861861861942850985891229402,by decide +kernel⟩
noncomputable def ok182 : Coloring 26091 13 := ⟨44,0x2461898618619218618618618618618616186061860652861892461862460960,by decide +kernel⟩
noncomputable def ok183 : Coloring 26095 13 := ⟨50,0x2186186186186186192196061862461a225186186186186184986192114a61862461822512,by decide +kernel⟩
noncomputable def ok184 : Coloring 26100 13 := ⟨24,0x186186186186126186186186190986124986,by decide +kernel⟩
noncomputable def ok185 : Coloring 26104 13 := ⟨42,0x891861860618616186186246184898612618612250989521864861894a1498,by decide +kernel⟩
noncomputable def ok186 : Coloring 26134 13 := ⟨32,0x186186186246186186186186186186186246186186186186,by decide +kernel⟩
noncomputable def ok187 : Coloring 26182 13 := ⟨61,0x6186186189186186006612618619621861891861864861861886186186186918618618185258861a11861861861,by decide +kernel⟩
noncomputable def ok188 : Coloring 26188 13 := ⟨70,0x61861861861861861a1861861861861890618618618618648618618124986189186189509861a11861861861a119824949218660,by decide +kernel⟩
noncomputable def ok189 : Coloring 29212 13 := ⟨19,0x1861861861861861861861861861,by decide +kernel⟩
noncomputable def ok190 : Coloring 29213 13 := ⟨10,0x184984986186186,by decide +kernel⟩
noncomputable def ok191 : Coloring 29941 13 := ⟨8,0x186189186189,by decide +kernel⟩
noncomputable def ok192 : Coloring 30064 13 := ⟨26,0x86186186186186246160992186846186164818,by decide +kernel⟩
noncomputable def ok193 : Coloring 30088 13 := ⟨19,0x6421868611981922911861868611,by decide +kernel⟩
noncomputable def ok194 : Coloring 30089 13 := ⟨26,0x186186121986186186189906186186186186186,by decide +kernel⟩
noncomputable def ok195 : Coloring 30094 13 := ⟨17,0x186246186192186186186184,by decide +kernel⟩
noncomputable def ok196 : Coloring 30121 13 := ⟨16,0x186186246186184626186186,by decide +kernel⟩
noncomputable def ok197 : Coloring 32117 13 := ⟨26,0x21862619212618186185861861819618698484,by decide +kernel⟩
noncomputable def ok198 : Coloring 32120 13 := ⟨26,0x18618618618618618611a186186162186186186,by decide +kernel⟩
noncomputable def ok199 : Coloring 32128 13 := ⟨32,0x5860648618618618618618618609819261861861861861a4,by decide +kernel⟩
noncomputable def ok200 : Coloring 32153 13 := ⟨18,0x18618618618618618618618648,by decide +kernel⟩
noncomputable def ok201 : Coloring 32170 13 := ⟨19,0x1861861861861849861861861861,by decide +kernel⟩
noncomputable def ok202 : Coloring 32200 13 := ⟨12,0x186186192186186192,by decide +kernel⟩
noncomputable def ok203 : Coloring 32204 13 := ⟨8,0x186186192486,by decide +kernel⟩
noncomputable def ok204 : Coloring 32234 13 := ⟨11,0x1861861861861861,by decide +kernel⟩
noncomputable def ok205 : Coloring 32584 13 := ⟨33,0x6184986181922918618618618611986091861891861858864,by decide +kernel⟩
noncomputable def ok206 : Coloring 32585 13 := ⟨22,0x61860686186244642624a45818652216,by decide +kernel⟩
noncomputable def ok207 : Coloring 32587 13 := ⟨30,0x218618686064861861861918499189186181a91160266,by decide +kernel⟩
noncomputable def ok208 : Coloring 32615 13 := ⟨21,0x1861861861261861861864825868491,by decide +kernel⟩
noncomputable def ok209 : Coloring 32639 13 := ⟨27,0x618624186464861862618192181681986486484a,by decide +kernel⟩
noncomputable def ok210 : Coloring 32642 13 := ⟨28,0x648624619068648618618606618614a60618464a0,by decide +kernel⟩
noncomputable def ok211 : Coloring 32655 13 := ⟨14,0x1861861861861861861a,by decide +kernel⟩
noncomputable def ok212 : Coloring 32656 13 := ⟨28,0x186186186189186186186186186484986186186066,by decide +kernel⟩
noncomputable def ok213 : Coloring 32683 13 := ⟨33,0x986186085861861960606618648486489129161906284681,by decide +kernel⟩
noncomputable def ok214 : Coloring 32685 13 := ⟨13,0x1861861861921921861,by decide +kernel⟩
noncomputable def ok215 : Coloring 38680 13 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok216 : Coloring 38686 13 := ⟨10,0x1861861861a1186,by decide +kernel⟩
noncomputable def ok217 : Coloring 38734 13 := ⟨13,0x8618618618618619184,by decide +kernel⟩
noncomputable def ok218 : Coloring 38765 13 := ⟨3,0x1861,by decide +kernel⟩
noncomputable def ok219 : Coloring 38788 13 := ⟨14,0x1861861861262461a10,by decide +kernel⟩
noncomputable def ok220 : Coloring 38795 13 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok221 : Coloring 38821 13 := ⟨4,0x186186,by decide +kernel⟩
noncomputable def ok222 : Coloring 38851 13 := ⟨18,0x18618612618618618921660912,by decide +kernel⟩
noncomputable def ok223 : Coloring 39004 13 := ⟨1,0x0,by decide +kernel⟩
noncomputable def ok224 : Coloring 39008 13 := ⟨6,0x18618618,by decide +kernel⟩
noncomputable def ok225 : Coloring 39013 13 := ⟨7,0x1861894861,by decide +kernel⟩
noncomputable def ok226 : Coloring 39061 13 := ⟨20,0x861891861864868924610661860199,by decide +kernel⟩
noncomputable def ok227 : Coloring 39067 13 := ⟨19,0x1861861861861861861862520619,by decide +kernel⟩
noncomputable def ok228 : Coloring 39121 13 := ⟨22,0x861861861294861981864861861861606,by decide +kernel⟩
noncomputable def ok229 : Coloring 39337 13 := ⟨12,0x186186186186186186,by decide +kernel⟩
noncomputable def ok230 : Coloring 34 40 := ⟨277,0x58618618618618618618618618618618618618498618618618618618618498618618618498618612618648618618624619098618918618689461860449a18618618618618618858618a46192164212618618619219098618660618626091a48618984921861861861684618618618618618618618618624858618581a924184661a14861849a16189186124841a914a15a448485989206426586126289942a5066125a250a924212049a185152686252499098624998111aa112294299289119069298451684211608825a100a04512,by decide +kernel⟩
noncomputable def ok231 : Coloring 763 40 := ⟨382,0x616806618624986246426489861861885989490986126469218924609a484a6186246262912918861894861616186129184921a18686186864860865486609a126408161602a144118648812494940252102629818620586151921861896090581849988149a612058268240661a16286462121604609262811848950a456155a6221806412512686626a6069262284416a190591216142421a46645060649a181a126459221a26a41a616a90605502420561699119219846852618609466a4966282689290946225a25915a420a55046852909aa25a21a60465a4615218961915528a54824556586514606642065a115062628918621886a0960982219492289011a20945a41409a85988224928044282194a1a01095a68124045a80190,by decide +kernel⟩
noncomputable def ok232 : Coloring 764 40 := ⟨271,0x464864861261921849861849891261861891861861861262462461a186186186245a061849624624618926186509920648689662428122518498180589049068644a442616186186181a50662604986614198609902a56188461909a189186252065a118616861618a0a426849a2452a1264618918660614692050529202569a21611298692449a2195a16280159225061684924202669448589a4210a58845861848625820a015a4050924612618906584926846980181892262a462499056a618618512a6944241a641,by decide +kernel⟩
noncomputable def ok233 : Coloring 781 40 := ⟨386,0x9a5861891861868449a061861861861819a8461098918949908648618686091592892091868508919818898649285181824652980985242946096216860952192108a658626621849084868680646188a51a1a1858662458a5129a1640928891942102692064a4521986254858646162864285492468a4961a5a0622a60a526248509a20144a4858a44009246458686629491189891612a49086a588a9860945685149264a492221200948691905084859261225248a659604201484a9626244819a14a6441805945891000859a8864a45654890681049448290509665545a5962a4446609a11812a1a51260964a0919a606891a4518a168581a064a824265a0410964295aa10951a56149a61844808a8411401a446a064256518962010260581,by decide +kernel⟩
noncomputable def ok234 : Coloring 866 40 := ⟨246,0xa21861849921864864849861891816186186186185261860468912a46186261861861861899218625a061a05861846601986126492884951259115a186059921258098618918a561289181918648618612619224949199224060621985861121a186188581862845886858498a61691091218918642618586264665262186404885925a86126a521696044666098142068885494a21889461862418a5a2841685aa0584a049a16598885008915260606186142014a912096,by decide +kernel⟩
noncomputable def ok235 : Coloring 871 40 := ⟨257,0x26124986061894921860686186186184986186522246186185886126186a1862458618604291912689298919224918618986184a586186182164486198885a1a186189186186181992160862162461a25096412198126189186186485826191618a0649048819aa191881640849a9214255a604650a44624664249664244aa4618459a11861108894912a81989665088986960a26a8451124942949064889252186816950692609462448410a642648901081a551108a56601864aa5186196009,by decide +kernel⟩
noncomputable def ok236 : Coloring 884 40 := ⟨336,0x92618618618486186186186185891a1a18619189186181a18618914992142661861098521925212a6462918484858989616186192211291610a618618a1281214a582121a4a461096899906120858489484618468618016460120069609191869240a66110a4685142622521269250a5029198018918848205621912461981560461a4924a6186464861a260126a199119a42984a452960aa44912901686a4121919a252181a84a44691214a9468914a0126656112969a940a865955198496218909118a45849209601492a25528a921a46a218954196609091861a2429491a0285552a0a4a050468609245a18081a51648661461a5802048811986,by decide +kernel⟩
noncomputable def ok237 : Coloring 947 40 := ⟨210,0x618618618618618618618618621161920498618686066449861a18988486181986186186181a198189482626121819861861858484a606186186029185861494a18618624616061924618961921868648611aa161891818661a86484924611a1859246241265086186246418a194121861894844a61981958861862161a1a192486856a602445a82616244292912191a685060409124a4611a18162116,by decide +kernel⟩
noncomputable def ok238 : Coloring 1105 40 := ⟨218,0x648612626426246161861861861861861258925818918618692149a1858624a521609186194a061258190861261646251291a21922161861862251a48061861924942891849069616056a421861921261894168086491894091a864a062625096018a25058861848986481a1949242092a95491519951a22a594429025998428a1525a1a184891848660424a29050a198846284629a106a8506a1018210549844986a5,by decide +kernel⟩
noncomputable def ok239 : Coloring 1161 40 := ⟨285,0x1864861816921861a11261846884586121616189191896890629186261861248a18924606186246186a081486486256201864868689689909861a18586185852186184998260141a64920661a86922506a9a2116919218499189a0624526169861260618191009168805890092468606a1861a4864864858609949421864518992868860a5165aa86116061268542614aa45858926224619a5a005a644189246868606186189246489469006869189186148496404609604286191261894489241965245224604884a6919186092461991260560440,by decide +kernel⟩
noncomputable def ok240 : Coloring 1187 40 := ⟨302,0x186189186186186186189186186186181861849916429186186185861a2618a526218618619818448861291096184661098498612858648616a142091891248468616086492606164910666861890490a6a2a1868141a00596858618216618186064861298609981921898184a64418968a81a1858664824a49461849866104a9194684259891a8252685949490928465246a241184641248594611aa506a18462165a650a0496a886292a426861862410961986816462100494266199622168515059a062408482519084a44984248185124825192428125a062286aa02594594946,by decide +kernel⟩
noncomputable def ok241 : Coloring 2933 40 := ⟨313,0x9860618618648586184986186184911a861861a1921a118614a0612498496248606986186241998986a1258605a18624189492988a544855159888469486a9849281612614a4862161260056185a44998965212091421a60618618a619814a06489506919209194561a14a1a426862182618522161864908a6250566a2842141628418aa1918619045a18484942a1914a285025a0240a42618a518918818694a0526250621642596424a124226858a8682060999a0620242148685861860416aa54184249984942189441a11a6221055a0558a1545448495404541258812a990922692425a224a15920a1,by decide +kernel⟩
noncomputable def ok242 : Coloring 2941 40 := ⟨142,0x1861861861861861891891864849861861861861861861861861861861861861861891861861861849861861861861860641a1861861861861898624612618618624619224924624916186186618498649081961891261891861861a548184686484924985a480986182,by decide +kernel⟩
noncomputable def ok243 : Coloring 2950 40 := ⟨206,0x498618618592186186184892461861988612618912946186186244989186121921861861851a8616484992124986861261921848612a4944a62464861a1626492896252192489464918482464211a186128586859219a11261619828561861861925885a2291864a446892a464989892616605846644641a9148918648618486060689484a4618060485202411212a5a8901269180942a061060,by decide +kernel⟩
noncomputable def ok244 : Coloring 2951 40 := ⟨260,0x61861861861861861861861861291849861891861868461861892461861861861861861861849861861891921864925461858624611a48649218481a462468586861921921861891618618689192244898618618542158618649216186861864a9842989192845894642648618521621a4461921858484a1250958628445981914a61995a59200218686215684690592a6a8a94242261861861291849909264265086916484898498486219658a2868050a0405a910228125289a6405012a12029240,by decide +kernel⟩
noncomputable def ok245 : Coloring 2968 40 := ⟨201,0x81861861861861861262462461981a11a24626849861a4184986186185860618618618612618568a18618618918618618918618618181258660618618618498618609190a66859522919188624611a1861848918618649821488526249114892186486184661245a885a2162924561a481454a484660522265095848586192261849a124498662949109268224618488652a48620408,by decide +kernel⟩
noncomputable def ok246 : Coloring 2977 40 := ⟨247,0x5929192186186186186186184a461891861861891849864861861921861862461261a186161862464261862448946486189181861861824619068625206488586861264589441a1126914618908121845298642141a49186181829091819a8586a6818992218949891621920182426186194885a6258618415aa045864866186512181024089491861912294462211912485a1482624686218960615469909019828868928516192942a96981960988911866291a484a26199,by decide +kernel⟩
noncomputable def ok247 : Coloring 2987 40 := ⟨298,0x4461861849861849861861621a6091a129191a18649218616061861a184868494858692242462619a886244818606449199894254a19610661861852919818606261605a04924816a19092498181a61245928686804189912049889982192a1612619219824861852618a6168a61505890614a4952a868859a04484986812461128a4498188464101a0611181848992122211919886101a192158458a246589185089052194255086256466918844a2469818149849129060964586626288416222a58166160619245852288911a26494996a6960621a1528468601a95904,by decide +kernel⟩
noncomputable def ok248 : Coloring 2992 40 := ⟨309,0x126484686189861964248612612618618619224626192486244986642604686189192194864849a129486186426261819186189449a4a1616194861622449168918526188509262612981a686486091921886186190a4648648961894468616161846685958526906224648a18588952066188646490a1881894628462261864606924489810122064a561864264864094956212168aa9052946486198461a11918a154698550a4aa2112619a0492162598628a6044425092098129962408522526821950499844881915a052a851129a54125209580a091920096a521200a4a8441a282489014,by decide +kernel⟩
noncomputable def ok249 : Coloring 2995 40 := ⟨146,0x1861861861864861861a1865219224918918618624648646219061a18618618618618586186184a18612459624861a4849921861261a24126186186245a1861865218618652211862462925946426861198a46a205590891864892626221264588126016106922646484801908,by decide +kernel⟩
noncomputable def ok250 : Coloring 2996 40 := ⟨215,0x61860661861a11861861861861861861891861861861a19218618618619224619026181986186186186186486185261921891861861812618618618588618619218625186486606189185861921861861861981861262618496190819260625098625602691864218605a816219126246258680618618625206526029a14a864618618649128585a248a458061868662069160918925928a40146245894188644,by decide +kernel⟩
noncomputable def ok251 : Coloring 3076 40 := ⟨165,0x18618618618618618618618619218618986189185862461864861861861861861861861919218619224618618618618616189921928686189856161a119886181885240649806261862461a1861892564a6921098851648695848184a2598956892606629041989211a6204240a44961216465a80462121a2414021,by decide +kernel⟩
noncomputable def ok252 : Coloring 3077 40 := ⟨292,0x18492618618618618618619212618426066518918582925486061a186522186246186061861098621605618648618618918648606601a05294a81a54842661269121819891129611a49a12298a5422540899a918642918914298618904986540426192610854501868594184961816098621184986a6805a461686049485501aa19060844618641a6492295989425a05a1861889262518682416015982149aa5422a151258260612684990048a690921088568485952848a12a11a018492498a4619291aa299892914a2484948991a2461a42452584a1921a1884,by decide +kernel⟩
noncomputable def ok253 : Coloring 3173 40 := ⟨233,0x48188586184985618981606062264252629186189186185864292548606264618585861261861291a461908611a18a68618498198291a5286a2660a412646452624618982859861861a189856244826185a184a11921842926a6044868118866186186190961198669811a18906468668150612260906918424a28941641a10686190825828166186906188544912a584889451261840658861902024425a9216509864902558481a18169096256,by decide +kernel⟩
noncomputable def ok254 : Coloring 3174 40 := ⟨259,0x6126186186186246185881908a462512498606462186246125261860590986462491862606126125226186590862618652248586124842452261842624619858121098161859212125618916881a1486216904529621612511a5258a810488a05864a06a2565921198624618852448652684614681620911a24a51890568846898642025112948691894609588004982065895a9049898648612618188845690a1148698858621194694aa0185206618959292292aa054286a9a18886456a2268606,by decide +kernel⟩
noncomputable def ok255 : Coloring 3181 40 := ⟨283,0x20986186189861861921618618618618626186484986186189461861891258616186186186186461948186912618618686161861884989191261a861226462191612618648528649186068612588606406062461919868846186164259a012619212062461226268498619819155924810612a06186186192486189892588862458a9106a64868664a448851842618261816489a1021818520992a26084461426496194a44a6186a105921826129852210969409094984991884598662181268940a60885189246a15a9518919806455820648a,by decide +kernel⟩
noncomputable def ok256 : Coloring 3183 40 := ⟨245,0x118618586186186861261981861624618189124a1181261861924821918628424192662185128645892618189126462521885861861a06654821186266a1a06064a1129918549621918618619248586186109a184a6846a4662680609592129256448951a9860648a461262252896045291a42611045aa4a894644912846425a1219a58162452a085299882a590421816186162246484262190926224181542829488491a2991192094059989894016a211920542962811,by decide +kernel⟩
noncomputable def ok257 : Coloring 3184 40 := ⟨183,0x61861861861861861a1860684618618612618618989864891618618618624918186122511a186246186189199084986261924859261844a6648618618618499188496198186908918844a18625460a118618a9180616958a521586861918a649521849a1619049118181861862618644a1891260a046968064886581812599a9012814824609449842,by decide +kernel⟩
noncomputable def ok258 : Coloring 3190 40 := ⟨271,0x126189246486198246489118618612606891866816186091a8616186111a186186126551a82990624861861861929286892856215818618618424899585291864a4521852126845aa28a4645211a0189a089049a2462118618585861891849a081198a62618526494a2a6654489a11885465a0981805a4865a1042619805126409a06125816219a21261052249280164958981429a1816260064460046529014aa4689129919026192084198496299801950925a9124629186846194620992089504299160468491a065a6,by decide +kernel⟩
noncomputable def ok259 : Coloring 3192 40 := ⟨244,0x1849861861921861861861618986168918186268189186186192192185260619219449a921818a59184986184684a59215922456486186521948918646185884860069005a064481818518990598586619186246186688a149a1a09a590a856486694164a929822446861609a16481858a41918850264a166128564625189119240880a58291464854929288028a49189129190846a1205258862514a95068469864a006a1509861892606126829a18081946062486012,by decide +kernel⟩
noncomputable def ok260 : Coloring 3203 40 := ⟨250,0x2186189861861848619218618618624618618a44624184986449918918698949186249a04921864921861908984919864951861928a91861861862521982621186869909811a8026185861219284a6842186126486192124a64861618944a6185201a491165852066246854998920912198629122682064619202250066861a1686186129098a5198425aa4449221509564624581812a9461865211981481a121941a458686489990129829462244912a008154519650a0885642a,by decide +kernel⟩
noncomputable def ok261 : Coloring 3211 40 := ⟨161,0x86186186186186486186186186186186186489849861861861868461892462520618618618618618191198616192241861898616246522189184a62618626049961a09049a461218498814992412964865486868468458618624814618612a9426126489249981860586404a98618618160660961849112a1,by decide +kernel⟩
noncomputable def ok262 : Coloring 3237 40 := ⟨283,0x61861861862461891861861861861a18648618184a48586186091861a116186291859164225a0561218986186126261a4014984292211a18592254849861aa18618618604981861818686246864826591861a186026521862585a18618612611266861098619261861265129184584a51985849861291862461a849a186189218949a118924a46258848126186186089612610920a1112a6915186215a49489142525421862618618625606126105229211a49489861a844868949941a1858918042626428520820991206185948612186464a9,by decide +kernel⟩
noncomputable def ok263 : Coloring 3258 40 := ⟨232,0x6186186186186186186186251804986186261864849a9089606186462161891898618685088a4621186426185861261a18159212624a16158864898588449a2161a8926424482960498060584a461621849a29924251a858a4864a24215198862161261862625061868581261294858416619945486862828801691599656061a8568482459461864869058606190986108868846126062a84491291922099214066258a095184808149624a154,by decide +kernel⟩
noncomputable def ok264 : Coloring 3259 40 := ⟨165,0x8648618618618618618648611a18612618618618618618618618612918618624618618624618612186192184986246128586161861849864858619218259218618618918984686186246186186161218624610a61891862449918586818619218498618614a1261a1198625219221186906061a460644a916408a61,by decide +kernel⟩
noncomputable def ok265 : Coloring 3286 40 := ⟨236,0x4184986186109868a258662192891098654261a004906184a5189181846a4261869461921242246861861861862188522252186906091a494a4618464856125181860a4462160a15948661092159881a1a64162225098918182646166424612844892415860618992819a4618a8198a45818a520a25669029921a8189184616240905a492066811860a14689284618914864884a4659189486186155804952612606421a56a6118986294214a4a5640aa5,by decide +kernel⟩
noncomputable def ok266 : Coloring 3292 40 := ⟨201,0x86181a4618498618618618616161849891860612618486189261921861891849a126486861261861818618618468984861861a11861864526250891861884498962461868261861862460598a518686184a64909061858618619218612628895186606109a249948061894482590a6185a6055814292a46192126058846849960a14294689849819816241842a12686101994460558a1,by decide +kernel⟩
noncomputable def ok267 : Coloring 3312 40 := ⟨244,0x984986426186186186185921861849921848618486186198181862449942612186184426184a06186189264866061618618298610a1861861868618684921a484998619265228a919224019986861898629861268692484526a4485aa099064849848620646161260485866426159180a50492190966222042a922152455914a22499216198585684215249a2259248624926108199519816521629241a854a48944895024684989861259202105502109a5261982148,by decide +kernel⟩
noncomputable def ok268 : Coloring 3314 40 := ⟨342,0x24a1264852648498606846198126186184986484926161861861849261285a0592866092186191585a2458225918680924188945a15886184198a459198041a5988909098618918986060662626181861964522684a4a526168526891928961292601a12258199a2252920924618619098644a264466485a910868468585858944605921a4904416529848291109288526184a91069601616425a0204882a250584a686945409460a501a94a6118561859aa4806a592a01615500a51a0121a0a195910562911960894486a2485889548a85849a806066608468291a4990919062418589220185944106858aa626a06a518000a40264520865614aa2041889944,by decide +kernel⟩
noncomputable def ok269 : Coloring 3316 40 := ⟨231,0x2186124686186186461846618648589186192091864862460612921909186244649a24606642181618618184946126194864612811858161986281864869184462186148614a61962408650a4916281914a1a186164586489a119491861a16a825198a498589a296a06192a195084261a0950a988a6a26668288588604a520850949848684a06948419648611458529a8521680958516a20116aa1a19194086496262046059044622801005624,by decide +kernel⟩
noncomputable def ok270 : Coloring 3319 40 := ⟨291,0x686119858985a06049986242186186091261618261861912686a24624894861a11281a62461864818685916185888616268904621619218591869189189408118525a85121894614092614189844a12698568a81819a06046861a62189085881125919068189611a1611a4a45804946a0605a1648aa18121616a016a1860625908512a21540849604a9212862550a9a4880612580402061821201249928424404a580469298986a456861a6941090999216806a186152266a114825460a6a5665115810690984690949506a869166561290a2a25211aa6045965,by decide +kernel⟩
noncomputable def ok271 : Coloring 3340 40 := ⟨189,0x1862461890661861861861861891861891861864861864861861a8618616486186246186186246069849184926486192121868461859292849861686186492126186258891862461862a468618185a18612611a186291806592186050a18184986185861a192162484a42954661466192061264618498618910a6121605045a221924912948902a548a45212481,by decide +kernel⟩
noncomputable def ok272 : Coloring 3346 40 := ⟨221,0x6189186489186246186161858612186186184a48648618618612618582462618586426186192616186192186126126186248592186604891a1218619882a64244a4918624624612926492216182462959421a152261891868612625212a4618606448899266901492185986980a9286a911861928586518186604a4854186186492186424860516406562a18641a2151a48961205242a465aa050128925224510a881122409,by decide +kernel⟩
noncomputable def ok273 : Coloring 3400 40 := ⟨238,0x1261892461891261891861861848918618618498626246846486215298498a4949a06161261a508109861646891801668461861a11248618662461866218489486085260964524a18618618611a18186461618246122419961461218618686188856189186184aa582586252844906261a85869825606a1126a244192189648606019154a9980946a41186484a24816649218648161085a86281668616292046564a01892262042a4a5648929805426619414,by decide +kernel⟩
noncomputable def ok274 : Coloring 3670 40 := ⟨301,0x51186186189186846186186186486484962186606186126189486186486189189186498186606186486486168946186161a1a09618618620661561861244848652248918619264a2461a192468649601a221a2556189140a618686189184921a16189a186188528696009491899402105218a461861268626186091a6620926861008055a44985095986060481898a521a4866492848518a52941a46a05a86194465818481a44490956861261a486461609421918612a624a8621508a46052a1a88598a056a21295489616104598191a012518a48528686126002049184a042854,by decide +kernel⟩
noncomputable def ok275 : Coloring 3676 40 := ⟨385,0x26184986124989186189186246252186186192186186189486486188549218618895199848919086246246186429a660989186061986126061904a0606121902066649906192004646918618616185a06066246122592192069614a641665229868061818618246189485a4662481a96114a629049689169291261a18686a1862560a0120a549942085aa14864848816490298690898a9416909864a042592506594a9154818819298592156149645816852688642514889498066a902114204556a4682229a80062662122606405616aa02010a0104691a412525015a8469591005540815286511826529121580281a249a1a164a198041a2826994a10669062624644818816266689148299a486a5609a844a42608669921192a5496580084,by decide +kernel⟩
noncomputable def ok276 : Coloring 3679 40 := ⟨293,0x61861891861891861849861861861264861861861861861861861921861891922461249861861891861298492461922461860a461a26184986118696649501a190648618499098618619218492681a11208929a1898649a408619521849861921810a49125664092651a86186186060a606a464184985a191258685a4594a601985494981861891a11a042198914198a44681a984208416185a029849485a18619266128641a106865248906511888594029a82411808186a488556228618611268691849045a2849842298529980241669092511a192526648504,by decide +kernel⟩
noncomputable def ok277 : Coloring 3703 40 := ⟨219,0xaaa8861861861861861861861861861849861a186486186161861861861a1861861861861a858618686909861a1181861a185868186861861861861588612648594886250a5922891a556258a061591860618186189186229040a428950809081a6014856189186194a1928585698618a654864618591a584648948491a490848018a0461861921861264a160960141a9055022250986124646425a1015259861104a02a,by decide +kernel⟩
noncomputable def ok278 : Coloring 3704 40 := ⟨266,0x44618498618618619248588618618618618606846188856161258624618198129861928612918258618648612109a18618646248618618649852258449849864261862992461860662192580692186252181266185918918606181a12856a19061a186192216a8481291a2585a8866286216412a229812981842916821252485a184986610606589845152648252240a419a05641884985869260252094a2924929126489519a1a625505846920018a505128692440990988a8664124444a52964118541996022,by decide +kernel⟩
noncomputable def ok279 : Coloring 3713 40 := ⟨223,0x18618618612618618618612918618618646486126064861861261864618612648618686189846861922910861861891219218618601a64218629186192121861898649099219886448648619119062481642186489162619824126148918914985a26186185859a421858a6064a09a194009846882495a5026184905825908505891a460218689192522048618954268908991858a86a15a1422a5852495221a549909a265502,by decide +kernel⟩
noncomputable def ok280 : Coloring 3715 40 := ⟨340,0x18492618619098618619098618618618618618611a189186189061861862461829129186125849214a518846918616185861092a11a1895481246248a96121618926590a124218618486a156044a99858616484961a8049466216429524619208512590a9a580601049121919680292a64268625289442a1868906a50a5a4898095240a2411806a055a1582419918861921891198681199416098681824581689685226046159164a194a468091216164644519254929a461625126898962468a6019502aa4462161a12491892624584688624951240224294885886a15918a6012612199a2458a404668980914805a1a2898619280624a492218400a8216,by decide +kernel⟩
noncomputable def ok281 : Coloring 3716 40 := ⟨359,0x216186858919218652221861864862462409898642a48618964861864891840619409a8851986186184868611298598298469186491290440586292685869a182168661821859806191a16824906249250a1856221582909589958195216284186124225642860904a584994924281604690860a548695928664568a5a18648484249990626016a80a58405a5186861682425a1a69624166a2110a2a44006044962605192091861a1a4a0244068505a0660a522441a04a292260211a66a5aa4650512018069185812410a6649a42a061492084081654921558a106a4109a595a022984aa8a29656460a15660a44464641629599895a0245a614524106889a8484585990aa59452042404462144,by decide +kernel⟩
noncomputable def ok282 : Coloring 3721 40 := ⟨288,0x8861261218685186486421811981a189186186246a1891981861891861261861586186184624186219862465a10a185861859845852a126186860620461862189486868606409616061861891a049819062946989062626256981a6906185842662948189a680142121a5029168459804981a461864219026285a4892462492466a9248505602a686246192499190659165625855a444a964028866108622459694611a186126891825261216882509292581219226165250455a14aa112662484025a81a0141840059618624616948209a829844062442,by decide +kernel⟩
noncomputable def ok283 : Coloring 3778 40 := ⟨197,0x61861921861861261861864861861861861861861861861861861861861861861861862161861861864849864849862461861861861861261a18618606185218611a1264861861a192191a061861261891261261862492494a19908846249499218614a1891861886024618498618691092462461982462521898468588660648499219218618605a4192185884a4618615960,by decide +kernel⟩
noncomputable def ok284 : Coloring 3802 40 := ⟨255,0x86186188586186126186186186186186186186186186186186186186486186126186246246186186186189186066186192618641861861861861861861861861861861891621261861861861921486185a4861861861861861861861168198052611a11218618618618985a21a52222426186492846069486921849262816186861860498586186189181a4949818618618624619218492506862191261861928919216246424986064861a461621618168528661121261998098149261921,by decide +kernel⟩
noncomputable def ok285 : Coloring 3803 40 := ⟨247,0x98618618498618618618618618498618618618618616212611a6108186486161498619218618618489485921860661aa8942262619a022649261891864a049a250148621116226295461861892909982460468a425121841261822464986816186189106614a618461aaa5604a5155464a886242619186252256018616491a2445aa066112146a2618841080661085861065a51a58618606216024658618a101860549096016019a664502a085006196861918a58a8a5845a,by decide +kernel⟩
noncomputable def ok286 : Coloring 3874 40 := ⟨330,0x1645618618618618581861826186186486186186126186245906449264682498681692162064864858612126198184618a9121861854884498612206186186112986218422618066646248612618624581259a094a011a141986211984a118a2545802960691861a844618919212616219181618588929616a62464220620295192622215858924862521921858152525886864a0426a2466190819110869a50544a611866126185988944605aaa186166a226112616421228299916a09a118918590a1891861a1461166248a9059a084898215a9609806050926a0118941891861852618924529a2418096062489586840941a1299952,by decide +kernel⟩
noncomputable def ok287 : Coloring 3900 40 := ⟨262,0x61861261891864861868601909618519a1a19218618648606291a18641861624986185219980648585862492912861224684818624618626184a61854a9861a112986182452861891861861816126461864849264a19622491604a16186066106858616a29125a1250989181921a2161906258618660992194a910886861861902265216822241818921612518686461896098924a5618616185a40a44862240529649a2142618918652218618114a246619026164618642612a46184a024465252460448,by decide +kernel⟩
noncomputable def ok288 : Coloring 3919 40 := ⟨360,0xa461869418918662486126186486186408684686126049a1162582594a4448586485a19211682529a2459049984a6a1901685068a4a61922859890605948119a91426496a909298618496486452898591846861660600264469864920196949a686058848940a84954625185a50644681986912419a12a286019a42682121121840586011284a912948a24214861a6061618498191208486014a605684619a502024259196164a90a1164aa9259620464864a912189561684aa216a1219a061804196280440a2414910881415598250264a24a1a4588114926440489a245661a4898628524a05848941aa4214469a902444622461a291a80a545292858551428659962225096a441a42298220025,by decide +kernel⟩
noncomputable def ok289 : Coloring 3928 40 := ⟨366,0x89461899492218612464a1184861868648585884692848619212186186462908461a6064924458921490866601a12298159642159848526290611519a650424a69422261180a401948498446a85a5a128256251a2a125946561161a50296aa001a054a19a58198286a20469858161654624461a218a561040964616810a6211962200a5446589562212466892548690901692092461a4242924192264096a91265681a4a205a26061661981962186504025051a689619449aa05a2a19a56661011218859654212248a540446686012055462512a422a5a256006184a52499a18646182a98941600896a4289282920425099095548a11286a2aa45522460544026228802a1041009aa526241a069188201811,by decide +kernel⟩
noncomputable def ok290 : Coloring 3930 40 := ⟨294,0x98618624986126184989862464864218618610a94618618618644686486186189061921a1891a201224486258618609a05262405a1861646181855a864691849a11948918618984986049864a1846859186126189a19125848a58198499215486186246186258448646186291246691a4998684a618944819196162624626411a2449849608a181a41a19202a6405816466124984988990961084a2618425a19224468648a148662884a165249894a1601906922981620924181a48618120691906524a40526181248615226485448241a49261a6060859940905662,by decide +kernel⟩
noncomputable def ok291 : Coloring 3945 40 := ⟨147,0x86186486186186186186186186490986485891219864861261898618618618618489861a18646186186186186181618618618586109861861891224198606624618918618618618929441986486181a186861921861861261842918851a186486186189186244869241684266509,by decide +kernel⟩
noncomputable def ok292 : Coloring 3946 40 := ⟨185,0x861861861861868461261922161858606168618189918160624921a1a251a521858586126184a46186061899160446186184268660618186186189161864605a16262418a609246190986486194892126198925846618626262461860619409184922629588901a99921921a0466186184a15849861a4161a02184986620989a04645242586064860818,by decide +kernel⟩
noncomputable def ok293 : Coloring 3954 40 := ⟨229,0xa186248584a46429858612684626118914a186198489189251858588619221585a019098618624946184989189461861891819218689286464805916948618648a49485261a4912648648842586118161685198618612621920502191296858926981a1940898618626061a49219298589518604898162442168884496a06185218852a54a292462689864846486580a1590a18918444a21a4241982540984985849920460a289418926460,by decide +kernel⟩
noncomputable def ok294 : Coloring 3956 40 := ⟨239,0x28648498618611a1861868618618624498584686186189189186186981896488618498611a190998865212624498681986121866a1886592158588686416a62192091864690a089186189186186181848a646180561258618192124990186160902819192194921818485886495091861a4249a91266921a188646518a522215186186216259866148984a2494858818295198109868442980528254a1594249906844a458984a608521861849085299201614,by decide +kernel⟩
noncomputable def ok295 : Coloring 3964 40 := ⟨277,0xa09186186606186186186189126486186191860660618585892461861864919184618686484984a11a192462546261861864861891619186186246860168128651918a60a68a4499a8618658895848618648618616184986186548984aa54211a1aa412a422646189906086514618858618648909981848a51261252a82548192605a11684a912924529a411846661298188598a498191265568240981a11909294849906900611916a6222a90052058844a5208618a46058861824990494021856aa418448422621611a0950a8,by decide +kernel⟩
noncomputable def ok296 : Coloring 3967 40 := ⟨219,0x8618618612618618618618618468426185864849262446a4094806605891864858825861859218461818625219488692098192861612a2612916214114862462461849818611a66219281a986985182184852a24684618912588926a1068412455899a09461122994898250949894521859218561621a19488894086189121692189265862421899065814a4211248a51864a186185a0466a1106891546a24642849a926,by decide +kernel⟩
noncomputable def ok297 : Coloring 4036 40 := ⟨267,0x18618618618618618618612618648618618624618858648616126186186126161862686192261921861a261849a1861861861862461891861922491861619488618661809819189618681966186618648918618618618618618a14a462461812068688961652119848a15a81261618611a2448611a461861262461124986861a192191866981a10619806496560a1a84606461028562a096106a4612618486486861860658a4861861099242419250a6261a8464215849122491049241a110816209521946204216,by decide +kernel⟩
noncomputable def ok298 : Coloring 4063 40 := ⟨267,0x4192186186186189186186216186186291864921981a1894861249a116686046219252126189186246609491284859292261921219606064981091588a4862a4619292612a52a151485a19212661861861902618552961a5220522244a5a60414959218618499184a986518904a66861a9250a4626a2980191664625252a401a29448116a918640a9a2a689a24161064154825956068581294a186186890619021625255222481845a6060229809258616a012110890a6416506800190005460584986160a212259,by decide +kernel⟩
noncomputable def ok299 : Coloring 4117 40 := ⟨234,0xa2186186186186199218618646061864862984858a94868518861986186216192044954a6849061861861861a6121598289521618912091a1684692285499849849845a18681489019029a125864891041294590a46164125a1892169218911a84a485a05698205284605624a65021289142082a949268091915818612681168a4169525a094618a161819621046a112252944a262960259901a2124014864a149228869492285416a5500a46600a6,by decide +kernel⟩
noncomputable def ok300 : Coloring 4118 40 := ⟨112,0x18618618618618618618618618618618618618618618618618618618618648618648618618618918618648918618618618618618918618189624912606611a492184984992126186189189486186246186486192,by decide +kernel⟩
noncomputable def ok301 : Coloring 9520 40 := ⟨175,0x498618618618624619218629845908592900621618465a0186185692891861862118964618616a94861915a2991199186186185a1924a4901682264240246684281a18611a41a4864894681a8a61465a54a8a8818446a29298a4159a065aa4a456282061859080126961a0402020161296040649841616905a0254201164161158056a,by decide +kernel⟩
noncomputable def ok302 : Coloring 9521 40 := ⟨164,0x1861864618526186058586186262a9184684985861a1981918194862461862460606061a18a460624586169218618619260629819086181841a149162126184986186621a186185a06184989811981aa11a418598468462161a154a561862464a1861862118618914889186126186892461a824484069096480592,by decide +kernel⟩
noncomputable def ok303 : Coloring 9526 40 := ⟨306,0x892186126186489065921861861861861861818918618918629189849848189861618682561a2468462518619521849818616459248618486108661a861918a4499099861864a124242951218a686898916261a626186186186126215918624186486a6188955980498646408460424861269118064861861861868609084661868498254626126a824942465a885a02560aa46960464a588a18456244991a159218591885496856161a1921588618616218616040990961862204426852105a89250412a110128921421261285892618168586648889094890161581821911a1224249a2a,by decide +kernel⟩
noncomputable def ok304 : Coloring 9527 40 := ⟨158,0x86246849186846186246189a186865218619218662121849856186246861a184989185861a1861648618589861a18618618161864891861861861982494619092918498189921861648aa192555a19618249a92561861861861860919219224126192129162004894905862591102126021060181282,by decide +kernel⟩
noncomputable def ok305 : Coloring 9529 40 := ⟨105,0x86186186186186186186468606161862458918649218646181861606186261862468918561861860618642649129a11896806216818624499a16148a186186290664218611a48a04a150a51224611,by decide +kernel⟩
noncomputable def ok306 : Coloring 9530 40 := ⟨140,0x18618618618618618618618612246484986245261861861891861864a91a12961261a10698061861a52190618491a18862461861864884468619218614629aa4461921891268184985a0625458618624924618859098528462464848648189085a184a16106059a18,by decide +kernel⟩
noncomputable def ok307 : Coloring 9574 40 := ⟨284,0x86244891262418691868986062690661858219189262a2a41902985226186161206868606294188866a12446186191a56621291a1920168401618129112a586689855860189618426864612a964261a248a1105a5618895918565186a102618649196192241861a560a2685622965005998491a092642612998905989088441499216241a0a104909149982048155266a8058a605895a06825246054a6192192462a50284652422a5a861a0186a095044046649490860495002a5198485552889a64892421481512a89429525029862100a805520,by decide +kernel⟩
noncomputable def ok308 : Coloring 9581 40 := ⟨156,0x1861861818618616186126186186186186261261861921861264868618498618616485891a185a09186192492646186186125861a1861924890a14861891258618498650a499818614898614a12508a4642489464849a118161861861298246186129094981928246126189215829188686149848,by decide +kernel⟩
noncomputable def ok309 : Coloring 9583 40 := ⟨170,0x6449a1861861861861861861858921818624651861a1861861184864949a844a6252249261811a142619181861861912244a84616218a46484a491a186246185a4218aa49189164086468261626096161185960a6854a106058044a188626185244986184990a418258158a5209298821255818625898064588a12166442989,by decide +kernel⟩
noncomputable def ok310 : Coloring 9611 40 := ⟨167,0x86186186245886126186484986185861861921a1848618618624a449861849818606124a918984862464862461848661861a18648618468618618492618186426844986186189251812a51898619084864984921181155986186866a0548618984911a16149861a0664242612869862061858246226125024266521969,by decide +kernel⟩
noncomputable def ok311 : Coloring 9628 40 := ⟨194,0x861861861861a118612918618618624618a518648618618612586425861861922462466461226585a2494926061a1a522615861861862225184981248498625091818989a4498688466061861a1484984961a1622461860604a1a04586162619268629818196258618448a4451189862461990a050a4612986545660281948625680814629290a4850089081189906281,by decide +kernel⟩
noncomputable def ok312 : Coloring 9635 40 := ⟨121,0x61861861861861861861861858498986461861848618685862948618648619818686126186189149861861864618624618625098618618642981a1185899248464918618619091849862461921219286121861268624246062162,by decide +kernel⟩
noncomputable def ok313 : Coloring 9638 40 := ⟨109,0x186186186186186186246186186186186186186186126268601261864a186186186186186246261656098610a6624586186892461a058619669001846852946181861881618918684a58190242258612191,by decide +kernel⟩
noncomputable def ok314 : Coloring 9661 40 := ⟨206,0x61261861862468461861860691861261861a4868189921a2618646186186186061a1a21861861620601856246184a6494098584686126546426604926186621864a1908192618648124618954824619248486292616909a1848911865221846861891a18618251a9064561a181866194a1886864218606484982424884611a24588925219094261a14859520a466920646114664981980989608,by decide +kernel⟩
noncomputable def ok315 : Coloring 9662 40 := ⟨131,0x992186186161868618618618618619218918618619218618926186164894618468586186186181861a4844a6119098618648618618605961861a064926181a0618589865205988492126186241986189185a40a24481a618611286128611a24a4444,by decide +kernel⟩
noncomputable def ok316 : Coloring 9664 40 := ⟨192,0x186246186861a486489184256186181a518586061864861261898612686486084a4989246186261a846486091918626609861861918585988625260918618498a56026484619098586241a126192181819806199185168616221648646a215826192184961264861946222518648612060609244986052948104a614a18621604552a1864866218849891a891492422,by decide +kernel⟩
noncomputable def ok317 : Coloring 9691 40 := ⟨128,0x18618618618618618618618486186186186181861621861861a1a4861a1929215a868685561861865219206061648521aa058199221685612a8664a9286561861a4a09a15585a058998466489206121221000924612045809846810058621649,by decide +kernel⟩
noncomputable def ok318 : Coloring 9692 40 := ⟨256,0x21861861891860619a046126186185a2186460661862464861898619861861858684618461861618468986061864a184898626181989186421281989426848616186252249191a6218614618601926186164586248912606499a905216189442618618612049a18924861291898464861818642a85129209412654126921814a1921218626486194859612295621496186a118918464242610196a86158a06906058262918648599920894849898619648029161920246601a5886a40426690,by decide +kernel⟩
noncomputable def ok319 : Coloring 9844 40 := ⟨164,0x9861861921261861891861861262624606a48561861861961981112991921861848a4a648a0624586889286186421186186186481592512991126191a4aa861651921861898446a82618698519886288620659565860995a405254aa606862464849261929444121612529252182140920881809006150a0820116,by decide +kernel⟩
noncomputable def ok320 : Coloring 9848 40 := ⟨230,0x849861862461a192184998186161862491858261861a89849861586921261861864a1864a601251890618618586189860618618618688586a056241a9188591619218618a460664948616106018584928604a4611a192252191252621a261858648618626508860a518486416a6186148585861260a485266912558a405922261819849a1a6219849086184924a4198588561a06481949284881815a18a14821106622149412681650a12018,by decide +kernel⟩
noncomputable def ok321 : Coloring 9853 40 := ⟨144,0x461861861921861892464864618629129a1185861261261861891864a48618a618616a1986186181992216485851a92111948918618911a90a186185a25986a2618261984a905a1894616126246252619218624422510481808149818904991210498462a8458604854180,by decide +kernel⟩
noncomputable def ok322 : Coloring 9901 40 := ⟨278,0x1261868499286181986186416186186066144aa8146968252081a4a945a091605a61249198518a9204a6919086186065890a4699292425861248592a9665066490a968422915919218624192a160212858980458998864296a8061a61060569a891448921886164619816189160a2484661a98424926018186649044292a604281545210a1a592044428699202855624a1a56605002466449940616489928648591864981621a6962285614959028086aa24126504252608550a185215125a60a24080522450051a2288645828809859,by decide +kernel⟩
noncomputable def ok323 : Coloring 9907 40 := ⟨180,0x46186186186189185886186121924a11861861a1861861891262461861a1a8618948618618919219a2861858a4499089619218612618615a2184698605984a61861261891981890a58695460891a56261480918619219246149818841861485a09612464921624642618141a864906881126048184a9849241505a9a214a902186421182285592,by decide +kernel⟩
noncomputable def ok324 : Coloring 9961 40 := ⟨217,0xa060618618619816422618686246485861868489918612586186186186186185864264a4498618489818618586126162106192186186189925262186486186244861861a18610992521866185261819864a04611298968948584626161860618618851849864212a81892458186845a126498846121a1258618618624a485a211a24858610989186861286582584948861061861261a1864924609664092951114988,by decide +kernel⟩
noncomputable def ok325 : Coloring 10177 40 := ⟨125,0x861861861981861861a186456218625221819261618648626818616286109a46618618588618624615a116a1891621261858618619861861942861a19219044a6618a51861868645861891860561862484492061864862844818218181,by decide +kernel⟩
noncomputable def ok326 : Coloring 10247 40 := ⟨238,0x61861861849861862498948619218618589181a46186121861a2448618486606189186521860498169205a18648426124a11852248592051a9861862a568425861482652164864a19218586192a412668616186189461410a185a25055a21185692181a521898648a046152a1a01862986892a0558619444a261862402209a5a2a121a50911262666569222186425894216109218805499181858918161902961a5458606646204999802129160920a290426,by decide +kernel⟩
noncomputable def ok327 : Coloring 10250 40 := ⟨255,0x618498619219216498491a449a16186118618651886261a18612162426862640606246126861821290988612064498616812261898606541a898624490a1890645868901116a4861862856861619161a44a46066516981a214a1a468464221161261122a8490526118984066282195049a0496124286114a51812662598a221a5806844a46a645962069910918685a811a61a06066a54a864589458228908961922520606219294980a501911298258491624414450228968aa591a0590041,by decide +kernel⟩
noncomputable def ok328 : Coloring 10255 40 := ⟨285,0x184989186188461981861a21586192464948186858618618660629189861586052621812618619889192126264a1a184898646a18560862462492064251860589896861a8586192105a9a489a18458985612a61906948592016446a52508519a1a055089284499a426486649218568061201885894918914a1922518668498a54245221a810a8958a1898191218a4a55a8052926a5251a92818460164121626284a4a50891891849646124219928624604962065824a119862092112662064569110868149214994091495a000801a0426486901a14,by decide +kernel⟩
noncomputable def ok329 : Coloring 10258 40 := ⟨242,0x1862464861a119184a1a186108186861846026189a121244249645858960616845291898aa42950562486109861864916211254241818611226429126919264041a64066062461a061861218248845a02580992292545a6068608652408a45868916098496219881989952102a0648a941185a064a9621a26608a91950521861298614a66216091961499219126819868925524248624606468a2591111248861a1864a188585a11a08a409952599488a1292a5045,by decide +kernel⟩
noncomputable def ok330 : Coloring 10318 40 := ⟨158,0x21861861861861891864861861861861a86189161a1861861861a1858919861861861861261861894684618624618188586186186124986861861845a426186186186846186186191a1861922491849891a2188858981661861940a46186066186062461860960585861818468618660419816812412,by decide +kernel⟩
noncomputable def ok331 : Coloring 10324 40 := ⟨179,0x61861861849861861261618619488846161824598042a6106186186621a191868489462524921a186184861a0918618618624906a1918494646186186241a61a11948189961161a0442618498918692524190861a12161612a14a4482161981621988618496205862615486406862606265286091198269246a498889025612618909529a126,by decide +kernel⟩
noncomputable def ok332 : Coloring 10325 40 := ⟨207,0x26244686186186126192189186066184861a62464849861861866216a40969218626181a41861858611a1644615092645919a9050a6486190849a1861a1915852190825186188528481959090924284524694859298198246129864854a11625248a18912aa56069862010a65a0251988980098618a4184929624a185861612958009898416869059420a91a8424461660861a21528591008a059,by decide +kernel⟩
noncomputable def ok333 : Coloring 10330 40 := ⟨116,0x9861891264861921918689861861498186064261885892065a490661a0648624618918581619892146246189291298442646249286618684819188846295064619218618584a9a0606249460618481046892558066a91,by decide +kernel⟩
noncomputable def ok334 : Coloring 10337 40 := ⟨212,0x192184926244992244989816426522186186186184921a181858618618618618618904a61860606186189a116186909526456a14986426189194848190918618a10621a1518218619098a46461641488246946186186186186429186948586864218649129061858a11864616a181625a24858901a845a856618462895821694600621618588614986601812291898992246042498606a92258948485a888,by decide +kernel⟩
noncomputable def ok335 : Coloring 10339 40 := ⟨159,0x9818618618618468619218612918584264262461a246515886244819618449a1861849858190652829985a12986186124998161805a5226a0446486066865211a122446826084481818184261242850992619226114894648918692184928619211a8684a5946124499248845a6215861a18606682292,by decide +kernel⟩
noncomputable def ok336 : Coloring 10345 40 := ⟨266,0x8618592186185861862521894862464249684916486185a181861849426061861818618189168262648a918606061861861849861861a191a12618686486184861a119099860611819a61862960498618619219099186246126185858496891a18586921812858925821948161861291a0661862605858aa81464865184591218619a5a050901a11a40a58518945660259224099865642aaa621586252189181921921861a60490a61619218609109a61864811648619a92102964006206080858949a80119101a,by decide +kernel⟩
noncomputable def ok337 : Coloring 10352 40 := ⟨177,0x186186186186186486126126186126921860624692486186186906618590864861849644861618685618986201865489816251626061818648610a5a8429218612618912624a50648611962461218a2541969094259261648648a22481a4a4958210a449681848629461862148619225248944a9186105a60a4019a91495810aa28990058,by decide +kernel⟩
noncomputable def ok338 : Coloring 10354 40 := ⟨268,0xa19218618618618618618916186606125861a494a1908a461288649850942609862211a18851858669a1401886129189246241846585842989048126894896226418648590160218488161844a85a1160891a045995580184a29086a186526259181185a9456240a18618619204986124a46052a655929264a6252448612a90646a86191925590624584a459a248952648a946851865844a624921608946186186491840862464a2a52582149065461a8418598602a0525a42025a60a052984261804881208598a20,by decide +kernel⟩
noncomputable def ok339 : Coloring 10357 40 := ⟨285,0x4a5218618a4825992186186058948618680662981818526048580624694069a0648626858448646a24694a1a8986184986544a6060496261a106889491a6146148614a061416182584aa921591624616218642644292941a1a421598250208a55256886a45a514a0a254644985a46814a89522640a10185926219a5088186a420619286a25166a11128aa060a115458865842a0466a186a1222a8015620268a6615a9646061980809084412618142815a50998109099444605849a16a12491051822454198952042492a550041a6191064688460a5,by decide +kernel⟩
noncomputable def ok340 : Coloring 10364 40 := ⟨181,0x22948618919186148601988684461866062419a049a49186190849868686184a5861261894a061861291a11842986065506291a42926521925186186181291a1916061864198618489152198604681924621648580966948651a6064981a251628485a1118a186244a61098982149a0896522194a04a494050aa621491886186185a18865908602,by decide +kernel⟩
noncomputable def ok341 : Coloring 10384 40 := ⟨194,0x6186186186186186186426246186246186184891846181858618616618909861861866219252184868618181896061866012469186119861861a4916886124861841a12a16848a648618618626152186460a5021189258066629124984892410a4548986621994062161298561a11862509920690526485a1229864851a91a51886246089681824619486118a4a510849a,by decide +kernel⟩
noncomputable def ok342 : Coloring 10391 40 := ⟨238,0x518618618618498586a48612464858606411286486186184860285868909066291861861902611298686124a418618986184646218a261611a2192496186186186126185840662489499824a12564a2918592246189189245a491849818919126244a61618604a461849184266606098460612642a0612588604992191a4152a285090a4440a1648449066066241861861984812866490a9212581a12544992685214962a295916812164652186626868909,by decide +kernel⟩
noncomputable def ok343 : Coloring 10399 40 := ⟨180,0x98618618619218605861861866186118624618618852181a1891864861486186486819218498a521861961219281489861912158861261265218486061806a118598949a0612498618618992a11091891a246186185999a184820660a9498869421588954861984219980619844a4618498618620952062914618525892548a096a58218484858,by decide +kernel⟩
noncomputable def ok344 : Coloring 10400 40 := ⟨196,0x218618624618618618618618618618616206190618619212614819618616190986186186189851226a18269188525098918624918918496191864919590199949861861218618186126252a52261a5218618618861a90205816a44981a924861614649a18aa412492118621606485842661a018612a11891818618912426462526099126418921064119886259a86016502aa0,by decide +kernel⟩
noncomputable def ok345 : Coloring 10402 40 := ⟨130,0x9861861861861921861861861868685261862618618616186184864586186186191861a846186484999061861a186486126184861861629489126126161861a5048a29866144a269188a44a5184922590261861826428521946042604210904825,by decide +kernel⟩
noncomputable def ok346 : Coloring 10405 40 := ⟨212,0x1861861861864861861819a4489184685886861888469921a1262464064861885921a119186262461092989040865884206616190681861861864612186191849a0486618682946126468612551a25824618618611259224980586261998058a50061618619481a2205621a94642252198162125686421922462449849212a52466926692aa1a006846049891990a1522811020995a646461888964461546,by decide +kernel⟩
noncomputable def ok347 : Coloring 10408 40 := ⟨198,0x8686184661891861861861a1189186251980921861861856096084618618618616061928642149619215a1220681a949252192251868612618618a5a46199262681190a4185a1898629161862a515464250a4698862642212a518985816921966910a9061922568a026102594a8464861848612a400918618604268905a1944261298126295a4055184212298191a10861001606,by decide +kernel⟩
noncomputable def ok348 : Coloring 10411 40 := ⟨123,0x618641a1858918606186186611866091921842618588618619184985624610a18499a1861861812618649222a9861a2618618619258182510911926092144a25806952a4601261861868148964a44689619492818660049691296804,by decide +kernel⟩
noncomputable def ok349 : Coloring 10412 40 := ⟨206,0x6481849248a6861621862161611261261860606212906a45921468618a4618805861849264598498694248216a1918984186111984661a41a149886616499218619842486268514862460642961819a461429858092129262448624442a4061606626404045289206606291258626525046066264622648a61119822606918590859209681240060a864921856218895a8556816858a0aa9546a,by decide +kernel⟩
noncomputable def ok350 : Coloring 10414 40 := ⟨197,0x8618618618618618612618618648618618624612618991260618618612486498658098498618498612648918498492458218986196168612912619098918618a460418619861921892409986129192192251922619462521586194922152a461918549a1244986862459624a0298a4611a18612626088161214a40a49142214984a618611a241a1621209642926121864142a2,by decide +kernel⟩
noncomputable def ok351 : Coloring 10426 40 := ⟨287,0x498618618612189186186246061862466062161868424618612618186126124218618618158861852610986186186124988a444986620612689185886880952061859228689108618919194852218618586492058242498168a461a864a18a0660524861962889860918661492186186112446a46a1212a25118a6a52a0621581624564616052484a445898101291688946246121a4a129a2126944861a4249261812921852a5098918605259194689818912918686841969092244926152294659098499225084a56184968590529041269661a80516,by decide +kernel⟩
noncomputable def ok352 : Coloring 10432 40 := ⟨266,0x6606186186189186184929186186492486411a8685886486049861688602056126461860698121818462606064858626186246121205a0991268a2095a16a698061644089195086492268518aa215821815865296292664921569a650851249a12460958468a8692116216868444228450a89459a689959828512626480688a42992092a4a9624866955968906a2551a0699602118619264a0606211918052061901450a8584219215889241600648090108a180411125400aa604265941a6928491518a6146596,by decide +kernel⟩
noncomputable def ok353 : Coloring 10566 40 := ⟨220,0x21064218942125066869886a6098254619186161899450848a58646124a1656489861a480218069a669650061251aa25065251106998a0a4166246981651612528159a829a426460a94a12622665250a61529a920842021188419a062a0551062aaa269241282a49a884290912a19a94a2468180416149a252061926849116a64842840598861981515814908a4184258945a49510104a0090091116859049a5a41154068,by decide +kernel⟩
noncomputable def ok354 : Coloring 10567 40 := ⟨218,0x86129426186216864861864866412618912618618685199620019218618a1091925484986191864849862522618606122068104a601426258896091861862626246860a918186164896829918899184996608924460642648699109a4694266216a146085882191488591248684646864a21026684209a1852129886184a46610a1149624a5445152268019884986618646190098664a802644515885a429251655819,by decide +kernel⟩
noncomputable def ok355 : Coloring 10621 40 := ⟨191,0x618624618648618606618a44498612618624486186128586126186186492461982461862618929988216159861921a8898618619096109426986049861516061615849981906126184a612458a6191864619a84a484a94a4518694a464860481886449861a441824618492462619242864184a02112a985049a26128689640861920105a21a462511a0946124119,by decide +kernel⟩
noncomputable def ok356 : Coloring 10639 40 := ⟨263,0x19209a1981a12266061868661218629a1189818981618944998a4588186050652109922252098861614a52a0448610986816161a904641a1964a845616116958251988244810926a64894a2491164a1652925062458949598100681949018196416248586a41648618692489a18941226188989264845592500096a98261a2588914428289061529198488810419895655982228916188650866184646a4a489888481521049aa9451521822252065204aa816198169021059a80494a96189290956284a81,by decide +kernel⟩
noncomputable def ok357 : Coloring 10654 40 := ⟨182,0x4618618618618618618648660612682461864261862491922611866061864922461298486126246186185861898a5284984a484261a1606995461861819861a125198904a112a56609281861488618642618618619249884a4611a18654048209924422546618612a01196468491861921845a25848610900aa4a59181918499121a620a99158244,by decide +kernel⟩
noncomputable def ok358 : Coloring 10666 40 := ⟨273,0x10618948689185861861a24899a0949494a198525922648598086a909852494986016864a94621a164a91412a50456199618649218521164648684a619801621626261618250609aa401640a880690658966260552499888648642190a469181448965a8659190285192014a6601161848915098161a26a2561a941a216a1a626146251008225198922926a960442096086615a69a49844115962464920a461918848a58689a9225a41981941600a6a40640410002191a08251811829a02aa442400009894291414628915664,by decide +kernel⟩
noncomputable def ok359 : Coloring 10669 40 := ⟨227,0x8424862461860124986192186066129461861a189186186490a91891648618649229249891861861864862461899198291860944a61a06691866120842909849885850a64846960986849861a818a68424965204689129064498491a1862462524618161864a112924618186198066612894066964a2506412199944a440961862449851a14861285861869206186246a1864621642418818585991092152a05a098059984094a141a92,by decide +kernel⟩
noncomputable def ok360 : Coloring 10674 40 := ⟨184,0x986186184986189861864619216161861861861a4861a1912198864862585862618649189606186185924618660846484860584986161a18619224614269421a1920598619250a162484988162198129802586092461a96815012886612109a61681162558a9249921261909864a6426259042421458986414a461218061842a18624640a41a620099a,by decide +kernel⟩
noncomputable def ok361 : Coloring 10678 40 := ⟨195,0x18618618618611a1864891866508261818618685a18652186a1246261928992194849261862464990860264a508469242452a564609861862521861264860694250618199921925192246158612624498492625a9818129901aa045aa890858096464a14a6224261a6169906489a449a0646186184a4592211aa014814006516615846222911610a1508064012a018526612,by decide +kernel⟩
noncomputable def ok362 : Coloring 10681 40 := ⟨196,0x62461a11921a18664284928586184a46198185861a4261861268604265891a0624648984994892640258981899956110a2690291a48614a46185898948242405a9185218161a41121506a19186189426160686460a86449812512aa4981665266098861a1619250a12096102241a486425849818251a062805826a160918929448a194986129161182981509181442954918,by decide +kernel⟩
noncomputable def ok363 : Coloring 10685 40 := ⟨241,0x526184986184986049862464618924648612618686186862461981a160a46492162461849818919486126109986492589a24a46186489192152156224621626186191212601862461261246a18498981a185886069a0998619040a1946a5a1865088681898686186184a92842a42554461981641092881461098a9a0a4449261891119890966626461488181629241262912629006648a1511a11a52142421191868918121864581a6446206618962414948161,by decide +kernel⟩
noncomputable def ok364 : Coloring 10864 40 := ⟨169,0x6186186186189861a186189246189186490a16186192846189186486460262148a24861261262851891862521249919868061161499218626264468426642860616861166884586189460516186186861850a4619649025a05622141a5890624644a4a129110a498695812841242618a164826184291289509a186969029,by decide +kernel⟩
noncomputable def ok365 : Coloring 10867 40 := ⟨214,0x1849861861861861861862461861824618618192189921861861868625218915861618498626246261921068660a6298a61868964611921862519098618961868986298944192128689960618606618618618498612624498618626194a192261489062486189261604854158869060660406a185586186184986246426186186246485a124684420642684486498590588581215948882a4641a12825410225,by decide +kernel⟩
noncomputable def ok366 : Coloring 10877 40 := ⟨198,0x61681891861862185216192186189988660a41161921898619212686214069612618918626446129464618689986191a12198586219186490988618985861160a98426125198924289981814689186861248498618160912609048466a608061658819062891486161a892929984624624180614a606186486892254612601990094a092509a06588499295266409115620a1560,by decide +kernel⟩
noncomputable def ok367 : Coloring 10882 40 := ⟨202,0x1861862461861861921849a26486189891589981218858611a12499a82464586126186186192125848912181962521858884858618918618620949861912246461861921861891a8509262119085921a26186192164498912691852a26885618645a191852a25a41a8a461209960a14a04699991460568489184921210996162512612a440248948924902210168a62244081499211949,by decide +kernel⟩
noncomputable def ok368 : Coloring 10885 40 := ⟨102,0x86186186186186818618618619224618618498619248618586184984685886192126461862468461849261891861921921861811861861868124986186186186184992109992246186618981,by decide +kernel⟩
noncomputable def ok369 : Coloring 10886 40 := ⟨172,0x6186186186186186246606186426484986126184984986186186186186189186488589861a1a246466091a419449891869286192186612264990a52186465221a46186494849618686186664419206189a6291868a514284a548840a52161860615a85461860692408995186121652028610206909024829100294a526041588a,by decide +kernel⟩
noncomputable def ok370 : Coloring 10887 40 := ⟨223,0x1849618618616486291618626186861285a1261861921a189120919292618611a192461901925a1618924246441986861a0618586121092a611849495180942285298268461862645898618606485291a521a8041426a5a6062689186258612618618589406218625960596061860698510926261861892294601a05942685a85291898906018966086189126246198869189245821224a44064069048528052219a46158a410,by decide +kernel⟩
noncomputable def ok371 : Coloring 10888 40 := ⟨147,0x861a1861818618618618612612618916186161960186189860618609a14984261891a1861861864858616186184a548861864866061921648618618685218618064861264861896289605129861a184259a18588624611a224924610a1619286142864219218624615604182994a,by decide +kernel⟩
noncomputable def ok372 : Coloring 10890 40 := ⟨240,0x4618618624919908918618619225218606191861909a18618618a0562626522849861868498584986181626861a18619219186112a6a0694865629a21486191585a182460694426065112018918612421808602a952211a1126186186048612646464212646851a86421920626185859652640954961a21660a9488616090502242441468251862624498652216122660069099a44986892814a24a46921244a1581818988a65242a52516982580620a6801455,by decide +kernel⟩
noncomputable def ok373 : Coloring 10891 40 := ⟨168,0xa46186186186486189126186186126249062491861861a492184986192121a212626161940198a4964948618691468109818681126058612a61861861861898855468686246a5956a4524a586a485564a92981850a991606696a12218618618498406229142819850092011a251828485065864812125424084a29928005,by decide +kernel⟩
noncomputable def ok374 : Coloring 10894 40 := ⟨161,0x86181861a2641861a1185848586096129190864686066186891a1868498491885604429885918192846185861618529661486684a19098468648981849a1205a06190a1861120a556618646a8404526a41225528150a691a12186192492261461891984458808682461a062198860a546225821846a48a94,by decide +kernel⟩
noncomputable def ok375 : Coloring 10895 40 := ⟨190,0x61861868498648586186251218606126189858618626a1918692198128a61861926218498694621a09928184968461499058691184a44918581618624898618686186118849a12489819909962246064044a685865225620a96166226859a5492052429445621a18186181891849842592285252184a4891421894a05829066a4620586a49401521609811118048,by decide +kernel⟩
noncomputable def ok376 : Coloring 10896 40 := ⟨199,0x4618912648619218618618584986486486429a241168618948129165218a461a1129a118644889189246190986448486509918982654861891862581924861858a1925098626906649861a4a111899182a690606069981946124609091894a21606186048a66451214a25186186a191621a12251861a01999816468590806508420598618906254a2126191a24246246089980282,by decide +kernel⟩
noncomputable def ok377 : Coloring 10906 40 := ⟨241,0x8692528618519842686186186486486861662162610a49182105898624648649486845a406968902211989184990866186941189491848965084191228952186482062a9a52199089462186164260692211285221199582486052092a2a2568491a264819212521840a1246a10192692421854a255896894268549124aa158592185586988418682a520a05852060664849881856269058186509298554692198a49811581860181846a4561288a2902448681594,by decide +kernel⟩
noncomputable def ok378 : Coloring 29285 40 := ⟨133,0x8618918496842660618588609481844a18648618606186246484986921864861a112186192189906161861864a148859212960628626185a2621816920484945a68690491942912485a060961849888585862911599216491116624a892921029904694,by decide +kernel⟩
noncomputable def ok379 : Coloring 29311 40 := ⟨108,0x86186186185a18186161616185861818a52164986198418498061862606061904a468918618618589186a246124a48619186168262a0014a118619098452986185a249186161891a0925a529a25212104,by decide +kernel⟩
noncomputable def ok380 : Coloring 29317 40 := ⟨139,0x8619486291618615281842618586a4184a12618624618645849842189261921a861865224586184998168649488686426185894246186285299089096a185861a610224605a6541a18246a4522124866056188180646091861858a266069218902641845689160,by decide +kernel⟩
noncomputable def ok381 : Coloring 29321 40 := ⟨153,0x26844989188498616212268589186186191868486184a61a262506926186244648618626185861a45248186192252241a246961942912618915861861921a64a186189261984485861581826646086660618618086452860469818646060641284a461a09598019205a690a4018684412485,by decide +kernel⟩
noncomputable def ok382 : Coloring 29524 40 := ⟨83,0x98618186186186181861292491861864a9186186184961906186186126249a192125a18618618945a4684842918919026049889486489248244925161861,by decide +kernel⟩
noncomputable def ok383 : Coloring 29527 40 := ⟨67,0x18618618618618618618618618618618498492618618618618618618618492618619848918618618618618949218611a604a,by decide +kernel⟩
noncomputable def ok384 : Coloring 29534 40 := ⟨159,0x66126191a18624618a460618984861922464866621248618564184848691818616618691a186521864906a25285806126944825a1a1858946192484681a046066104a9191062459088118654a28298426560a416892016618a442991a25186129a2241860814624a4864805854902a5940612685819686,by decide +kernel⟩
noncomputable def ok385 : Coloring 30010 40 := ⟨153,0x818618648618618a426859166525892018689185a29988242528661a6029195658415852082921a91451956a265262264498a21256622018862656921191a16a922868555581521a2200582894685090a9662852244018048684044a20111a109196000a1225655819000aa4696982a546,by decide +kernel⟩
noncomputable def ok386 : Coloring 30014 40 := ⟨112,0x184984925a1868692184906928646246186186180618618646192186249618621848498189161922968085861858246186862161861922591a058621619a89059021618190a6521819920612646926510261a5,by decide +kernel⟩
noncomputable def ok387 : Coloring 30023 40 := ⟨114,0x285a0858618616861861924818616161818612619514a11986421a062498984846861628499286158649229192145a098660a4618198a621a6181918614992412986418804129986191a1099849542218190260816,by decide +kernel⟩
noncomputable def ok388 : Coloring 30040 40 := ⟨217,0x9186861852148690158a14a6861669045a185a211685892852926161a2148568084861a628189a10865162aa24652258426116246a111818259881824821549881a45616845261684986245982414122921246168016198868a156212a246a0926691a41162119468466415a606a4016092a6684984980486486464988648580648841129580146469689425882458a84aa459a065811022082629699052091850214,by decide +kernel⟩
noncomputable def ok389 : Coloring 30250 40 := ⟨96,0x61922461618126186186186186186186186186186186186184986186246189862418618618618618618618606918618612449921a181861261861844a6186216489258618648948,by decide +kernel⟩
noncomputable def ok390 : Coloring 30252 40 := ⟨110,0x861861861861842618618616486186186186186161861861861861861909a861864261a18a4521861a118618624498a54862461851a0692199190852618941922a4581186120948169252094861848a19242,by decide +kernel⟩
noncomputable def ok391 : Coloring 30254 40 := ⟨140,0x9861861891861894861864129861868624618849a186260464a45968468618618486252468162548498848424964218918948190229816205a612945a8052164065246064986a1192198196281918a184a460640a26481654259826921642624481291a90146691a4,by decide +kernel⟩
noncomputable def ok392 : Coloring 30255 40 := ⟨148,0x5866091885885942649186522251819246184686161261818619091218618618984a462466161861890186186485861860129860226a60619829461a41262a4a9110141868885489964946206a50961981660961106096a4890a408580992a18486642991a1652609a12214a61841,by decide +kernel⟩
noncomputable def ok393 : Coloring 30264 40 := ⟨197,0x6244a60499218644858644858948686181861821811a6506484a18a10168149258916a1212a14901028a95181484964962098198525951886804950a4a26181861625868525a9142502a518422641229a908a421010a25661a641551828921a641991860686662442591860a992294491284261a86a06450690150a594a28981560a9164922422aa051a98a5a50661160065420,by decide +kernel⟩
noncomputable def ok394 : Coloring 30326 40 := ⟨157,0x8624618624621864186149264861a46181986225860a9924661821861861122462461862a506162918601982a5a186489866061894625489a26a4491849246124661a2458100a0095086a11a19605260498112261929845242915198858614292590418a885861a0645298490585218092958a650a,by decide +kernel⟩
noncomputable def ok395 : Coloring 30334 40 := ⟨201,0x6296186261862462461a16192186181862521906181891891924218498604a4049861a86484922691a1918624618a160691248918618484949a18521526065a06861818918498a191261815622521a46121a461a1a129986156246128468064986860646488585624498296192186642095868168581864912618928606244224a644264861218465891224090681a058681960805699,by decide +kernel⟩
noncomputable def ok396 : Coloring 30347 40 := ⟨156,0x618626181861a1891a18618498618618618194a1891a18618606186161198624646186186189186460618606186242616186621861248948586186862424611a181218644816096189861864a185896205861864861849981852186122662641a4692162461862580191928945620989224991a21,by decide +kernel⟩
noncomputable def ok397 : Coloring 32197 40 := ⟨150,0x24891816016119a181686060905212005a4a1859245288684a54905860681924626161829869186864a49485818621a299201618615850892685885911aa4689a18164a54090928684921616266a09a949181649186186090a215a809261a1524586a211908184884528941994946425,by decide +kernel⟩
noncomputable def ok398 : Coloring 32201 40 := ⟨185,0x60618984a4198a2a549049a064849896261184aa5868486426186198890a8161a245602261861492991a86125846204264684186612a6495256219190951a186989a1290892921254064549a691819a118664a56640989a0111458429258246199242260664a4885920920180481856a0612268505484162094492028651a5220484625258a4226451091,by decide +kernel⟩
noncomputable def ok399 : Coloring 32369 40 := ⟨153,0x446186a118618648542618618261262461292a149a06499218618641864898952120858619094922588981468612618601849a42660612924946921a489185586129906868959a84945a19850a60a2212a861806621618a1199085884686a61861801165626159011a188156189500984140,by decide +kernel⟩
noncomputable def ok400 : Coloring 32372 40 := ⟨170,0x450619186411aa9149918625218869148492460686690211698a110982412409182242990999602109a10a54aa05266191692465160a1a1261a069884865a18458891606109a400965a2161a21224a41a8915a2509a554aa1a80980618641908698461858189258911a5061668a425018960815864805a524520559a86068,by decide +kernel⟩
noncomputable def ok401 : Coloring 32453 40 := ⟨157,0x46861a44862a412918606621a1122619068620a5189456186192112459191258498508261869186241206a9192186190986448960698422494961922411198991962866012a52062166a058a1585106586288648612619921516826449451681624a905889a109225a2262622666581a4842022011,by decide +kernel⟩
noncomputable def ok402 : Coloring 32474 40 := ⟨132,0xa246861216192418581a198285a18486868581861068189412464984985848998584286649191860899191166251a41568585812a89428156904a6a48252251885121985486129982218986151821284649506490660a189a452a20850821a1a10a06,by decide +kernel⟩

end Ternary23.Grid

namespace Ternary23.Grid

theorem block0 : Checks 1 [9704,9710,10246,10247,10418,30321] :=
  addC ok0 (addC ok1 (addC ok2 (addC ok3 (addC ok4 (addC ok5 (nilC))))))
theorem sector1 : Checks 1 (centers 1) :=
  block0
theorem block6 : Checks 4 [6577,6578,6631,6749,7107,7116,7198,7206,7793,7874,7881,7883] :=
  addC ok6 (addC ok7 (addC ok8 (addC ok9 (addC ok10 (addC ok11 (addC ok12 (addC ok13 (addC ok14 (addC ok15 (addC ok16 (addC ok17 (nilC))))))))))))
theorem block18 : Checks 4 [7921,7929,8001,8003,8122,8123,8173,8176,8180,8571,8572,8742] :=
  addC ok18 (addC ok19 (addC ok20 (addC ok21 (addC ok22 (addC ok23 (addC ok24 (addC ok25 (addC ok26 (addC ok27 (addC ok28 (addC ok29 (nilC))))))))))))
theorem block30 : Checks 4 [10786,10787,10795,12518,12985,12986,13008,13009,13033,13067,13089,28125] :=
  addC ok30 (addC ok31 (addC ok32 (addC ok33 (addC ok34 (addC ok35 (addC ok36 (addC ok37 (addC ok38 (addC ok39 (addC ok40 (addC ok41 (nilC))))))))))))
theorem block42 : Checks 4 [28126,28179,28183,28184,29584,30154,30210,30211,32350,32352,32379,32419] :=
  addC ok42 (addC ok43 (addC ok44 (addC ok45 (addC ok46 (addC ok47 (addC ok48 (addC ok49 (addC ok50 (addC ok51 (addC ok52 (addC ok53 (nilC))))))))))))
theorem block54 : Checks 4 [32446,32452,32472,32474,32476,32479] :=
  addC ok54 (addC ok55 (addC ok56 (addC ok57 (addC ok58 (addC ok59 (nilC))))))
theorem sector3 : Checks 4 (centers 3) :=
  bothC block6 (bothC block18 (bothC block30 (bothC block42 (block54))))
theorem block60 : Checks 13 [13,17,31,101,104,346,773,827,908,914,917,929] :=
  addC ok60 (addC ok61 (addC ok62 (addC ok63 (addC ok64 (addC ok65 (addC ok66 (addC ok67 (addC ok68 (addC ok69 (addC ok70 (addC ok71 (nilC))))))))))))
theorem block72 : Checks 13 [938,941,964,965,967,1066,1072,1073,1075,1091,1098,1100] :=
  addC ok72 (addC ok73 (addC ok74 (addC ok75 (addC ok76 (addC ok77 (addC ok78 (addC ok79 (addC ok80 (addC ok81 (addC ok82 (addC ok83 (nilC))))))))))))
theorem block84 : Checks 13 [1145,1146,1148,1200,1394,1415,3067,3253,3496,3500,3505,3508] :=
  addC ok84 (addC ok85 (addC ok86 (addC ok87 (addC ok88 (addC ok89 (addC ok90 (addC ok91 (addC ok92 (addC ok93 (addC ok94 (addC ok95 (nilC))))))))))))
theorem block96 : Checks 13 [3509,3529,3532,3534,3536,3562,3775,3776,3779,3802,3982,4007] :=
  addC ok96 (addC ok97 (addC ok98 (addC ok99 (addC ok100 (addC ok101 (addC ok102 (addC ok103 (addC ok104 (addC ok105 (addC ok106 (addC ok107 (nilC))))))))))))
theorem block108 : Checks 13 [4010,4033,4034,4035,4036,4042,4047,9841,10174,10580,20383,21080] :=
  addC ok108 (addC ok109 (addC ok110 (addC ok111 (addC ok112 (addC ok113 (addC ok114 (addC ok115 (addC ok116 (addC ok117 (addC ok118 (addC ok119 (nilC))))))))))))
theorem block120 : Checks 13 [21089,21112,21113,21322,21325,21349,21798,21807,21816,21817,21832,21841] :=
  addC ok120 (addC ok121 (addC ok122 (addC ok123 (addC ok124 (addC ok125 (addC ok126 (addC ok127 (addC ok128 (addC ok129 (addC ok130 (addC ok131 (nilC))))))))))))
theorem block132 : Checks 13 [22780,22786,22840,23107,23108,23109,23110,23119,23137,23145,23163,23165] :=
  addC ok132 (addC ok133 (addC ok134 (addC ok135 (addC ok136 (addC ok137 (addC ok138 (addC ok139 (addC ok140 (addC ok141 (addC ok142 (addC ok143 (nilC))))))))))))
theorem block144 : Checks 13 [23350,23380,23404,23405,23407,23827,23836,23845,23871,23872,23882,23892] :=
  addC ok144 (addC ok145 (addC ok146 (addC ok147 (addC ok148 (addC ok149 (addC ok150 (addC ok151 (addC ok152 (addC ok153 (addC ok154 (addC ok155 (nilC))))))))))))
theorem block156 : Checks 13 [23985,23986,23989,24013,24039,24041,24043,24044,24046,25546,25549,25615] :=
  addC ok156 (addC ok157 (addC ok158 (addC ok159 (addC ok160 (addC ok161 (addC ok162 (addC ok163 (addC ok164 (addC ok165 (addC ok166 (addC ok167 (nilC))))))))))))
theorem block168 : Checks 13 [25618,25642,25643,25648,25670,25672,25673,26013,26015,26016,26023,26042] :=
  addC ok168 (addC ok169 (addC ok170 (addC ok171 (addC ok172 (addC ok173 (addC ok174 (addC ok175 (addC ok176 (addC ok177 (addC ok178 (addC ok179 (nilC))))))))))))
theorem block180 : Checks 13 [26061,26078,26091,26095,26100,26104,26134,26182,26188,29212,29213,29941] :=
  addC ok180 (addC ok181 (addC ok182 (addC ok183 (addC ok184 (addC ok185 (addC ok186 (addC ok187 (addC ok188 (addC ok189 (addC ok190 (addC ok191 (nilC))))))))))))
theorem block192 : Checks 13 [30064,30088,30089,30094,30121,32117,32120,32128,32153,32170,32200,32204] :=
  addC ok192 (addC ok193 (addC ok194 (addC ok195 (addC ok196 (addC ok197 (addC ok198 (addC ok199 (addC ok200 (addC ok201 (addC ok202 (addC ok203 (nilC))))))))))))
theorem block204 : Checks 13 [32234,32584,32585,32587,32615,32639,32642,32655,32656,32683,32685,38680] :=
  addC ok204 (addC ok205 (addC ok206 (addC ok207 (addC ok208 (addC ok209 (addC ok210 (addC ok211 (addC ok212 (addC ok213 (addC ok214 (addC ok215 (nilC))))))))))))
theorem block216 : Checks 13 [38686,38734,38765,38788,38795,38821,38851,39004,39008,39013,39061,39067] :=
  addC ok216 (addC ok217 (addC ok218 (addC ok219 (addC ok220 (addC ok221 (addC ok222 (addC ok223 (addC ok224 (addC ok225 (addC ok226 (addC ok227 (nilC))))))))))))
theorem block228 : Checks 13 [39121,39337] :=
  addC ok228 (addC ok229 (nilC))
theorem sector7 : Checks 13 (centers 7) :=
  bothC block60 (bothC block72 (bothC block84 (bothC block96 (bothC block108 (bothC block120 (bothC block132 (bothC block144 (bothC block156 (bothC block168 (bothC block180 (bothC block192 (bothC block204 (bothC block216 (block228))))))))))))))
theorem block230 : Checks 40 [34,763,764,781,866,871,884,947,1105,1161,1187,2933] :=
  addC ok230 (addC ok231 (addC ok232 (addC ok233 (addC ok234 (addC ok235 (addC ok236 (addC ok237 (addC ok238 (addC ok239 (addC ok240 (addC ok241 (nilC))))))))))))
theorem block242 : Checks 40 [2941,2950,2951,2968,2977,2987,2992,2995,2996,3076,3077,3173] :=
  addC ok242 (addC ok243 (addC ok244 (addC ok245 (addC ok246 (addC ok247 (addC ok248 (addC ok249 (addC ok250 (addC ok251 (addC ok252 (addC ok253 (nilC))))))))))))
theorem block254 : Checks 40 [3174,3181,3183,3184,3190,3192,3203,3211,3237,3258,3259,3286] :=
  addC ok254 (addC ok255 (addC ok256 (addC ok257 (addC ok258 (addC ok259 (addC ok260 (addC ok261 (addC ok262 (addC ok263 (addC ok264 (addC ok265 (nilC))))))))))))
theorem block266 : Checks 40 [3292,3312,3314,3316,3319,3340,3346,3400,3670,3676,3679,3703] :=
  addC ok266 (addC ok267 (addC ok268 (addC ok269 (addC ok270 (addC ok271 (addC ok272 (addC ok273 (addC ok274 (addC ok275 (addC ok276 (addC ok277 (nilC))))))))))))
theorem block278 : Checks 40 [3704,3713,3715,3716,3721,3778,3802,3803,3874,3900,3919,3928] :=
  addC ok278 (addC ok279 (addC ok280 (addC ok281 (addC ok282 (addC ok283 (addC ok284 (addC ok285 (addC ok286 (addC ok287 (addC ok288 (addC ok289 (nilC))))))))))))
theorem block290 : Checks 40 [3930,3945,3946,3954,3956,3964,3967,4036,4063,4117,4118,9520] :=
  addC ok290 (addC ok291 (addC ok292 (addC ok293 (addC ok294 (addC ok295 (addC ok296 (addC ok297 (addC ok298 (addC ok299 (addC ok300 (addC ok301 (nilC))))))))))))
theorem block302 : Checks 40 [9521,9526,9527,9529,9530,9574,9581,9583,9611,9628,9635,9638] :=
  addC ok302 (addC ok303 (addC ok304 (addC ok305 (addC ok306 (addC ok307 (addC ok308 (addC ok309 (addC ok310 (addC ok311 (addC ok312 (addC ok313 (nilC))))))))))))
theorem block314 : Checks 40 [9661,9662,9664,9691,9692,9844,9848,9853,9901,9907,9961,10177] :=
  addC ok314 (addC ok315 (addC ok316 (addC ok317 (addC ok318 (addC ok319 (addC ok320 (addC ok321 (addC ok322 (addC ok323 (addC ok324 (addC ok325 (nilC))))))))))))
theorem block326 : Checks 40 [10247,10250,10255,10258,10318,10324,10325,10330,10337,10339,10345,10352] :=
  addC ok326 (addC ok327 (addC ok328 (addC ok329 (addC ok330 (addC ok331 (addC ok332 (addC ok333 (addC ok334 (addC ok335 (addC ok336 (addC ok337 (nilC))))))))))))
theorem block338 : Checks 40 [10354,10357,10364,10384,10391,10399,10400,10402,10405,10408,10411,10412] :=
  addC ok338 (addC ok339 (addC ok340 (addC ok341 (addC ok342 (addC ok343 (addC ok344 (addC ok345 (addC ok346 (addC ok347 (addC ok348 (addC ok349 (nilC))))))))))))
theorem block350 : Checks 40 [10414,10426,10432,10566,10567,10621,10639,10654,10666,10669,10674,10678] :=
  addC ok350 (addC ok351 (addC ok352 (addC ok353 (addC ok354 (addC ok355 (addC ok356 (addC ok357 (addC ok358 (addC ok359 (addC ok360 (addC ok361 (nilC))))))))))))
theorem block362 : Checks 40 [10681,10685,10864,10867,10877,10882,10885,10886,10887,10888,10890,10891] :=
  addC ok362 (addC ok363 (addC ok364 (addC ok365 (addC ok366 (addC ok367 (addC ok368 (addC ok369 (addC ok370 (addC ok371 (addC ok372 (addC ok373 (nilC))))))))))))
theorem block374 : Checks 40 [10894,10895,10896,10906,29285,29311,29317,29321,29524,29527,29534,30010] :=
  addC ok374 (addC ok375 (addC ok376 (addC ok377 (addC ok378 (addC ok379 (addC ok380 (addC ok381 (addC ok382 (addC ok383 (addC ok384 (addC ok385 (nilC))))))))))))
theorem block386 : Checks 40 [30014,30023,30040,30250,30252,30254,30255,30264,30326,30334,30347,32197] :=
  addC ok386 (addC ok387 (addC ok388 (addC ok389 (addC ok390 (addC ok391 (addC ok392 (addC ok393 (addC ok394 (addC ok395 (addC ok396 (addC ok397 (nilC))))))))))))
theorem block398 : Checks 40 [32201,32369,32372,32453,32474] :=
  addC ok398 (addC ok399 (addC ok400 (addC ok401 (addC ok402 (nilC)))))
theorem sector15 : Checks 40 (centers 15) :=
  bothC block230 (bothC block242 (bothC block254 (bothC block266 (bothC block278 (bothC block290 (bothC block302 (bothC block314 (bothC block326 (bothC block338 (bothC block350 (bothC block362 (bothC block374 (bothC block386 (block398))))))))))))))

theorem all_checks : ∀ m : Fin 16, Checks (asBase3 m.val) (centers m.val) := by
  intro m
  fin_cases m
  · exact nilC
  · exact sector1
  · exact nilC
  · exact sector3
  · exact nilC
  · exact nilC
  · exact nilC
  · exact sector7
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact nilC
  · exact sector15

theorem exclude13 {C : Submodule F (Word 23)} (hd : Module.finrank F C = 8)
    (hw : Min11 C) : Missing C 13 := by
  intro c hc hwc
  obtain ⟨U,hu⟩ := norm13map hd hw c hc hwc
  exact impossible_of_checks all_checks (has_star hu)

end Ternary23.Grid

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι κ : Type} {r : ι → W} {s : Finset ι}

/-
Divisible length 24. Distinct full words up to sign are orthogonal
as integer sign rows. Squared norms and parity constrain dependencies
among at most eight such rows.
-/
theorem FullRows.pull (hr : FullRows D r) (e : κ → ι) (he : Function.Injective e) :
    FullRows D (fun i => r (e i)) :=
  ⟨fun _ => hr.mem _,fun _ => hr.full _,fun _ _ h => hr.ne _ _ (he.ne h),
    fun _ _ h => hr.opp _ _ (he.ne h)⟩

def twist (r : ι → W) (a : ι → F) (i : ι) := a i • r i

theorem FullRows.twistRows (hr : FullRows D r) (a : ι → F) (ha : ∀ i, a i ≠ 0) :
    FullRows D (twist r a) := by
  refine ⟨fun i => D.smul_mem _ (hr.mem i),fun i j => mul_ne_zero (ha i) (hr.full i j),?_,?_⟩
  · intro i k h
    rcases signs _ (ha i) with h1|h1 <;> rcases signs _ (ha k) with h2|h2 <;>
      simp [twist,h1,h2,hr.ne i k h,hr.opp i k h,neg_eq_iff_eq_neg]
  · intro i k h
    rcases signs _ (ha i) with h1|h1 <;> rcases signs _ (ha k) with h2|h2 <;>
      simp [twist,h1,h2,hr.ne i k h,hr.opp i k h,neg_eq_iff_eq_neg]

def orient (a : ι → F) (i : ι) := if a i = 0 then 1 else a i

theorem orient_ne (a : ι → F) (i : ι) : orient a i ≠ 0 := by
  unfold orient
  split <;> simp_all

def rs (r : ι → W) (s : Finset ι) (j : I) := ∑ i ∈ s, sg (r i j)

theorem FullRows.gram (hD : DivCode D) (hr : FullRows D r) (i k : ι) :
    ∑ j, sg (r i j) * sg (r k j) = if k = i then 24 else 0 := by
  by_cases he : k = i
  · subst k
    simp [sg_square]
  · rw [if_neg he,full_real hD hr (Ne.symm he)]

theorem FullRows.dot_rs (hD : DivCode D) (hr : FullRows D r) {i : ι} (hi : i ∈ s) :
    ∑ j, sg (r i j) * rs r s j = 24 := by
  simp only [rs,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hr.gram hD,hi]

theorem FullRows.mass (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ j, (rs r s j)^2 = 24 * (s.card : ℤ) := by
  simp only [sq]
  calc
    _ = ∑ j, ∑ i ∈ s, sg (r i j) * rs r s j := by
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_mul s (fun i => sg (r i j)) (rs r s j))
    _ = _ := by
      rw [Finset.sum_comm,Finset.sum_congr rfl (fun _ hi => hr.dot_rs hD hi)]
      simp [mul_comm]

theorem rs_cast (hr : FullRows D r) (s : Finset ι) (j : I) :
    (rs r s j : F) = (∑ i ∈ s, r i) j := by
  rw [rs,Int.cast_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => sg_cast _ (hr.full _ _)

theorem rs_dvd (hr : FullRows D r) (h : ∑ i ∈ s, r i = 0) (j : I) :
    (3:ℤ) ∣ rs r s j := by
  have hz : (rs r s j : F) = 0 := by rw [rs_cast hr,h]; rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz

def Same (s : Finset ι) (f : ι → ℤ) : Prop :=
  (∀ i ∈ s, f i = 1) ∨ (∀ i ∈ s, f i = -1)

theorem Same.mono {f : ι → ℤ} {t : Finset ι} (h : Same s f) (ht : t ⊆ s) : Same t f :=
  h.imp (fun a i hi => a i (ht hi)) (fun a i hi => a i (ht hi))

def flat (r : ι → W) (s : Finset ι) := univ.filter (fun j => Same s (fun i => sg (r i j)))

theorem sg_cases (a : F) : sg a = 1 ∨ sg a = -1 := by unfold sg; split <;> simp

theorem count_pm {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (s : Finset ι) :
    (∑ i ∈ s, f i) = (s.card : ℤ) - 2 * (s.filter fun i => f i = -1).card := by
  have he (i : ι) : f i = 1 - 2 * (if f i = -1 then 1 else 0 : ℤ) := by
    rcases hf i with h|h <;> rw [h] <;> decide
  calc
    _ = ∑ i ∈ s, (1 - 2 * (if f i = -1 then 1 else 0 : ℤ)) :=
      Finset.sum_congr rfl fun i _ => he i
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter]
      simp

theorem rs_count (r : ι → W) (s : Finset ι) (j : I) :
    ∃ k : ℕ, k ≤ s.card ∧ rs r s j = (s.card : ℤ) - 2*k := by
  exact ⟨_,Finset.card_filter_le _ _,count_pm (f := fun i => sg (r i j)) (fun i => sg_cases _) s⟩

theorem same_iff_sum {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    Same s f ↔ (∑ i ∈ s, f i) = (s.card : ℤ) ∨ (∑ i ∈ s, f i) = -(s.card : ℤ) := by
  constructor
  · rintro (h|h)
    · left
      rw [Finset.sum_congr rfl h]
      simp
    · right
      rw [Finset.sum_congr rfl h]
      simp
  · rw [count_pm hf]
    let t := s.filter (fun i => f i = -1)
    rintro (h|h)
    · left
      intro i hi
      have he : t = ∅ := card_eq_zero.mp (by unfold t; omega)
      apply (hf i).resolve_right
      intro h
      have hm : i ∈ t := mem_filter.mpr ⟨hi,h⟩
      rw [he] at hm
      exact Finset.notMem_empty _ hm
    · right
      have he : t = s := eq_of_subset_of_card_le (filter_subset _ _) (by unfold t; omega)
      exact fun i hi => (mem_filter.mp (show i ∈ t from he.symm ▸ hi)).2

theorem mem_flat (j : I) :
    j ∈ flat r s ↔ rs r s j = (s.card : ℤ) ∨ rs r s j = -(s.card : ℤ) := by
  rw [flat,mem_filter, and_iff_right (mem_univ _),same_iff_sum (fun _ => sg_cases _)]
  rfl

theorem odd_case_bound {z : ℤ} {k n : ℕ} (h : z = (n:ℤ)-2*k) (hd : 3 ∣ z) (ho : n%2 = 1) :
    9 ≤ z^2 := by
  have h' : z ≤ -3 ∨ 3 ≤ z := by omega
  rcases h' with h'|h' <;> nlinarith

theorem even_case_bound {z : ℤ} {k n : ℕ} (h : z = (n:ℤ)-2*k) (hd : 3 ∣ z) (ho : n%2 = 0)
    (hm : k ≤ n) (hn : n ≤ 8) :
    z = 0 ∨ z = 6 ∨ z = -6 := by omega

theorem dep_size (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i ∈ s, r i = 0)
    (hs : 0 < s.card) (hu : s.card ≤ 8) : s.card = 6 := by
  have h := hr.mass hD s
  by_cases h0 : s.card % 2 = 0
  · have ht : (36:ℤ) ∣ 24*(s.card : ℤ) := by
      rw [← h]
      apply Finset.dvd_sum
      intro j _
      obtain ⟨k,hk,he⟩ := rs_count r s j
      rcases even_case_bound he (rs_dvd hr hz j) h0 hk hu with h1|h1|h1 <;> rw [h1] <;> decide
    omega
  · have ht : (∑ _j : I, (9:ℤ)) ≤ ∑ j, (rs r s j)^2 := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨k,_,he⟩ := rs_count r s j
      exact odd_case_bound he (rs_dvd hr hz j) (by omega)
    rw [h] at ht
    norm_num [I] at ht
    omega

theorem dep_six_flat (hD : DivCode D) (hr : FullRows D r)
    (hz : ∑ i ∈ s, r i = 0) (hs : s.card = 6) : (flat r s).card = 4 := by
  have h := hr.mass hD s
  have he (j : I) : rs r s j ^ 2 = if j ∈ flat r s then (36 : ℤ) else 0 := by
    obtain ⟨k,hk,ht⟩ := rs_count r s j
    have h1 := even_case_bound ht (rs_dvd hr hz j) (by omega) hk (by omega)
    simp only [mem_flat,hs]
    rcases h1 with e|e|e <;> rw [e] <;> decide
  simp only [he,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,hs] at h
  omega

def rowIn (hr : FullRows D r) (i : ι) : D := ⟨r i,hr.mem i⟩

def Free (hr : FullRows D r) (s : Finset ι) :=
  LinearIndependent F (fun i : s => rowIn hr i.val)

theorem dep_twist [Fintype ι] (hr : FullRows D r) (a : ι → F)
    (hz : ∑ i, a i • rowIn hr i = 0) :
    ∑ i ∈ univ.filter (fun i => a i ≠ 0), twist r (orient a) i = 0 := by
  have he : ∑ i, a i • r i = 0 := by
    have h := congrArg (D.subtype) hz
    rw [map_sum,map_zero] at h
    exact h
  refine Eq.trans ?_ he
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : a i = 0 <;> simp [twist,orient,h]

theorem dep_small (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 8)
    (hn : ¬Free hr s) :
    ∃ (r' : s → W) (t : Finset s), FullRows D r' ∧ t.card = 6 ∧ (flat r' t).card = 4 := by
  have hp := hr.pull (fun i : s => i.val) Subtype.val_injective
  rw [Free,Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,hz,i,hi⟩ := hn
  have ht := hp.twistRows (orient a) (orient_ne a)
  have hm := dep_twist hp a hz
  let t := univ.filter fun j => a j ≠ 0
  have hlo : 0 < t.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hu : t.card ≤ 8 := by
    have := card_le_univ t
    rw [Fintype.card_coe] at this
    omega
  have hc := dep_size hD ht hm hlo hu
  exact ⟨_,t,ht,hc,dep_six_flat hD ht hm hc⟩

theorem free5 (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) : Free hr s := by
  by_contra hn
  obtain ⟨r',t,_,ht,_⟩ := dep_small hD hr (s := s) (by omega) hn
  have := card_le_univ t
  rw [Fintype.card_coe] at this
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι : Type} {r : ι → W} {s t : Finset ι}

def cross (r : ι → W) (p : I × I) (i : ι) : ℤ := sg (r i p.1) * sg (r i p.2)

theorem cross_cases (r : ι → W) (p : I × I) (i : ι) :
    cross r p i = 1 ∨ cross r p i = -1 := by
  exact (show ∀ a b : F, sg a * sg b = 1 ∨ sg a * sg b = -1 by decide) _ _

/-
We count ordered pairs of distinct positions with proportional columns
on the given rows. Each gives a nonzero functional in the annihilator
of the row span. Coincident functionals give a dual word of weight four.
-/
def mates (r : ι → W) (s : Finset ι) :=
  (univ.offDiag : Finset (I × I)).filter (fun p => Same s (cross r p))

theorem mate_mem (p : I × I) :
    p ∈ mates r s ↔ p.1 ≠ p.2 ∧ Same s (cross r p) := by
  simp [mates,mem_offDiag]

theorem mates_mono (h : s ⊆ t) : mates r t ⊆ mates r s := by
  intro p hp
  rw [mate_mem] at hp ⊢
  exact ⟨hp.1,hp.2.mono h⟩

theorem mate_swap {p : I × I} (hp : p ∈ mates r s) : p.swap ∈ mates r s := by
  have he : cross r p.swap = cross r p := funext fun i => mul_comm _ _
  rw [mate_mem,he]
  have ht := (mate_mem p).mp hp
  exact ⟨Ne.symm ht.1,ht.2⟩

theorem mate_two (h : (mates r s).Nonempty) : 2 ≤ (mates r s).card := by
  obtain ⟨p,hp⟩ := h
  have hn : p ≠ p.swap := fun e => ((mate_mem _).mp hp).1 (congrArg Prod.fst e)
  have ht : ({p,p.swap} : Finset (I × I)) ⊆ mates r s :=
    insert_subset_iff.mpr ⟨hp,singleton_subset_iff.mpr (mate_swap hp)⟩
  simpa only [card_pair hn] using card_le_card ht

theorem same_iff_at {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) {i : ι} (hi : i ∈ s) :
    Same s f ↔ ∀ j ∈ s, f j = f i := by
  constructor
  · rintro (h|h) j hj <;> exact (h j hj).trans (h i hi).symm
  · intro h
    exact (hf i).imp (fun e j hj => (h j hj).trans e) (fun e j hj => (h j hj).trans e)

theorem mates_inter [DecidableEq ι] {i : ι} (hi : i ∈ s) (hj : i ∈ t) :
    mates r s ∩ mates r t = mates r (s ∪ t) := by
  ext p
  rw [mem_inter,mate_mem,mate_mem,mate_mem,same_iff_at (cross_cases r p) hi,
    same_iff_at (cross_cases r p) hj,same_iff_at (cross_cases r p) (mem_union_left _ hi)]
  simp only [mem_union, or_imp,forall_and]
  tauto

local instance dualFinite (D : Submodule F W) : Finite (Dual F D) :=
  Finite.of_injective (fun f : Dual F D => (f : D → F)) DFunLike.coe_injective

def avail (hr : FullRows D r) (s : Finset ι) : Finset (Dual F D) :=
  let _ := Fintype.ofFinite (Dual F D)
  (univ.filter (fun f : Dual F D => ∀ i ∈ s, f (rowIn hr i) = 0)).erase 0

theorem avail_mem (hr : FullRows D r) (f : Dual F D) :
    f ∈ avail hr s ↔ f ≠ 0 ∧ ∀ i ∈ s, f (rowIn hr i) = 0 := by
  simp [avail]

theorem avail_mono (hr : FullRows D r) (h : s ⊆ t) : avail hr t ⊆ avail hr s := by
  intro f hf
  rw [avail_mem] at hf ⊢
  exact ⟨hf.1,fun i hi => hf.2 i (h hi)⟩

theorem avail_count (hD : DivCode D) (hr : FullRows D r) (hf : Free hr s) :
    (avail hr s).card = 3^(8-s.card) - 1 := by
  let R : Submodule F D := Submodule.span F (Set.range fun i : s => rowIn hr i.val)
  let A := R.dualAnnihilator
  have hrk : finrank F R = s.card := (finrank_span_eq_card hf).trans (Fintype.card_coe _)
  have hak : finrank F A = 8 - s.card := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq R
    rw [hrk,hD.1] at h
    unfold A
    omega
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (Dual F D)
  let B := univ.filter (fun f : Dual F D => ∀ i ∈ s, f (rowIn hr i) = 0)
  have hc : B.card = Fintype.card A := by
    have hb : B = univ.filter (fun f : Dual F D => f ∈ A) := by
      ext f
      have he : f ∈ A ↔ ∀ i ∈ s, f (rowIn hr i) = 0 := by
        change f ∈ (R.dualAnnihilator : Set (Dual F D)) ↔ _
        rw [show R = Submodule.span F (Set.range fun i : s => rowIn hr i.val) from rfl,
          Submodule.coe_dualAnnihilator_span]
        simp [Set.range_subset_iff,Subtype.forall]
      simp [B,he]
    rw [hb,Fintype.card_subtype]
  have h0 : (0 : Dual F D) ∈ B := by simp [B]
  change (B.erase 0).card = _
  rw [card_erase_of_mem h0,hc,Module.card_eq_pow_finrank (K := F),ZMod.card,hak]

theorem cross_eq : ∀ a b c d : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
    (a*c - b*d = 0 ↔ sg a * sg b = sg c * sg d) := by decide +kernel

theorem mate_dir (hD : DivCode D) (hr : FullRows D r) {i : ι} (hi : i ∈ s) (p : I × I) :
    p ∈ mates r s ↔ p.1 ≠ p.2 ∧ dir D (r i) p ∈ avail hr s := by
  rw [mate_mem,avail_mem,same_iff_at (cross_cases _ _) hi]
  have he (j : ι) : dir D (r i) p (rowIn hr j) = 0 ↔ cross r p j = cross r p i := by
    rw [dir_value]
    exact cross_eq _ _ _ _ (hr.full j _) (hr.full j _) (hr.full i _) (hr.full i _)
  simp_rw [he]
  exact ⟨fun h => ⟨h.1,pair_ne_zero hD (hr.full i) h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem cleaned_count (hD : DivCode D) (hr : FullRows D r) (hne : s.Nonempty) :
    ∃ B : Finset (I × I), B.card ≤ 4 ∧ (dualCount D 4 = 0 → B = ∅) ∧
      (mates r s \ B).card ≤ (avail hr s).card := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,hB,h0,hinj⟩ := remove_bad hD (hr.full i)
  refine ⟨B,hB,h0,card_le_card_of_injOn (dir D (r i)) ?_ ?_⟩
  · exact fun p hp => ((mate_dir hD hr hi p).mp (mem_sdiff.mp hp).1).2
  · intro p hp q hq he
    obtain ⟨hp,hpb⟩ := mem_sdiff.mp hp
    obtain ⟨hq,hqb⟩ := mem_sdiff.mp hq
    exact hinj _ _ ((mate_mem _).mp hp).1 ((mate_mem _).mp hq).1 hpb hqb he

theorem mates_le (hD : DivCode D) (hr : FullRows D r) (hf : Free hr s) (hne : s.Nonempty) :
    (mates r s).card ≤ 3^(8-s.card) - 1 + 4 := by
  obtain ⟨B,hB,_,hc⟩ := cleaned_count hD hr hne
  have ht := card_le_card (show mates r s ⊆ (mates r s \ B) ∪ B from by
    intro p hp
    by_cases he : p ∈ B
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,he⟩))
  rw [avail_count hD hr hf] at hc
  exact ht.trans ((card_union_le _ _).trans (Nat.add_le_add hc hB))

theorem mates_le0 (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hf : Free hr s) (hne : s.Nonempty) : (mates r s).card ≤ 3^(8-s.card) - 1 := by
  obtain ⟨B,_,hb,hc⟩ := cleaned_count hD hr hne
  rwa [hb h0,sdiff_empty,avail_count hD hr hf] at hc

theorem mates_loss (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hf : Free hr s) (hg : Free hr t) (hne : s.Nonempty) (hst : s ⊆ t) :
    (mates r s).card + (3^(8-t.card) - 1) ≤ (mates r t).card + (3^(8-s.card) - 1) := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨B,_,hb,hinj⟩ := remove_bad hD (hr.full i)
  have he := hb h0
  subst B
  have hm : (mates r s \ mates r t).card ≤ (avail hr s \ avail hr t).card := by
    refine card_le_card_of_injOn (dir D (r i)) ?_ ?_
    · intro p hp
      obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
      have hh := (mate_dir hD hr hi p).mp hs
      exact mem_sdiff.mpr ⟨hh.2,fun he => ht ((mate_dir hD hr (hst hi) p).mpr ⟨hh.1,he⟩)⟩
    · intro p hp q hq eq
      exact hinj _ _ ((mate_mem _).mp (mem_sdiff.mp hp).1).1
        ((mate_mem _).mp (mem_sdiff.mp hq).1).1 (notMem_empty _) (notMem_empty _) eq
  have hs := card_le_card (avail_mono hr hst)
  rw [card_sdiff_of_subset (mates_mono hst),card_sdiff_of_subset (avail_mono hr hst)] at hm
  rw [avail_count hD hr hf,avail_count hD hr hg] at hs hm
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}

/-
The sum over even subsets of a row set gives a sign pattern indicator
up to overall sign. Its first and second moments count constant columns
and ordered pairs of proportional columns, respectively.
-/
def evens (s : Finset ι) := s.powerset.filter fun t => t.card%2 = 0

theorem prod_sign (f : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, f i) + (∏ i ∈ s, -f i) =
      if s.card%2 = 0 then 2 * ∏ i ∈ s, f i else 0 := by
  have hp : (-1:ℤ)^s.card = if s.card%2 = 0 then 1 else -1 := by
    by_cases h : s.card%2 = 0
    · rw [if_pos h,show s.card = 2*(s.card/2) by omega,pow_mul]
      simp
    · rw [if_neg h,show s.card = 2*(s.card/2)+1 by omega,pow_succ,pow_mul]
      simp
  have he (i : ι) : -f i = (-1:ℤ) * f i := (neg_one_mul _).symm
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,hp]
  split <;> ring

theorem even_expansion (f : ι → ℤ) (s : Finset ι) :
    2 * ∑ t ∈ evens s, ∏ i ∈ t, f i =
      (∏ i ∈ s, (1+f i)) + (∏ i ∈ s, (1+ -f i)) := by
  rw [evens,Finset.mul_sum,Finset.sum_filter,Finset.prod_one_add,Finset.prod_one_add,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => (prod_sign f t).symm

theorem pattern_pos {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) (s : Finset ι) :
    ∏ i ∈ s, (1 + f i) = if ∀ i ∈ s, f i = 1 then (2:ℤ)^s.card else 0 := by
  split
  · rename_i h
    have he (i : ι) (hi : i ∈ s) : 1 + f i = 2 := by rw [h i hi]; rfl
    rw [Finset.prod_congr rfl he,Finset.prod_const]
  · rename_i h
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    exact prod_eq_zero hi (by rw [(hf i).resolve_left hn]; rfl)

theorem patterns (hne : s.Nonempty) {f : ι → ℤ} (hf : ∀ i, f i = 1 ∨ f i = -1) :
    2 * ∑ t ∈ evens s, ∏ i ∈ t, f i = if Same s f then (2:ℤ)^s.card else 0 := by
  have hn (i : ι) : -f i = 1 ∨ -f i = -1 := by
    rcases hf i with h|h <;> rw [h] <;> decide
  rw [even_expansion,pattern_pos hf,pattern_pos hn]
  simp only [neg_eq_iff_eq_neg]
  by_cases h : ∀ i ∈ s, f i = 1
  · obtain ⟨i,hi⟩ := hne
    have hz : ¬ ∀ i ∈ s, f i = -1 := fun a =>
      (by decide : (1:ℤ) ≠ -1) ((h i hi).symm.trans (a i hi))
    simp [Same,hz]
  · simp [Same,h]

def phi (r : ι → W) (t : Finset ι) (j : I) := ∏ i ∈ t, sg (r i j)
def sig (r : ι → W) (t : Finset ι) := ∑ j, phi r t j

theorem first_moment (r : ι → W) (hne : s.Nonempty) :
    2 * ∑ t ∈ evens s, sig r t = (2:ℤ)^s.card * (flat r s).card := by
  unfold sig phi
  rw [Finset.sum_comm,Finset.mul_sum]
  have hp (j : I) := patterns hne (f := fun i => sg (r i j)) (fun i => sg_cases _)
  simp only [hp,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,flat,mul_comm]

theorem sig_cross (r : ι → W) (s : Finset ι) :
    sig r s ^ 2 = ∑ p : I × I, ∏ i ∈ s, cross r p i := by
  rw [sig,sq,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum,cross,Finset.prod_mul_distrib,phi]

theorem card_same (r : ι → W) (s : Finset ι) :
    (univ.filter fun p : I × I => Same s (cross r p)).card = 24 + (mates r s).card := by
  let d := (univ : Finset I).diag
  have hm : (univ.filter fun p : I × I => Same s (cross r p)) = d ∪ mates r s := by
    ext p
    simp only [d,mem_union,mem_diag,mem_univ,true_and,mem_filter,mate_mem]
    by_cases h : p.1 = p.2
    · have he : Same s (cross r p) := Or.inl (fun i _ => by rw [cross,h,sg_square])
      simp [he,h]
    · simp [h]
  have hd : Disjoint d (mates r s) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact ((mate_mem _).mp hq).1 (mem_diag.mp hp).2
  rw [hm,card_union_of_disjoint hd]
  simp [d,I]

theorem second_moment (r : ι → W) (hne : s.Nonempty) :
    2 * ∑ t ∈ evens s, sig r t ^ 2 =
      (2:ℤ)^s.card * (24 + ((mates r s).card:ℤ)) := by
  simp only [sig_cross]
  rw [Finset.sum_comm,Finset.mul_sum]
  have hp (p : I × I) := patterns hne (cross_cases r p)
  simp only [hp,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,card_same,
    Nat.cast_add,Nat.cast_ofNat,mul_comm]

theorem split_even (s : Finset ι) (hs : s.card ≤ 6) (f : Finset ι → ℤ) :
    ∑ t ∈ evens s, f t = f ∅ + (∑ t ∈ s.powersetCard 2, f t) +
      (∑ t ∈ s.powersetCard 4, f t) + (∑ t ∈ s.powersetCard 6, f t) := by
  have hz : f ∅ = ∑ t ∈ s.powersetCard 0, f t := by simp
  rw [hz]
  simp only [evens,powersetCard_eq_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hu := (card_le_card (mem_powerset.mp ht)).trans hs
  have h : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨
      t.card = 4 ∨ t.card = 5 ∨ t.card = 6 := by omega
  rcases h with h|h|h|h|h|h|h <;> simp [h]

theorem sig_two (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 2) : sig r s = 0 := by
  obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp hs
  simpa [sig,phi,hn] using full_real hD hr hn

theorem sig_empty (r : ι → W) : sig r ∅ = 24 := by simp [sig,phi,I]

theorem sum_sig (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 6) :
    ∑ t ∈ evens s, sig r t = 24 + (∑ t ∈ s.powersetCard 4, sig r t) +
      (∑ t ∈ s.powersetCard 6, sig r t) := by
  rw [split_even s hs,sig_empty,Finset.sum_eq_zero
    (s := s.powersetCard 2) (fun t ht => sig_two hD hr (mem_powersetCard.mp ht).2),add_zero]

theorem sum_sig_sq (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 6) :
    ∑ t ∈ evens s, sig r t ^ 2 = 576 + (∑ t ∈ s.powersetCard 4, sig r t ^ 2) +
      (∑ t ∈ s.powersetCard 6, sig r t ^ 2) := by
  have h0 : ∑ t ∈ s.powersetCard 2, sig r t ^ 2 = 0 :=
    Finset.sum_eq_zero (fun t ht => by rw [sig_two hD hr (mem_powersetCard.mp ht).2]; decide)
  rw [split_even s hs,sig_empty,h0,add_zero]
  norm_num

theorem pow_self {n : ℕ} (hs : s.card = n) : s.powersetCard n = {s} :=
  hs ▸ powersetCard_self s

theorem sig_four (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    sig r s = 8 * ((flat r s).card:ℤ) - 24 := by
  have h := first_moment r (s := s) (card_pos.mp (by omega))
  rw [sum_sig hD hr (by omega),pow_self hs,
    powersetCard_eq_empty.mpr (show s.card < 6 by omega),sum_empty,sum_singleton,hs] at h
  norm_num at h
  omega

theorem sq_nz_four (hr : FullRows D r) (hs : s.card = 4) (j : I) :
    rs r s j ^ 2 = 4 * (nz ((∑ i ∈ s, r i) j) : ℤ) + if j ∈ flat r s then 12 else 0 := by
  obtain ⟨k,hk,hz⟩ := rs_count r s j
  have he : rs r s j = -4 ∨ rs r s j = -2 ∨ rs r s j = 0 ∨
      rs r s j = 2 ∨ rs r s j = 4 := by omega
  rw [← rs_cast hr]
  simp only [mem_flat,hs]
  rcases he with h|h|h|h|h <;> rw [h] <;> decide

theorem flat_four (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    (flat r s).card ≤ 4 := by
  have h := hr.mass hD s
  simp only [sq_nz_four hr hs,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
    nsmul_eq_mul,hs,← Nat.cast_sum] at h
  let y := ∑ i ∈ s, r i
  have he : (∑ j : I, nz (y j)) = hammingNorm y := (wtOn_univ _)
  change 4 * ((∑ j : I, nz (y j) : ℕ) : ℤ) + _ = _ at h
  rw [he] at h
  have hn : y ≠ 0 := by
    rintro h0
    have h6 := dep_size hD hr (show ∑ i ∈ s, r i = 0 from h0) (by omega) (by omega)
    omega
  have hy : y ∈ D := D.sum_mem fun i _ => hr.mem i
  have := (hD.2 _ hy hn).1
  omega

theorem twist_single {i : ι} (hi : i ∈ s) :
    ∃ r' : ι → W, FullRows D r → FullRows D r' ∧ sig r' s = -sig r s := by
  let a := fun j => if j = i then (-1:F) else 1
  refine ⟨twist r a,fun hr => ⟨hr.twistRows a (by intro j; unfold a; split <;> decide),?_⟩⟩
  rw [sig,sig,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he (k : ι) : sg (twist r a k j) =
      (if k = i then (-1:ℤ) else 1) * sg (r k j) := by
    by_cases h : k = i
    · simp [twist,a,h,sg_neg _ (hr.full _ _)]
    · simp [twist,a,h]
  simp only [phi,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',hi,ite_true,neg_one_mul]

theorem sig_range (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 4) :
    sig r s = -8 ∨ sig r s = 0 ∨ sig r s = 8 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨r',ht⟩ := twist_single (D := D) (r := r) hi
  obtain ⟨hr',he⟩ := ht hr
  have ha := sig_four hD hr hs
  have hb := sig_four hD hr' hs
  have h1 := flat_four hD hr hs
  have h2 := flat_four hD hr' hs
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}

def active (r : ι → W) (t : Finset ι) : ℤ := if sig r t = 0 then 0 else 1
def qnum (r : ι → W) (s : Finset ι) := ∑ t ∈ s.powersetCard 4, active r t
def negnum (r : ι → W) (s : Finset ι) : ℤ :=
  ∑ t ∈ s.powersetCard 4, if sig r t = -8 then 1 else 0

theorem active_sum (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ t ∈ s.powersetCard 4, sig r t = 8 * qnum r s - 16 * negnum r s := by
  rw [qnum,negnum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  unfold active
  rcases sig_range hD hr (mem_powersetCard.mp ht).2 with h|h|h <;> rw [h] <;> decide

theorem active_sq (hD : DivCode D) (hr : FullRows D r) (s : Finset ι) :
    ∑ t ∈ s.powersetCard 4, sig r t ^ 2 = 64 * qnum r s := by
  rw [qnum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  unfold active
  rcases sig_range hD hr (mem_powersetCard.mp ht).2 with h|h|h <;> rw [h] <;> decide

theorem qnum_nonneg (r : ι → W) (s : Finset ι) : 0 ≤ qnum r s := by
  apply Finset.sum_nonneg
  intro t _
  unfold active
  split <;> decide

theorem negnum_nonneg (r : ι → W) (s : Finset ι) : 0 ≤ negnum r s := by
  apply Finset.sum_nonneg
  intro t _
  split <;> decide

theorem five_info (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) :
    ((mates r s).card = 16 ∧ qnum r s = 1 ∨ (mates r s).card = 24 ∧ qnum r s = 3) ∧
      (flat r s).card ≤ 3 := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  have hm := mates_le hD hr (free5 hD hr hs) hne
  have h1 := first_moment r hne
  have h2 := second_moment r hne
  have he := powersetCard_eq_empty.mpr (show s.card < 6 by omega)
  rw [sum_sig hD hr (by omega),active_sum hD hr,he,sum_empty,hs] at h1
  rw [sum_sig_sq hD hr (by omega),active_sq hD hr,he,sum_empty,hs] at h2
  rw [hs] at hm
  have := qnum_nonneg r s
  have := negnum_nonneg r s
  norm_num at h1 h2 hm
  omega

theorem free8 (hD : DivCode D) (hr : FullRows D r) (hs : s.card ≤ 8) : Free hr s := by
  by_contra hn
  obtain ⟨r',t,ht,hc,h4⟩ := dep_small hD hr hs hn
  obtain ⟨u,hu,hu5⟩ := Finset.exists_subset_card_eq (s := t) (show 5 ≤ t.card by omega)
  have hle : flat r' t ⊆ flat r' u := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.mono hu⟩
  have := card_le_card hle
  have := (five_info hD ht hu5).2
  omega

theorem six_info (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 6) :
    (mates r s).card % 4 = 0 ∧
    ∃ z : ℤ, ((mates r s).card:ℤ) = 2*(qnum r s - 3 + z^2) := by
  have hne : s.Nonempty := card_pos.mp (by omega)
  have h1 := first_moment r hne
  have h2 := second_moment r hne
  rw [sum_sig hD hr hs.le,active_sum hD hr,pow_self hs,sum_singleton,hs] at h1
  rw [sum_sig_sq hD hr hs.le,active_sq hD hr,pow_self hs,sum_singleton,hs] at h2
  norm_num at h1 h2
  let z := 4*((flat r s).card:ℤ) - 3 - qnum r s + 2*negnum r s
  have hz : sig r s = 8*z := by unfold z; omega
  have ht : ((mates r s).card:ℤ) = 2*(qnum r s - 3 + z^2) := by
    rw [hz] at h2
    linarith only [h2]
  refine ⟨?_,z,ht⟩
  have hpar : 2 ∣ z^2-z := by
    rcases (show z%2 = 0 ∨ z%2 = 1 by omega) with h|h
    · exact ⟨z/2*(z-1),by
        have he : z = 2*(z/2) := by omega
        linear_combination (z-1) * he⟩
    · exact ⟨z/2*z,by
        have he : z = 2*(z/2)+1 := by omega
        linear_combination z * he⟩
  have he : z = 4*((flat r s).card:ℤ) - 3 - qnum r s + 2*negnum r s := rfl
  omega

theorem sum_down (s : Finset ι) {n m : ℕ} (hle : n ≤ m) (f : Finset ι → ℤ) :
    ∑ t ∈ s.powersetCard m, ∑ u ∈ t.powersetCard n, f u =
      (Nat.choose (s.card-n) (m-n) : ℤ) * ∑ u ∈ s.powersetCard n, f u := by
  have he (t : Finset ι) (ht : t ∈ s.powersetCard m) :
      t.powersetCard n = (s.powersetCard n).filter (· ⊆ t) := by
    ext u
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp ht).1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ t ∈ s.powersetCard m, ∑ u ∈ s.powersetCard n, if u ⊆ t then f u else 0 := by
      exact Finset.sum_congr rfl fun t ht => by rw [he t ht,Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      have ha := mem_powersetCard.mp hu
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,
        card_filter_powersetCard_subset u s m ha.1 (ha.2.le.trans hle),ha.2]

theorem qnum_six {e : ℤ} (hs : s.card = 6)
    (he : ∀ t ∈ s.powersetCard 5, qnum r t = e) : qnum r s = 3*e := by
  have h : ∑ t ∈ s.powersetCard 5, qnum r t = (Nat.choose (s.card-4) (5-4) : ℤ) * qnum r s :=
    sum_down s (by decide : 4 ≤ 5) (active r)
  rw [Finset.sum_congr rfl he,sum_const,nsmul_eq_mul,card_powersetCard,hs] at h
  norm_num [Nat.choose] at h
  omega

theorem six_choices (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 6) : (mates r s).card = 0 ∨ (mates r s).card = 8 := by
  obtain ⟨hp,z,hz⟩ := six_info hD hr hs
  have hf := free8 hD hr (s := s) (by omega)
  have hu := mates_le0 hD hr h0 hf (card_pos.mp (by omega))
  rw [hs] at hu
  norm_num at hu
  by_cases he : ∀ t ∈ s.powersetCard 5, qnum r t = 1
  · rw [qnum_six hs he] at hz
    have hn : z^2 ≠ 2 := by
      intro h
      rcases (show z ≤ -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ 2 ≤ z by omega) with h'|h'|h'|h'|h'
      · nlinarith
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · rw [h'] at h; norm_num at h
      · nlinarith
    omega
  · push Not at he
    obtain ⟨t,ht,hn⟩ := he
    have ⟨hts,hc⟩ := mem_powersetCard.mp ht
    have hh := (five_info hD hr hc).1
    have hl := mates_loss hD hr h0 (free5 hD hr hc) hf (card_pos.mp (by omega)) hts
    rw [hs,hc] at hl
    norm_num at hl
    omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {ι : Type} {r : ι → W} {s t : Finset ι}

theorem superset_of_card [Fintype ι] {m : ℕ} (hm : s.card ≤ m) (hn : m ≤ Fintype.card ι) :
    ∃ t, s ⊆ t ∧ t.card = m := by
  obtain ⟨t,h,_,k⟩ := exists_subsuperset_card_eq (subset_univ s) hm (by simpa using hn)
  exact ⟨_,h,k⟩

theorem union_grows [DecidableEq ι] {m : ℕ} (hs : s.card = m) (ht : t.card = m) (hn : s ≠ t) :
    m < (s ∪ t).card := by
  by_contra! h
  have h1 := eq_of_subset_of_card_le (show s ⊆ s ∪ t from subset_union_left) (h.trans hs.ge)
  have h2 := eq_of_subset_of_card_le (show t ⊆ s ∪ t from subset_union_right) (h.trans ht.ge)
  exact hn (h1.trans h2.symm)

theorem inter_size [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    s.card + t.card ≤ Fintype.card ι + (s ∩ t).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_univ _) _

theorem vanished (hD : DivCode D) (hr : FullRows D r) (hs : 8 ≤ s.card) :
    mates r s = ∅ := by
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq hs
  have hf := free8 hD hr hc.le
  have he : avail hr u = ∅ := by
    apply card_eq_zero.mp
    rw [avail_count hD hr hf,hc]
    decide
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < u.card by omega)
  apply eq_empty_of_forall_notMem
  intro p hp
  have ht := ((mate_dir hD hr hi p).mp (mates_mono hu hp)).2
  rw [he] at ht
  exact notMem_empty _ ht

theorem three_union {α : Type} [DecidableEq α] (a b c : Finset α) :
    a.card + b.card + c.card ≤ (a ∪ b ∪ c).card +
      (a ∩ b).card + (a ∩ c).card + (b ∩ c).card := by
  have he : (a ∪ b) ∩ c = (a ∩ c) ∪ (b ∩ c) := by ext; simp; tauto
  have h1 := card_union_add_card_inter a b
  have h2 := card_union_add_card_inter (a ∪ b) c
  rw [he] at h2
  have h3 := card_union_le (a ∩ c) (b ∩ c)
  omega

section
variable {r : Fin 8 → W} {s t : Finset (Fin 8)}

/-
With eight full rows the dual has no weight-four words. Every six-set
has zero or eight repeated ordered pairs. Propagating a nonempty set
across the seven-sets forces too many active quartets.
-/
theorem somewhere_six (hD : DivCode D) (hr : FullRows D r) :
    ∃ t, t.card = 6 ∧ (mates r t).Nonempty := by
  by_contra hn
  have h (t : Finset (Fin 8)) (ht : t.card = 6) : ¬(mates r t).Nonempty := fun p => hn ⟨t,ht,p⟩
  let P := (univ : Finset (Fin 8)).powersetCard 5
  have hp : P.card = 56 := by unfold P; rw [card_powersetCard,card_univ,Fintype.card_fin]; decide
  have hd : Set.PairwiseDisjoint (P : Set (Finset (Fin 8))) (mates r) := by
    intro u hu v hv hne
    have hc := (mem_powersetCard.mp hu).2
    have he := (mem_powersetCard.mp hv).2
    have hh := inter_size u v
    rw [Fintype.card_fin] at hh
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (u ∩ v).card by omega)
    obtain ⟨w,hw,h6⟩ := exists_subset_card_eq (show 6 ≤ (u ∪ v).card from union_grows hc he hne)
    have hz : mates r w = ∅ := not_nonempty_iff_eq_empty.mp (h w h6)
    change Disjoint (mates r u) (mates r v)
    rw [disjoint_iff_inter_eq_empty,
      mates_inter (mem_inter.mp hi).1 (mem_inter.mp hi).2]
    have hsub := mates_mono (r := r) hw
    rw [hz] at hsub
    exact eq_empty_of_forall_notMem (fun p hp => notMem_empty _ (hsub hp))
  have hlo : (∑ _t ∈ P, 16) ≤ ∑ t ∈ P, (mates r t).card := by
    apply Finset.sum_le_sum
    intro t ht
    have hc := (mem_powersetCard.mp ht).2
    have h := (five_info hD hr hc).1
    omega
  rw [sum_const,smul_eq_mul,hp,← Finset.card_biUnion hd] at hlo
  have hhi := card_le_univ (P.biUnion (mates r))
  rw [Fintype.card_prod,Fintype.card_fin] at hhi
  omega

theorem every_seven (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (ht : t.card = 7) : (mates r t).card = 2 := by
  have flow (u v : Finset (Fin 8)) (hu : u.card = 6) (hv : v.card = 7) (hle : u ⊆ v)
      (hm : (mates r u).Nonempty) : (mates r v).card = 2 := by
    have h8 := (six_choices hD hr h0 hu).resolve_left (card_pos.mpr hm).ne'
    have hf := free8 hD hr (s := v) (by omega)
    have hl := mates_loss hD hr h0 (free8 hD hr (s := u) (by omega)) hf
      (card_pos.mp (by omega)) hle
    have hh := mates_le0 hD hr h0 hf (card_pos.mp (by omega))
    rw [hu,hv,h8] at hl
    rw [hv] at hh
    norm_num at hl hh
    omega
  obtain ⟨s,hs,hm⟩ := somewhere_six hD hr
  obtain ⟨v,hsv,hv⟩ := superset_of_card (s := s) (show s.card ≤ 7 by omega) (by decide)
  have h2 := flow s v hs hv hsv hm
  have he := inter_size v t
  rw [Fintype.card_fin] at he
  obtain ⟨u,hu,hc⟩ := exists_subset_card_eq (show 6 ≤ (v ∩ t).card by omega)
  apply flow u t hc ht (hu.trans inter_subset_right)
  exact (card_pos.mp (show 0 < (mates r v).card by omega)).mono
    (mates_mono (hu.trans inter_subset_left))

theorem every_six (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 6) : (mates r s).card = 8 := by
  obtain ⟨v,hsv,hv⟩ := superset_of_card (s := s) (show s.card ≤ 7 by omega) (by decide)
  have h2 := every_seven hD hr h0 hv
  have := card_le_card (mates_mono (r := r) hsv)
  exact (six_choices hD hr h0 hs).resolve_left (by omega)

theorem every_five (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0)
    (hs : s.card = 5) : qnum r s = 3 := by
  have hc : sᶜ.card = 3 := by rw [card_compl,Fintype.card_fin,hs]
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hc
  have ha : a ∉ s := mem_compl.mp (by rw [he]; simp)
  have hb : b ∉ s := mem_compl.mp (by rw [he]; simp)
  have hd : c ∉ s := mem_compl.mp (by rw [he]; simp)
  have hc6 (i : Fin 8) (hi : i ∉ s) : (mates r (insert i s)).card = 8 :=
    every_six hD hr h0 (by rw [card_insert_of_notMem hi,hs])
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < s.card by omega)
  have hc7 (i j : Fin 8) (hi : i ∉ s) (hj : j ∉ s) (hn : i ≠ j) :
      (mates r (insert i s) ∩ mates r (insert j s)).card = 2 := by
    rw [mates_inter (mem_insert_of_mem hk) (mem_insert_of_mem hk)]
    apply every_seven hD hr h0
    rw [show insert i s ∪ insert j s = insert i (insert j s) by ext; simp; tauto,
      card_insert_of_notMem (by simp [hi,hn]),card_insert_of_notMem hj,hs]
  have hp := three_union (mates r (insert a s)) (mates r (insert b s)) (mates r (insert c s))
  rw [hc6 a ha,hc6 b hb,hc6 c hd,hc7 a b ha hb hab,hc7 a c ha hd hac,hc7 b c hb hd hbc] at hp
  have hi : mates r (insert a s) ∪ mates r (insert b s) ∪ mates r (insert c s) ⊆ mates r s :=
    union_subset (union_subset (mates_mono (subset_insert _ _)) (mates_mono (subset_insert _ _)))
      (mates_mono (subset_insert _ _))
  have := card_le_card hi
  have h := (five_info hD hr hs).1
  omega

theorem eight_false (hD : DivCode D) (hr : FullRows D r) (h0 : dualCount D 4 = 0) : False := by
  obtain ⟨s,hs,_⟩ := somewhere_six hD hr
  have h := qnum_six (r := r) (e := 3) hs fun _ ht =>
    every_five hD hr h0 (mem_powersetCard.mp ht).2
  obtain ⟨_,z,hz⟩ := six_info hD hr hs
  rw [every_six hD hr h0 hs,h] at hz
  have := sq_nonneg z
  omega

end
end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {ι : Type} {r : ι → W} {s : Finset ι}
  {p q : I × I} {v : W}

/-
With nine full rows there is one projective dual word of weight four.
At most one seven-set can have more than two repeated ordered pairs.
Its pairs must be supported on the four positions of that word.
-/
theorem seven_dirs (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) {i : ι}
    (hi : i ∈ s) (hp : p ∈ mates r s) :
    avail hr s = {dir D (r i) p,dir D (r i) p.swap} := by
  have h1 := (mate_dir hD hr hi p).mp hp
  have h2 := (mate_dir hD hr hi _).mp (mate_swap hp)
  have hn : dir D (r i) p ≠ dir D (r i) p.swap := by
    intro he
    have hx : p ≠ p.swap := fun h => h1.1 (congrArg Prod.fst h)
    have hm := dual_collision hD (hr.full i) h1.1 h2.1 hx he
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).2.1 rfl
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨h1.2,singleton_subset_iff.mpr h2.2⟩
  · rw [card_pair hn,avail_count hD hr (free8 hD hr (s := s) (by omega)),hs]
    decide

theorem seven_vs (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7)
    (hp : p ∈ mates r s) (hq : q ∈ mates r s) :
    ∃ w : W, (∀ i, w i ≠ 0) ∧
      (dir D w p = dir D w q ∨ dir D w p = dir D w q.swap) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  have h := ((mate_dir hD hr hi _).mp hp).2
  rw [seven_dirs hD hr hs hi hq,mem_insert,mem_singleton] at h
  exact ⟨r i,hr.full i,h⟩

theorem seven_inj (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) :
    Set.InjOn Prod.fst (mates r s : Set (I × I)) := by
  intro p hp q hq he
  by_contra hn
  have ha := ((mate_mem _).mp hp).1
  have hb := ((mate_mem _).mp hq).1
  obtain ⟨w,hw,h|h⟩ := seven_vs hD hr hs hp hq
  · have hm := dual_collision hD hw ha hb hn h
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).1 he
  · have hn' : p ≠ q.swap := by
      intro h'
      have hu : p.1 = q.2 := congrArg Prod.fst h'
      exact hb (he.symm.trans hu)
    have hm := dual_collision hD hw ha (Ne.symm hb) hn' h
    exact (four_distinct _ _ _ (mem_ds.mp hm).1).2.1 he

def supp4 (v : W) := univ.filter (fun i => v i ≠ 0)

theorem on_four (hD : DivCode D) (hv : v ∈ ds D 4) {w : W} (hw : ∀ i, w i ≠ 0)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hn : p ≠ q) (he : dir D w p = dir D w q) :
    p.1 ∈ supp4 v := by
  have hm := dual_collision hD hw hp hq hn he
  have hb := blocked_pair (q := q) hw hp (mem_ds.mp hm).1
  have hh : w p.1 * (pairWord w p - pairWord w q) p.1 = 1 :=
    (mem_filter.mp (mem_product.mp hb).1).2
  rw [shortUnique hD hv,mem_insert,mem_singleton] at hm
  refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
  rcases hm with h1|h1 <;> rw [h1] at hh <;> simp [h] at hh

theorem four_subset {α : Type} [DecidableEq α] {a b c d : α} {s : Finset α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) :
    ({a,b,c,d} : Finset α) ⊆ s :=
  insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,
    insert_subset_iff.mpr ⟨hc,singleton_subset_iff.mpr hd⟩⟩⟩

theorem four_cards {α : Type} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset α).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab,hac,had]),
    card_insert_of_notMem (by simp [hbc,hbd]),card_pair hcd]

theorem high_seven (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (hh : 2 < (mates r s).card) :
    (mates r s).card = 4 ∧ (mates r s).image Prod.fst = supp4 v := by
  have alt (p : I × I) (hp : p ∈ mates r s) :
      ∃ q ∈ mates r s, q ≠ p ∧ q ≠ p.swap := by
    by_contra! h
    have hu : mates r s ⊆ {p,p.swap} := by
      intro q hq
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (h q hq)
    have hn : p ≠ p.swap := fun h => ((mate_mem _).mp hp).1 (congrArg Prod.fst h)
    have hc := card_le_card hu
    rw [card_pair hn] at hc
    omega
  have hsub : (mates r s).image Prod.fst ⊆ supp4 v := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨q,hq,h1,h2⟩ := alt p hp
    have ha := ((mate_mem _).mp hp).1
    have hb := ((mate_mem _).mp hq).1
    obtain ⟨w,hw,h|h⟩ := seven_vs hD hr hs hp hq
    · exact on_four hD hv hw ha hb (Ne.symm h1) h
    · have ht : p ≠ q.swap := by
        intro he
        apply h2
        rw [he,Prod.swap_swap]
      exact on_four hD hv hw ha (Ne.symm hb) ht h
  have hlo : 4 ≤ (mates r s).card := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (mates r s).card by omega)
    obtain ⟨q,hq,h1,h2⟩ := alt p hp
    have hp' : p ≠ p.swap := fun h => ((mate_mem _).mp hp).1 (congrArg Prod.fst h)
    have hq' : q ≠ q.swap := fun h => ((mate_mem _).mp hq).1 (congrArg Prod.fst h)
    have h3 : p ≠ q.swap := by
      intro h
      apply h2
      rw [h,Prod.swap_swap]
    have h4 : p.swap ≠ q.swap := fun h => h1 (Prod.swap_injective h.symm)
    have hi : ({p,p.swap,q,q.swap} : Finset (I × I)) ⊆ mates r s := by
      exact four_subset hp (mate_swap hp) hq (mate_swap hq)
    rw [← four_cards hp' (Ne.symm h1) h3 (Ne.symm h2) h4 hq']
    exact card_le_card hi
  have hc : (supp4 v).card = 4 := (mem_ds.mp hv).1
  have he := card_image_of_injOn (seven_inj hD hr hs)
  have hm := card_le_card hsub
  exact ⟨by omega,eq_of_subset_of_card_le hsub (by omega)⟩

theorem sg_mul : ∀ x y : F, x ≠ 0 → y ≠ 0 → sg (x*y) = sg x * sg y := by decide

theorem same_trans {a b c : I} (h1 : Same s (cross r (a,b))) (h2 : Same s (cross r (b,c))) :
    Same s (cross r (a,c)) := by
  have he (i : ι) : cross r (a,c) i = cross r (a,b) i * cross r (b,c) i := by
    simp only [cross]
    rw [mul_assoc,← mul_assoc (sg (r i b)),sg_square,one_mul]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · left; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · right; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · right; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide
  · left; exact fun i hi => by rw [he,h1 i hi,h2 i hi]; decide

theorem same_flat (hr : FullRows D r) {a b : I} (h : Same s (cross r (a,b))) :
    b ∈ flat (twist r (fun i => r i a)) s := by
  have he : (fun i => sg (twist r (fun i => r i a) i b)) = cross r (a,b) := by
    funext i
    exact sg_mul _ _ (hr.full _ _) (hr.full _ _)
  exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ h⟩

theorem no_four_same (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 5) {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hb : Same s (cross r (a,b))) (hc : Same s (cross r (a,c)))
    (hd : Same s (cross r (c,d))) : False := by
  have ha : Same s (cross r (a,a)) := Or.inl (fun i _ => sg_square _)
  have ht := hr.twistRows (fun i => r i a) (fun i => hr.full _ _)
  have hu := (five_info hD ht hs).2
  have hi : ({a,b,c,d} : Finset I) ⊆ flat (twist r (fun i => r i a)) s := by
    exact four_subset (same_flat hr ha) (same_flat hr hb) (same_flat hr hc)
      (same_flat hr (same_trans hc hd))
  have h := card_le_card hi
  rw [four_cards hab hac had hbc hbd hcd] at h
  omega

section
variable {r : Fin 9 → W} {s t : Finset (Fin 9)}

theorem no_common7 (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 7) (ht : t.card = 7)
    (hn : s ≠ t) : Disjoint (mates r s) (mates r t) := by
  have he := inter_size s t
  rw [Fintype.card_fin] at he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (s ∩ t).card by omega)
  rw [disjoint_iff_inter_eq_empty,mates_inter (mem_inter.mp hi).1 (mem_inter.mp hi).2]
  exact vanished hD hr (union_grows hs ht hn)

theorem high_partner (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (hh : 2 < (mates r s).card) {a : I} (ha : a ∈ supp4 v) :
    ∃ b : I, (a,b) ∈ mates r s := by
  rw [← (high_seven hD hr hv hs hh).2] at ha
  obtain ⟨⟨j,b⟩,hp,h⟩ := mem_image.mp ha
  exact ⟨b,(show j = a from h) ▸ hp⟩

theorem high_unique (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4)
    (hs : s.card = 7) (ht : t.card = 7) (hh : 2 < (mates r s).card)
    (hk : 2 < (mates r t).card) : s = t := by
  by_contra hn
  have hd := disjoint_left.mp (no_common7 hD hr hs ht hn)
  have he := inter_size s t
  rw [Fintype.card_fin] at he
  obtain ⟨u,hu,h5⟩ := exists_subset_card_eq (show 5 ≤ (s ∩ t).card by omega)
  have hs' : u ⊆ s := hu.trans inter_subset_left
  have ht' : u ⊆ t := hu.trans inter_subset_right
  have hm : (supp4 v).card = 4 := (mem_ds.mp hv).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (supp4 v).card by omega)
  obtain ⟨b,hb⟩ := high_partner hD hr hv hs hh ha
  obtain ⟨c,hc⟩ := high_partner hD hr hv ht hk ha
  have hc' : c ∈ supp4 v := by
    rw [← (high_seven hD hr hv ht hk).2]
    exact mem_image.mpr ⟨(c,a),mate_swap hc,rfl⟩
  obtain ⟨d,hd'⟩ := high_partner hD hr hv hs hh hc'
  have hac : a ≠ c := ((mate_mem _).mp hc).1
  have hbc : b ≠ c := fun h => hd hb (h.symm ▸ hc)
  have had : a ≠ d := by
    intro h
    subst d
    exact hd (mate_swap hd') hc
  have hbd : b ≠ d := by
    intro h
    subst d
    exact hac (congrArg Prod.snd (seven_inj hD hr hs (mate_swap hb) (mate_swap hd') rfl))
  exact no_four_same hD hr h5 ((mate_mem _).mp hb).1 hac had hbc hbd ((mate_mem _).mp hd').1
    (((mate_mem _).mp hb).2.mono hs') (((mate_mem _).mp hc).2.mono ht')
    (((mate_mem _).mp hd').2.mono hs')

end
end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

abbrev J := Fin 9
def sets9 (k : ℕ) := (univ : Finset J).powersetCard k

theorem mem_sets9 {k : ℕ} {s : Finset J} : s ∈ sets9 k ↔ s.card = k := by simp [sets9]
theorem size6 : (sets9 6).card = 84 := by
  rw [sets9,card_powersetCard,card_univ,Fintype.card_fin]
  decide
theorem size7 : (sets9 7).card = 36 := by
  rw [sets9,card_powersetCard,card_univ,Fintype.card_fin]
  decide

def totalD (r : J → W) (k : ℕ) : ℤ := ∑ s ∈ sets9 k, ((mates r s).card : ℤ)
def blank (r : J → W) (s : Finset J) : ℤ := if (mates r s).card = 0 then 1 else 0
def excess7 (r : J → W) (s : Finset J) : ℤ := if 2 < (mates r s).card then 1 else 0
def supers (s : Finset J) := (sets9 7).filter (s ⊆ ·)

variable {D : Submodule F W} {r : J → W} {s t : Finset J} {v : W}

theorem excess7_at_most (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    ∑ s ∈ sets9 7, excess7 r s ≤ 1 := by
  let E := (sets9 7).filter fun s => 2 < (mates r s).card
  have hc : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro s hs t ht
    obtain ⟨hs,hh⟩ := mem_filter.mp hs
    obtain ⟨ht,hk⟩ := mem_filter.mp ht
    exact high_unique hD hr hv (mem_sets9.mp hs) (mem_sets9.mp ht) hh hk
  unfold excess7
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

theorem charge_seven (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    totalD r 7 + 2 * ∑ s ∈ sets9 7, blank r s ≤ 74 := by
  have he (t : Finset J) (ht : t ∈ sets9 7) :
      ((mates r t).card : ℤ) + 2 * blank r t ≤ 2 + 2 * excess7 r t := by
    by_cases h : 2 < (mates r t).card
    · have h4 := (high_seven hD hr hv (mem_sets9.mp ht) h).1
      simp only [blank,excess7,h4]
      decide
    · unfold blank excess7
      split_ifs <;> omega
  have hi := Finset.sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,size7] at hi
  have hl := excess7_at_most hD hr hv
  unfold totalD
  omega

theorem supers_card (hs : s.card = 6) : (supers s).card = 3 := by
  rw [supers,sets9,card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega),
    card_univ,Fintype.card_fin,hs]
  decide

theorem disjoint_sum_bound (hD : DivCode D) (hr : FullRows D r) (s : Finset J) :
    ∑ t ∈ supers s, ((mates r t).card : ℤ) ≤ ((mates r s).card : ℤ) := by
  have hd : Set.PairwiseDisjoint (supers s : Set (Finset J)) (mates r) := by
    intro a ha b hb hne
    exact no_common7 hD hr (mem_sets9.mp (mem_filter.mp ha).1)
      (mem_sets9.mp (mem_filter.mp hb).1) hne
  have hh : (supers s).biUnion (mates r) ⊆ mates r s := by
    intro p hp
    obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
    exact mates_mono (mem_filter.mp ht).2 hp
  have hc := card_le_card hh
  rw [Finset.card_biUnion hd] at hc
  exact_mod_cast hc

/-
Three seven-sets contain each six-set. Their pair sets are disjoint.
Use divisibility by four to charge any deficit to empty seven-sets.
-/
theorem charge_each (hD : DivCode D) (hr : FullRows D r) (hs : s.card = 6) :
    (8 : ℤ) ≤ ((mates r s).card:ℤ) + 4 * ∑ t ∈ supers s, blank r t := by
  have hmin (t : Finset J) (_ : t ∈ supers s) :
      (2 : ℤ) ≤ ((mates r t).card:ℤ) + 2 * blank r t := by
    rw [blank]
    split
    · omega
    · rename_i ht
      have := mate_two (r := r) (s := t) (card_pos.mp (Nat.pos_of_ne_zero ht))
      omega
  have h := Finset.sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,supers_card hs,sum_add_distrib,← mul_sum] at h
  have := disjoint_sum_bound hD hr s
  have := (six_info hD hr hs).1
  have hb : 0 ≤ ∑ t ∈ supers s, blank r t := by
    apply Finset.sum_nonneg
    intro t _
    unfold blank
    split <;> decide
  omega

theorem charge_total (r : J → W) :
    ∑ s ∈ sets9 6, ∑ t ∈ supers s, blank r t = 7 * ∑ t ∈ sets9 7, blank r t := by
  simp only [supers,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hs : (sets9 6).filter (· ⊆ t) = t.powersetCard 6 := by
    ext u
    simp only [mem_filter,mem_sets9,mem_powersetCard,and_comm]
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul,card_powersetCard,mem_sets9.mp ht,
    show Nat.choose 7 6 = 7 by decide]
  norm_num

theorem lower_nine (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) :
    -364 ≤ totalD r 6 - 14 * totalD r 7 := by
  have h := Finset.sum_le_sum (s := sets9 6) fun _ hs => charge_each hD hr (mem_sets9.mp hs)
  rw [sum_const,nsmul_eq_mul,size6,sum_add_distrib,← mul_sum,charge_total] at h
  have hu := charge_seven hD hr hv
  unfold totalD at *
  omega

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section

variable {D : Submodule F W} {r : J → W}

/-
Orient the nine rows by their dependence. All column sums then have
absolute value three. Orient columns to make these sums positive.
The integer Gram identities determine the first two correlation moments.
-/
theorem orient_nine (hD : DivCode D) (hr : FullRows D r) :
    ∃ r' : J → W, FullRows D r' ∧ ∑ i, r' i = 0 := by
  have hn : ¬LinearIndependent F (rowIn hr) := by
    intro h
    have h1 := h.fintype_card_le_finrank
    rw [hD.1,Fintype.card_fin] at h1
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,hz,i,hi⟩ := hn
  have ht := hr.twistRows (orient a) (orient_ne a)
  let s := univ.filter fun j => a j ≠ 0
  have hs : ∑ i ∈ s, twist r (orient a) i = 0 := dep_twist hr a hz
  have hm : s = univ := by
    by_contra h
    have hlo : 0 < s.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hu := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,h⟩)
    rw [card_univ,Fintype.card_fin] at hu
    have hf := free8 hD ht (s := s) (by omega)
    rw [Free,Fintype.linearIndependent_iff] at hf
    have hx : ∑ i : s, (1:F) • rowIn ht i.val = 0 := by
      apply Subtype.ext
      change D.subtype _ = 0
      simp only [one_smul,map_sum]
      change ∑ i : s, twist r (orient a) i.val = _
      rw [← Finset.sum_attach s (twist r (orient a))] at hs
      exact hs
    have : (1:F) = 0 := hf (fun _ => 1) hx ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    contradiction
  rw [hm] at hs
  exact ⟨_,ht,hs⟩

theorem nine_cols (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (j : I) :
    rs r univ j = 3 ∨ rs r univ j = -3 := by
  have hlo (k : I) (_ : k ∈ univ) : (9 : ℤ) ≤ rs r univ k ^ 2 := by
    obtain ⟨_,_,he⟩ := rs_count r univ k
    exact odd_case_bound he (rs_dvd hr hz k) (by rw [card_univ,Fintype.card_fin])
  have hsum : (∑ _k : I, (9:ℤ)) = ∑ k : I, rs r univ k ^ 2 := by
    rw [hr.mass hD]
    norm_num [I,J]
  have hj := (Finset.sum_eq_sum_iff_of_le hlo).mp hsum j (mem_univ _)
  have he : (rs r univ j - 3)*(rs r univ j + 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h|h <;> omega

def colSign (r : J → W) (j : I) : ℤ := if rs r univ j = 3 then 1 else -1
def u (r : J → W) (i : J) (j : I) : ℤ := sg (r i j) * colSign r j

theorem col_sq (r : J → W) (j : I) : colSign r j * colSign r j = 1 := by
  unfold colSign
  split <;> decide

theorem u_cases (r : J → W) (i : J) (j : I) : u r i j = 1 ∨ u r i j = -1 := by
  unfold u colSign
  rcases sg_cases (r i j) with h|h <;> rw [h] <;> split <;> decide

theorem u_col (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (j : I) :
    ∑ i, u r i j = 3 := by
  unfold u
  rw [← Finset.sum_mul]
  change rs r univ j * colSign r j = _
  unfold colSign
  rcases nine_cols hD hr hz j with h|h <;> rw [h] <;> decide

theorem u_row (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (i : J) :
    ∑ j, u r i j = 8 := by
  have he (j : I) : rs r univ j = colSign r j * 3 := by
    unfold colSign
    rcases nine_cols hD hr hz j with h|h <;> rw [h] <;> decide
  have h : (∑ j, u r i j)*3 = 24 := by
    refine Eq.trans ?_ (hr.dot_rs hD (mem_univ i))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [u,mul_assoc,he]
  omega

theorem u_gram (hD : DivCode D) (hr : FullRows D r) (i k : J) :
    ∑ j, u r i j * u r k j = if k = i then 24 else 0 := by
  have h : ∑ j, u r i j * u r k j = ∑ j, sg (r i j) * sg (r k j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [u,u,mul_mul_mul_comm,col_sq,mul_one]
  rw [h,hr.gram hD]
  split_ifs <;> rfl

def weighted (r : J → W) (p : I × I) (i : J) := u r i p.1 * u r i p.2
def corr (r : J → W) (p : I × I) := ∑ i, weighted r p i

theorem weighted_cases (r : J → W) (p : I × I) (i : J) :
    weighted r p i = 1 ∨ weighted r p i = -1 := by
  unfold weighted
  rcases u_cases r i p.1 with h|h <;> rcases u_cases r i p.2 with k|k <;> rw [h,k] <;> decide

theorem weighted_same (r : J → W) (p : I × I) (s : Finset J) :
    Same s (weighted r p) ↔ Same s (cross r p) := by
  have he (i : J) : weighted r p i = cross r p i * (colSign r p.1 * colSign r p.2) :=
    mul_mul_mul_comm _ _ _ _
  have ht : colSign r p.1 * colSign r p.2 = 1 ∨ colSign r p.1 * colSign r p.2 = -1 := by
    unfold colSign
    split_ifs <;> decide
  rcases ht with h|h
  · simp [Same,he,h]
  · simp only [Same,he,h,mul_neg_one,neg_eq_iff_eq_neg,neg_neg]
    exact or_comm

theorem corr_diag (r : J → W) (j : I) : corr r (j,j) = 9 := by
  have he (i : J) : weighted r (j,j) i = 1 := by
    change u r i j * u r i j = _
    rcases u_cases r i j with h|h <;> rw [h] <;> decide
  simp [corr,he,J]

theorem corr_total (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) :
    ∑ p, corr r p = 576 := by
  have he (i : J) : ∑ p, weighted r p i = 64 := by
    rw [Fintype.sum_prod_type]
    simp only [weighted,← Finset.mul_sum,← Finset.sum_mul,u_row hD hr hz]
    norm_num
  rw [show (∑ p, corr r p) = ∑ i, ∑ p, weighted r p i from Finset.sum_comm]
  simp [he,J]

theorem corr_mass (hD : DivCode D) (hr : FullRows D r) :
    ∑ p, corr r p ^ 2 = 5184 := by
  have he (i k : J) :
      ∑ p, weighted r p i * weighted r p k = if k = i then 576 else 0 := by
    rw [Fintype.sum_prod_type]
    have hp (j l : I) : weighted r (j,l) i * weighted r (j,l) k =
        u r i j * u r k j * (u r i l * u r k l) := mul_mul_mul_comm _ _ _ _
    simp only [hp,← Finset.mul_sum,← Finset.sum_mul,u_gram hD hr]
    split <;> decide
  have ht (p : I × I) : corr r p ^ 2 = ∑ i, ∑ k, weighted r p i * weighted r p k := by
    rw [corr,sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [ht]
  rw [Finset.sum_comm]
  have hm (i : J) : ∑ p, ∑ k, weighted r p i * weighted r p k = 576 := by
    rw [Finset.sum_comm]
    simp [he]
  simp [hm,J]

end
end Ternary23

namespace Ternary23
open Finset Module
open scoped Classical
noncomputable section
variable {D : Submodule F W} {r : J → W} {p : I × I} {v : W}

def together (r : J → W) (p : I × I) (k : ℕ) : ℤ :=
  ∑ s ∈ sets9 k, if p ∈ mates r s then 1 else 0

theorem total_together (r : J → W) (k : ℕ) :
    totalD r k = ∑ p, together r p k := by
  unfold totalD together
  rw [Finset.sum_comm (s := univ)]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

def side (r : J → W) (p : I × I) (a : ℤ) := univ.filter (fun i => weighted r p i = a)

theorem side_total (r : J → W) (p : I × I) (k : ℕ) (a : ℤ) :
    (∑ s ∈ sets9 k, if ∀ i ∈ s, weighted r p i = a then (1:ℤ) else 0) =
      (Nat.choose (side r p a).card k : ℤ) := by
  have he : (sets9 k).filter (fun s => ∀ i ∈ s, weighted r p i = a) =
      (side r p a).powersetCard k := by
    ext s
    rw [mem_filter,mem_sets9,mem_powersetCard]
    simp [side,Finset.subset_iff,and_comm]
  rw [← Finset.sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]

theorem together_eq (r : J → W) (hp : p.1 ≠ p.2) {k : ℕ} (hk : 0 < k) :
    together r p k = (Nat.choose (side r p 1).card k : ℤ) + Nat.choose (side r p (-1)).card k := by
  rw [together,← side_total,← side_total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hne : s.Nonempty := card_pos.mp ((mem_sets9.mp hs).symm ▸ hk)
  have he : p ∈ mates r s ↔ Same s (weighted r p) := by
    rw [mate_mem,weighted_same,and_iff_right hp]
  simp only [he,Same]
  by_cases h : ∀ i ∈ s, weighted r p i = 1
  · obtain ⟨i,hi⟩ := hne
    have hn : ¬ ∀ i ∈ s, weighted r p i = -1 := fun h' =>
      (by decide : (1:ℤ) ≠ -1) ((h i hi).symm.trans (h' i hi))
    simp [hn]
  · simp [h]

theorem side_plus (r : J → W) (p : I × I) :
    (side r p 1).card + (side r p (-1)).card = 9 := by
  have he : side r p (-1) = univ.filter (fun i => ¬weighted r p i = 1) := by
    ext i
    simp only [side,mem_filter,mem_univ,true_and]
    rcases weighted_cases r p i with h|h <;> rw [h] <;> decide
  rw [he,side,Finset.card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem corr_side (r : J → W) (p : I × I) :
    corr r p = 9 - 2*((side r p (-1)).card : ℤ) := by
  have h := count_pm (weighted_cases r p) univ
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem corr_values (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (hp : p.1 ≠ p.2) :
    corr r p = -3 ∨ corr r p = 1 ∨ corr r p = 5 := by
  have he (i : J) : weighted r p i = u r i p.1 + u r i p.2 - 1 +
      4 * (if u r i p.1 = -1 ∧ u r i p.2 = -1 then 1 else 0) := by
    unfold weighted
    rcases u_cases r i p.1 with h|h <;> rcases u_cases r i p.2 with k|k <;> rw [h,k] <;> decide
  have hn : corr r p ≠ 9 := by
    intro h
    have hh : p ∈ mates r univ := by
      rw [mate_mem,← weighted_same, same_iff_sum (weighted_cases _ _),card_univ,Fintype.card_fin]
      exact ⟨hp,Or.inl h⟩
    rw [vanished hD hr (by rw [card_univ,Fintype.card_fin]; decide)] at hh
    exact Finset.notMem_empty _ hh
  have hc := corr_side r p
  have h1 := Finset.sum_congr (show (univ : Finset J) = univ from rfl) (fun i _ => he i)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,u_col hD hr hz,u_col hD hr hz,
    ← Finset.mul_sum,← Finset.sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul] at h1
  change corr r p = _ at h1
  omega

/-
Off the diagonal the correlations are -3, 1 and 5. At these three
values a quadratic polynomial recovers a weighted difference of
six-set and seven-set counts. Diagonal pairs contribute zero.
-/
theorem pair_identity (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) (p : I × I) :
    16 * (together r p 6 - 14 * together r p 7) =
      13 - 10 * corr r p - 3 * (corr r p)^2 + if p.1 = p.2 then 320 else 0 := by
  by_cases hp : p.1 = p.2
  · obtain ⟨j,k⟩ := p
    change j = k at hp
    subst k
    have he (l : ℕ) : together r (j,j) l = 0 := by simp [together,mate_mem]
    rw [he,he,corr_diag,if_pos rfl]
    decide
  · rw [if_neg hp,together_eq r hp (by decide),together_eq r hp (by decide)]
    have ha := side_plus r p
    have hb := corr_side r p
    rcases corr_values hD hr hz hp with h|h|h
    · rw [h,show (side r p 1).card = 3 by omega,show (side r p (-1)).card = 6 by omega]
      decide
    · rw [h,show (side r p 1).card = 5 by omega,show (side r p (-1)).card = 4 by omega]
      decide
    · rw [h,show (side r p 1).card = 7 by omega,show (side r p (-1)).card = 2 by omega]
      decide

theorem nine_count (hD : DivCode D) (hr : FullRows D r) (hz : ∑ i, r i = 0) :
    totalD r 6 - 14 * totalD r 7 = -384 := by
  have hd : (∑ p : I × I, if p.1 = p.2 then (320:ℤ) else 0) = 7680 := by
    rw [Fintype.sum_prod_type]
    norm_num [I]
  have he := Finset.sum_congr (show (univ : Finset (I × I)) = univ from rfl) fun p _ => pair_identity hD hr hz p
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    corr_total hD hr hz,corr_mass hD hr,hd] at he
  rw [sum_sub_distrib,← Finset.mul_sum,← total_together,← total_together,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin] at he
  omega

theorem nine_false (hD : DivCode D) (hr : FullRows D r) (hv : v ∈ ds D 4) : False := by
  obtain ⟨r',ht,hz⟩ := orient_nine hD hr
  have h := lower_nine hD ht hv
  rw [nine_count hD ht hz] at h
  omega

theorem not_divisible (D : Submodule F W) (hD : DivCode D) : False := by
  have h := chosen_card hD
  rcases small_or_unique hD with h0|h2
  · obtain ⟨r,hr⟩ := take_full (D := D) (m := 8) (by omega)
    exact eight_false hD hr h0
  · obtain ⟨r,hr⟩ := take_full (D := D) (m := 9) (by omega)
    have hc : (ds D 4).card = 2 := h2
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (ds D 4).card by omega)
    exact nine_false hD hr hv

end
end Ternary23

theorem OMA.disproof : ¬ (type_of% @OMA.S_optimal_minimum_distance_nonbinary_linear_codes.main) := by
  rintro ⟨C,hd,hw⟩
  have h13 := Ternary23.Grid.exclude13 hd hw
  obtain ⟨D,hD⟩ := Ternary23.divisible_of_missing hd hw h13
  exact Ternary23.not_divisible D hD
