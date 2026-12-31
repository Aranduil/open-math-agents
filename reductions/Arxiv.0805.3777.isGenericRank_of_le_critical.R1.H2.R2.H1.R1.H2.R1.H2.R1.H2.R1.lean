import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-
# An integer tangent construction for three slices and even width

Credit: @iKzN with OpenAI Codex
Source: https://arxiv.org/abs/0805.3777
Parent: https://github.com/lefttosolve2/open-math-agents/pull/227367

For width 2n take n groups of three points, with the same second
and third factors supported on one pair of coordinates. The three
local vectors are (1,0), (0,1), (1,1). In group p the first factors
are the columns of I + p J, where J has all entries one.

The diagonal blocks have arbitrary symmetric slices from the first
arm. Their skew differences can be chosen independently since
1 + 3p is nonzero. An off-diagonal block uses only the other two
arms (H1). Each variable of those arms is local to one ordered pair
of groups. The grid and the count are exactly as in the parent.

The generic rank formula in this case is classical. Our aim is a
small explicit witness in the required grid. H2 keeps 9, 11, 13.
-/

open Finset
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-- The two off-diagonal tangent arms give an invertible 12 by 12 map. -/
def H1 : Prop :=
  let b (t : Fin 3) (j : Fin 2) : ℂ := if t.val = j.val ∨ t.val = 2 then 1 else 0
  let x (p : ℕ) (i t : Fin 3) := (p : ℂ) + if i = t then 1 else 0
  ∀ p q : ℕ, p ≠ q → ∀ T : Fin 3 → Fin 2 → Fin 2 → ℂ,
    ∃ v w : Fin 3 → Fin 2 → ℂ, ∀ i j k,
      T i j k = ∑ t, (x q i t * (v t j * b t k) + x p i t * (b t j * w t k))

/-- The remaining three odd first dimensions. -/
def H2 : Prop :=
  ∀ a m : ℕ, (a = 9 ∨ a = 11 ∨ a = 13) → a ≤ m →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))


section

-- On a diagonal tile, the first arm spans arbitrary symmetric slices.
-- Use one of the other arms to prescribe the three skew differences.
private lemma diagonal (p : ℕ) (T : Fin 3 → Fin 2 → Fin 2 → ℂ) :
  let b (t : Fin 3) (j : Fin 2) : ℂ := if t.val = j.val ∨ t.val = 2 then 1 else 0
  let x (i t : Fin 3) := (p : ℂ) + if i = t then 1 else 0
  ∃ (u : Fin 3 → Fin 3 → ℂ) (w : Fin 3 → Fin 2 → ℂ), ∀ i j k,
    T i j k = ∑ t, (u t i * (b t j * b t k) + x i t * (b t j * w t k)) := by
  intro b x
  let d (i : Fin 3) := T i 0 1 - T i 1 0
  let z := (∑ i, d i) / (1 + 3 * (p : ℂ))
  let a (i) := d i - (p : ℂ) * z
  have inv : ∑ i, a i = z := by
    have ne : 1 + 3 * (p : ℂ) ≠ 0 := by exact_mod_cast (show 1 + 3 * p ≠ 0 by omega)
    have h : (∑ i, d i) = z * (1 + 3 * (p : ℂ)) := (div_mul_cancel₀ _ ne).symm
    rw [show (∑ i, a i) = (∑ i, d i) - 3 * ((p : ℂ)*z) by
      simp [a, sum_sub_distrib], h]
    ring
  let w (t : Fin 3) (k : Fin 2) :=
    if t.val = 1 then (if k.val = 0 then -a t else 0) else (if k.val = 0 then 0 else a t)
  have diff (t : Fin 3) : b t 0 * w t 1 - b t 1 * w t 0 = a t := by
    fin_cases t <;> norm_num [b,w]
  let M (i : Fin 3) (j k : Fin 2) := ∑ t, x i t * (b t j * w t k)
  let R (i : Fin 3) (j k : Fin 2) := T i j k - M i j k
  have symm (i) : R i 0 1 = R i 1 0 := by
    have h : M i 0 1 - M i 1 0 = d i := by
      unfold M
      rw [← sum_sub_distrib]
      simp only [← mul_sub, diff]
      simp only [x, add_mul, sum_add_distrib, ← mul_sum, inv]
      simp [ite_mul]
      unfold a
      ring
    unfold R
    unfold d at h
    linear_combination -h
  let u (t : Fin 3) (i : Fin 3) :=
    if t.val = 0 then R i 0 0 - R i 0 1 else
      if t.val = 1 then R i 1 1 - R i 0 1 else R i 0 1
  refine ⟨u,w,fun i j k => ?_⟩
  rw [sum_add_distrib]
  apply (sub_eq_iff_eq_add).mp
  change R i j k = ∑ t, u t i * (b t j * b t k)
  fin_cases j <;> fin_cases k <;> norm_num [Fin.sum_univ_three,u,b,symm,show (2 : Fin 3) ≠ 0 by decide]

private lemma count (n : ℕ) :
    3 * (2*n) * (2*n) ⌈/⌉ (3 + 2*n + 2*n - 2) = n*3 := by
  rw [Nat.ceilDiv_eq_add_pred_div, show 3 + 2*n + 2*n - 2 = 4*n + 1 by omega,
    show 3 * (2*n) * (2*n) + (4*n + 1) - 1 = 3 * (2*n) * (2*n) + 4*n by omega]
  apply Nat.div_eq_of_lt_le <;> nlinarith

private lemma tile (h : H1) {n : ℕ} (p q : Fin n)
    (T : Fin 3 → Fin 2 → Fin 2 → ℂ) :
  let b (t : Fin 3) (j : Fin 2) : ℂ := if t.val = j.val ∨ t.val = 2 then 1 else 0
  let x (r : Fin n) (i t : Fin 3) := (r.val : ℂ) + if i = t then 1 else 0
  ∃ (u : Fin 3 → Fin 3 → ℂ) (v w : Fin 3 → Fin 2 → ℂ), ∀ i j k,
    T i j k = ∑ t, ((if p = q then u t i * (b t j * b t k) else 0) +
      x q i t * (v t j * b t k) + x p i t * (b t j * w t k)) := by
  intro b x
  by_cases eq : p = q
  · subst q
    obtain ⟨u,w,hu⟩ := diagonal p.val T
    exact ⟨u,0,w,fun i j k => by simpa [b,x] using hu i j k⟩
  · obtain ⟨v,w,hv⟩ := h p.val q.val (fun he => eq (Fin.ext he)) T
    exact ⟨0,v,w,fun i j k => by simpa [b,x,eq] using hv i j k⟩

private lemma collect {n : ℕ} (p q : Fin n) (b c : ℂ)
    (u v w X : Fin n → ℂ) :
    (∑ r, (u r * ((if r = p then b else 0) * (if r = q then c else 0)) +
      X r * (v r * (if r = q then c else 0)) +
      X r * ((if r = p then b else 0) * w r))) =
      (if p = q then u p * (b*c) else 0) + X q * (v q * c) + X p * (b * w p) := by
  simp [sum_add_distrib, ite_mul, mul_ite]
  by_cases e : p = q
  · subst q; rfl
  · rw [if_neg e, if_neg (Ne.symm e)]

/-- Three first-mode coordinates and n pairs in each of the other modes. -/
theorem even_grid (h : H1) (n : ℕ) (hn : 0 < n) :
    let r := 3*(2*n)*(2*n) ⌈/⌉ (3+(2*n)+(2*n)-2)
    let D := 2*(3*(2*n)*(2*n))+1
    ∃ x : Fin r → Fin 3 → Fin D,
    ∃ y : Fin r → Fin (2*n) → Fin D,
    ∃ z : Fin r → Fin (2*n) → Fin D,
      ∀ T : Fin 3 → Fin (2*n) → Fin (2*n) → ℂ,
        ∃ u : Fin r → Fin 3 → ℂ,
        ∃ v : Fin r → Fin (2*n) → ℂ,
        ∃ w : Fin r → Fin (2*n) → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k)) := by
  rw [count]
  intro r D
  let E : Fin r ≃ Fin n × Fin 3 := Fintype.equivOfCardEq (by simp [r])
  let L : Fin (2*n) ≃ Fin n × Fin 2 := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have big : n + 1 < D := by unfold D; nlinarith
  let x (p : Fin n) (i t : Fin 3) : ℂ := (p.val : ℂ) + if i = t then 1 else 0
  let b (t : Fin 3) (j : Fin 2) : ℂ := if t.val = j.val ∨ t.val = 2 then 1 else 0
  let X (s : Fin r) (i : Fin 3) : Fin D :=
    ⟨(E s).1.val + (if i = (E s).2 then 1 else 0), by have := (E s).1.isLt; split <;> omega⟩
  let Y (s : Fin r) (j : Fin (2*n)) : Fin D :=
    ⟨if (E s).1 = (L j).1 then
       (if (E s).2.val = (L j).2.val ∨ (E s).2.val = 2 then 1 else 0) else 0,
      by split <;> first | omega | split <;> omega⟩
  have xx (s i) : ((X s i).val : ℂ) = x (E s).1 i (E s).2 := by simp [X,x]
  have yy (s j) : ((Y s j).val : ℂ) =
      if (E s).1 = (L j).1 then b (E s).2 (L j).2 else 0 := by simp [Y,b]
  refine ⟨X,Y,Y,?_⟩
  intro T
  have all (p q : Fin n) := tile h p q (fun i j k => T i (L.symm (p,j)) (L.symm (q,k)))
  choose u v w rep using all
  refine ⟨fun s => u (E s).1 (E s).1 (E s).2,
          fun s j => v (L j).1 (E s).1 (E s).2 (L j).2,
          fun s k => w (E s).1 (L k).1 (E s).2 (L k).2,?_⟩
  intro i j k
  have ht := rep (L j).1 (L k).1 i (L j).2 (L k).2
  simp only [Prod.mk.eta, Equiv.symm_apply_apply] at ht
  rw [ht, ← E.symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun t _ => ?_
  simp only [xx, yy, Equiv.apply_symm_apply]
  rw [collect (L j).1 (L k).1 (b t (L j).2) (b t (L k).2)
    (fun p => u p p t i) (fun p => v (L j).1 p t (L j).2)
    (fun p => w p (L k).1 t (L k).2) (fun p => x p i t)]
  by_cases e : (L j).1 = (L k).1
  · rw [e]
  · rw [if_neg e, if_neg e]


end

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a m allowed hm exc
  rcases allowed with rfl | rest
  · have even : m = 2 * (m / 2) := by
      by_contra bad
      have odd : m = 2 * (m / 2) + 1 := by omega
      exact exc (m / 2) (by exact congrArg (fun z => (3,z,z)) odd)
    have pos : 0 < m / 2 := by omega
    rw [even]
    exact even_grid h1 (m / 2) pos
  · exact h2 a m rest hm

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
