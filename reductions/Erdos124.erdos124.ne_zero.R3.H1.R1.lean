import OMAReductions.R_Erdos124_erdos124_ne_zero_R3
import Mathlib
open Finset Filter
open scoped Pointwise

/-! Each base has a first unused exponent f(d). Grow an interval [A,B]
by adding the least unused power x. The cost sum d^f(d)/(d-1) grows by
exactly x, keeping the coverage inequality invariant. In the strict case
the entire certificate consists of finite data. At equality the arithmetic
condition asks for a lower bound on simultaneous overshoots of powers.
H1 is a concrete finite seed at level two, used even for larger alphabets. -/

namespace OMA.R_Erdos124_erdos124_ne_zero_R3_H1_R1
theorem extend (D : Finset ℕ) (k A B : ℕ) (f : ℕ → ℕ)
    (d : ℕ) (hd : d ∈ D) (hk : k ≤ f d)
    (hov : A + d ^ f d ≤ B + 1)
    (h : ∀ n : ℕ, A ≤ n → n ≤ B → ∃ s : ℕ → Finset ℕ,
      (∀ e ∈ D, ∀ j ∈ s e, k ≤ j ∧ j < f e) ∧ (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n) :
    ∀ n : ℕ, A ≤ n → n ≤ B + d ^ f d → ∃ s : ℕ → Finset ℕ,
      (∀ e ∈ D, ∀ j ∈ s e, k ≤ j ∧ j < (Function.update f d (f d + 1)) e) ∧
        (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n := by
  intro n hn htop
  have monot (e : ℕ) : f e ≤ (Function.update f d (f d + 1)) e := by
    by_cases he : e = d <;> simp [he]
  by_cases small : n ≤ B
  · obtain ⟨s,hs,eq⟩ := h n hn small
    exact ⟨s,fun e he j hj => ⟨(hs e he j hj).1,lt_of_lt_of_le (hs e he j hj).2 (monot e)⟩,eq⟩
  obtain ⟨s,hs,eq⟩ := h (n - d ^ f d) (by omega) (by omega)
  have no : f d ∉ s d := fun hx => (lt_irrefl _ (hs d hd _ hx).2)
  let t := Function.update s d (insert (f d) (s d))
  refine ⟨t,?_,?_⟩
  · intro e he j hj
    by_cases same : e = d
    · subst e
      simp only [t,Function.update_self,mem_insert] at hj ⊢
      rcases hj with rfl | hj
      · exact ⟨hk,Nat.lt_succ_self _⟩
      · exact ⟨(hs d hd j hj).1, Nat.lt_succ_of_lt (hs d hd j hj).2⟩
    · simpa only [t,Function.update_of_ne same] using
        hs e he j (by simpa only [t,Function.update_of_ne same] using hj)
  · have gain : (∑ e ∈ D, ∑ j ∈ t e, e ^ j) =
        ∑ e ∈ D, ((∑ j ∈ s e, e ^ j) + if e = d then e ^ f e else 0) := by
      apply sum_congr rfl
      intro e _
      by_cases he : e = d
      · subst e
        simp [t,sum_insert no,add_comm]
      · simp [t,he]
    rw [gain,sum_add_distrib,eq,sum_ite_eq',if_pos hd]
    omega

theorem cost (D : Finset ℕ) (f : ℕ → ℕ) (d : ℕ) (hd : d ∈ D) (hd3 : 3 ≤ d) :
    (∑ e ∈ D, (e : ℚ) ^ (Function.update f d (f d + 1)) e / (e - 1 : ℚ)) =
      (∑ e ∈ D, (e : ℚ) ^ f e / (e - 1 : ℚ)) + d ^ f d := by
  have aux : (d : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ d := by exact_mod_cast hd3
    linarith
  calc
    _ = ∑ e ∈ D, ((e : ℚ) ^ f e / (e - 1 : ℚ) + if e = d then (e : ℚ) ^ f e else 0) := by
      apply sum_congr rfl
      intro e _
      by_cases he : e = d
      · subst e
        rw [Function.update_self,if_pos rfl,pow_succ]
        field_simp
        ring
      · simp [he]
    _ = _ := by rw [sum_add_distrib,sum_ite_eq',if_pos hd]

theorem grow (D : Finset ℕ) (k A : ℕ) (W : ℕ) (C : ℚ)
    (hne : D.Nonempty) (hD : ∀ d ∈ D, 3 ≤ d)
    (hC : ∀ (f : ℕ → ℕ) (x : ℕ), W ≤ x → (∀ e ∈ D, x ≤ e ^ f e) →
      (x : ℚ) + C ≤ ∑ e ∈ D, (e : ℚ) ^ f e / (e - 1 : ℚ))
    (r B : ℕ) (f : ℕ → ℕ)
    (hk : ∀ d ∈ D, k ≤ f d) (hw : ∀ d ∈ D, W ≤ d ^ f d)
    (cap : (A : ℚ) + (∑ e ∈ D, (e : ℚ) ^ f e / (e - 1 : ℚ)) ≤ B + 1 + C)
    (h : ∀ n : ℕ, A ≤ n → n ≤ B → ∃ s : ℕ → Finset ℕ,
      (∀ e ∈ D, ∀ j ∈ s e, k ≤ j ∧ j < f e) ∧ (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n) :
    ∀ n : ℕ, A ≤ n → n ≤ B + r → ∃ s : ℕ → Finset ℕ,
      (∀ e ∈ D, ∀ j ∈ s e, k ≤ j) ∧ (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n := by
  induction r generalizing B f with
  | zero =>
    intro n ha hb
    obtain ⟨s,hs,eq⟩ := h n ha (by omega)
    exact ⟨s,fun e he j hj => (hs e he j hj).1,eq⟩
  | succ r ih =>
    obtain ⟨d,hd,hmin⟩ := exists_min_image D (fun e => e ^ f e) hne
    have hc := hC f (d ^ f d) (hw d hd) hmin
    have hb : (A : ℚ) + ((d ^ f d : ℕ) : ℚ) ≤ B + 1 := by linarith
    have hov : A + d ^ f d ≤ B + 1 := by exact_mod_cast hb
    have pos := hD d hd
    have hw1 : 1 ≤ d ^ f d := Nat.one_le_pow _ _ (by omega)
    let g := Function.update f d (f d + 1)
    have monot (e : ℕ) : f e ≤ g e := by
      by_cases he : e = d <;> simp [g,he]
    intro n ha hn
    refine ih (B + d ^ f d) g (fun e he => (hk e he).trans (monot e)) ?_ ?_
      (extend D k A B f d hd (hk d hd) hov h) n ha (by omega)
    · intro e he
      have := hD e he
      exact (hw e he).trans (Nat.pow_le_pow_right (by omega) (monot e))
    · unfold g
      rw [cost D f d hd pos]
      push_cast
      linarith

theorem budget (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (W : ℕ)
    (f : ℕ → ℕ) (x : ℕ) (hx : W ≤ x) (h : ∀ e ∈ D, x ≤ e ^ f e) :
    (x : ℚ) + W * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) ≤
      ∑ e ∈ D, (e : ℚ) ^ f e / (e - 1 : ℚ) := by
  calc
    _ ≤ (x : ℚ) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
      have hxq : (W : ℚ) ≤ x := by exact_mod_cast hx
      nlinarith
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro e he
      have heq : (3 : ℚ) ≤ e := by exact_mod_cast hD e he
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h e he) (by linarith)

theorem finish (D E : Finset ℕ) (k A B W : ℕ) (C : ℚ) (g : ℕ → ℕ)
    (hsub : E ⊆ D) (hne : E.Nonempty) (hD : ∀ d ∈ D, 3 ≤ d)
    (hC : ∀ (f : ℕ → ℕ) (x : ℕ), W ≤ x → (∀ e ∈ E, x ≤ e ^ f e) →
      (x : ℚ) + C ≤ ∑ e ∈ E, (e : ℚ) ^ f e / (e - 1 : ℚ))
    (hk : ∀ d ∈ E, k ≤ g d) (hw : ∀ d ∈ E, W ≤ d ^ g d)
    (cap : (A : ℚ) + (∑ e ∈ E, (e : ℚ) ^ g e / (e - 1 : ℚ)) ≤ B + 1 + C)
    (h : ∀ n : ℕ, A ≤ n → n ≤ B → ∃ s : ℕ → Finset ℕ,
      (∀ e ∈ E, ∀ j ∈ s e, k ≤ j ∧ j < g e) ∧ (∑ e ∈ E, ∑ j ∈ s e, e ^ j) = n) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  filter_upwards [eventually_ge_atTop A] with n hn
  obtain ⟨s,hs,eq⟩ := grow E k A W C hne (fun d hd => hD d (hsub hd)) hC n B g hk hw cap h n hn (by omega)
  let t (d : ℕ) : Finset ℕ := if d ∈ E then s d else ∅
  have heq : (∑ d ∈ D, ∑ j ∈ t d, d ^ j) = n := by
    rw [← sum_subset hsub (f := fun d => ∑ j ∈ t d, d ^ j) (by
      intro d _ hd
      simp [t,hd]),← eq]
    exact sum_congr rfl fun d hd => by simp [t,hd]
  rw [← heq]
  apply OMA.R_Erdos124_erdos124_ne_zero_R3.sum_mem_level D k t
  intro d _ j hj
  by_cases hd : d ∈ E
  · exact hs d hd j (by simpa [t,hd] using hj)
  · simp [t,hd] at hj

def H1 : Prop :=
  ∀ n : ℕ, 77614 ≤ n → n ≤ 6153362 → ∃ s : ℕ → Finset ℕ,
    (∀ e ∈ ({3,4,5} : Finset ℕ), ∀ j ∈ s e, 2 ≤ j ∧
      j < (if e = 3 then 14 else if e = 4 then 11 else 10)) ∧
    (∑ e ∈ ({3,4,5} : Finset ℕ), ∑ j ∈ s e, e ^ j) = n

def H2 : Prop :=
  ∀ (D : Finset ℕ) (k : ℕ), (∀ d ∈ D, 3 ≤ d) → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
    1 ≤ k → D.gcd id = 1 → ¬ (k ≤ 2 ∧ ({3,4,5} : Finset ℕ) ⊆ D) →
    ∃ (A B W : ℕ) (g : ℕ → ℕ), (∀ d ∈ D, k ≤ g d) ∧ (∀ d ∈ D, W ≤ d ^ g d) ∧
      (A : ℚ) + (∑ e ∈ D, (e : ℚ) ^ g e / (e - 1 : ℚ)) ≤
        B + 1 + W * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) ∧
      ∀ n : ℕ, A ≤ n → n ≤ B → ∃ s : ℕ → Finset ℕ,
        (∀ e ∈ D, ∀ j ∈ s e, k ≤ j ∧ j < g e) ∧ (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n

def H3 : Prop :=
  ∀ (D : Finset ℕ) (k : ℕ), (∀ d ∈ D, 3 ≤ d) → 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
    1 ≤ k → D.gcd id = 1 →
    ∃ (A B W : ℕ) (C : ℚ) (g : ℕ → ℕ), (∀ d ∈ D, k ≤ g d) ∧ (∀ d ∈ D, W ≤ d ^ g d) ∧
      (∀ (f : ℕ → ℕ) (x : ℕ), W ≤ x → (∀ e ∈ D, x ≤ e ^ f e) →
        (x : ℚ) + C ≤ ∑ e ∈ D, (e : ℚ) ^ f e / (e - 1 : ℚ)) ∧
      (A : ℚ) + (∑ e ∈ D, (e : ℚ) ^ g e / (e - 1 : ℚ)) ≤ B + 1 + C ∧
      ∀ n : ℕ, A ≤ n → n ≤ B → ∃ s : ℕ → Finset ℕ,
        (∀ e ∈ D, ∀ j ∈ s e, k ≤ j ∧ j < g e) ∧ (∑ e ∈ D, ∑ j ∈ s e, e ^ j) = n

theorem main : H1 → H2 → H3 → OMA.R_Erdos124_erdos124_ne_zero_R3.H1 := by
  intro small strict critical D k hD hs hk _ hg
  have hne : D.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hs
    norm_num at hs
  rcases hs.eq_or_lt with he|hl
  · obtain ⟨A,B,W,C,g,hk',hw,hC,cap,seed⟩ := critical D k hD he hk hg
    exact finish D D k A B W C g (by exact Subset.rfl) hne hD hC hk' hw cap seed
  by_cases tiny : k ≤ 2 ∧ ({3,4,5} : Finset ℕ) ⊆ D
  · let E : Finset ℕ := {3,4,5}
    let g : ℕ → ℕ := fun e => if e = 3 then 14 else if e = 4 then 11 else 10
    have low : 1 ≤ ∑ d ∈ E, (d - 1 : ℚ)⁻¹ := by norm_num [E]
    refine finish D E k 77614 6153362 4194304 _ g tiny.2 ⟨3,by simp [E]⟩ hD
      (budget E (fun d hd => hD d (tiny.2 hd)) low 4194304) ?_ ?_ ?_ ?_
    · intro d _
      have := tiny.1
      unfold g
      split_ifs <;> omega
    · norm_num [E,g]
    · norm_num [E,g]
    · intro n hn hb
      obtain ⟨s,hs',eq⟩ := small n hn hb
      exact ⟨s,fun d hd j hj => ⟨tiny.1.trans (hs' d hd j hj).1,(hs' d hd j hj).2⟩,eq⟩
  obtain ⟨A,B,W,g,hk',hw,cap,seed⟩ := strict D k hD hl hk hg tiny
  exact finish D D k A B W _ g Subset.rfl hne hD (budget D hD hs W) hk' hw cap seed

end OMA.R_Erdos124_erdos124_ne_zero_R3_H1_R1

