import OMAReductions.R_arxiv_2003_09162_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.Proof_arxiv_2003_09162_R1_H2_R1_H2_R1_H1

open Finset

private noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma ω_cube : ω ^ 3 = 1 := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma ω_ne_one : ω ≠ 1 := by
  intro h
  have him : ω.im = 0 := by rw [h]; simp
  have hval : ω.im = Real.sin (2 * Real.pi / 3) := by
    unfold ω
    have heq : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_im]
  rw [hval] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma ω_sum_three : 1 + ω + ω ^ 2 = 0 := by
  have h : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
    have h1 : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
    rw [h1, ω_cube, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ω_ne_one)

private noncomputable def χ (a : ZMod 3) : ℂ := ω ^ a.val

private lemma χ_zero : χ 0 = 1 := by
  simp [χ]

private lemma zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

private lemma zmod3_univ : (univ : Finset (ZMod 3)) = {0, 1, 2} := by
  decide

private lemma χ_add (a b : ZMod 3) : χ (a + b) = χ a * χ b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;>
    rcases zmod3_cases b with rfl | rfl | rfl
  · simp [χ]
  · simp [χ]
  · simp [χ]
  · simp [χ]
  · change ω ^ ((1 + 1 : ZMod 3).val) = ω ^ ((1 : ZMod 3).val) * ω ^ ((1 : ZMod 3).val)
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have h2 : (1 + 1 : ZMod 3).val = 2 := rfl
    rw [h1, h2]; ring
  · change ω ^ ((1 + 2 : ZMod 3).val) = ω ^ ((1 : ZMod 3).val) * ω ^ ((2 : ZMod 3).val)
    have h0 : (1 + 2 : ZMod 3).val = 0 := rfl
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have h2 : (2 : ZMod 3).val = 2 := rfl
    rw [h0, h1, h2, pow_zero, pow_one]
    have h3 : ω * ω ^ 2 = ω ^ 3 := by ring
    rw [h3, ω_cube]
  · simp [χ]
  · change ω ^ ((2 + 1 : ZMod 3).val) = ω ^ ((2 : ZMod 3).val) * ω ^ ((1 : ZMod 3).val)
    have h0 : (2 + 1 : ZMod 3).val = 0 := rfl
    have h1 : (1 : ZMod 3).val = 1 := rfl
    have h2 : (2 : ZMod 3).val = 2 := rfl
    rw [h0, h1, h2, pow_zero, pow_one]
    have h3 : ω ^ 2 * ω = ω ^ 3 := by ring
    rw [h3, ω_cube]
  · change ω ^ ((2 + 2 : ZMod 3).val) = ω ^ ((2 : ZMod 3).val) * ω ^ ((2 : ZMod 3).val)
    have h1 : (2 + 2 : ZMod 3).val = 1 := rfl
    have h2 : (2 : ZMod 3).val = 2 := rfl
    rw [h1, h2, pow_one]
    have h4 : ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
    rw [h4, ω_cube, one_mul]

private lemma χ_sum_eq (k : ZMod 3) :
    (∑ a : ZMod 3, χ (a * k)) = if k = 0 then (3 : ℂ) else 0 := by
  have hsum : (∑ a : ZMod 3, χ (a * k)) = χ (0 * k) + χ (1 * k) + χ (2 * k) := by
    rw [zmod3_univ]
    have h01 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
    have h12 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]
  rw [hsum]
  rcases zmod3_cases k with rfl | rfl | rfl
  · simp only [mul_zero, χ_zero, ↓reduceIte]; norm_num
  · have hne : (1 : ZMod 3) ≠ 0 := by decide
    rw [if_neg hne]
    have h0 : (0 * 1 : ZMod 3).val = 0 := rfl
    have h1 : (1 * 1 : ZMod 3).val = 1 := rfl
    have h2 : (2 * 1 : ZMod 3).val = 2 := rfl
    simp only [χ, h0, h1, h2, pow_zero, pow_one]
    exact ω_sum_three
  · have hne : (2 : ZMod 3) ≠ 0 := by decide
    rw [if_neg hne]
    have h0 : (0 * 2 : ZMod 3).val = 0 := rfl
    have h1 : (1 * 2 : ZMod 3).val = 2 := rfl
    have h2 : (2 * 2 : ZMod 3).val = 1 := rfl
    simp only [χ, h0, h1, h2, pow_zero, pow_one]
    linear_combination ω_sum_three

private lemma χ_pair (x y : ZMod 3) :
    χ (x - y) + χ (y - x) = if x = y then (2 : ℂ) else -1 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, χ_zero, ↓reduceIte]
    norm_num
  · rw [if_neg hxy]
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hneg : y - x = -(x - y) := by ring
    rw [hneg]
    have hcases : x - y = 1 ∨ x - y = 2 := by
      generalize x - y = d at hne ⊢
      fin_cases d
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h1 | h2
    · rw [h1]
      have h1v : (1 : ZMod 3).val = 1 := rfl
      have h2v : (-(1 : ZMod 3)).val = 2 := rfl
      simp only [χ, h1v, h2v, pow_one]
      linear_combination ω_sum_three
    · rw [h2]
      have h2v : (2 : ZMod 3).val = 2 := rfl
      have h1v : (-(2 : ZMod 3)).val = 1 := rfl
      simp only [χ, h2v, h1v, pow_one]
      linear_combination ω_sum_three

private lemma χ_prod_zmod {α : Type*} (s : Finset α) (f : α → ZMod 3) :
    (∏ i ∈ s, χ (f i)) = χ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [χ_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, χ_add, ih]

private def headOf {V E : Type} (t h : E → V) (o : E → Bool) (e : E) : V :=
  if o e then t e else h e

private def tailOf {V E : Type} (t h : E → V) (o : E → Bool) (e : E) : V :=
  if o e then h e else t e

private def indeg {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (o : E → Bool) (v : V) : ℕ :=
  (univ.filter fun e => headOf t h o e = v).card

private lemma char_sum_eq_orientations
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) :
    (∑ c : V → ZMod 3, ∏ i : E, if c (t i) = c (h i) then (2 : ℤ) else -1) =
      (3 : ℤ) ^ Fintype.card V *
        ((univ.filter fun o : E → Bool =>
          ∀ v : V, (2 * (indeg t h o v : ℤ) -
            ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))) % 3 = 0).card : ℤ) := by
  have hC : (((∑ c : V → ZMod 3, ∏ i : E, if c (t i) = c (h i) then (2 : ℤ) else -1) : ℤ) : ℂ) =
      (((3 : ℤ) ^ Fintype.card V *
        ((univ.filter fun o : E → Bool =>
          ∀ v : V, (2 * (indeg t h o v : ℤ) -
            ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))) % 3 = 0).card : ℤ) : ℤ) : ℂ) := by
    rw [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    have hcast_lhs : (∑ c : V → ZMod 3, ((∏ i : E, if c (t i) = c (h i) then (2 : ℤ) else -1 : ℤ) : ℂ)) =
        ∑ c : V → ZMod 3, ∏ i : E, (if c (t i) = c (h i) then (2 : ℂ) else -1) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Int.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> norm_num
    rw [hcast_lhs]
    have h1 : ∀ c : V → ZMod 3,
        (∏ i : E, (if c (t i) = c (h i) then (2 : ℂ) else -1)) =
        ∑ o : E → Bool, ∏ i : E, χ (c (headOf t h o i) - c (tailOf t h o i)) := by
      intro c
      have hpt : ∀ i : E, (if c (t i) = c (h i) then (2 : ℂ) else -1) =
          ∑ b : Bool, χ (c (if b then t i else h i) - c (if b then h i else t i)) := by
        intro i
        rw [Fintype.sum_bool]
        simpa using (χ_pair (c (t i)) (c (h i))).symm
      simp_rw [hpt]
      rw [Fintype.prod_sum]
      rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ o : E → Bool,
        (∑ c : V → ZMod 3, ∏ i : E, χ (c (headOf t h o i) - c (tailOf t h o i))) =
        if ∀ v : V, (2 * (indeg t h o v : ℤ) -
          ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))) % 3 = 0
        then (3 : ℂ) ^ Fintype.card V else 0 := by
      intro o
      let bal : V → ZMod 3 := fun v =>
        ∑ i : E, ((if headOf t h o i = v then (1 : ZMod 3) else 0) -
          (if tailOf t h o i = v then (1 : ZMod 3) else 0))
      have hprod_eq : ∀ c : V → ZMod 3,
          (∏ i : E, χ (c (headOf t h o i) - c (tailOf t h o i))) =
          ∏ v : V, χ (c v * bal v) := by
        intro c
        rw [χ_prod_zmod, χ_prod_zmod]
        congr 1
        have hsum_v : (∑ v : V, c v * bal v) =
            ∑ i : E, ∑ v : V, c v *
              ((if headOf t h o i = v then (1 : ZMod 3) else 0) -
               (if tailOf t h o i = v then (1 : ZMod 3) else 0)) := by
          simp_rw [bal, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum_v]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        simp
      simp_rw [hprod_eq]
      rw [← Fintype.prod_sum (fun v a => χ (a * bal v))]
      simp_rw [χ_sum_eq]
      have hbal_iff : ∀ v : V, bal v = 0 ↔
          (2 * (indeg t h o v : ℤ) -
            ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))) % 3 = 0 := by
        intro v
        have hcast : bal v =
            ((2 * (indeg t h o v : ℤ) -
              ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0)) : ℤ) : ZMod 3) := by
          have hind : (indeg t h o v : ℤ) = ∑ i : E, if headOf t h o i = v then (1 : ℤ) else 0 := by
            simp [indeg]
          have hpair : ∀ i : E,
              (if headOf t h o i = v then (1 : ℤ) else 0) +
              (if tailOf t h o i = v then (1 : ℤ) else 0) =
              (if t i = v then (1 : ℤ) else 0) + (if h i = v then (1 : ℤ) else 0) := by
            intro i
            cases hoi : o i
            · simp [headOf, tailOf, hoi, add_comm]
            · simp [headOf, tailOf, hoi]
          have hdiffZ : 2 * (indeg t h o v : ℤ) -
              ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0)) =
              ∑ i : E, ((if headOf t h o i = v then (1 : ℤ) else 0) -
                (if tailOf t h o i = v then (1 : ℤ) else 0)) := by
            rw [hind, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            linarith [hpair i]
          rw [hdiffZ]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact Int.dvd_iff_emod_eq_zero
      by_cases hall : ∀ v : V, (2 * (indeg t h o v : ℤ) -
          ∑ i : E, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))) % 3 = 0
      · rw [if_pos hall]
        have hpt : ∀ v : V, (if bal v = 0 then (3 : ℂ) else 0) = 3 := fun v =>
          if_pos ((hbal_iff v).mpr (hall v))
        simp_rw [hpt]
        simp
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨v₀, hv₀⟩ := hall
        refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
        exact if_neg (fun h0 => hv₀ ((hbal_iff v₀).mp h0))
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast hC

private def Reaches {V E : Type} (t h : E → V) (o : E → Bool) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ e : E, tailOf t h o e = x ∧ Reaches t h o k (headOf t h o e) y

private lemma reaches_update_of_avoid {V E : Type} [DecidableEq E]
    (t h : E → V) (o : E → Bool) (e : E) (u : V) :
    ∀ m : ℕ, ∀ y : V, Reaches t h o m y u →
      (∀ j ≤ m, ¬ Reaches t h o j (tailOf t h o e) u) →
      Reaches t h (Function.update o e (!o e)) m y u := by
  intro m
  induction m with
  | zero =>
    intro y hy _
    exact hy
  | succ m ih =>
    intro y ⟨e', he'_tail, hrest⟩ hno
    have hne : e' ≠ e := by
      intro heq
      subst e'
      exact hno (m + 1) (le_refl _) ⟨e, rfl, hrest⟩
    refine ⟨e', ?_, ?_⟩
    · simp only [tailOf, Function.update_of_ne hne]
      exact he'_tail
    · have hhead : headOf t h (Function.update o e (!o e)) e' = headOf t h o e' := by
        simp [headOf, Function.update_of_ne hne]
      rw [hhead]
      exact ih (headOf t h o e') hrest (fun j hj => hno j (Nat.le_succ_of_le hj))

private lemma indeg_flip {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (o : E → Bool) (e : E) (hne : headOf t h o e ≠ tailOf t h o e) :
    indeg t h (Function.update o e (!o e)) (tailOf t h o e) =
      indeg t h o (tailOf t h o e) + 1 ∧
    indeg t h (Function.update o e (!o e)) (headOf t h o e) + 1 =
      indeg t h o (headOf t h o e) ∧
    ∀ v : V, v ≠ tailOf t h o e → v ≠ headOf t h o e →
      indeg t h (Function.update o e (!o e)) v = indeg t h o v := by
  set o' := Function.update o e (!o e)
  have hhead_e : headOf t h o' e = tailOf t h o e := by
    dsimp [o', headOf, tailOf]; simp; cases o e <;> simp
  have hhead_ne : ∀ i : E, i ≠ e → headOf t h o' i = headOf t h o i := by
    intro i hi; simp [o', headOf, Function.update_of_ne hi]
  refine ⟨?_, ?_, ?_⟩
  · have hset : (univ.filter fun i : E => headOf t h o' i = tailOf t h o e) =
        insert e (univ.filter fun i : E => headOf t h o i = tailOf t h o e) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hi : i = e
      · subst hi; simp [hhead_e]
      · simp [hi, hhead_ne i hi]
    have hnotmem : e ∉ (univ.filter fun i : E => headOf t h o i = tailOf t h o e) := by
      simp [hne]
    simp only [indeg, hset, Finset.card_insert_of_notMem hnotmem]
  · have hset : (univ.filter fun i : E => headOf t h o i = headOf t h o e) =
        insert e (univ.filter fun i : E => headOf t h o' i = headOf t h o e) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hi : i = e
      · subst hi; simp
      · simp [hi, hhead_ne i hi]
    have hnotmem : e ∉ (univ.filter fun i : E => headOf t h o' i = headOf t h o e) := by
      simp [hhead_e, hne.symm]
    simp only [indeg, hset, Finset.card_insert_of_notMem hnotmem]
  · intro v hvt hvh
    simp only [indeg]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    by_cases hi : i = e
    · subst hi; simp [hhead_e, hvt.symm, hvh.symm]
    · simp [hhead_ne i hi]

private lemma exists_lt_excess {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V) (b : V → ℕ) :
    ∀ k : ℕ, ∀ o : E → Bool, ∀ w u : V,
      Reaches t h o k w u → indeg t h o w < b w → b u < indeg t h o u →
      ∃ o' : E → Bool,
        (∑ v : V, (indeg t h o' v - b v)) < (∑ v : V, (indeg t h o v - b v)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro o w u hreach hw hu
    cases k with
    | zero =>
      subst hreach
      omega
    | succ k =>
      by_cases hshorter : ∃ m ≤ k, Reaches t h o m w u
      · obtain ⟨m, hm, hrm⟩ := hshorter
        exact ih m (by omega) o w u hrm hw hu
      · push Not at hshorter
        obtain ⟨e, he_tail, hrest⟩ := hreach
        let x := headOf t h o e
        have hxw : x ≠ w := by
          intro h
          exact hshorter k (le_refl k) (h ▸ hrest)
        have hne_ht : headOf t h o e ≠ tailOf t h o e := by
          rwa [he_tail]
        let o' := Function.update o e (!o e)
        have hflip := indeg_flip t h o e hne_ht
        rw [he_tail] at hflip
        change indeg t h o' w = indeg t h o w + 1 ∧
          indeg t h o' x + 1 = indeg t h o x ∧
          ∀ v : V, v ≠ w → v ≠ x → indeg t h o' v = indeg t h o v at hflip
        obtain ⟨hflip_w, hflip_x, hflip_other⟩ := hflip
        have hreach' : Reaches t h o' k x u := by
          refine reaches_update_of_avoid t h o e u k x hrest ?_
          intro j hj
          rw [he_tail]
          exact hshorter j (hj.trans (le_refl k))
        have hsum_rel :
            (∑ v : V, (indeg t h o' v - b v)) + (indeg t h o w - b w) + (indeg t h o x - b x) =
            (∑ v : V, (indeg t h o v - b v)) + (indeg t h o' w - b w) + (indeg t h o' x - b x) := by
          have hpair : ∀ f : V → ℕ,
              (∑ v : V, f v) = f w + f x + ∑ v ∈ (univ.erase w).erase x, f v := by
            intro f
            have hw_mem : w ∈ (univ : Finset V) := mem_univ w
            have hx_mem : x ∈ univ.erase w := mem_erase.mpr ⟨hxw, mem_univ x⟩
            rw [← Finset.add_sum_erase _ f hw_mem, ← Finset.add_sum_erase _ f hx_mem]
            ring
          rw [hpair (fun v => indeg t h o' v - b v), hpair (fun v => indeg t h o v - b v)]
          have hrem : (∑ v ∈ (univ.erase w).erase x, (indeg t h o' v - b v)) =
              ∑ v ∈ (univ.erase w).erase x, (indeg t h o v - b v) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvx : v ≠ x := (mem_erase.mp hv).1
            have hvw : v ≠ w := (mem_erase.mp (mem_erase.mp hv).2).1
            rw [hflip_other v hvw hvx]
          rw [hrem]
          omega
        by_cases hx_gt : b x < indeg t h o x
        · refine ⟨o', ?_⟩
          have hw0 : indeg t h o w - b w = 0 := by omega
          have hw'0 : indeg t h o' w - b w = 0 := by omega
          have hx_dec : indeg t h o' x - b x < indeg t h o x - b x := by omega
          omega
        · have hxu : x ≠ u := by rintro rfl; omega
          have hwu : w ≠ u := by rintro rfl; omega
          have hu' : b u < indeg t h o' u := by
            rw [hflip_other u hwu.symm hxu.symm]
            exact hu
          have hx' : indeg t h o' x < b x := by omega
          have hphi_eq : (∑ v : V, (indeg t h o' v - b v)) =
              (∑ v : V, (indeg t h o v - b v)) := by
            have hw0 : indeg t h o w - b w = 0 := by omega
            have hw'0 : indeg t h o' w - b w = 0 := by omega
            have hx0 : indeg t h o x - b x = 0 := by omega
            have hx'0 : indeg t h o' x - b x = 0 := by omega
            omega
          obtain ⟨o'', ho''⟩ := ih k (by omega) o' x u hreach' hx' hu'
          exact ⟨o'', hphi_eq ▸ ho''⟩

private lemma hakimi_orient {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (t h : E → V) (b : V → ℕ)
    (hsum : (∑ v : V, b v) = Fintype.card E)
    (hJ : ∀ S : Finset V,
      (univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card ≤ ∑ v ∈ S, b v) :
    ∃ o : E → Bool, ∀ v : V, indeg t h o v = b v := by
  let Φ : (E → Bool) → ℕ := fun o => ∑ v : V, (indeg t h o v - b v)
  obtain ⟨o, _, hmin⟩ := Finset.exists_min_image (univ : Finset (E → Bool)) Φ
    ⟨fun _ => true, mem_univ _⟩
  have hsum_indeg : (∑ v : V, indeg t h o v) = Fintype.card E := by
    simp only [indeg]
    rw [← Finset.card_biUnion]
    · have hun : (univ.biUnion fun v : V => univ.filter fun e : E => headOf t h o e = v) = univ := by
        ext e
        simp
      rw [hun, Finset.card_univ]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      have h1 : headOf t h o e = v₁ := (mem_filter.mp he₁).2
      have h2 : headOf t h o e = v₂ := (mem_filter.mp he₂).2
      exact hne (h1.symm.trans h2)
  have hPhi0 : Φ o = 0 := by
    by_contra hpos
    have hex_u : ∃ u : V, b u < indeg t h o u := by
      by_contra hall
      push Not at hall
      have h0 : Φ o = 0 := Finset.sum_eq_zero fun v _ => by
        have := hall v; omega
      exact hpos h0
    obtain ⟨u, hu⟩ := hex_u
    classical
    let R : Finset V := univ.filter fun v => ∃ k : ℕ, Reaches t h o k v u
    have huR : u ∈ R := mem_filter.mpr ⟨mem_univ u, ⟨0, rfl⟩⟩
    have hex_w : ∃ w ∈ R, indeg t h o w < b w := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ v ∈ R, b v < ∑ v ∈ R, indeg t h o v :=
        Finset.sum_lt_sum (fun v hv => hall v hv) ⟨u, huR, hu⟩
      have hind_le : ∑ v ∈ R, indeg t h o v ≤
          (univ.filter fun e : E => t e ∈ R ∧ h e ∈ R).card := by
        simp only [indeg]
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun e he => ?_
          obtain ⟨v, hvR, hve⟩ := mem_biUnion.mp he
          have hhead : headOf t h o e = v := (mem_filter.mp hve).2
          obtain ⟨k, hkr⟩ := (mem_filter.mp hvR).2
          have htailR : tailOf t h o e ∈ R :=
            mem_filter.mpr ⟨mem_univ _, ⟨k + 1, ⟨e, rfl, hhead.symm ▸ hkr⟩⟩⟩
          refine mem_filter.mpr ⟨mem_univ e, ?_⟩
          cases ho : o e
          · simp only [headOf, tailOf, ho, Bool.false_eq_true, ↓reduceIte] at hhead htailR
            exact ⟨htailR, hhead ▸ hvR⟩
          · simp only [headOf, tailOf, ho, ↓reduceIte] at hhead htailR
            exact ⟨hhead ▸ hvR, htailR⟩
        · intro v₁ _ v₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro e he₁ he₂
          exact hne (((mem_filter.mp he₁).2).symm.trans (mem_filter.mp he₂).2)
      linarith [hJ R]
    obtain ⟨w, hwR, hw⟩ := hex_w
    obtain ⟨k, hkr⟩ := (mem_filter.mp hwR).2
    obtain ⟨o', ho'⟩ := exists_lt_excess t h b k o w u hkr hw hu
    have hle : Φ o ≤ Φ o' := hmin o' (mem_univ o')
    dsimp only [Φ] at hle
    omega
  have hle_all : ∀ v : V, indeg t h o v ≤ b v := by
    intro v
    have hv0 : indeg t h o v - b v = 0 :=
      (Finset.sum_eq_zero_iff.mp hPhi0) v (mem_univ v)
    omega
  refine ⟨o, fun v => ?_⟩
  by_contra hne
  have hlt : indeg t h o v < b v := lt_of_le_of_ne (hle_all v) hne
  have hsum_lt : (∑ x : V, indeg t h o x) < ∑ x : V, b x :=
    Finset.sum_lt_sum (fun x _ => hle_all x) ⟨v, mem_univ v, hlt⟩
  omega

lemma h1_core (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) :
    let D (v : V) := ∑ i, ((if t i = v then (1 : ℤ) else 0) + (if h i = v then 1 else 0))
    let J (S : Finset V) := ∑ i, if t i ∈ S ∧ h i ∈ S then (1 : ℤ) else 0
    0 < (∑ c : V → ZMod 3, ∏ i, if c (t i) = c (h i) then (2 : ℤ) else -1) ↔
      ∃ b : V → ℤ, (∑ v, b v) = Fintype.card E ∧
        (∀ v, (2 * b v - D v) % 3 = 0) ∧ (∀ S, J S ≤ ∑ v ∈ S, b v) := by
  intro D J
  rw [char_sum_eq_orientations t h]
  have h3pos : (0 : ℤ) < (3 : ℤ) ^ Fintype.card V := by positivity
  constructor
  · intro hpos
    have hcard_pos : 0 < (univ.filter fun o : E → Bool =>
        ∀ v : V, (2 * (indeg t h o v : ℤ) - D v) % 3 = 0).card := by
      have : (0 : ℤ) < ((univ.filter fun o : E → Bool =>
          ∀ v : V, (2 * (indeg t h o v : ℤ) - D v) % 3 = 0).card : ℤ) :=
        pos_of_mul_pos_right hpos h3pos.le
      exact_mod_cast this
    obtain ⟨o, ho⟩ := Finset.card_pos.mp hcard_pos
    have hmod : ∀ v : V, (2 * (indeg t h o v : ℤ) - D v) % 3 = 0 := (mem_filter.mp ho).2
    refine ⟨fun v => (indeg t h o v : ℤ), ?_, hmod, ?_⟩
    · have hsum_indeg : (∑ v : V, indeg t h o v) = Fintype.card E := by
        simp only [indeg]
        rw [← Finset.card_biUnion]
        · have hun : (univ.biUnion fun v : V =>
              univ.filter fun e : E => headOf t h o e = v) = univ := by
            ext e; simp
          rw [hun, Finset.card_univ]
        · intro v₁ _ v₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro e he₁ he₂
          exact hne (((mem_filter.mp he₁).2).symm.trans (mem_filter.mp he₂).2)
      dsimp only
      exact_mod_cast hsum_indeg
    · intro S
      have hJeq : J S = ((univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card : ℤ) := by
        simp [J]
      rw [hJeq]
      have hle : (univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card ≤ ∑ v ∈ S, indeg t h o v := by
        simp only [indeg]
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun e he => ?_
          obtain ⟨htS, hhS⟩ := (mem_filter.mp he).2
          refine mem_biUnion.mpr ⟨headOf t h o e, ?_, mem_filter.mpr ⟨mem_univ e, rfl⟩⟩
          cases ho' : o e <;> simp [headOf, ho', htS, hhS]
        · intro v₁ _ v₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro e he₁ he₂
          exact hne (((mem_filter.mp he₁).2).symm.trans (mem_filter.mp he₂).2)
      dsimp only
      exact_mod_cast hle
  · rintro ⟨b, hsum, hmod, hJ⟩
    have hb_nn : ∀ v : V, 0 ≤ b v := by
      intro v
      have h1 := hJ {v}
      have hJ_nn : 0 ≤ J {v} := Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num
      simp only [Finset.sum_singleton] at h1
      linarith
    let bN : V → ℕ := fun v => Int.toNat (b v)
    have hbN_eq : ∀ v : V, (bN v : ℤ) = b v := fun v => Int.toNat_of_nonneg (hb_nn v)
    have hsumN : (∑ v : V, bN v) = Fintype.card E := by
      have : ((∑ v : V, bN v : ℕ) : ℤ) = (Fintype.card E : ℤ) := by
        push_cast
        simp_rw [hbN_eq]
        exact hsum
      exact_mod_cast this
    have hJN : ∀ S : Finset V,
        (univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card ≤ ∑ v ∈ S, bN v := by
      intro S
      have : ((univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card : ℤ) ≤
          ((∑ v ∈ S, bN v : ℕ) : ℤ) := by
        push_cast
        simp_rw [hbN_eq]
        have hJeq : J S = ((univ.filter fun e : E => t e ∈ S ∧ h e ∈ S).card : ℤ) := by
          simp [J]
        rw [← hJeq]
        exact hJ S
      exact_mod_cast this
    obtain ⟨o, ho⟩ := hakimi_orient t h bN hsumN hJN
    have ho_mem : o ∈ univ.filter (fun o' : E → Bool =>
        ∀ v : V, (2 * (indeg t h o' v : ℤ) - D v) % 3 = 0) := by
      refine mem_filter.mpr ⟨mem_univ o, fun v => ?_⟩
      rw [ho v, hbN_eq v]
      exact hmod v
    have hcard_pos : (0 : ℤ) < ((univ.filter fun o' : E → Bool =>
        ∀ v : V, (2 * (indeg t h o' v : ℤ) - D v) % 3 = 0).card : ℤ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨o, ho_mem⟩
    exact mul_pos h3pos hcard_pos

end OMA.Proof_arxiv_2003_09162_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_arxiv_2003_09162_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_arxiv_2003_09162_R1_H2_R1_H2_R1_H1.h1_core
