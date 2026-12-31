import OMAReductions.R_oeis_a290844_R2_H2_R1
import Mathlib

namespace OMA.P_oeis_a290844_R2_H2_R1_H1

def N : ℕ := 2214502422

def sols : List ℕ := [2, 6, 42, 1806, 47058]

def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, a, 0 => a
  | fuel + 1, a, b => gcdFuel fuel b (a % b)

def hasOddFactor : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, q, d =>
    if d * d > q then false
    else if q % d == 0 then true
    else hasOddFactor fuel q (d + 2)

def hasFactor (fuel q : ℕ) : Bool :=
  if q < 2 then true
  else if q == 2 then false
  else if q % 2 == 0 then true
  else hasOddFactor fuel q 3

def prodOdd (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => m * prodOdd (m + 2) k

def maxLenAux (P m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if P * prodOdd m (acc + 1) < N then maxLenAux P m fuel (acc + 1) else acc

def maxLen (P m : ℕ) : ℕ := maxLenAux P m 9 0

def checkOddRangeAux (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => if f (lo + 2 * n) then checkOddRangeAux f lo n else false

def checkOddRange (f : ℕ → Bool) (lo hi : ℕ) : Bool :=
  if lo ≤ hi then checkOddRangeAux f lo ((hi - lo) / 2 + 1) else true

def check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, P, m, a, b =>
    let singleOk : Bool :=
      if a * P > 0 && (b * (P + 1)) % (a * P) == 0 then
        let q := (b * (P + 1)) / (a * P)
        if m ≤ q && P * q < N then
          if sols.contains (P * q) then true else hasFactor 20000 q
        else true
      else true
    if !singleOk then false
    else
      let rMax := maxLen P m
      if rMax < 2 then true
      else
        let pLo0 := max m (b / a + 1)
        let pLo := if pLo0 % 2 == 0 then pLo0 + 1 else pLo0
        let pHi := (b * (rMax + 1) - 1) / a
        checkOddRange (fun p =>
          if P * p * (p + 2) < N && !hasFactor 200 p then
            let num := a * p - b
            let den := b * p
            let g := gcdFuel 64 num den
            check fuel (P * p) (p + 2) (num / g) (den / g)
          else true) pLo pHi

lemma check_root : check 9 2 3 1 2 = true := by
  decide +kernel

lemma gcdFuel_spec : ∀ (fuel a b : ℕ),
    gcdFuel fuel a b ∣ a ∧ gcdFuel fuel a b ∣ b ∧ (0 < a ∨ 0 < b → 1 ≤ gcdFuel fuel a b)
  | 0, _, _ => ⟨one_dvd _, one_dvd _, fun _ => le_rfl⟩
  | _ + 1, a, 0 => ⟨dvd_refl a, dvd_zero a, fun h => by change 1 ≤ a; rcases h with h | h <;> omega⟩
  | fuel + 1, a, b + 1 => by
    have ih := gcdFuel_spec fuel (b + 1) (a % (b + 1))
    refine ⟨?_, ih.1, fun _ => ih.2.2 (Or.inl (Nat.succ_pos b))⟩
    have hmod := Nat.div_add_mod a (b + 1)
    have hd1 : gcdFuel fuel (b + 1) (a % (b + 1)) ∣ (b + 1) * (a / (b + 1)) :=
      dvd_mul_of_dvd_left ih.1 _
    have hd2 := dvd_add hd1 ih.2.1
    rwa [hmod] at hd2

lemma hasOddFactor_sound : ∀ (fuel q d : ℕ), 2 ≤ d → hasOddFactor fuel q d = true → ¬ q.Prime
  | 0, _, _, _, h => by simp [hasOddFactor] at h
  | fuel + 1, q, d, hd, h => by
    simp only [hasOddFactor] at h
    split_ifs at h with h1 h2
    · intro hp
      have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      have hlt : d < q := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
    · exact hasOddFactor_sound fuel q (d + 2) (by omega) h

lemma hasFactor_sound (fuel q : ℕ) (h : hasFactor fuel q = true) : ¬ q.Prime := by
  unfold hasFactor at h
  split_ifs at h with h1 h2 h3
  · intro hp; have := hp.two_le; omega
  · intro hp
    have h2dvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
    have hne : q ≠ 2 := by intro heq; simp [heq] at h2
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h' | h' <;> omega
  · exact hasOddFactor_sound fuel q 3 (by omega) h

lemma prodOdd_mono_len {m k₁ k₂ : ℕ} (hm : 1 ≤ m) (h : k₁ ≤ k₂) :
    prodOdd m k₁ ≤ prodOdd m k₂ := by
  induction k₁ generalizing m k₂ with
  | zero =>
    simp only [prodOdd]
    clear h
    induction k₂ generalizing m with
    | zero => simp [prodOdd]
    | succ k ih =>
      simp only [prodOdd]
      have := ih (m := m + 2) (by omega)
      nlinarith
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      simp only [prodOdd]
      exact Nat.mul_le_mul_left m (ih (by omega) (by omega))

lemma prodOdd_le_prod : ∀ (qs : List ℕ) (m : ℕ),
    qs.Pairwise (· < ·) → (∀ q ∈ qs, m ≤ q ∧ q % 2 = 1) → prodOdd m qs.length ≤ qs.prod
  | [], _, _, _ => by simp [prodOdd]
  | q :: rs, m, hpw, hm => by
    simp only [List.length_cons, List.prod_cons, prodOdd]
    have hpw' := List.pairwise_cons.mp hpw
    have hq := hm q (by simp)
    have hrec : prodOdd (m + 2) rs.length ≤ rs.prod :=
      prodOdd_le_prod rs (m + 2) hpw'.2 (fun r hr => by
        have hqr := hpw'.1 r hr
        have hr' := hm r (by simp [hr])
        exact ⟨by omega, hr'.2⟩)
    exact Nat.mul_le_mul hq.1 hrec

lemma le_maxLenAux_self (P m : ℕ) : ∀ (fuel acc : ℕ), acc ≤ maxLenAux P m fuel acc
  | 0, acc => le_rfl
  | fuel + 1, acc => by
    simp only [maxLenAux]
    split_ifs
    · exact le_trans (Nat.le_succ acc) (le_maxLenAux_self P m fuel (acc + 1))
    · exact le_rfl

lemma le_maxLenAux (P m : ℕ) (hm : 1 ≤ m) :
    ∀ (fuel acc k : ℕ), k ≤ acc + fuel → acc ≤ k → P * prodOdd m k < N →
      k ≤ maxLenAux P m fuel acc
  | 0, acc, k, hk, hacc, _ => by simp [maxLenAux]; omega
  | fuel + 1, acc, k, hk, hacc, hN => by
    simp only [maxLenAux]
    by_cases heq : acc = k
    · subst heq
      split_ifs
      · exact le_trans (Nat.le_succ acc) (le_maxLenAux_self P m fuel (acc + 1))
      · exact le_rfl
    · have hlt : acc + 1 ≤ k := by omega
      have hle : prodOdd m (acc + 1) ≤ prodOdd m k := prodOdd_mono_len hm hlt
      have hcond : P * prodOdd m (acc + 1) < N := lt_of_le_of_lt (Nat.mul_le_mul_left P hle) hN
      rw [if_pos hcond]
      exact le_maxLenAux P m hm fuel (acc + 1) k (by omega) hlt hN

lemma checkOddRangeAux_spec (f : ℕ → Bool) (lo : ℕ) :
    ∀ (n : ℕ), checkOddRangeAux f lo n = true → ∀ j < n, f (lo + 2 * j) = true
  | 0, _, _, hj => by omega
  | n + 1, h, j, hj => by
    simp only [checkOddRangeAux] at h
    split_ifs at h with hf
    by_cases hjn : j = n
    · subst hjn; exact hf
    · exact checkOddRangeAux_spec f lo n h j (by omega)

lemma checkOddRange_spec (f : ℕ → Bool) (lo hi : ℕ)
    (h : checkOddRange f lo hi = true) {p : ℕ}
    (hlo : lo ≤ p) (hhi : p ≤ hi) (hpar : p % 2 = lo % 2) : f p = true := by
  unfold checkOddRange at h
  rw [if_pos (le_trans hlo hhi)] at h
  have hj : (p - lo) / 2 < (hi - lo) / 2 + 1 := by omega
  have heq : lo + 2 * ((p - lo) / 2) = p := by omega
  have := checkOddRangeAux_spec f lo ((hi - lo) / 2 + 1) h ((p - lo) / 2) hj
  rwa [heq] at this

lemma list_prod_pos : ∀ (qs : List ℕ), (∀ q ∈ qs, 1 ≤ q) → 1 ≤ qs.prod
  | [], _ => le_rfl
  | q :: rs, h => by
    simp only [List.prod_cons]
    have hq := h q (by simp)
    have hrs := list_prod_pos rs (fun r hr => h r (by simp [hr]))
    nlinarith

lemma sum_inv_le_len_div : ∀ (qs : List ℕ) (p : ℕ),
    1 ≤ p → (∀ q ∈ qs, p ≤ q) →
    (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum ≤ (qs.length : ℚ) / p
  | [], p, _, _ => by simp
  | q :: rs, p, hp, hge => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hq : (1 : ℚ) / q ≤ 1 / p :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hge q (by simp)))
    have hrs := sum_inv_le_len_div rs p hp (fun r hr => hge r (by simp [hr]))
    have hdiv : ((rs.length : ℚ) + 1) / p = 1 / p + (rs.length : ℚ) / p := by ring
    linarith

lemma check_sound : ∀ (fuel P m a b : ℕ),
    check fuel P m a b = true →
    1 ≤ P → 1 ≤ a → 1 ≤ b → 3 ≤ m →
    ∀ (qs : List ℕ), qs ≠ [] → qs.length ≤ 9 →
    (∀ q ∈ qs, q.Prime ∧ q % 2 = 1) →
    qs.Pairwise (· < ·) →
    (∀ q ∈ qs, m ≤ q) →
    P * qs.prod < N →
    (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum + 1 / (P * qs.prod : ℚ) = (a : ℚ) / b →
    P * qs.prod ∈ sols
  | 0, _, _, _, _, hcheck, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [check] at hcheck
  | fuel + 1, P, m, a, b, hcheck, hP, ha, hb, hm, qs, hne, hlen, hprime, hpw, hge, hbound, heq => by
    unfold check at hcheck
    dsimp only at hcheck
    set singleOk : Bool :=
      if a * P > 0 && (b * (P + 1)) % (a * P) == 0 then
        let q := (b * (P + 1)) / (a * P)
        if m ≤ q && P * q < N then
          if sols.contains (P * q) then true else hasFactor 20000 q
        else true
      else true
    have hsingleOk : singleOk = true := by
      cases h : singleOk
      · simp [h] at hcheck
      · rfl
    rw [hsingleOk] at hcheck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
    dsimp only [singleOk] at hsingleOk
    ·
      match qs with
      | [] => exact absurd rfl hne
      | [q] =>
        simp only [List.prod_cons, List.prod_nil, mul_one] at hbound ⊢
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          List.prod_cons, List.prod_nil, mul_one] at heq
        have hqp : q.Prime := (hprime q (by simp)).1
        have hqm : m ≤ q := hge q (by simp)
        have hqpos : (0 : ℚ) < q := Nat.cast_pos.mpr hqp.pos
        have hPpos : (0 : ℚ) < P := Nat.cast_pos.mpr hP
        have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr hb
        have hcrossQ : ((b * (P + 1) : ℕ) : ℚ) = ((a * P * q : ℕ) : ℚ) := by
          push_cast
          field_simp at heq
          linarith
        have hcross : b * (P + 1) = (a * P) * q := by exact_mod_cast hcrossQ
        have haP : 0 < a * P := Nat.mul_pos ha hP
        have hmod : (b * (P + 1)) % (a * P) = 0 := by rw [hcross]; exact Nat.mul_mod_right _ _
        have hdiv : (b * (P + 1)) / (a * P) = q := by rw [hcross]; exact Nat.mul_div_right q haP
        have hcond1 : (a * P > 0 && (b * (P + 1)) % (a * P) == 0) = true := by
          simp [haP, hmod]
        have hcond2 : (m ≤ q && P * q < N) = true := by
          simp [hqm, hbound]
        rw [if_pos hcond1] at hsingleOk
        rw [hdiv, if_pos hcond2] at hsingleOk
        by_cases hmem : sols.contains (P * q) = true
        · exact List.contains_iff_mem.mp hmem
        · rw [if_neg hmem] at hsingleOk
          exact absurd hqp (hasFactor_sound 20000 q hsingleOk)
      | p :: q2 :: rest =>
        set rs : List ℕ := q2 :: rest
        have hpw' := List.pairwise_cons.mp hpw
        have hp_info := hprime p (by simp)
        have hq2_info := hprime q2 (by simp [rs])
        have hp_lt_q2 : p < q2 := hpw'.1 q2 (by simp [rs])
        have hp2_le_q2 : p + 2 ≤ q2 := by omega
        have hprodOdd : P * prodOdd m (p :: rs).length < N := by
          have hle := prodOdd_le_prod (p :: rs) m hpw (fun q hq => ⟨hge q hq, (hprime q hq).2⟩)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left P hle) hbound
        have hrMax_ge : (p :: rs).length ≤ maxLen P m :=
          le_maxLenAux P m (by omega) 9 0 (p :: rs).length (by omega) (Nat.zero_le _) hprodOdd
        have hrMax_ge2 : 2 ≤ maxLen P m := le_trans (by simp [rs]) hrMax_ge
        have hnotlt : ¬ maxLen P m < 2 := by omega
        rw [if_neg hnotlt] at hcheck
        -- Show pLo ≤ p ≤ pHi and p % 2 = pLo % 2
        have hprod_pos : 0 < P * (p :: rs).prod := by
          have := list_prod_pos (p :: rs) (fun q hq => (hprime q hq).1.pos)
          nlinarith
        have hrs_sum_nonneg : 0 ≤ (rs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum := by
          apply List.sum_nonneg
          intro x hx
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
          positivity
        have hinv_p_lt : (1 : ℚ) / p < (a : ℚ) / b := by
          simp only [List.map_cons, List.sum_cons] at heq
          have hprod_posQ : (0 : ℚ) < (P : ℚ) * ((p :: rs).prod : ℚ) := by
            have h0 : (0 : ℚ) < ((P * (p :: rs).prod : ℕ) : ℚ) := Nat.cast_pos.mpr hprod_pos
            simpa using h0
          have hterm_pos : (0 : ℚ) < 1 / (P * (p :: rs).prod : ℚ) := div_pos one_pos hprod_posQ
          linarith
        have hb_lt_ap : b < a * p := by
          have hppos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_info.1.pos
          have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr hb
          have hQ : (b : ℚ) < (a : ℚ) * p := by
            rw [div_lt_div_iff₀ hppos hbpos] at hinv_p_lt
            linarith
          exact_mod_cast hQ
        have hba_le : b / a + 1 ≤ p := by
          have : b / a < p := Nat.div_lt_of_lt_mul (by linarith)
          omega
        have hpLo0_le : max m (b / a + 1) ≤ p := max_le (hge p (by simp)) hba_le
        set pLo0 := max m (b / a + 1)
        set pLo := if pLo0 % 2 == 0 then pLo0 + 1 else pLo0
        set pHi := (b * (maxLen P m + 1) - 1) / a
        have hpLo_le : pLo ≤ p := by
          dsimp only [pLo]
          split_ifs with heven
          · have : pLo0 % 2 = 0 := beq_iff_eq.mp heven
            omega
          · exact hpLo0_le
        have hpLo_par : p % 2 = pLo % 2 := by
          dsimp only [pLo]
          split_ifs with heven
          · have : pLo0 % 2 = 0 := beq_iff_eq.mp heven
            omega
          · have : pLo0 % 2 ≠ 0 := by intro h; exact heven (beq_iff_eq.mpr h)
            omega
        have hp_le_pHi : p ≤ pHi := by
          have hsum_le : ((p :: rs).map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum ≤ ((p :: rs).length : ℚ) / p :=
            sum_inv_le_len_div (p :: rs) p hp_info.1.pos (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hqrs
              · exact le_rfl
              · exact le_of_lt (hpw'.1 q hqrs))
          have hlen_le : ((p :: rs).length : ℚ) / p ≤ (maxLen P m : ℚ) / p :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hrMax_ge) (Nat.cast_nonneg p)
          have hrest_pos : 1 ≤ rest.prod := list_prod_pos rest (fun q hq => (hprime q (by simp [rs, hq])).1.pos)
          have hp_lt_Pprod : p < P * (p :: rs).prod := by
            simp only [rs, List.prod_cons]
            have hq2_ge : 2 ≤ q2 := hq2_info.1.two_le
            have hp_pos : 1 ≤ p := hp_info.1.pos
            have h1 : 2 ≤ q2 * rest.prod := by nlinarith
            have h2 : p < p * (q2 * rest.prod) := by nlinarith
            nlinarith
          have hinv_lt : (1 : ℚ) / (P * (p :: rs).prod : ℚ) < 1 / p :=
            one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hp_info.1.pos) (by exact_mod_cast hp_lt_Pprod)
          have hab_lt : (a : ℚ) / b < ((maxLen P m : ℚ) + 1) / p := by
            have hadd : ((maxLen P m : ℚ) + 1) / p = (maxLen P m : ℚ) / p + 1 / p := by ring
            linarith
          have hap_lt : a * p < b * (maxLen P m + 1) := by
            have hppos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_info.1.pos
            have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr hb
            rw [div_lt_div_iff₀ hbpos hppos] at hab_lt
            have hQ : ((a * p : ℕ) : ℚ) < ((b * (maxLen P m + 1) : ℕ) : ℚ) := by
              push_cast; linarith
            exact_mod_cast hQ
          have hap_le : a * p ≤ b * (maxLen P m + 1) - 1 := by omega
          exact Nat.le_div_iff_mul_le ha |>.mpr (by linarith)
        have hfp := checkOddRange_spec _ pLo pHi hcheck hpLo_le hp_le_pHi hpLo_par
        have hPpp2 : P * p * (p + 2) < N := by
          have hrest_pos : 1 ≤ rest.prod := list_prod_pos rest (fun q hq => (hprime q (by simp [rs, hq])).1.pos)
          have hle : P * p * (p + 2) ≤ P * (p :: rs).prod := by
            simp only [rs, List.prod_cons]
            have h1 : p + 2 ≤ q2 * rest.prod := by nlinarith
            have h2 : p * (p + 2) ≤ p * (q2 * rest.prod) := Nat.mul_le_mul_left p h1
            calc P * p * (p + 2) = P * (p * (p + 2)) := by ring
              _ ≤ P * (p * (q2 * rest.prod)) := Nat.mul_le_mul_left P h2
          exact lt_of_le_of_lt hle hbound
        have hnotfac : hasFactor 200 p = false := by
          cases h : hasFactor 200 p
          · rfl
          · exact absurd hp_info.1 (hasFactor_sound 200 p h)
        have hcond : (P * p * (p + 2) < N && !hasFactor 200 p) = true := by
          simp [hPpp2, hnotfac]
        rw [if_pos hcond] at hfp
        set num := a * p - b
        set den := b * p
        set g := gcdFuel 64 num den
        have hnum_pos : 1 ≤ num := by omega
        have hden_pos : 1 ≤ den := Nat.mul_pos hb hp_info.1.pos
        have hg := gcdFuel_spec 64 num den
        have hg_pos : 1 ≤ g := hg.2.2 (Or.inl hnum_pos)
        have hnum_eq : num / g * g = num := Nat.div_mul_cancel hg.1
        have hden_eq : den / g * g = den := Nat.div_mul_cancel hg.2.1
        have ha'_pos : 1 ≤ num / g := by
          rcases Nat.eq_zero_or_pos (num / g) with h0 | hpos
          · rw [h0, zero_mul] at hnum_eq; omega
          · exact hpos
        have hb'_pos : 1 ≤ den / g := by
          rcases Nat.eq_zero_or_pos (den / g) with h0 | hpos
          · rw [h0, zero_mul] at hden_eq; omega
          · exact hpos
        have hP'_eq : P * p * rs.prod = P * (p :: rs).prod := by
          simp [List.prod_cons, mul_assoc]
        have heq' : (rs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum + 1 / ((P * p : ℕ) * rs.prod : ℚ) =
            ((num / g : ℕ) : ℚ) / ((den / g : ℕ) : ℚ) := by
          have hfrac : ((num / g : ℕ) : ℚ) / ((den / g : ℕ) : ℚ) = (num : ℚ) / (den : ℚ) := by
            have hgQ : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h1 : ((num / g : ℕ) : ℚ) * g = num := by exact_mod_cast hnum_eq
            have h2 : ((den / g : ℕ) : ℚ) * g = den := by exact_mod_cast hden_eq
            rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
            have : ((num / g : ℕ) : ℚ) * den * g = (num : ℚ) * ((den / g : ℕ) : ℚ) * g := by
              calc ((num / g : ℕ) : ℚ) * den * g = ((num / g : ℕ) : ℚ) * g * den := by ring
                _ = num * den := by rw [h1]
                _ = num * (((den / g : ℕ) : ℚ) * g) := by rw [h2]
                _ = num * ((den / g : ℕ) : ℚ) * g := by ring
            exact mul_right_cancel₀ hgQ this
          rw [hfrac]
          have hnumQ : (num : ℚ) = (a : ℚ) * p - b := by
            dsimp only [num]
            rw [Nat.cast_sub (le_of_lt hb_lt_ap)]
            push_cast; rfl
          have hdenQ : (den : ℚ) = (b : ℚ) * p := by dsimp only [den]; push_cast; rfl
          rw [hnumQ, hdenQ]
          simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul] at heq
          have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hprodQ : ((P * p : ℕ) * rs.prod : ℚ) = (P : ℚ) * ((p : ℚ) * rs.prod) := by
            push_cast; ring
          rw [hprodQ]
          have : ((a : ℚ) * p - b) / ((b : ℚ) * p) = (a : ℚ) / b - 1 / p := by
            field_simp
          rw [this]
          linarith
        have hres := check_sound fuel (P * p) (p + 2) (num / g) (den / g) hfp
          (Nat.mul_pos hP hp_info.1.pos) ha'_pos hb'_pos (by omega)
          rs (by simp [rs]) (by simp at hlen; omega)
          (fun q hq => hprime q (by simp [hq]))
          hpw'.2
          (fun q hq => by have := hpw'.1 q hq; have := (hprime q (by simp [hq])).2; omega)
          (by rw [hP'_eq]; exact hbound)
          heq'
        rwa [hP'_eq] at hres

lemma inv_nat_le {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : (1 : ℚ) / (b : ℕ) ≤ 1 / (a : ℕ) :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

lemma list_prod_le_of_forall₂ : ∀ {bs qs : List ℕ},
    List.Forall₂ (· ≤ ·) bs qs → bs.prod ≤ qs.prod
  | [], [], _ => le_rfl
  | _ :: _, _ :: _, List.Forall₂.cons h1 h2 => Nat.mul_le_mul h1 (list_prod_le_of_forall₂ h2)

lemma list_sum_inv_le_of_forall₂ : ∀ {bs qs : List ℕ},
    (∀ b ∈ bs, 0 < b) → List.Forall₂ (· ≤ ·) bs qs →
    (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum ≤ (bs.map (fun b : ℕ => (1 : ℚ) / (b : ℚ))).sum
  | [], [], _, _ => le_rfl
  | b :: bs, q :: qs, hb, List.Forall₂.cons h1 h2 => by
    simp only [List.map_cons, List.sum_cons]
    have hinv := inv_nat_le (hb b (by simp)) h1
    have ih := list_sum_inv_le_of_forall₂ (fun x hx => hb x (by simp [hx])) h2
    linarith only [hinv, ih]

lemma odd_primes_sum_lt_one {bs qs : List ℕ}
    (hb : ∀ b ∈ bs, 0 < b) (hfa : List.Forall₂ (· ≤ ·) bs qs)
    (hlt : (bs.map (fun b : ℕ => (1 : ℚ) / (b : ℚ))).sum + 1 / (bs.prod : ℚ) < 1) :
    (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum + 1 / (qs.prod : ℚ) < 1 := by
  have h1 := list_sum_inv_le_of_forall₂ hb hfa
  have hbprod : 0 < bs.prod := list_prod_pos bs (fun b h => hb b h)
  have h2 : (1 : ℚ) / (qs.prod : ℚ) ≤ 1 / (bs.prod : ℚ) :=
    inv_nat_le hbprod (list_prod_le_of_forall₂ hfa)
  linarith only [h1, h2, hlt]

lemma odd_primes_bound (qs : List ℕ) (hne : qs ≠ [])
    (hprime : ∀ q ∈ qs, q.Prime ∧ q % 2 = 1)
    (hpw : qs.Pairwise (· < ·))
    (hbound : qs.prod < N) :
    qs.length ≤ 8 ∧ (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum + 1 / (qs.prod : ℚ) < 1 := by
  have h3 : ∀ {p : ℕ}, p.Prime → p % 2 = 1 → 3 ≤ p := fun hp hodd => by
    have := hp.two_le; omega
  have h5 : ∀ {p : ℕ}, p.Prime → 3 < p → 5 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p; norm_num at hp
  have h7 : ∀ {p : ℕ}, p.Prime → 5 < p → 7 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p; norm_num at hp
  have h11 : ∀ {p : ℕ}, p.Prime → 7 < p → 11 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p <;> norm_num at hp
  have h13 : ∀ {p : ℕ}, p.Prime → 11 < p → 13 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p; norm_num at hp
  have h17 : ∀ {p : ℕ}, p.Prime → 13 < p → 17 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p <;> norm_num at hp
  have h19 : ∀ {p : ℕ}, p.Prime → 17 < p → 19 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p; norm_num at hp
  have h23 : ∀ {p : ℕ}, p.Prime → 19 < p → 23 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p <;> norm_num at hp
  have h29 : ∀ {p : ℕ}, p.Prime → 23 < p → 29 ≤ p := fun {p} hp h => by
    by_contra hlt; interval_cases p <;> norm_num at hp
  match qs with
  | [] => exact absurd rfl hne
  | [q1] =>
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 List.Forall₂.nil
  | [q1, q2] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 List.Forall₂.nil)
  | [q1, q2, q3] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 List.Forall₂.nil))
  | [q1, q2, q3, q4] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7, 11]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 (List.Forall₂.cons b4 List.Forall₂.nil)))
  | [q1, q2, q3, q4, q5] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    have b5 : 13 ≤ q5 := h13 (hprime q5 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7, 11, 13]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 (List.Forall₂.cons b4 (List.Forall₂.cons b5 List.Forall₂.nil))))
  | [q1, q2, q3, q4, q5, q6] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    have b5 : 13 ≤ q5 := h13 (hprime q5 (by simp)).1 (by omega)
    have b6 : 17 ≤ q6 := h17 (hprime q6 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7, 11, 13, 17]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 (List.Forall₂.cons b4 (List.Forall₂.cons b5 (List.Forall₂.cons b6 List.Forall₂.nil)))))
  | [q1, q2, q3, q4, q5, q6, q7] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    have b5 : 13 ≤ q5 := h13 (hprime q5 (by simp)).1 (by omega)
    have b6 : 17 ≤ q6 := h17 (hprime q6 (by simp)).1 (by omega)
    have b7 : 19 ≤ q7 := h19 (hprime q7 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7, 11, 13, 17, 19]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 (List.Forall₂.cons b4 (List.Forall₂.cons b5 (List.Forall₂.cons b6 (List.Forall₂.cons b7 List.Forall₂.nil))))))
  | [q1, q2, q3, q4, q5, q6, q7, q8] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    have b5 : 13 ≤ q5 := h13 (hprime q5 (by simp)).1 (by omega)
    have b6 : 17 ≤ q6 := h17 (hprime q6 (by simp)).1 (by omega)
    have b7 : 19 ≤ q7 := h19 (hprime q7 (by simp)).1 (by omega)
    have b8 : 23 ≤ q8 := h23 (hprime q8 (by simp)).1 (by omega)
    refine ⟨by simp, odd_primes_sum_lt_one (bs := [3, 5, 7, 11, 13, 17, 19, 23]) (by decide) ?_ (by norm_num)⟩
    exact List.Forall₂.cons b1 (List.Forall₂.cons b2 (List.Forall₂.cons b3 (List.Forall₂.cons b4 (List.Forall₂.cons b5 (List.Forall₂.cons b6 (List.Forall₂.cons b7 (List.Forall₂.cons b8 List.Forall₂.nil)))))))
  | q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: q8 :: q9 :: rest =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
    have b1 : 3 ≤ q1 := h3 (hprime q1 (by simp)).1 (hprime q1 (by simp)).2
    have b2 : 5 ≤ q2 := h5 (hprime q2 (by simp)).1 (by omega)
    have b3 : 7 ≤ q3 := h7 (hprime q3 (by simp)).1 (by omega)
    have b4 : 11 ≤ q4 := h11 (hprime q4 (by simp)).1 (by omega)
    have b5 : 13 ≤ q5 := h13 (hprime q5 (by simp)).1 (by omega)
    have b6 : 17 ≤ q6 := h17 (hprime q6 (by simp)).1 (by omega)
    have b7 : 19 ≤ q7 := h19 (hprime q7 (by simp)).1 (by omega)
    have b8 : 23 ≤ q8 := h23 (hprime q8 (by simp)).1 (by omega)
    have b9 : 29 ≤ q9 := h29 (hprime q9 (by simp)).1 (by omega)
    have brest : 1 ≤ rest.prod := list_prod_pos rest (fun q hq => (hprime q (by simp [hq])).1.pos)
    have hprod : 3234846615 ≤ (q1 :: q2 :: q3 :: q4 :: q5 :: q6 :: q7 :: q8 :: q9 :: rest).prod := by
      simp only [List.prod_cons]
      have := Nat.mul_le_mul b9 brest
      have := Nat.mul_le_mul b8 this
      have := Nat.mul_le_mul b7 this
      have := Nat.mul_le_mul b6 this
      have := Nat.mul_le_mul b5 this
      have := Nat.mul_le_mul b4 this
      have := Nat.mul_le_mul b3 this
      have := Nat.mul_le_mul b2 this
      exact Nat.mul_le_mul b1 this
    unfold N at hbound
    omega

lemma primary_pseudoperfect_mem_sols (n : ℕ) (hn3 : 3 ≤ n) (hnN : n < N)
    (hsf : Squarefree n) (hppn : n ∣ 1 + ∑ p ∈ n.primeFactors, n / p) : n ∈ sols := by
  have hn0 : n ≠ 0 := by omega
  have hprod_sf : n.primeFactors.prod id = n := Nat.prod_primeFactors_of_squarefree hsf
  set ps : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hmem_ps : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort (· ≤ ·)
  have hnodup : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hpw_le : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hpw : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : ps[i] ≠ ps[j] := fun h => absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
    omega
  have hlist_prod : ∀ (l : List ℕ) (s : Finset ℕ), l.Nodup → (∀ x, x ∈ l ↔ x ∈ s) →
      l.prod = s.prod id := by
    intro l
    induction l with
    | nil =>
      intro s _ hm
      have hs : s = ∅ := by ext x; simp [← hm x]
      simp [hs]
    | cons a t ih =>
      intro s hnd hm
      rw [List.nodup_cons] at hnd
      have ha : a ∈ s := (hm a).mp (by simp)
      have ht : ∀ x, x ∈ t ↔ x ∈ s.erase a := by
        intro x
        rw [Finset.mem_erase, ← hm x, List.mem_cons]
        constructor
        · intro hx; exact ⟨fun h => hnd.1 (h ▸ hx), Or.inr hx⟩
        · rintro ⟨hne, rfl | hx⟩
          · exact absurd rfl hne
          · exact hx
      rw [List.prod_cons, ih (s.erase a) hnd.2 ht, ← Finset.mul_prod_erase s id ha]
      rfl
  have hlist_sum : ∀ (l : List ℕ) (s : Finset ℕ) (f : ℕ → ℚ), l.Nodup → (∀ x, x ∈ l ↔ x ∈ s) →
      (l.map f).sum = ∑ x ∈ s, f x := by
    intro l
    induction l with
    | nil =>
      intro s f _ hm
      have hs : s = ∅ := by ext x; simp [← hm x]
      simp [hs]
    | cons a t ih =>
      intro s f hnd hm
      rw [List.nodup_cons] at hnd
      have ha : a ∈ s := (hm a).mp (by simp)
      have ht : ∀ x, x ∈ t ↔ x ∈ s.erase a := by
        intro x
        rw [Finset.mem_erase, ← hm x, List.mem_cons]
        constructor
        · intro hx; exact ⟨fun h => hnd.1 (h ▸ hx), Or.inr hx⟩
        · rintro ⟨hne, rfl | hx⟩
          · exact absurd rfl hne
          · exact hx
      rw [List.map_cons, List.sum_cons, ih (s.erase a) f hnd.2 ht, Finset.add_sum_erase s f ha]
  have hps_prod : ps.prod = n := by
    rw [hlist_prod ps n.primeFactors hnodup hmem_ps, hprod_sf]
  have hps_sum : (ps.map (fun p : ℕ => (1 : ℚ) / (p : ℚ))).sum = ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    exact hlist_sum ps n.primeFactors (fun p : ℕ => (1 : ℚ) / (p : ℚ)) hnodup hmem_ps
  rcases hppn with ⟨c, hc⟩
  have hc_pos : 1 ≤ c := by
    by_contra h0; push_neg at h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc; omega
  have heq_rat : (ps.map (fun p : ℕ => (1 : ℚ) / (p : ℚ))).sum + 1 / (ps.prod : ℚ) = (c : ℚ) := by
    rw [hps_sum, hps_prod]
    have hsum_div : ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) = (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      rw [Nat.cast_div hdvd hp0]
      ring
    have hcQ : 1 + ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℚ) = (n : ℚ) * c := by
      have := congrArg (fun x : ℕ => (x : ℚ)) hc
      push_cast at this
      exact this
    rw [hsum_div] at hcQ
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp
    linarith
  have hps_ne : ps ≠ [] := by
    intro h; rw [h, List.prod_nil] at hps_prod; omega
  have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((hmem_ps p).mp hp)
  match hps_eq : ps with
  | [] => exact absurd rfl hps_ne
  | p0 :: qs =>
    have hp0_prime : p0.Prime := hps_prime p0 (by simp)
    by_cases hp0_two : p0 = 2
    · subst hp0_two
      have hpw' := List.pairwise_cons.mp hpw
      have hqs_ne : qs ≠ [] := by
        intro h; rw [h, List.prod_cons, List.prod_nil, mul_one] at hps_prod; omega
      have hqs_prime : ∀ q ∈ qs, q.Prime ∧ q % 2 = 1 := by
        intro q hq
        have hqp : q.Prime := hps_prime q (by simp [hq])
        have h2lt : 2 < q := hpw'.1 q hq
        refine ⟨hqp, ?_⟩
        rcases hqp.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hqs_bound : qs.prod < N := by
        simp only [List.prod_cons] at hps_prod
        omega
      have hodd := odd_primes_bound qs hqs_ne hqs_prime hpw'.2 hqs_bound
      have hqs_prod_pos : (0 : ℚ) < qs.prod := Nat.cast_pos.mpr (list_prod_pos qs (fun q hq => (hqs_prime q hq).1.pos))
      have hc_lt2 : (c : ℚ) < 2 := by
        simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul, Nat.cast_ofNat] at heq_rat
        have hhalf : (1 : ℚ) / (2 * (qs.prod : ℚ)) ≤ 1 / (qs.prod : ℚ) := by
          apply one_div_le_one_div_of_le hqs_prod_pos; linarith
        linarith [hodd.2]
      have hc1 : c = 1 := by
        have hc_lt2_nat : c < 2 := by exact_mod_cast hc_lt2
        omega
      have heq_qs : (qs.map (fun q : ℕ => (1 : ℚ) / (q : ℚ))).sum + 1 / ((2 : ℕ) * qs.prod : ℚ) = (1 : ℚ) / 2 := by
        simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_mul, Nat.cast_ofNat] at heq_rat
        rw [hc1] at heq_rat
        push_cast at heq_rat ⊢
        linarith
      have hmem := check_sound 9 2 3 1 2 check_root (by omega) (by omega) (by omega) (by omega)
        qs hqs_ne (by omega) hqs_prime hpw'.2
        (fun q hq => by have := hpw'.1 q hq; omega)
        (by simp only [List.prod_cons] at hps_prod; omega)
        heq_qs
      simp only [List.prod_cons] at hps_prod
      rwa [hps_prod] at hmem
    · have hps_odd : ∀ q ∈ p0 :: qs, q.Prime ∧ q % 2 = 1 := by
        intro q hq
        have hqp := hps_prime q hq
        refine ⟨hqp, ?_⟩
        rcases hqp.eq_two_or_odd with rfl | hodd
        · rcases List.mem_cons.mp hq with h0 | htail
          · exact absurd h0.symm hp0_two
          · have := (List.pairwise_cons.mp hpw).1 2 htail
            have := hp0_prime.two_le
            omega
        · exact hodd
      have hodd := odd_primes_bound (p0 :: qs) hps_ne hps_odd hpw (by rw [hps_prod]; exact hnN)
      have hc1 : (1 : ℚ) ≤ c := Nat.one_le_cast.mpr hc_pos
      linarith [hodd.2]

end OMA.P_oeis_a290844_R2_H2_R1_H1

open OMA.P_oeis_a290844_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a290844_R2_H2_R1.H1 := by
  intro n k hn3 hnN hk2 heven hsf hppn hpfk hpf1 hpf2 hpf3 hpf4
  exfalso
  have hmem : n ∈ sols := primary_pseudoperfect_mem_sols n hn3 hnN hsf hppn
  simp only [sols, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · omega
  · have h13 : 13 ∈ (2 * 6 + 1).primeFactors := by
      rw [Nat.mem_primeFactors]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hdiv := (hpf3 13 h13).2
    norm_num at hdiv
  · have h5 : 5 ∈ (2 * 42 + 1).primeFactors := by
      rw [Nat.mem_primeFactors]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hdiv := (hpf3 5 h5).2
    norm_num at hdiv
  · have h5 : 5 ∈ (2 * 1806 + 3).primeFactors := by
      rw [Nat.mem_primeFactors]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hdiv := (hpf4 5 h5).2
    norm_num at hdiv
  · have h5 : 5 ∈ (47058 + 2).primeFactors := by
      rw [Nat.mem_primeFactors]; refine ⟨by norm_num, by norm_num, by norm_num⟩
    have hdiv := (hpf2 5 h5 (by norm_num)).2
    norm_num at hdiv
