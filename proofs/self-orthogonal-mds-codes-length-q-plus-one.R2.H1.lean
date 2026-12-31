import OMAReductions.R_self_orthogonal_mds_codes_length_q_plus_one_R2
import Mathlib

/-!
Proof of `OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2.H1`:
for every odd prime power `q = p^m >= 25` (`m >= 2`), no Euclidean self-orthogonal
code of length `q + 1` over `GaloisField p m` contains the `(q - 1) / 2` generator
rows of an extended Generalized Reed-Solomon code with nonzero column multipliers.

Proof outline:
1. Self-orthogonality of the `(q - 1)/2` extended GRS rows gives
   `sum_{x in F} c(x) x^s = 0` for all `0 <= s <= q - 4` and
   `sum_{x in F} c(x) x^(q - 3) = -c_inf`, where `c(x) = v(x)^2` and `c_inf = v_inf^2`.
2. Using `1 - (x - y)^(q - 1) = delta_{x, y}` on `F` and expanding `(x - y)^(q - 1)`
   via the binomial theorem, all terms `j <= q - 4` vanish, forcing
   `c(y) = c_inf * y^2 + alpha_1 * y + alpha_0` for all `y in F`.
3. Completing the square in odd characteristic yields `gamma in F \ {0}` such that
   every `x in F` has a nonzero `u(x) in F` with `u(x)^2 - x^2 = gamma`.
4. Counting `{(x, u) in F x F : u^2 - x^2 = gamma}` gives at least `2q` pairs
   `(x, +- u(x))` on one hand, and at most `q - 1` via the injection
   `(x, u) -> u - x in F \ {0}` on the other, contradicting `2q <= q - 1`.
-/


open OMA.S_self_orthogonal_mds_codes_length_q_plus_one
open OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2
open Finset

private lemma two_ne_zero_galois {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : GaloisField p m) ≠ 0 := by
  intro h2
  have hdiv : p ∣ 2 := (CharP.cast_eq_zero_iff (GaloisField p m) p 2).mp (by simpa using h2)
  have hprime : p.Prime := Fact.out
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
  have hge : 2 ≤ p := hprime.two_le
  exact hp2 (le_antisymm hle hge)

private lemma prime_pow_eq_zero_galois {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    ((p ^ m : ℕ) : GaloisField p m) = 0 := by
  rw [CharP.cast_eq_zero_iff (GaloisField p m) p]
  exact dvd_pow_self p (by omega)

private lemma choose_q_sub_one_q_sub_three {p m : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hm : 2 ≤ m) (hq : 25 ≤ p ^ m) :
    (((p ^ m - 1).choose (p ^ m - 3) : ℕ) : GaloisField p m) = 1 := by
  set q := p ^ m
  have hsym : (q - 1).choose (q - 3) = (q - 1).choose 2 := by
    have h := Nat.choose_symm (show q - 3 ≤ q - 1 by omega)
    rw [show q - 1 - (q - 3) = 2 by omega] at h
    exact h.symm
  rw [hsym, Nat.choose_two_right]
  have h2mul : 2 * ((q - 1) * (q - 1 - 1) / 2) = (q - 1) * (q - 2) := by
    rw [show q - 1 - 1 = q - 2 by omega]
    have heven : 2 ∣ (q - 1) * (q - 2) := by
      rcases Nat.even_or_odd (q - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (q - 2), by nlinarith⟩
      · have hq2 : q - 2 = 2 * t := by omega
        exact ⟨(q - 1) * t, by rw [hq2]; ring⟩
    exact Nat.mul_div_cancel' heven
  have hcast : (2 : GaloisField p m) * (((q - 1) * (q - 1 - 1) / 2 : ℕ) : GaloisField p m) =
      ((q - 1 : ℕ) : GaloisField p m) * ((q - 2 : ℕ) : GaloisField p m) := by
    have hc := congrArg (Nat.cast : ℕ → GaloisField p m) h2mul
    simpa [Nat.cast_mul] using hc
  have hq0 : ((q : ℕ) : GaloisField p m) = 0 := prime_pow_eq_zero_galois (by omega)
  have hq1 : ((q - 1 : ℕ) : GaloisField p m) = -1 := by
    have h : ((q - 1 : ℕ) : GaloisField p m) + 1 = ((q : ℕ) : GaloisField p m) := by
      have hc := congrArg (Nat.cast : ℕ → GaloisField p m) (show q - 1 + 1 = q by omega)
      simpa [Nat.cast_add] using hc
    rw [hq0] at h
    exact eq_neg_of_add_eq_zero_left h
  have hq2 : ((q - 2 : ℕ) : GaloisField p m) = -2 := by
    have h : ((q - 2 : ℕ) : GaloisField p m) + 2 = ((q : ℕ) : GaloisField p m) := by
      have hc := congrArg (Nat.cast : ℕ → GaloisField p m) (show q - 2 + 2 = q by omega)
      simpa [Nat.cast_add] using hc
    rw [hq0] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [hq1, hq2] at hcast
  have h2ne : (2 : GaloisField p m) ≠ 0 := two_ne_zero_galois hp2
  apply mul_left_cancel₀ h2ne
  calc
    (2 : GaloisField p m) * (((q - 1) * (q - 1 - 1) / 2 : ℕ) : GaloisField p m)
        = (-1 : GaloisField p m) * (-2) := hcast
    _ = (2 : GaloisField p m) * 1 := by ring

private lemma hyperbola_contradiction {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (γ : F) (hγ : γ ≠ 0)
    (hu : ∀ x : F, ∃ u : F, u ≠ 0 ∧ u ^ 2 = x ^ 2 + γ) : False := by
  choose u hu_ne hu_sq using hu
  let S : Finset (F × F) := Finset.univ.filter fun r => r.2 ^ 2 - r.1 ^ 2 = γ
  have hmem_pos : ∀ x : F, (x, u x) ∈ S := fun x => by
    simp only [S, mem_filter, mem_univ, true_and]
    rw [hu_sq x]
    ring
  have hmem_neg : ∀ x : F, (x, -u x) ∈ S := fun x => by
    simp only [S, mem_filter, mem_univ, true_and]
    rw [neg_sq, hu_sq x]
    ring
  have hlow : 2 * Fintype.card F ≤ S.card := by
    let f : Fin 2 × F → F × F := fun t => if t.1 = 0 then (t.2, u t.2) else (t.2, -u t.2)
    have hf_maps : ∀ t ∈ (Finset.univ : Finset (Fin 2 × F)), f t ∈ S := fun t _ => by
      dsimp only [f]
      split_ifs
      · exact hmem_pos t.2
      · exact hmem_neg t.2
    have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin 2 × F)) := by
      intro a _ b _ hab
      dsimp only [f] at hab
      rcases a with ⟨i, x⟩
      rcases b with ⟨j, y⟩
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, if_true, if_false,
        one_ne_zero] at hab
      · rcases Prod.mk.inj hab with ⟨rfl, _⟩; rfl
      · rcases Prod.mk.inj hab with ⟨rfl, hux⟩
        have h2u : (2 : F) * u x = 0 := by
          calc
            (2 : F) * u x = u x + u x := by ring
            _ = u x + (-u x) := by nth_rw 2 [hux]
            _ = 0 := add_neg_cancel _
        exact absurd h2u (mul_ne_zero h2 (hu_ne x))
      · rcases Prod.mk.inj hab with ⟨rfl, hux⟩
        have h2u : (2 : F) * u x = 0 := by
          calc
            (2 : F) * u x = u x + u x := by ring
            _ = (-u x) + u x := by nth_rw 1 [← hux]
            _ = 0 := neg_add_cancel _
        exact absurd h2u (mul_ne_zero h2 (hu_ne x))
      · rcases Prod.mk.inj hab with ⟨rfl, _⟩; rfl
    have hcard := Finset.card_le_card_of_injOn f hf_maps hf_inj
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hcard
  have hhigh : S.card ≤ Fintype.card F - 1 := by
    let g : F × F → F := fun r => r.2 - r.1
    have hg_maps : ∀ r ∈ S, g r ∈ Finset.univ.erase (0 : F) := fun r hr => by
      simp only [S, mem_filter, mem_univ, true_and] at hr
      rw [mem_erase]
      refine ⟨?_, mem_univ _⟩
      intro h0
      have hfac : (r.2 - r.1) * (r.2 + r.1) = γ := by
        calc
          (r.2 - r.1) * (r.2 + r.1) = r.2 ^ 2 - r.1 ^ 2 := by ring
          _ = γ := hr
      have h0' : r.2 - r.1 = 0 := h0
      rw [h0', zero_mul] at hfac
      exact hγ hfac.symm
    have hg_inj : Set.InjOn g S := by
      intro r hr s hs hEq
      have hr' : r.2 ^ 2 - r.1 ^ 2 = γ := (mem_filter.mp hr).2
      have hs' : s.2 ^ 2 - s.1 ^ 2 = γ := (mem_filter.mp hs).2
      dsimp only [g] at hEq
      have hd_ne : r.2 - r.1 ≠ 0 := by
        intro h0
        have hfac : (r.2 - r.1) * (r.2 + r.1) = γ := by
          calc
            (r.2 - r.1) * (r.2 + r.1) = r.2 ^ 2 - r.1 ^ 2 := by ring
            _ = γ := hr'
        rw [h0, zero_mul] at hfac
        exact hγ hfac.symm
      have hsum : r.2 + r.1 = s.2 + s.1 := by
        apply mul_left_cancel₀ hd_ne
        calc
          (r.2 - r.1) * (r.2 + r.1) = r.2 ^ 2 - r.1 ^ 2 := by ring
          _ = γ := hr'
          _ = s.2 ^ 2 - s.1 ^ 2 := hs'.symm
          _ = (s.2 - s.1) * (s.2 + s.1) := by ring
          _ = (r.2 - r.1) * (s.2 + s.1) := by rw [hEq]
      have h2_2 : (2 : F) * r.2 = (2 : F) * s.2 := by
        calc
          (2 : F) * r.2 = (r.2 - r.1) + (r.2 + r.1) := by ring
          _ = (s.2 - s.1) + (s.2 + s.1) := by rw [hEq, hsum]
          _ = (2 : F) * s.2 := by ring
      have h2_1 : (2 : F) * r.1 = (2 : F) * s.1 := by
        calc
          (2 : F) * r.1 = (r.2 + r.1) - (r.2 - r.1) := by ring
          _ = (s.2 + s.1) - (s.2 - s.1) := by rw [hEq, hsum]
          _ = (2 : F) * s.1 := by ring
      exact Prod.ext (mul_left_cancel₀ h2 h2_1) (mul_left_cancel₀ h2 h2_2)
    have hcard := Finset.card_le_card_of_injOn g hg_maps hg_inj
    simpa [Finset.card_erase_of_mem, Finset.card_univ] using hcard
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  omega


theorem OMA.solution : OMA.R_self_orthogonal_mds_codes_length_q_plus_one_R2.H1 := by
  intro p m hp hp2 hm hq a v hv
  rintro ⟨C, horth, hmem⟩
  classical
  haveI : Finite (GaloisField p m) := Finite.of_equiv (Fin (p ^ m)) a
  letI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  let q := p ^ m
  set k := (q - 1) / 2 with hk_def
  have hprime : p.Prime := Fact.out
  have hp_odd : Odd p := hprime.odd_of_ne_two hp2
  have hq_odd : Odd q := hp_odd.pow
  have h2k : 2 * k = q - 1 := by
    rcases hq_odd with ⟨t, ht⟩
    omega
  have hk_ge : 12 ≤ k := by omega
  have hcardF : Fintype.card (GaloisField p m) = q :=
    (Fintype.card_eq_nat_card.trans (card_galoisField_eq (by omega)))
  let g : Fin k → Fin (q + 1) → GaloisField p m := fun r i =>
    if h : i.val < q then v i * (a ⟨i.val, h⟩) ^ r.val
    else if r.val + 1 = k then v i else 0
  let c : GaloisField p m → GaloisField p m := fun x =>
    (v (Fin.castSucc (a.symm x))) ^ 2
  let cInf : GaloisField p m := (v (Fin.last q)) ^ 2
  have hdot : ∀ r₁ r₂ : Fin k,
      (∑ x : GaloisField p m, c x * x ^ (r₁.val + r₂.val)) +
      (if r₁.val + 1 = k ∧ r₂.val + 1 = k then cInf else 0) = 0 := by
    intro r₁ r₂
    have h0 := horth (g r₁) (hmem r₁) (g r₂) (hmem r₂)
    rw [Fin.sum_univ_castSucc] at h0
    have hfin : (∑ i : Fin q, g r₁ i.castSucc * g r₂ i.castSucc) =
        ∑ x : GaloisField p m, c x * x ^ (r₁.val + r₂.val) := by
      have h1 : ∀ i : Fin q, g r₁ i.castSucc * g r₂ i.castSucc =
          (v i.castSucc) ^ 2 * (a i) ^ (r₁.val + r₂.val) := by
        intro i
        have hi : i.castSucc.val < q := i.isLt
        simp only [g, hi, dite_true]
        have hfin_eq : (⟨i.castSucc.val, hi⟩ : Fin q) = i := Fin.ext rfl
        rw [hfin_eq, pow_add]
        ring
      simp_rw [h1]
      rw [← Equiv.sum_comp a (fun x : GaloisField p m => c x * x ^ (r₁.val + r₂.val))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [c]
    have hlast : g r₁ (Fin.last q) * g r₂ (Fin.last q) =
        if r₁.val + 1 = k ∧ r₂.val + 1 = k then cInf else 0 := by
      have hlt : ¬ (Fin.last q).val < q := by simp
      simp only [g, hlt, dite_false, cInf]
      by_cases h1 : r₁.val + 1 = k <;> by_cases h2 : r₂.val + 1 = k <;> simp [h1, h2, sq]
    rw [hfin, hlast] at h0
    exact h0
  have hvanish : ∀ s : ℕ, s ≤ q - 4 →
      ∑ x : GaloisField p m, c x * x ^ s = 0 := by
    intro s hs
    let r1 : ℕ := min s (k - 1)
    let r2 : ℕ := s - r1
    have hr1 : r1 < k := by omega
    have hr2 : r2 < k := by omega
    have hsum_r : r1 + r2 = s := by omega
    have hnot : ¬ (r1 + 1 = k ∧ r2 + 1 = k) := by omega
    have hd := hdot ⟨r1, hr1⟩ ⟨r2, hr2⟩
    simpa [hsum_r, hnot] using hd
  have htop : ∑ x : GaloisField p m, c x * x ^ (q - 3) = -cInf := by
    have hd := hdot ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩
    have hsum_r : (k - 1) + (k - 1) = q - 3 := by omega
    have hk1 : k - 1 + 1 = k := by omega
    simp only [hsum_r, hk1, and_self, ite_true] at hd
    exact eq_neg_of_add_eq_zero_left hd
  -- Binomial expansion of c y = sum_x c x * (1 - (x - y)^(q-1))
  let S2 : GaloisField p m := ∑ x : GaloisField p m, c x * x ^ (q - 2)
  let S1 : GaloisField p m := ∑ x : GaloisField p m, c x * x ^ (q - 1)
  let α₁ : GaloisField p m := -((-1 : GaloisField p m) ^ 1 * (((q - 1).choose (q - 2) : ℕ) : GaloisField p m) * S2)
  let α₀ : GaloisField p m := -((-1 : GaloisField p m) ^ 0 * (((q - 1).choose (q - 1) : ℕ) : GaloisField p m) * S1)
  have hquad : ∀ y : GaloisField p m, c y = cInf * y ^ 2 + α₁ * y + α₀ := by
    intro y
    have hdelta : c y = ∑ x : GaloisField p m, c x * (1 - (x - y) ^ (q - 1)) := by
      symm
      rw [Finset.sum_eq_single y]
      · rw [sub_self, zero_pow (by omega), sub_zero, mul_one]
      · intro x _ hxy
        have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        have hpow : (x - y) ^ (q - 1) = 1 := by
          rw [← hcardF]
          exact FiniteField.pow_card_sub_one_eq_one (x - y) hne
        rw [hpow, sub_self, mul_zero]
      · intro hy
        exact absurd (mem_univ y) hy
    have hsub : ∑ x : GaloisField p m, c x * (1 - (x - y) ^ (q - 1)) =
        -(∑ x : GaloisField p m, c x * (x - y) ^ (q - 1)) := by
      have h0 : ∑ x : GaloisField p m, c x = 0 := by
        simpa using hvanish 0 (by omega)
      calc
        ∑ x : GaloisField p m, c x * (1 - (x - y) ^ (q - 1))
            = (∑ x : GaloisField p m, c x) - ∑ x : GaloisField p m, c x * (x - y) ^ (q - 1) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = -(∑ x : GaloisField p m, c x * (x - y) ^ (q - 1)) := by rw [h0, zero_sub]
    have hbin : ∑ x : GaloisField p m, c x * (x - y) ^ (q - 1) =
        ∑ j ∈ Finset.range q,
          ((-1 : GaloisField p m) ^ (q - 1 - j) * (((q - 1).choose j : ℕ) : GaloisField p m) *
            y ^ (q - 1 - j)) * (∑ x : GaloisField p m, c x * x ^ j) := by
      have hq_eq : q = (q - 1) + 1 := by omega
      have hstep : ∀ x : GaloisField p m,
          c x * (x - y) ^ (q - 1) =
            ∑ j ∈ Finset.range q,
              ((-1 : GaloisField p m) ^ (q - 1 - j) * (((q - 1).choose j : ℕ) : GaloisField p m) *
                y ^ (q - 1 - j)) * (c x * x ^ j) := by
        intro x
        rw [sub_eq_add_neg, add_pow, hq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_eq_neg_one_mul, mul_pow]
        ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    have hsplit : q = ((q - 3) + 1) + 1 + 1 := by omega
    rw [hdelta, hsub, hbin]
    have hrange : Finset.range q = Finset.range (((q - 3) + 1) + 1 + 1) := congrArg Finset.range hsplit
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow_zero : ∑ j ∈ Finset.range (q - 3),
        ((-1 : GaloisField p m) ^ (q - 1 - j) * (((q - 1).choose j : ℕ) : GaloisField p m) *
          y ^ (q - 1 - j)) * (∑ x : GaloisField p m, c x * x ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hvanish j (by omega), mul_zero]
    rw [hlow_zero, zero_add]
    have he1 : (q - 3) + 1 = q - 2 := by omega
    have he2 : (q - 3) + 1 + 1 = q - 1 := by omega
    have hd3 : q - 1 - (q - 3) = 2 := by omega
    have hd2 : q - 1 - (q - 2) = 1 := by omega
    have hd1 : q - 1 - (q - 1) = 0 := by omega
    rw [he1, he2, hd3, hd2, hd1, htop]
    have hch := choose_q_sub_one_q_sub_three hp2 hm hq
    rw [hch]
    dsimp only [α₁, α₀, S2, S1]
    ring
  -- Complete the square and invoke hyperbola_contradiction
  have h2ne : (2 : GaloisField p m) ≠ 0 := two_ne_zero_galois hp2
  let w : GaloisField p m := v (Fin.last q)
  have hw_ne : w ≠ 0 := hv (Fin.last q)
  have hcInf : cInf = w ^ 2 := rfl
  let β : GaloisField p m := α₁ / (2 * w ^ 2)
  let γ : GaloisField p m := α₀ / w ^ 2 - β ^ 2
  have hu_all : ∀ x : GaloisField p m, ∃ u : GaloisField p m, u ≠ 0 ∧ u ^ 2 = x ^ 2 + γ := by
    intro x
    let u : GaloisField p m := v (Fin.castSucc (a.symm (x - β))) / w
    refine ⟨u, div_ne_zero (hv _) hw_ne, ?_⟩
    have hq_val := hquad (x - β)
    have hcu : u ^ 2 = c (x - β) / w ^ 2 := by
      dsimp only [u, c]
      rw [div_pow]
    rw [hcu, hq_val, hcInf]
    dsimp only [β, γ]
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_ne
    field_simp [hw2, h2ne]
    ring
  have hγ_ne : γ ≠ 0 := by
    obtain ⟨u0, hu0_ne, hu0_sq⟩ := hu_all 0
    rw [zero_pow (by norm_num), zero_add] at hu0_sq
    rw [← hu0_sq]
    exact pow_ne_zero 2 hu0_ne
  exact hyperbola_contradiction h2ne γ hγ_ne hu_all


