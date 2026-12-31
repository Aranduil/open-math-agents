import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The symmetric Theta(8) case of the prism Cayley graph split, proved using the existing embedding and a swap of the two rails. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Subcase (a): ord(ā) >= 5 and b̄ ∉ ⟨ā⟩ in the abelianization A = Q ⧸ commutator Q.
-- Also covers ord(b̄) >= 5 and ā ∉ ⟨b̄⟩ by swapping the two rails.
-- Constructs a 23-vertex Theta(8) (l = 3, θ = true) directly in the prism Cayley graph on Bool × A.

open scoped Classical commutatorElement

namespace Erdos64PrismH1

private def u0 : Bool → Bool × Fin 5 × Fin 3
  | false => (false, 1, 0)
  | true  => (false, 3, 2)

private def w0 : Fin 3 → ℕ → Bool × Fin 5 × Fin 3
  | 0, 0 => (false, 1, 0)
  | 0, 1 => (true,  1, 0)
  | 0, 2 => (true,  1, 1)
  | 0, 3 => (false, 1, 1)
  | 0, 4 => (false, 2, 1)
  | 0, 5 => (false, 3, 1)
  | 0, 6 => (true,  3, 1)
  | 0, 7 => (true,  3, 2)
  | 0, _ => (false, 3, 2)
  | 1, 0 => (false, 1, 0)
  | 1, 1 => (false, 2, 0)
  | 1, 2 => (false, 3, 0)
  | 1, 3 => (false, 4, 0)
  | 1, 4 => (true,  4, 0)
  | 1, 5 => (true,  4, 1)
  | 1, 6 => (true,  4, 2)
  | 1, 7 => (false, 4, 2)
  | 1, _ => (false, 3, 2)
  | 2, 0 => (false, 1, 0)
  | 2, 1 => (false, 0, 0)
  | 2, 2 => (true,  0, 0)
  | 2, 3 => (true,  0, 1)
  | 2, 4 => (true,  0, 2)
  | 2, 5 => (false, 0, 2)
  | 2, 6 => (false, 1, 2)
  | 2, 7 => (false, 2, 2)
  | 2, _ => (false, 3, 2)

private def adj0 (u v : Bool × Fin 5 × Fin 3) : Bool :=
  (u.1 != v.1 && u.2 == v.2) ||
  (u.1 == false && v.1 == false && u.2.2 == v.2.2 && (v.2.1.val == u.2.1.val + 1 || u.2.1.val == v.2.1.val + 1)) ||
  (u.1 == true  && v.1 == true  && u.2.1 == v.2.1 && (v.2.2.val == u.2.2.val + 1 || u.2.2.val == v.2.2.val + 1))

private lemma u0_inj : Function.Injective u0 := by
  intro a b h; cases a <;> cases b <;> simp [u0] at h ⊢

private lemma w0_start : ∀ e : Fin 3, w0 e 0 = u0 (![false, false, false] e) := by decide
private lemma w0_end : ∀ e : Fin 3, w0 e 8 = u0 (![true, true, true] e) := by decide
private lemma w0_adj : ∀ (e : Fin 3) (i : Fin 8), adj0 (w0 e i.val) (w0 e (i.val + 1)) = true := by decide
private lemma w0_ne_u0 : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val → ∀ c : Bool, w0 e i.val ≠ u0 c := by decide
private lemma w0_inj : ∀ (e : Fin 3) (i : Fin 8), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 8), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j := by decide

end Erdos64PrismH1

private abbrev Erdos64PrismH1.Goal (Q : Type) [Group Q] (a b : Q) : Prop :=
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A)
        (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧
      Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧
      (∀ e, W e (2 ^ l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2 ^ l →
        (SimpleGraph.fromRel (fun u v : Bool × A =>
          (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
          (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj
          (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2 ^ l → ∀ d j, 0 < j → j < 2 ^ l →
        W e i = W d j → e = d ∧ i = j)

private theorem Erdos64PrismH1.swap_rails
    (Q : Type) [Group Q] (a b : Q)
    (h : Erdos64PrismH1.Goal Q b a) : Erdos64PrismH1.Goal Q a b := by
  obtain ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl2, hl5, hcard,
    hU, hstart, hend, hadj, hWU, hWW⟩ := h
  let swap : Bool × A → Bool × A := fun p => (!p.1, p.2)
  have hinv : Function.LeftInverse swap swap := by
    rintro ⟨s, g⟩
    cases s <;> rfl
  have hswap : Function.Injective swap := hinv.injective
  have hrel : ∀ u v : Bool × A,
      ((u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f a else f b) * u.2)) →
      (((swap u).1 = false ∧ (swap v).1 = true ∧ (swap v).2 = (swap u).2) ∨
        ((swap u).1 = (swap v).1 ∧
          (swap v).2 = (if (swap u).1 then f b else f a) * (swap u).2)) ∨
      (((swap v).1 = false ∧ (swap u).1 = true ∧ (swap u).2 = (swap v).2) ∨
        ((swap v).1 = (swap u).1 ∧
          (swap u).2 = (if (swap v).1 then f b else f a) * (swap v).2)) := by
    rintro ⟨su, gu⟩ ⟨sv, gv⟩ hr
    rcases hr with ⟨hsu, hsv, hg⟩ | ⟨hs, hg⟩
    · dsimp only at hsu hsv hg
      subst hsu; subst hsv
      right; left
      exact ⟨rfl, rfl, hg.symm⟩
    · dsimp only at hs hg
      subst sv
      left; right
      cases su <;> exact ⟨rfl, hg⟩
  refine ⟨A, instG, instF, f, l, θ, fun c => swap (U c), fun e i => swap (W e i),
    hsurj, hl2, hl5, hcard, hswap.comp hU, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; exact congrArg swap (hstart e)
  · intro e; exact congrArg swap (hend e)
  · intro e i hi
    have he := hadj e i hi
    rcases he with ⟨hne, hr | hr⟩
    · exact ⟨fun hh => hne (hswap hh), hrel _ _ hr⟩
    · refine ⟨fun hh => hne (hswap hh), ?_⟩
      exact (hrel _ _ hr).symm
  · intro e i hi1 hi2 c hh
    exact hWU e i hi1 hi2 c (hswap hh)
  · intro e i hi1 hi2 d j hj1 hj2 hh
    exact hWW e i hi1 hi2 d j hj1 hj2 (hswap hh)

private theorem Erdos64PrismH1.theta
    (Q : Type) [Group Q] [Fintype Q] (a b : Q)
    (hodd : Odd (Nat.card Q))
    (hx5 : 5 ≤ orderOf (QuotientGroup.mk' (commutator Q) a))
    (hy : QuotientGroup.mk' (commutator Q) b ∉ Subgroup.zpowers (QuotientGroup.mk' (commutator Q) a)) :
    Erdos64PrismH1.Goal Q a b := by
  let A := Q ⧸ commutator Q
  let _instF : Fintype A := Fintype.ofFinite A
  let q : Q →* A := QuotientGroup.mk' (commutator Q)
  set x : A := q a
  set y : A := q b
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (commutator Q)
  have hcomm : ∀ u v : A, u * v = v * u := by
    intro u v
    obtain ⟨g, rfl⟩ := hsurj u
    obtain ⟨h, rfl⟩ := hsurj v
    have hmem : g * h * g⁻¹ * h⁻¹ ∈ commutator Q := by
      change ⁅g, h⁆ ∈ commutator Q
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have h1 : q (g * h * g⁻¹ * h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    simp only [map_mul, map_inv] at h1
    apply eq_of_mul_inv_eq_one
    rw [mul_inv_rev, ← mul_assoc]
    exact h1
  have hcardA_dvd : Nat.card A ∣ Nat.card Q := by
    have hmul := Subgroup.card_mul_index (commutator Q)
    rw [Subgroup.index_eq_card] at hmul
    exact ⟨Nat.card (commutator Q), by rw [mul_comm]; exact hmul.symm⟩
  have hoddA : Odd (Nat.card A) := Odd.of_dvd_nat hodd hcardA_dvd
  have hodd_y : Odd (orderOf y) := Odd.of_dvd_nat hoddA (orderOf_dvd_natCard y)
  have hy2 : y ^ 2 ∉ Subgroup.zpowers x := by
    intro hy2_mem
    obtain ⟨m, hm⟩ := hodd_y
    have hpow : (y ^ 2) ^ (m + 1) ∈ Subgroup.zpowers x := Subgroup.pow_mem _ hy2_mem (m + 1)
    have heq : (y ^ 2) ^ (m + 1) = y := by
      rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, ← hm, pow_orderOf_eq_one, one_mul]
    rw [heq] at hpow
    exact hy hpow
  have hx_ne1 : x ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hx5; omega
  have hy_ne1 : y ≠ 1 := by
    intro h1; rw [h1] at hy; exact hy (Subgroup.one_mem _)
  let φ : Bool × Fin 5 × Fin 3 → Bool × A := fun p => (p.1, x ^ p.2.1.val * y ^ p.2.2.val)
  have hφ : Function.Injective φ := by
    rintro ⟨s1, i1, j1⟩ ⟨s2, i2, j2⟩ h
    have hs : s1 = s2 := congrArg Prod.fst h
    have hxy : x ^ i1.val * y ^ j1.val = x ^ i2.val * y ^ j2.val := congrArg Prod.snd h
    have hj : j1 = j2 := by
      by_contra hne
      have hval_ne : j1.val ≠ j2.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hsub : j2.val = j1.val + (j2.val - j1.val) := by omega
        rw [hsub, pow_add] at hxy
        have hxy' : x ^ i1.val * y ^ j1.val = (y ^ (j2.val - j1.val) * x ^ i2.val) * y ^ j1.val := by
          calc x ^ i1.val * y ^ j1.val
              = x ^ i2.val * (y ^ j1.val * y ^ (j2.val - j1.val)) := hxy
            _ = x ^ i2.val * (y ^ (j2.val - j1.val) * y ^ j1.val) := by rw [hcomm (y ^ j1.val)]
            _ = (x ^ i2.val * y ^ (j2.val - j1.val)) * y ^ j1.val := by rw [mul_assoc]
            _ = (y ^ (j2.val - j1.val) * x ^ i2.val) * y ^ j1.val := by rw [hcomm (x ^ i2.val)]
        have hcan : x ^ i1.val = y ^ (j2.val - j1.val) * x ^ i2.val := mul_right_cancel hxy'
        have hyd : y ^ (j2.val - j1.val) = x ^ i1.val * (x ^ i2.val)⁻¹ := by
          rw [hcan, mul_inv_cancel_right]
        have hmem : y ^ (j2.val - j1.val) ∈ Subgroup.zpowers x := by
          rw [hyd]
          exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        have hd : j2.val - j1.val = 1 ∨ j2.val - j1.val = 2 := by omega
        rcases hd with hd1 | hd2
        · rw [hd1, pow_one] at hmem; exact hy hmem
        · rw [hd2] at hmem; exact hy2 hmem
      · have hsub : j1.val = j2.val + (j1.val - j2.val) := by omega
        rw [hsub, pow_add] at hxy
        have hxy' : (y ^ (j1.val - j2.val) * x ^ i1.val) * y ^ j2.val = x ^ i2.val * y ^ j2.val := by
          calc (y ^ (j1.val - j2.val) * x ^ i1.val) * y ^ j2.val
              = (x ^ i1.val * y ^ (j1.val - j2.val)) * y ^ j2.val := by rw [hcomm (y ^ (j1.val - j2.val))]
            _ = x ^ i1.val * (y ^ (j1.val - j2.val) * y ^ j2.val) := by rw [mul_assoc]
            _ = x ^ i1.val * (y ^ j2.val * y ^ (j1.val - j2.val)) := by rw [hcomm (y ^ (j1.val - j2.val))]
            _ = x ^ i2.val * y ^ j2.val := hxy
        have hcan : y ^ (j1.val - j2.val) * x ^ i1.val = x ^ i2.val := mul_right_cancel hxy'
        have hyd : y ^ (j1.val - j2.val) = x ^ i2.val * (x ^ i1.val)⁻¹ := by
          rw [← hcan, mul_inv_cancel_right]
        have hmem : y ^ (j1.val - j2.val) ∈ Subgroup.zpowers x := by
          rw [hyd]
          exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
            (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
        have hd : j1.val - j2.val = 1 ∨ j1.val - j2.val = 2 := by omega
        rcases hd with hd1 | hd2
        · rw [hd1, pow_one] at hmem; exact hy hmem
        · rw [hd2] at hmem; exact hy2 hmem
    subst hs; subst hj
    have hxi : x ^ i1.val = x ^ i2.val := mul_right_cancel hxy
    have hi : i1 = i2 := by
      by_contra hne
      have hval_ne : i1.val ≠ i2.val := fun hv => hne (Fin.ext hv)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 : x ^ (i2.val - i1.val) = 1 := by
          have hsub : i2.val = i1.val + (i2.val - i1.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.symm.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have h1 : x ^ (i1.val - i2.val) = 1 := by
          have hsub : i1.val = i2.val + (i1.val - i2.val) := by omega
          rw [hsub, pow_add] at hxi
          exact mul_left_cancel (hxi.trans (mul_one _).symm)
        have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hz := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    subst hi; rfl
  let G := SimpleGraph.fromRel (fun u v : Bool × A =>
    (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
    (u.1 = v.1 ∧ v.2 = (if u.1 then y else x) * u.2))
  have hadj_v : ∀ g : A, G.Adj (false, g) (true, g) := fun g => ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hadj_x : ∀ g : A, G.Adj (false, g) (false, x * g) := fun g =>
    ⟨fun h => hx_ne1 (by simpa using (congrArg Prod.snd h).symm), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_y : ∀ g : A, G.Adj (true, g) (true, y * g) := fun g =>
    ⟨fun h => hy_ne1 (by simpa using (congrArg Prod.snd h).symm), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hstep_x : ∀ (i j : ℕ), x ^ (i + 1) * y ^ j = x * (x ^ i * y ^ j) := by
    intro i j; rw [pow_succ', mul_assoc]
  have hstep_y : ∀ (i j : ℕ), x ^ i * y ^ (j + 1) = y * (x ^ i * y ^ j) := by
    intro i j; rw [pow_succ', ← mul_assoc, hcomm (x ^ i) y, mul_assoc]
  have hφ_adj : ∀ u v : Bool × Fin 5 × Fin 3, Erdos64PrismH1.adj0 u v = true → G.Adj (φ u) (φ v) := by
    rintro ⟨s1, i1, j1⟩ ⟨s2, i2, j2⟩ h
    simp only [Erdos64PrismH1.adj0, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with (⟨hs, hij⟩ | ⟨⟨⟨hs1, hs2⟩, hj⟩, hi⟩) | ⟨⟨⟨hs1, hs2⟩, hi⟩, hj⟩
    · cases hij
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · exact hadj_v _
      · exact (hadj_v _).symm
      · exact absurd rfl hs
    · subst hs1; subst hs2; subst hj
      rcases hi with h1 | h2
      · dsimp only [φ]; rw [h1, hstep_x]; exact hadj_x _
      · dsimp only [φ]; rw [h2, hstep_x]; exact (hadj_x _).symm
    · subst hs1; subst hs2; subst hi
      rcases hj with h1 | h2
      · dsimp only [φ]; rw [h1, hstep_y]; exact hadj_y _
      · dsimp only [φ]; rw [h2, hstep_y]; exact (hadj_y _).symm
  refine ⟨A, inferInstance, _instF, q, 3, true,
    fun c => φ (Erdos64PrismH1.u0 c),
    fun e i => φ (Erdos64PrismH1.w0 e i),
    hsurj, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp Erdos64PrismH1.u0_inj
  · intro e; exact congrArg φ (Erdos64PrismH1.w0_start e)
  · intro e; exact congrArg φ (Erdos64PrismH1.w0_end e)
  · intro e i hi; exact hφ_adj _ _ (Erdos64PrismH1.w0_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 c h; exact Erdos64PrismH1.w0_ne_u0 e ⟨i, hi2⟩ hi1 c (hφ h)
  · intro e i hi1 hi2 d j hj1 hj2 h
    have ⟨he, hij⟩ := Erdos64PrismH1.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hφ h)
    exact ⟨he, congrArg Fin.val hij⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Q _ _ a b _ hodd _ _ _ hcase
  rcases hcase with ⟨hx5, hy⟩ | ⟨hy5, hx⟩
  · exact Erdos64PrismH1.theta Q a b hodd hx5 hy
  · exact Erdos64PrismH1.swap_rails Q a b (Erdos64PrismH1.theta Q b a hodd hy5 hx)
