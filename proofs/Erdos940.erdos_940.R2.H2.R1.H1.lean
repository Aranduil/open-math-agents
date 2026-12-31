import OMAReductions.R_Erdos940_erdos_940_R2_H2_R1
import Mathlib

-- Step Erdos940.erdos_940.R2.H2.R1.H1: hypothesis H1 of reduction Erdos940.erdos_940.R2.H2.R1
-- Credit: @PythonProgrammer77

open Filter Finset
open scoped Classical

namespace Erdos940H1Proof

private def Rep (r : ℕ) : ℕ → ℕ → Prop
  | 0, s => ∃ x : ℕ, 1 ≤ x ∧ s = x ^ r
  | m + 1, s => ∃ t x : ℕ, Rep r m t ∧ 1 ≤ x ∧ s = t * x ^ (r + m + 1)

private lemma rep_one (r : ℕ) : ∀ m : ℕ, Rep r m 1
  | 0 => ⟨1, le_rfl, (one_pow r).symm⟩
  | m + 1 => ⟨1, 1, rep_one r m, le_rfl, by simp⟩

private lemma rep_pos {r : ℕ} : ∀ {m s : ℕ}, Rep r m s → 1 ≤ s
  | 0, _, ⟨x, hx, rfl⟩ => Nat.one_le_pow r x hx
  | _ + 1, _, ⟨_, x, ht, hx, rfl⟩ => Nat.mul_pos (rep_pos ht) (Nat.one_le_pow _ x hx)

private lemma rep_mul {r : ℕ} : ∀ {m a b : ℕ}, Rep r m a → Rep r m b → Rep r m (a * b)
  | 0, _, _, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩ =>
    ⟨x * y, Nat.mul_pos hx hy, (mul_pow x y r).symm⟩
  | _ + 1, _, _, ⟨t₁, x₁, ht₁, hx₁, rfl⟩, ⟨t₂, x₂, ht₂, hx₂, rfl⟩ =>
    ⟨t₁ * t₂, x₁ * x₂, rep_mul ht₁ ht₂, Nat.mul_pos hx₁ hx₂, by rw [mul_pow]; ring⟩

private lemma rep_mono {r m n s : ℕ} (hmn : m ≤ n) (hs : Rep r m s) : Rep r n s := by
  induction n, hmn using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => exact ⟨s, 1, ih, le_rfl, by simp⟩

private lemma rep_prime_pow {r p v : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p) (hv : r ≤ v) :
    Rep r (r - 1) (p ^ v) := by
  let q := v / r
  let rem := v % r
  have hq : 1 ≤ q := Nat.div_pos hv hr
  have hrem_lt : rem < r := Nat.mod_lt v hr
  have hdiv : r * q + rem = v := Nat.div_add_mod v r
  by_cases h0 : rem = 0
  · have hv' : v = q * r := by rw [← hdiv, h0, add_zero, Nat.mul_comm]
    have hrep0 : Rep r 0 (p ^ v) := ⟨p ^ q, Nat.one_le_pow q p hp, by rw [hv', pow_mul]⟩
    exact rep_mono (Nat.zero_le _) hrep0
  · have hv' : v = (q - 1) * r + (r + rem) := by
      have : r * q = (q - 1) * r + r := by
        rw [Nat.mul_comm r q]
        have := Nat.sub_add_cancel hq
        nlinarith
      omega
    have hrep0 : Rep r 0 ((p ^ (q - 1)) ^ r) := ⟨p ^ (q - 1), Nat.one_le_pow _ p hp, rfl⟩
    have hrepm : Rep r (rem - 1) ((p ^ (q - 1)) ^ r) := rep_mono (Nat.zero_le _) hrep0
    have hrep_rem : Rep r rem (p ^ v) := by
      have heq : rem = (rem - 1) + 1 := by omega
      rw [heq]
      refine ⟨(p ^ (q - 1)) ^ r, p, hrepm, hp, ?_⟩
      rw [show r + (rem - 1) + 1 = r + rem by omega, ← pow_mul, ← pow_add, ← hv']
    exact rep_mono (by omega : rem ≤ r - 1) hrep_rem

private lemma rep_of_full {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hfull : r.Full s) :
    Rep r (r - 1) s := by
  have hs0 : s ≠ 0 := by omega
  have hprod : ∏ p ∈ s.factorization.support, p ^ (s.factorization p) = s :=
    Nat.prod_factorization_pow_eq_self hs0
  rw [← hprod]
  refine Finset.prod_induction (fun p => p ^ s.factorization p)
    (fun x => Rep r (r - 1) x)
    (fun _ _ ha hb => rep_mul ha hb) (rep_one r (r - 1)) ?_
  intro p hp
  have hp_mem : p ∈ s.primeFactors := by rwa [← Nat.support_factorization]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hdvd : p ^ r ∣ s := hfull p hp_mem
  have hle : r ≤ s.factorization p := (hp_prime.pow_dvd_iff_le_factorization hs0).mp hdvd
  exact rep_prime_pow hr hp_prime.one_le hle

private lemma card_rep_le (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    ∀ N : ℕ, (((Icc 1 N).filter (Rep r m)).card : ℝ) ≤
      (∑' x : ℕ, (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) ^ m *
        (N : ℝ) ^ (1 / (r : ℝ)) := by
  set S : ℝ := ∑' x : ℕ, (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hexp_gt : (1 : ℝ) < ((r : ℝ) + 1) / (r : ℝ) := by
    rw [one_lt_div hr_pos]
    linarith
  have hsumm : Summable (fun x : ℕ => (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr hexp_gt
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun x => by positivity
  induction m with
  | zero =>
    intro N
    rw [pow_zero, one_mul]
    have hsub : (Icc 1 N).filter (Rep r 0) ⊆ (Icc 1 (Nat.nthRoot r N)).image (fun x => x ^ r) := by
      intro s hs
      obtain ⟨hs_mem, x, hx1, rfl⟩ := mem_filter.mp hs
      have hle : x ^ r ≤ N := (mem_Icc.mp hs_mem).2
      have hx_le : x ≤ Nat.nthRoot r N := (Nat.le_nthRoot_iff (by omega)).mpr hle
      exact mem_image.mpr ⟨x, mem_Icc.mpr ⟨hx1, hx_le⟩, rfl⟩
    have hcard : ((Icc 1 N).filter (Rep r 0)).card ≤ Nat.nthRoot r N := by
      calc ((Icc 1 N).filter (Rep r 0)).card
          ≤ ((Icc 1 (Nat.nthRoot r N)).image (fun x => x ^ r)).card := card_le_card hsub
        _ ≤ (Icc 1 (Nat.nthRoot r N)).card := card_image_le
        _ = Nat.nthRoot r N := by simp
    have hpow : ((Nat.nthRoot r N : ℕ) : ℝ) ^ (r : ℝ) ≤ (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.le_nthRoot_iff (by omega)).mp le_rfl
    have hroot : ((Nat.nthRoot r N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / (r : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (r : ℝ))
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
      exact h1
    exact (Nat.cast_le.mpr hcard).trans hroot
  | succ m ih =>
    intro N
    have hsub : (Icc 1 N).filter (Rep r (m + 1)) ⊆
        (Icc 1 N).biUnion (fun x =>
          ((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).image
            (fun t => t * x ^ (r + m + 1))) := by
      intro s hs
      obtain ⟨hs_mem, t, x, ht, hx1, rfl⟩ := mem_filter.mp hs
      have hle : t * x ^ (r + m + 1) ≤ N := (mem_Icc.mp hs_mem).2
      have ht1 : 1 ≤ t := rep_pos ht
      have hxp_pos : 0 < x ^ (r + m + 1) := Nat.pow_pos (by omega)
      have hx_le : x ≤ N := by
        calc x ≤ x ^ (r + m + 1) := Nat.le_self_pow (by omega) x
          _ ≤ t * x ^ (r + m + 1) := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ N := hle
      have ht_le : t ≤ N / x ^ (r + m + 1) := (Nat.le_div_iff_mul_le hxp_pos).mpr hle
      exact mem_biUnion.mpr ⟨x, mem_Icc.mpr ⟨hx1, hx_le⟩,
        mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht1, ht_le⟩, ht⟩, rfl⟩⟩
    have hcard : ((Icc 1 N).filter (Rep r (m + 1))).card ≤
        ∑ x ∈ Icc 1 N, ((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).card := by
      calc ((Icc 1 N).filter (Rep r (m + 1))).card
          ≤ ((Icc 1 N).biUnion (fun x =>
              ((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).image
                (fun t => t * x ^ (r + m + 1)))).card := card_le_card hsub
        _ ≤ ∑ x ∈ Icc 1 N,
              (((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).image
                (fun t => t * x ^ (r + m + 1))).card := card_biUnion_le
        _ ≤ ∑ x ∈ Icc 1 N, ((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).card :=
            sum_le_sum fun _ _ => card_image_le
    have hstep1 : (((Icc 1 N).filter (Rep r (m + 1))).card : ℝ) ≤
        ∑ x ∈ Icc 1 N, (S ^ m * (N : ℝ) ^ (1 / (r : ℝ))) *
          ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
      calc (((Icc 1 N).filter (Rep r (m + 1))).card : ℝ)
          ≤ ∑ x ∈ Icc 1 N, (((Icc 1 (N / x ^ (r + m + 1))).filter (Rep r m)).card : ℝ) := by
            exact_mod_cast hcard
        _ ≤ ∑ x ∈ Icc 1 N, S ^ m * ((N / x ^ (r + m + 1) : ℕ) : ℝ) ^ (1 / (r : ℝ)) :=
            sum_le_sum fun x _ => ih (N / x ^ (r + m + 1))
        _ ≤ ∑ x ∈ Icc 1 N, (S ^ m * (N : ℝ) ^ (1 / (r : ℝ))) *
              ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
            apply sum_le_sum
            intro x hx
            have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (mem_Icc.mp hx).1
            have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := by linarith
            have hdiv_le : ((N / x ^ (r + m + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((x : ℝ) ^ (r + m + 1)) := by
              have h := Nat.cast_div_le (α := ℝ) (m := N) (n := x ^ (r + m + 1))
              simpa [Nat.cast_pow] using h
            have hrpow1 : ((N / x ^ (r + m + 1) : ℕ) : ℝ) ^ (1 / (r : ℝ)) ≤
                ((N : ℝ) / ((x : ℝ) ^ (r + m + 1))) ^ (1 / (r : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le (by positivity)
            have hrpow2 : ((N : ℝ) / ((x : ℝ) ^ (r + m + 1))) ^ (1 / (r : ℝ)) =
                (N : ℝ) ^ (1 / (r : ℝ)) *
                  ((1 : ℝ) / (x : ℝ) ^ (((r + m + 1 : ℕ) : ℝ) / (r : ℝ))) := by
              rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity),
                ← Real.rpow_natCast (x : ℝ) (r + m + 1),
                ← Real.rpow_mul hx_nonneg, mul_one_div, mul_one_div]
            have hexp_le : ((r : ℝ) + 1) / (r : ℝ) ≤ ((r + m + 1 : ℕ) : ℝ) / (r : ℝ) := by
              apply div_le_div_of_nonneg_right _ hr_pos.le
              push_cast
              linarith
            have hpow_ge : (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ)) ≤
                (x : ℝ) ^ (((r + m + 1 : ℕ) : ℝ) / (r : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
            have hinv_le : (1 : ℝ) / (x : ℝ) ^ (((r + m + 1 : ℕ) : ℝ) / (r : ℝ)) ≤
                (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) hpow_ge
            have hcomb : ((N / x ^ (r + m + 1) : ℕ) : ℝ) ^ (1 / (r : ℝ)) ≤
                (N : ℝ) ^ (1 / (r : ℝ)) * ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) := by
              calc ((N / x ^ (r + m + 1) : ℕ) : ℝ) ^ (1 / (r : ℝ))
                  ≤ (N : ℝ) ^ (1 / (r : ℝ)) *
                      ((1 : ℝ) / (x : ℝ) ^ (((r + m + 1 : ℕ) : ℝ) / (r : ℝ))) := by
                    rw [← hrpow2]; exact hrpow1
                _ ≤ (N : ℝ) ^ (1 / (r : ℝ)) *
                      ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) :=
                    mul_le_mul_of_nonneg_left hinv_le (by positivity)
            calc S ^ m * ((N / x ^ (r + m + 1) : ℕ) : ℝ) ^ (1 / (r : ℝ))
                ≤ S ^ m * ((N : ℝ) ^ (1 / (r : ℝ)) *
                    ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hcomb (pow_nonneg hS_nonneg m)
              _ = (S ^ m * (N : ℝ) ^ (1 / (r : ℝ))) *
                    ((1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))) := by ring
    calc (((Icc 1 N).filter (Rep r (m + 1))).card : ℝ)
        ≤ (S ^ m * (N : ℝ) ^ (1 / (r : ℝ))) *
            ∑ x ∈ Icc 1 N, (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ)) := by
          rw [mul_sum]; exact hstep1
      _ ≤ (S ^ m * (N : ℝ) ^ (1 / (r : ℝ))) * S :=
          mul_le_mul_of_nonneg_left
            (hsumm.sum_le_tsum (Icc 1 N) (fun x _ => by positivity))
            (by positivity)
      _ = S ^ (m + 1) * (N : ℝ) ^ (1 / (r : ℝ)) := by rw [pow_succ]; ring

private lemma full_card_bound (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℕ, ∀ N : ℕ, 1 ≤ N →
      ((range N).filter (fun s => r.Full s)).card ≤ M * Nat.nthRoot r N := by
  set S : ℝ := ∑' x : ℕ, (1 : ℝ) / (x : ℝ) ^ (((r : ℝ) + 1) / (r : ℝ))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun x => by positivity
  refine ⟨2 * (Nat.ceil (S ^ (r - 1)) + 1), fun N hN => ?_⟩
  let F := (range N).filter (fun s => r.Full s)
  have hsub : F ⊆ insert 0 ((Icc 1 N).filter (Rep r (r - 1))) := by
    intro s hs
    obtain ⟨hsN, hfull⟩ := mem_filter.mp hs
    have hs_lt : s < N := mem_range.mp hsN
    by_cases hs0 : s = 0
    · subst hs0; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hs_lt.le⟩, rep_of_full hr (by omega) hfull⟩)
  have hcard_le : F.card ≤ 1 + ((Icc 1 N).filter (Rep r (r - 1))).card := by
    calc F.card ≤ (insert 0 ((Icc 1 N).filter (Rep r (r - 1)))).card := card_le_card hsub
      _ ≤ ((Icc 1 N).filter (Rep r (r - 1))).card + 1 := card_insert_le _ _
      _ = 1 + ((Icc 1 N).filter (Rep r (r - 1))).card := Nat.add_comm _ _
  have ha1 : 1 ≤ Nat.nthRoot r N := (Nat.le_nthRoot_iff (by omega)).mpr (by simpa using hN)
  have hN_lt : N < (Nat.nthRoot r N + 1) ^ r := by
    by_contra h
    push Not at h
    have := (Nat.le_nthRoot_iff (by omega)).mpr h
    omega
  have hN_rpow : (N : ℝ) ^ (1 / (r : ℝ)) ≤ ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((Nat.nthRoot r N + 1 : ℕ) : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hN_lt.le
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity : 0 ≤ 1 / (r : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
    exact h1
  have hreal : (F.card : ℝ) ≤ (2 * (Nat.ceil (S ^ (r - 1)) + 1) * Nat.nthRoot r N : ℕ) := by
    have hrep := card_rep_le r hr (r - 1) N
    have hceil : S ^ (r - 1) ≤ (Nat.ceil (S ^ (r - 1)) : ℝ) := Nat.le_ceil _
    have h1 : (F.card : ℝ) ≤ 1 + S ^ (r - 1) * ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := by
      calc (F.card : ℝ)
          ≤ 1 + (((Icc 1 N).filter (Rep r (r - 1))).card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ 1 + S ^ (r - 1) * (N : ℝ) ^ (1 / (r : ℝ)) := by linarith
        _ ≤ 1 + S ^ (r - 1) * ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := by
            gcongr
    have h2 : 1 + S ^ (r - 1) * ((Nat.nthRoot r N + 1 : ℕ) : ℝ) ≤
        ((Nat.ceil (S ^ (r - 1)) + 1 : ℕ) : ℝ) * ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := by
      have ha1r : (1 : ℝ) ≤ ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.nthRoot r N + 1)
      push_cast
      nlinarith
    have h3 : ((Nat.nthRoot r N + 1 : ℕ) : ℝ) ≤ (2 * Nat.nthRoot r N : ℕ) := by
      exact_mod_cast (by omega : Nat.nthRoot r N + 1 ≤ 2 * Nat.nthRoot r N)
    calc (F.card : ℝ)
        ≤ ((Nat.ceil (S ^ (r - 1)) + 1 : ℕ) : ℝ) * ((Nat.nthRoot r N + 1 : ℕ) : ℝ) := h1.trans h2
      _ ≤ ((Nat.ceil (S ^ (r - 1)) + 1 : ℕ) : ℝ) * (2 * Nat.nthRoot r N : ℕ) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = (2 * (Nat.ceil (S ^ (r - 1)) + 1) * Nat.nthRoot r N : ℕ) := by push_cast; ring
  exact_mod_cast hreal

private lemma range_sum_getD (L : List ℕ) :
    (∑ i ∈ range L.length, L.getD i 0) = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ih]

private lemma multiset_to_fin_sum {F : Finset ℕ} (h0 : 0 ∈ F) {k : ℕ}
    (S : Multiset ℕ) (hk : S.card ≤ k) (hmem : ∀ s ∈ S, s ∈ F) :
    ∃ f : Fin k → ℕ, (∀ i, f i ∈ F) ∧ ∑ i, f i = S.sum := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep S
  change (L : Multiset ℕ) = S at hL
  subst hL
  have hlen : L.length ≤ k := hk
  refine ⟨fun i => L.getD i.val 0, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases h : i.val < L.length
    · rw [List.getD_eq_getElem L 0 h]
      exact hmem _ (Multiset.mem_coe.mpr (List.getElem_mem h))
    · rw [List.getD_eq_default L 0 (by omega)]
      exact h0
  · rw [Multiset.sum_coe, ← range_sum_getD L]
    have h1 : (∑ i : Fin k, L.getD i.val 0) = ∑ i ∈ range k, L.getD i 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
    have h2 : (∑ i ∈ range L.length, L.getD i 0) = ∑ i ∈ range k, L.getD i 0 := by
      refine Finset.sum_subset (range_mono hlen) ?_
      intro i _ hi
      have : L.length ≤ i := by simpa [mem_range] using hi
      exact List.getD_eq_default L 0 this
    rw [h1, ← h2]

end Erdos940H1Proof

theorem OMA.solution : OMA.R_Erdos940_erdos_940_R2_H2_R1.H1 := by
  intro r hr
  obtain ⟨M, hM⟩ := Erdos940H1Proof.full_card_bound r (by omega)
  refine ⟨2 * M ^ (r - 1), ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  let F := (range N).filter (fun s => r.Full s)
  let E := (range N).filter fun n => ∃ S : Multiset ℕ,
    S.card ≤ r ∧ (∀ s ∈ S, r.Full s) ∧ n = S.sum ∧
    ¬ (S.card = r ∧ S.Nodup ∧ 0 ∉ S)
  have h0F : 0 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.Full.zero_right r⟩
  let A₁ := (Fintype.piFinset (fun _ : Fin (r - 1) => F)).image (fun f => ∑ i, f i)
  let A₂ := (F ×ˢ Fintype.piFinset (fun _ : Fin (r - 2) => F)).image
    (fun p => 2 * p.1 + ∑ i, p.2 i)
  have hsub : E ⊆ A₁ ∪ A₂ := by
    intro n hn
    obtain ⟨hnN, S, hcard, hfull, rfl, hnot⟩ := mem_filter.mp hn
    have hsum_lt : S.sum < N := mem_range.mp hnN
    have hmemF : ∀ s ∈ S, s ∈ F := by
      intro s hs
      have hs_le : s ≤ S.sum := Multiset.le_sum_of_mem hs
      exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hs_le hsum_lt), hfull s hs⟩
    by_cases hcard_lt : S.card < r
    · obtain ⟨f, hf, hsum⟩ := Erdos940H1Proof.multiset_to_fin_sum h0F (k := r - 1) S (by omega) hmemF
      refine mem_union_left _ (mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, hsum⟩)
    · have hcard_eq : S.card = r := by omega
      by_cases hzero : (0 : ℕ) ∈ S
      · let S' := S.erase 0
        have hS'_card : S'.card ≤ r - 1 := by
          have hc := Multiset.card_erase_of_mem hzero
          change S'.card = S.card - 1 at hc
          omega
        have hS'_sum : S'.sum = S.sum := by
          have hadd := Multiset.cons_erase hzero
          have := congrArg Multiset.sum hadd
          simpa [S'] using this
        have hS'_mem : ∀ s ∈ S', s ∈ F := fun s hs => hmemF s (Multiset.mem_of_mem_erase hs)
        obtain ⟨f, hf, hsum⟩ := Erdos940H1Proof.multiset_to_fin_sum h0F (k := r - 1) S' hS'_card hS'_mem
        refine mem_union_left _ (mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr hf, hsum.trans hS'_sum⟩)
      · have hnot_nodup : ¬ S.Nodup := fun hnd => hnot ⟨hcard_eq, hnd, hzero⟩
        rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
        push Not at hnot_nodup
        obtain ⟨t, ht_cnt⟩ := hnot_nodup
        have ht1 : t ∈ S := Multiset.count_pos.mp (by omega)
        let S₁ := S.erase t
        have ht2 : t ∈ S₁ := by
          rw [← Multiset.count_pos, Multiset.count_erase_self]
          omega
        let S₂ := S₁.erase t
        have hS₂_card : S₂.card ≤ r - 2 := by
          have hc1 := Multiset.card_erase_of_mem ht1
          have hc2 := Multiset.card_erase_of_mem ht2
          change S₁.card = S.card - 1 at hc1
          change S₂.card = S₁.card - 1 at hc2
          omega
        have hS₂_sum : 2 * t + S₂.sum = S.sum := by
          have h1 := congrArg Multiset.sum (Multiset.cons_erase ht1)
          have h2 := congrArg Multiset.sum (Multiset.cons_erase ht2)
          simp only [Multiset.sum_cons] at h1 h2
          change t + S₁.sum = S.sum at h1
          change t + S₂.sum = S₁.sum at h2
          omega
        have hS₂_mem : ∀ s ∈ S₂, s ∈ F := fun s hs =>
          hmemF s (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hs))
        obtain ⟨f, hf, hsum⟩ := Erdos940H1Proof.multiset_to_fin_sum h0F (k := r - 2) S₂ hS₂_card hS₂_mem
        refine mem_union_right _ (mem_image.mpr ⟨(t, f),
          mem_product.mpr ⟨hmemF t ht1, Fintype.mem_piFinset.mpr hf⟩, ?_⟩)
        dsimp only
        omega
  have hA₁ : A₁.card ≤ F.card ^ (r - 1) := by
    calc A₁.card ≤ (Fintype.piFinset (fun _ : Fin (r - 1) => F)).card := card_image_le
      _ = F.card ^ (r - 1) := by simp [Fintype.card_piFinset]
  have hA₂ : A₂.card ≤ F.card ^ (r - 1) := by
    calc A₂.card ≤ (F ×ˢ Fintype.piFinset (fun _ : Fin (r - 2) => F)).card := card_image_le
      _ = F.card * F.card ^ (r - 2) := by simp [Fintype.card_piFinset]
      _ = F.card ^ (r - 1) := by
          rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]
  have hE_le : E.card ≤ 2 * F.card ^ (r - 1) := by
    calc E.card ≤ (A₁ ∪ A₂).card := card_le_card hsub
      _ ≤ A₁.card + A₂.card := card_union_le _ _
      _ ≤ F.card ^ (r - 1) + F.card ^ (r - 1) := Nat.add_le_add hA₁ hA₂
      _ = 2 * F.card ^ (r - 1) := by ring
  have hF_le : F.card ≤ M * Nat.nthRoot r N := hM N hN
  have ha_pos : 0 < Nat.nthRoot r N := (Nat.le_nthRoot_iff (by omega)).mpr (by simpa using hN)
  have ha_pow : (Nat.nthRoot r N) ^ r ≤ N := (Nat.le_nthRoot_iff (by omega)).mp le_rfl
  have ha_div : (Nat.nthRoot r N) ^ (r - 1) ≤ N / Nat.nthRoot r N := by
    refine (Nat.le_div_iff_mul_le ha_pos).mpr ?_
    rwa [← pow_succ, show r - 1 + 1 = r by omega]
  calc E.card ≤ 2 * F.card ^ (r - 1) := hE_le
    _ ≤ 2 * (M * Nat.nthRoot r N) ^ (r - 1) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hF_le _)
    _ = 2 * M ^ (r - 1) * (Nat.nthRoot r N) ^ (r - 1) := by rw [mul_pow, mul_assoc]
    _ ≤ 2 * M ^ (r - 1) * (N / Nat.nthRoot r N) := Nat.mul_le_mul_left _ ha_div
    _ ≤ 2 * M ^ (r - 1) * (N / Nat.nthRoot r N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
