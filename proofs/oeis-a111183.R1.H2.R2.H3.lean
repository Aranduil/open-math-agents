import OMAReductions.R_oeis_a111183_R1_H2_R2
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `oeis-a111183.R1.H2.R2.H3` via Brun's pure sieve with dyadic cutoff.
For odd `h`, no prime `p ≥ 3` has `p + h` prime, so the count is zero.
For even `h` (`0 < h < 2k`), let `Q` be the primes in `(2k, 2^m]` where
`L = Nat.log 2 N`, `T = Nat.log 2 L`, `m = L / (100 * T)`, and `r = 15 * T`.
We combine:
1. Exact Bonferroni upper bound `1_{m=0} ≤ ∑_{j=0}^{2r} (-1)^j C(m, j)`,
2. Exact Chinese Remainder count `3^|S|` per period `M = ∏_{q ∈ S} q`,
3. Dyadic Chebyshev Mertens upper bound `∑_{p ≤ 2^m} 1/p ≤ 5 + 2 T` (giving the Chernoff
   tail bound `2^{-(2r+1)} exp(6 ∑ 1/q)`), and
4. Euler-product Mertens lower bound `1 + m/2 ≤ exp(2 + ∑_{p ≤ 2^m} 1/p)` (giving the
   main product bound `exp(-3 ∑_{q ∈ Q} 1/q) ≤ exp(6k+6) / (1 + m/2)^3`).
-/

namespace OMA.P_oeis_a111183_R1_H2_R2_H3

open Finset Real
open scoped BigOperators

private lemma alt_sum_choose (m K : ℕ) :
    ∑ j ∈ Finset.range (K + 1), (-1 : ℝ) ^ j * ((m + 1).choose j : ℝ) =
      (-1 : ℝ) ^ K * (m.choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma bonferroni_le (m r : ℕ) :
    (if m = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) := by
  cases m with
  | zero =>
    rw [if_pos rfl]
    have hsum : ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
        simp
      · intro h0
        exact (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
    linarith
  | succ m =>
    rw [if_neg (Nat.succ_ne_zero m), alt_sum_choose m (2 * r)]
    have hev : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    rw [hev, one_mul]
    exact Nat.cast_nonneg _

private lemma single_prime_roots {k h q : ℕ} (hh : 0 < h) (hhk : h < 2 * k)
    (hq : q.Prime) (hkq : 2 * k < q) :
    ((Finset.range q).filter (fun p => q ∣ p * (p + h) * (p + 2 * k))).card = 3 := by
  have heq : (Finset.range q).filter (fun p => q ∣ p * (p + h) * (p + 2 * k)) =
      {0, q - h, q - 2 * k} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hpq, hdvd⟩
      have h1 : q ∣ p * (p + h) ∨ q ∣ p + 2 * k := hq.dvd_mul.mp hdvd
      rcases h1 with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · left
          exact Nat.eq_zero_of_dvd_of_lt h1 hpq
        · right; left
          obtain ⟨c, hc⟩ := h2
          have hc1 : c = 1 := by
            have hge : 0 < c := by
              by_contra h0
              have : c = 0 := by omega
              subst this; simp at hc; omega
            have hle : c < 2 := by
              by_contra h2'
              have : 2 * q ≤ q * c := by nlinarith
              omega
            omega
          rw [hc1, mul_one] at hc
          omega
      · right; right
        obtain ⟨c, hc⟩ := h3
        have hc1 : c = 1 := by
          have hge : 0 < c := by
            by_contra h0
            have : c = 0 := by omega
            subst this; simp at hc; omega
          have hle : c < 2 := by
            by_contra h2'
            have : 2 * q ≤ q * c := by nlinarith
            omega
          omega
        rw [hc1, mul_one] at hc
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨hq.pos, by simp⟩
      · refine ⟨by omega, ?_⟩
        rw [show q - h + h = q by omega]
        exact dvd_mul_of_dvd_left (dvd_mul_left q _) _
      · refine ⟨by omega, ?_⟩
        rw [show q - 2 * k + 2 * k = q by omega]
        exact dvd_mul_left q _
  rw [heq]
  have h1 : (0 : ℕ) ≠ q - h := by omega
  have h2 : (0 : ℕ) ≠ q - 2 * k := by omega
  have h3 : q - h ≠ q - 2 * k := by omega
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
    Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

private lemma dvd_poly_mod {r p M h k : ℕ} (hrM : r ∣ M) :
    r ∣ p * (p + h) * (p + 2 * k) ↔ r ∣ (p % M) * (p % M + h) * (p % M + 2 * k) := by
  have hm : p % M ≡ p [MOD r] := (Nat.mod_modEq p M).of_dvd hrM
  have h1 : p % M + h ≡ p + h [MOD r] := hm.add_right h
  have h2 : p % M + 2 * k ≡ p + 2 * k [MOD r] := hm.add_right (2 * k)
  have hprod : (p % M) * (p % M + h) * (p % M + 2 * k) ≡ p * (p + h) * (p + 2 * k) [MOD r] :=
    (hm.mul h1).mul h2
  exact (Nat.ModEq.dvd_iff hprod (dvd_refl r)).symm

private lemma crt_mod_count {k h : ℕ} (hh : 0 < h) (hhk : h < 2 * k) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 2 * k < q) →
      ((Finset.range (∏ q ∈ S, q)).filter
        (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card = 3 ^ S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert q S hqS ih =>
    intro hS
    have hq_prop := hS q (Finset.mem_insert_self q S)
    have hS_prop : ∀ r ∈ S, r.Prime ∧ 2 * k < r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hih := ih hS_prop
    set M := ∏ r ∈ S, r
    have hcop : Nat.Coprime q M := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne : q ≠ r := fun heq => hqS (heq ▸ hr)
      exact (Nat.coprime_primes hq_prop.1 (hS_prop r hr).1).mpr hne
    have hprod_eq : ∏ r ∈ insert q S, r = q * M := Finset.prod_insert hqS
    rw [hprod_eq, Finset.card_insert_of_notMem hqS, pow_succ']
    let φ : ℕ → ℕ × ℕ := fun p => (p % q, p % M)
    have hφ_inj : Set.InjOn φ (Finset.range (q * M) : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have h1 : p1 < q * M := Finset.mem_range.mp hp1
      have h2 : p2 < q * M := Finset.mem_range.mp hp2
      have hqeq : p1 % q = p2 % q := congrArg Prod.fst heq
      have hMeq : p1 % M = p2 % M := congrArg Prod.snd heq
      rcases le_total p1 p2 with hle | hle
      · have hd1 : q ∣ p2 - p1 := (Nat.modEq_iff_dvd' hle).mp hqeq
        have hd2 : M ∣ p2 - p1 := (Nat.modEq_iff_dvd' hle).mp hMeq
        have hd : q * M ∣ p2 - p1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
        have h0 : p2 - p1 = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · have hd1 : q ∣ p1 - p2 := (Nat.modEq_iff_dvd' hle).mp hqeq.symm
        have hd2 : M ∣ p1 - p2 := (Nat.modEq_iff_dvd' hle).mp hMeq.symm
        have hd : q * M ∣ p1 - p2 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
        have h0 : p1 - p2 = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
    have hMpos : 0 < M := Finset.prod_pos fun r hr => (hS_prop r hr).1.pos
    have hφ_img_all : (Finset.range (q * M)).image φ = Finset.range q ×ˢ Finset.range M := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq_prop.1.pos),
          Finset.mem_range.mpr (Nat.mod_lt p hMpos)⟩
      · rw [Finset.card_image_of_injOn hφ_inj, Finset.card_range, Finset.card_product,
          Finset.card_range, Finset.card_range]
    let A := (Finset.range q).filter (fun p => q ∣ p * (p + h) * (p + 2 * k))
    let B := (Finset.range M).filter (fun p => ∀ r ∈ S, r ∣ p * (p + h) * (p + 2 * k))
    let C := (Finset.range (q * M)).filter (fun p => ∀ r ∈ insert q S, r ∣ p * (p + h) * (p + 2 * k))
    have hC_img : C.image φ = A ×ˢ B := by
      ext x
      constructor
      · intro hx
        obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hx
        have hp_rng : p < q * M := Finset.mem_range.mp (Finset.mem_filter.mp hpC).1
        have hp_dvd := (Finset.mem_filter.mp hpC).2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hq_prop.1.pos), ?_⟩
          exact (dvd_poly_mod (dvd_refl q)).mp (hp_dvd q (Finset.mem_insert_self q S))
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hMpos), ?_⟩
          intro r hr
          exact (dvd_poly_mod (Finset.dvd_prod_of_mem _ hr)).mp
            (hp_dvd r (Finset.mem_insert_of_mem hr))
      · intro hx
        have hxAB := Finset.mem_product.mp hx
        have hx_all : x ∈ Finset.range q ×ˢ Finset.range M :=
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hxAB.1).1, (Finset.mem_filter.mp hxAB.2).1⟩
        rw [← hφ_img_all] at hx_all
        obtain ⟨p, hp_rng, rfl⟩ := Finset.mem_image.mp hx_all
        refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_rng, ?_⟩, rfl⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact (dvd_poly_mod (dvd_refl r)).mpr (Finset.mem_filter.mp hxAB.1).2
        · exact (dvd_poly_mod (Finset.dvd_prod_of_mem _ hrS)).mpr
            ((Finset.mem_filter.mp hxAB.2).2 r hrS)
    have hC_inj : Set.InjOn φ (C : Set ℕ) := hφ_inj.mono (Finset.filter_subset _ _)
    calc
      C.card = (C.image φ).card := (Finset.card_image_of_injOn hC_inj).symm
      _ = (A ×ˢ B).card := by rw [hC_img]
      _ = A.card * B.card := Finset.card_product A B
      _ = 3 * 3 ^ S.card := by rw [single_prime_roots hh hhk hq_prop.1 hq_prop.2, hih]

private lemma crt_range_count_err {k h : ℕ} (hh : 0 < h) (hhk : h < 2 * k)
    (N : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 2 * k < q) :
    let M := ∏ q ∈ S, q
    let cnt := ((Finset.range N).filter (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card
    |(cnt : ℝ) - (N : ℝ) * (3 : ℝ) ^ S.card / (M : ℝ)| ≤ (3 : ℝ) ^ S.card := by
  intro M cnt
  have hMpos : 0 < M := Finset.prod_pos fun q hq => (hS q hq).1.pos
  let P : ℕ → Prop := fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k)
  have hP_shift : ∀ t a : ℕ, P (t * M + a) ↔ P a := by
    intro t a
    constructor <;> intro hp q hq
    · have hd := Finset.dvd_prod_of_mem (fun x => x) hq
      have h1 := (dvd_poly_mod hd).mp (hp q hq)
      have hmod : (t * M + a) % M = a % M := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      rw [hmod] at h1
      exact (dvd_poly_mod hd).mpr h1
    · have hd := Finset.dvd_prod_of_mem (fun x => x) hq
      have h1 := (dvd_poly_mod hd).mp (hp q hq)
      have hmod : (t * M + a) % M = a % M := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
      rw [← hmod] at h1
      exact (dvd_poly_mod hd).mpr h1
  have hblock : ∀ t : ℕ, ((Finset.Ico (t * M) ((t + 1) * M)).filter P).card = 3 ^ S.card := by
    intro t
    have hbij : ((Finset.Ico (t * M) ((t + 1) * M)).filter P).card =
        ((Finset.range M).filter P).card := by
      refine Finset.card_bij (fun p _ => p - t * M) ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        have hmul : (t + 1) * M = t * M + M := by ring
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [← hP_shift t (p - t * M), Nat.add_sub_cancel' h1.1]
        exact h2
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1).1
        omega
      · intro a ha
        have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have ha2 := (Finset.mem_filter.mp ha).2
        have hmul : (t + 1) * M = t * M + M := by ring
        refine ⟨t * M + a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          (hP_shift t a).mpr ha2⟩, by omega⟩
    rw [hbij]
    exact crt_mod_count hh hhk S hS
  have hmult : ∀ Q : ℕ, ((Finset.range (Q * M)).filter P).card = Q * 3 ^ S.card := by
    intro Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      have hmul : (Q + 1) * M = Q * M + M := by ring
      have hunion : Finset.range ((Q + 1) * M) =
          Finset.range (Q * M) ∪ Finset.Ico (Q * M) ((Q + 1) * M) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (Q * M)) (Finset.Ico (Q * M) ((Q + 1) * M)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have := Finset.mem_range.mp hx1
        have := (Finset.mem_Ico.mp hx2).1
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih, hblock Q]
      ring
  have hlo : (N / M) * 3 ^ S.card ≤ cnt := by
    rw [← hmult (N / M)]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.range_mono (Nat.div_mul_le_self N M)))
  have hhi : cnt ≤ (N / M + 1) * 3 ^ S.card := by
    rw [← hmult (N / M + 1)]
    have hle : N ≤ (N / M + 1) * M := by
      have hdm := Nat.div_add_mod N M
      have hlt := Nat.mod_lt N hMpos
      nlinarith
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hle))
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hq_lo : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMr]
    exact_mod_cast Nat.div_mul_le_self N M
  have hq_hi : (N : ℝ) / (M : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hMr]
    have hdm := Nat.div_add_mod N M
    have hlt := Nat.mod_lt N hMpos
    have hle : N ≤ (N / M + 1) * M := by nlinarith
    have hler : (N : ℝ) ≤ (((N / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hler
    linarith
  have hlo_r : ((N / M : ℕ) : ℝ) * (3 : ℝ) ^ S.card ≤ (cnt : ℝ) := by exact_mod_cast hlo
  have hhi_r : (cnt : ℝ) ≤ (((N / M : ℕ) : ℝ) + 1) * (3 : ℝ) ^ S.card := by
    have h1 : (cnt : ℝ) ≤ (((N / M + 1) * 3 ^ S.card : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at h1
    exact h1
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ S.card := by positivity
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (3 : ℝ) ^ S.card / (M : ℝ) = ((N : ℝ) / (M : ℝ)) * (3 : ℝ) ^ S.card := by ring
    rw [this]
    nlinarith
  · have : (N : ℝ) * (3 : ℝ) ^ S.card / (M : ℝ) = ((N : ℝ) / (M : ℝ)) * (3 : ℝ) ^ S.card := by ring
    rw [this]
    nlinarith

private lemma harmonic_upper_pow2 (K : ℕ) :
    ∑ t ∈ Finset.Icc (1 : ℕ) (2 ^ K), (1 : ℝ) / (t : ℝ) ≤ (K : ℝ) + 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hunion : Finset.Icc 1 (2 ^ (K + 1)) =
        Finset.Icc 1 (2 ^ K) ∪ Finset.Ioc (2 ^ K) (2 ^ (K + 1)) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpos : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
      have hle : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ K)) (Finset.Ioc (2 ^ K) (2 ^ (K + 1))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have := (Finset.mem_Icc.mp ht1).2
      have := (Finset.mem_Ioc.mp ht2).1
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hblk : ∑ t ∈ Finset.Ioc (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℝ) / (t : ℝ) ≤ 1 := by
      have hterm : ∀ t ∈ Finset.Ioc (2 ^ K : ℕ) (2 ^ (K + 1)),
          (1 : ℝ) / (t : ℝ) ≤ (1 : ℝ) / ((2 ^ K : ℕ) : ℝ) := by
        intro t ht
        have hgt := (Finset.mem_Ioc.mp ht).1
        have hpos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hgt.le)
      calc
        ∑ t ∈ Finset.Ioc (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℝ) / (t : ℝ)
          ≤ ∑ _t ∈ Finset.Ioc (2 ^ K : ℕ) (2 ^ (K + 1)), (1 : ℝ) / ((2 ^ K : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ioc (2 ^ K : ℕ) (2 ^ (K + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ K : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_Ioc, show 2 ^ (K + 1) - 2 ^ K = 2 ^ K by rw [pow_succ]; omega]
            have hne : ((2 ^ K : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    push_cast
    linarith

private lemma chebyshev_dyadic_block (t : ℕ) (ht : 1 ≤ t) :
    ∑ p ∈ (Finset.Ioc (2 ^ t) (2 ^ (t + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (2 : ℝ) / (t : ℝ) := by
  let B := (Finset.Ioc (2 ^ t) (2 ^ (t + 1))).filter Nat.Prime
  have hdvd_each : ∀ p ∈ B, p ∣ (2 ^ (t + 1)).choose (2 ^ t) := by
    intro p hp
    have hp_rng := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hfac : (2 ^ (t + 1)).choose (2 ^ t) * (2 ^ t).factorial * (2 ^ t).factorial =
        (2 ^ (t + 1)).factorial := by
      have hsub : 2 ^ (t + 1) - 2 ^ t = 2 ^ t := by rw [pow_succ]; omega
      have h := Nat.choose_mul_factorial_mul_factorial
        (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ t))
      rwa [hsub] at h
    have hp_dvd_top : p ∣ (2 ^ (t + 1)).factorial := hp_pr.dvd_factorial.mpr hp_rng.2
    have hp_ndvd_bot : ¬ p ∣ (2 ^ t).factorial := by
      rw [hp_pr.dvd_factorial]
      omega
    rw [← hfac] at hp_dvd_top
    rcases hp_pr.dvd_mul.mp hp_dvd_top with h12 | h3
    · rcases hp_pr.dvd_mul.mp h12 with h1 | h2
      · exact h1
      · exact (hp_ndvd_bot h2).elim
    · exact (hp_ndvd_bot h3).elim
  have hprod_dvd : ∏ p ∈ B, p ∣ (2 ^ (t + 1)).choose (2 ^ t) := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (∀ p ∈ S, p ∣ (2 ^ (t + 1)).choose (2 ^ t)) → ∏ p ∈ S, p ∣ (2 ^ (t + 1)).choose (2 ^ t) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a S ha ih =>
        intro hpr hdvd
        rw [Finset.prod_insert ha]
        have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
        have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          exact (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr
            (fun heq => ha (heq ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
            (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
    exact haux B (fun p hp => (Finset.mem_filter.mp hp).2) hdvd_each
  have hchoose_pos : 0 < (2 ^ (t + 1)).choose (2 ^ t) :=
    Nat.choose_pos (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))
  have hchoose_le : (2 ^ (t + 1)).choose (2 ^ t) ≤ 2 ^ (2 ^ (t + 1)) := by
    have hsum : ∑ i ∈ Finset.range (2 ^ (t + 1) + 1), (2 ^ (t + 1)).choose i = 2 ^ (2 ^ (t + 1)) :=
      Nat.sum_range_choose (2 ^ (t + 1))
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_succ t); omega))
  have hpow_le : 2 ^ (t * B.card) ≤ 2 ^ (2 ^ (t + 1)) := by
    calc
      2 ^ (t * B.card) = (2 ^ t) ^ B.card := by rw [pow_mul]
      _ = ∏ _p ∈ B, 2 ^ t := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod' fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le
      _ ≤ (2 ^ (t + 1)).choose (2 ^ t) := Nat.le_of_dvd hchoose_pos hprod_dvd
      _ ≤ 2 ^ (2 ^ (t + 1)) := hchoose_le
  have hcard_mul : t * B.card ≤ 2 ^ (t + 1) :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
  have hsum_le : ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ (B.card : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
    calc
      ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ ∑ _p ∈ B, (1 : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hgt.le)
      _ = (B.card : ℝ) / ((2 ^ t : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h2tpos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
  have hbound : (B.card : ℝ) / ((2 ^ t : ℕ) : ℝ) ≤ (2 : ℝ) / (t : ℝ) := by
    rw [div_le_div_iff₀ h2tpos htpos]
    have h1 : (t : ℝ) * (B.card : ℝ) ≤ ((2 ^ (t + 1) : ℕ) : ℝ) := by exact_mod_cast hcard_mul
    have h2 : ((2 ^ (t + 1) : ℕ) : ℝ) = 2 * ((2 ^ t : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith
  exact hsum_le.trans hbound

private lemma mertens_upper (m K : ℕ) (hmK : m ≤ 2 ^ K) :
    ∑ p ∈ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 3 + 2 * (K : ℝ) := by
  have hpart : ∀ n : ℕ,
      ∑ p ∈ (Finset.Icc 2 (2 ^ n)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        1 / 2 + 2 * ∑ t ∈ Finset.Ico 1 n, (1 : ℝ) / (t : ℝ) := by
    intro n
    induction n with
    | zero =>
      have hempty : (Finset.Icc 2 (2 ^ 0)).filter Nat.Prime = ∅ := by decide
      rw [hempty]
      norm_num
    | succ n ih =>
      cases n with
      | zero =>
        have h2 : (Finset.Icc 2 (2 ^ 1)).filter Nat.Prime = {2} := by decide
        rw [h2]
        norm_num
      | succ n =>
        have hunion : Finset.Icc 2 (2 ^ (n + 2)) =
            Finset.Icc 2 (2 ^ (n + 1)) ∪ Finset.Ioc (2 ^ (n + 1)) (2 ^ (n + 2)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          have h1 : 2 ≤ 2 ^ (n + 1) := by
            have := Nat.one_le_pow n 2 (by omega)
            rw [pow_succ]; omega
          have h2 : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
          omega
        have hdisj : Disjoint (Finset.Icc 2 (2 ^ (n + 1)))
            (Finset.Ioc (2 ^ (n + 1)) (2 ^ (n + 2))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_Icc.mp hx1).2
          have := (Finset.mem_Ioc.mp hx2).1
          omega
        rw [hunion, Finset.filter_union, Finset.sum_union
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : n + 1 ∉ Finset.Ico 1 (n + 1) := by simp
        rw [hico, Finset.sum_insert hnot]
        have hblk := chebyshev_dyadic_block (n + 1) (by omega)
        have h2eq : n + 1 + 1 = n + 2 := rfl
        rw [h2eq] at hblk
        have h2div : 2 * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = (2 : ℝ) / ((n + 1 : ℕ) : ℝ) := by ring
        linarith
  have hsub : Finset.Ico (1 : ℕ) m ⊆ Finset.Icc (1 : ℕ) (2 ^ K) := by
    intro t ht
    have := Finset.mem_Ico.mp ht
    exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
  have hharm : ∑ t ∈ Finset.Ico (1 : ℕ) m, (1 : ℝ) / (t : ℝ) ≤ (K : ℝ) + 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (harmonic_upper_pow2 K)
  linarith [hpart m]

private lemma harmonic_lower_pow2 (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hunion : Finset.Icc 1 (2 ^ (m + 1)) =
        Finset.Icc 1 (2 ^ m) ∪ Finset.Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hle : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ m)) (Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have := (Finset.mem_Icc.mp hn1).2
      have := (Finset.mem_Ioc.mp hn2).1
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hblk : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (n : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)),
          (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        intro n hn
        have hgt := (Finset.mem_Ioc.mp hn).1
        have hle := (Finset.mem_Ioc.mp hn).2
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hgt
          exact_mod_cast this
        exact one_div_le_one_div_of_le hnpos (by exact_mod_cast hle)
      calc
        (1 : ℝ) / 2 = ((Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℝ) *
            ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [Nat.card_Ioc, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega]
          rw [pow_succ]
          push_cast
          have hne : ((2 : ℝ) ^ m) ≠ 0 := by positivity
          field_simp
        _ = ∑ _n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ioc (2 ^ m : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum hterm
    push_cast
    linarith

private lemma sum_inv_sq_le_one (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 := by
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h2 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hsub] at h2 ⊢
    have hdiff : (1 : ℝ) / ((n : ℝ) - 1) - (1 : ℝ) / (n : ℝ) =
        1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      have h1ne : (n : ℝ) ≠ 0 := h1.ne'
      have h2ne : (n : ℝ) - 1 ≠ 0 := h2.ne'
      field_simp
      ring
    rw [hdiff]
    apply one_div_le_one_div_of_le (mul_pos h2 h1)
    nlinarith
  have htele : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) =
        1 - (1 : ℝ) / (M : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      cases M with
      | zero => simp
      | succ M =>
        have hunion : Finset.Icc 2 (M + 2) = insert (M + 2) (Finset.Icc 2 (M + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : M + 2 ∉ Finset.Icc 2 (M + 1) := by simp
        rw [hunion, Finset.sum_insert hnot, ih (by omega)]
        have hsub1 : M + 2 - 1 = M + 1 := by omega
        rw [hsub1]
        ring
  by_cases hN : 1 ≤ N
  · calc
      ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - (1 : ℝ) / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 - (1 : ℝ) / (N : ℝ) := htele N hN
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
          linarith
  · have hN0 : N = 0 := by omega
    subst hN0
    simp

private lemma mertens_lower_exp (m : ℕ) :
    1 + (m : ℝ) / 2 ≤
      Real.exp ((∑ p ∈ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 2) := by
  let P := (Finset.Icc 2 (2 ^ m)).filter Nat.Prime
  have hgeom : ∀ p ∈ P,
      (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpr
      linarith
    have hmul : ∀ n : ℕ, (∑ e ∈ Finset.range n, ((1 : ℝ) / (p : ℝ)) ^ e) * (1 - (1 : ℝ) / (p : ℝ)) =
        1 - ((1 : ℝ) / (p : ℝ)) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    have hpow : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (m + 1) := by positivity
    have hle1 : (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) * (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 := by
      linarith [hmul (m + 1)]
    simpa [one_div] using (le_div_iff₀ hpos).mpr hle1
  have heuler : ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ P, ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e := by
    rw [Finset.prod_sum]
    let Φ : ℕ → ∀ p, p ∈ P → ℕ := fun n p _ => n.factorization p
    have hΦ_mem : ∀ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), Φ n ∈ P.pi (fun _ => Finset.range (m + 1)) := by
      intro n hn
      rw [Finset.mem_pi]
      intro p hp
      rw [Finset.mem_range]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn2 : n ≤ 2 ^ m := (Finset.mem_Icc.mp hn).2
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
      have hle1 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
        Nat.pow_le_pow_left hp2 _
      have hle2 : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hle3 : 2 ^ (n.factorization p) ≤ 2 ^ m := le_trans (le_trans hle1 hle2) hn2
      have hle4 : n.factorization p ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle3
      dsimp only [Φ]
      omega
    have hprod_eq : ∀ n ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        ∏ p ∈ P.attach, p.val ^ (Φ n p.val p.property) = n := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn2 : n ≤ 2 ^ m := (Finset.mem_Icc.mp hn).2
      have hsub : n.primeFactors ⊆ P := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hp_dvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, le_trans hp_le hn2⟩, hp_pr⟩
      have h1 : ∏ p ∈ P.attach, p.val ^ (Φ n p.val p.property) =
          ∏ p ∈ P, p ^ (n.factorization p) := by
        exact Finset.prod_attach P (fun p => p ^ (n.factorization p))
      rw [h1]
      have h2 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = ∏ p ∈ P, p ^ (n.factorization p) := by
        refine Finset.prod_subset hsub fun p _ hp_not => ?_
        have h0 : n.factorization p = 0 := by
          by_contra hne
          exact hp_not (Nat.mem_primeFactors.mpr ⟨(Nat.prime_of_mem_primeFactors
            (Finsupp.mem_support_iff.mpr hne)), Nat.dvd_of_mem_primeFactors
            (Finsupp.mem_support_iff.mpr hne), hn0⟩)
        rw [h0, pow_zero]
      rw [← h2]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hΦ_inj : Set.InjOn Φ (Finset.Icc (1 : ℕ) (2 ^ m) : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      rw [← hprod_eq n1 hn1, ← hprod_eq n2 hn2, heq]
    have hval : ∀ n ∈ Finset.Icc (1 : ℕ) (2 ^ m),
        (1 : ℝ) / (n : ℝ) = ∏ p ∈ P.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (Φ n p.val p.property) := by
      intro n hn
      have h1 : (∏ p ∈ P.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (Φ n p.val p.property)) =
          1 / ((∏ p ∈ P.attach, p.val ^ (Φ n p.val p.property) : ℕ) : ℝ) := by
        simp only [one_div, inv_pow, ← Finset.prod_inv_distrib, Nat.cast_prod, Nat.cast_pow]
      rw [h1, hprod_eq n hn]
    obtain ⟨e, he⟩ : ∃ e : {n // n ∈ Finset.Icc (1 : ℕ) (2 ^ m)} ↪ (∀ p, p ∈ P → ℕ),
        ∀ x, e x = Φ x.val :=
      ⟨⟨fun x => Φ x.val, fun a b h => Subtype.ext (hΦ_inj a.2 b.2 h)⟩, fun _ => rfl⟩
    let g : (∀ p, p ∈ P → ℕ) → ℝ := fun f =>
      ∏ p ∈ P.attach, ((1 : ℝ) / (p.val : ℝ)) ^ (f p.val p.property)
    have hmap_sub : (Finset.Icc (1 : ℕ) (2 ^ m)).attach.map e ⊆
        P.pi (fun _ => Finset.range (m + 1)) := by
      intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hf
      rw [he x]
      exact hΦ_mem x.val x.2
    calc
      ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), g (Φ n) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).attach, g (Φ x.val) :=
          (Finset.sum_attach (Finset.Icc (1 : ℕ) (2 ^ m)) (fun n => g (Φ n))).symm
      _ = ∑ x ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).attach, g (e x) :=
          Finset.sum_congr rfl (fun x _ => by rw [he x])
      _ = ∑ f ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).attach.map e, g f :=
          (Finset.sum_map (Finset.Icc (1 : ℕ) (2 ^ m)).attach e g).symm
      _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (m + 1)), g f :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub
            (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hinv_exp : ∀ p ∈ P,
      (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤ Real.exp ((1 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) ^ 2)) := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    set u := (1 : ℝ) / (p : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu12 : u ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpr
    have h1mu : 0 < 1 - u := by linarith
    have halg : (1 - u)⁻¹ ≤ 1 + u + 2 * u ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1mu]
      nlinarith
    have hexp : 1 + u + 2 * u ^ 2 ≤ Real.exp (u + 2 * u ^ 2) := by
      have := Real.add_one_le_exp (u + 2 * u ^ 2)
      linarith
    have hsq : 2 * u ^ 2 = 2 / ((p : ℝ) ^ 2) := by simp [u]; ring
    rw [← hsq]
    exact halg.trans hexp
  have hsq_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
      (sum_inv_sq_le_one (2 ^ m))
  calc
    1 + (m : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (n : ℝ) := harmonic_lower_pow2 m
    _ ≤ ∏ p ∈ P, ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e := heuler
    _ ≤ ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
        Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
    _ ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) ^ 2)) :=
        Finset.prod_le_prod (fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          exact inv_nonneg.mpr (by linarith)) hinv_exp
    _ = Real.exp (∑ p ∈ P, ((1 : ℝ) / (p : ℝ) + 2 / ((p : ℝ) ^ 2))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 2) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib]
        have h2 : ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) ^ 2) = 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        linarith

private lemma brun_sieve_bound {k h : ℕ} (hh : 0 < h) (hhk : h < 2 * k) (hk : 22 ≤ k)
    (N y r : ℕ) :
    let Q := (Finset.Icc (2 * k + 1) y).filter Nat.Prime
    let S_good := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime ∧ (p + h).Prime)
    let U := ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
    (S_good.card : ℝ) ≤
      (y : ℝ) +
      ((N + 1 : ℕ) : ℝ) * Real.exp (-3 * U) +
      ((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U)) +
      ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1) := by
  intro Q S_good U
  have hQ_prop : ∀ q ∈ Q, q.Prime ∧ 2 * k < q := by
    intro q hq
    exact ⟨(Finset.mem_filter.mp hq).2, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega⟩
  let S_small := S_good.filter (fun p => p ≤ y)
  let S_big := S_good.filter (fun p => ¬ p ≤ y)
  have hsplit : S_good.card = S_small.card + S_big.card :=
    (Finset.card_filter_add_card_filter_not (s := S_good) (p := fun p => p ≤ y)).symm
  have hsmall_le : S_small.card ≤ y := by
    have hsub : S_small ⊆ Finset.Icc 1 y := by
      intro p hp
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hp2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_Icc.mpr ⟨by omega, hp2⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  let bad : ℕ → Finset ℕ := fun p => Q.filter (fun q => q ∣ p * (p + h) * (p + 2 * k))
  have hbig_zero : ∀ p ∈ S_big, (bad p).card = 0 := by
    intro p hp
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hqQ := (Finset.mem_filter.mp hq).1
    have hqdvd := (Finset.mem_filter.mp hq).2
    have hq_pr := (hQ_prop q hqQ).1
    have hq_le : q ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).2
    have hp_gt : y < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hd1 : ¬ q ∣ p := fun hd => by
      rcases (Nat.dvd_prime hp_pr.1).mp hd with h1 | h2
      · exact hq_pr.ne_one h1
      · omega
    have hd2 : ¬ q ∣ p + h := fun hd => by
      rcases (Nat.dvd_prime hp_pr.2.2).mp hd with h1 | h2
      · exact hq_pr.ne_one h1
      · omega
    have hd3 : ¬ q ∣ p + 2 * k := fun hd => by
      rcases (Nat.dvd_prime hp_pr.2.1).mp hd with h1 | h2
      · exact hq_pr.ne_one h1
      · omega
    rcases hq_pr.dvd_mul.mp hqdvd with h12 | h3
    · rcases hq_pr.dvd_mul.mp h12 with h1 | h2
      · exact hd1 h1
      · exact hd2 h2
    · exact hd3 h3
  let F := Q.powerset.filter (fun S => S.card ≤ 2 * r)
  have hbonf_sum : (S_big.card : ℝ) ≤
      ∑ S ∈ F, (-1 : ℝ) ^ S.card *
        (((Finset.range (N + 1)).filter
          (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card : ℝ) := by
    have h1 : (S_big.card : ℝ) ≤
        ∑ p ∈ Finset.range (N + 1), if (bad p).card = 0 then (1 : ℝ) else 0 := by
      have hsub : S_big ⊆ (Finset.range (N + 1)).filter (fun p => (bad p).card = 0) := by
        intro p hp
        have hpN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbig_zero p hp⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card hsub
    have h2 : (∑ p ∈ Finset.range (N + 1), if (bad p).card = 0 then (1 : ℝ) else 0) ≤
        ∑ p ∈ Finset.range (N + 1),
          ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * ((bad p).card.choose j : ℝ) :=
      Finset.sum_le_sum fun p _ => bonferroni_le (bad p).card r
    have h3 : ∀ p : ℕ,
        (∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * ((bad p).card.choose j : ℝ)) =
        ∑ S ∈ F, if ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k) then (-1 : ℝ) ^ S.card else 0 := by
      intro p
      have hfib : ∑ S ∈ F, (if ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k) then (-1 : ℝ) ^ S.card else 0) =
          ∑ j ∈ Finset.range (2 * r + 1),
            ∑ S ∈ F.filter (fun S => S.card = j),
              if ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k) then (-1 : ℝ) ^ S.card else 0 := by
        rw [Finset.sum_fiberwise_of_maps_to]
        intro S hS
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfilt : (∑ S ∈ F.filter (fun S => S.card = j),
            if ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k) then (-1 : ℝ) ^ S.card else 0) =
          ∑ S ∈ (F.filter (fun S => S.card = j)).filter
            (fun S => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k)), (-1 : ℝ) ^ S.card := by
        convert (Finset.sum_filter (s := F.filter (fun S => S.card = j))
          (p := fun S => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))
          (f := fun S => (-1 : ℝ) ^ S.card)).symm
      rw [hfilt]
      have hset : (F.filter (fun S => S.card = j)).filter
          (fun S => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k)) =
          (bad p).powersetCard j := by
        ext S
        simp only [F, bad, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨hSQ, _⟩, hcard⟩, hdvd⟩
          exact ⟨fun q hqS => Finset.mem_filter.mpr ⟨hSQ hqS, hdvd q hqS⟩, hcard⟩
        · rintro ⟨hSb, hcard⟩
          refine ⟨⟨⟨fun q hqS => (Finset.mem_filter.mp (hSb hqS)).1, hcard ▸ hjle⟩, hcard⟩,
            fun q hqS => (Finset.mem_filter.mp (hSb hqS)).2⟩
      rw [hset]
      have hconst : ∑ S ∈ (bad p).powersetCard j, (-1 : ℝ) ^ S.card =
          ∑ _S ∈ (bad p).powersetCard j, (-1 : ℝ) ^ j :=
        Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    have h4 : (∑ p ∈ Finset.range (N + 1),
          ∑ S ∈ F, if ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k) then (-1 : ℝ) ^ S.card else 0) =
        ∑ S ∈ F, (-1 : ℝ) ^ S.card *
          (((Finset.range (N + 1)).filter
            (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hfilt : (∑ x ∈ Finset.range (N + 1),
            if ∀ q ∈ S, q ∣ x * (x + h) * (x + 2 * k) then (-1 : ℝ) ^ S.card else 0) =
          ∑ _x ∈ (Finset.range (N + 1)).filter
            (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k)), (-1 : ℝ) ^ S.card := by
        rw [Finset.sum_filter]
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
    calc
      (S_big.card : ℝ) ≤ ∑ p ∈ Finset.range (N + 1),
          ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * ((bad p).card.choose j : ℝ) := h1.trans h2
      _ = ∑ S ∈ F, (-1 : ℝ) ^ S.card *
            (((Finset.range (N + 1)).filter
              (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card : ℝ) := by
          simp_rw [h3]; exact h4
  have hterm_err : ∀ S ∈ F,
      (-1 : ℝ) ^ S.card *
        (((Finset.range (N + 1)).filter
          (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) +
        (3 : ℝ) ^ S.card := by
    intro S hS
    have hSQ : S ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have herr := crt_range_count_err hh hhk (N + 1) S (fun q hq => hQ_prop q (hSQ hq))
    dsimp only at herr
    have hprod_eq : (3 : ℝ) ^ S.card / ((∏ q ∈ S, q : ℕ) : ℝ) = ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := by
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const]
    have habs : |(-1 : ℝ) ^ S.card *
        ((((Finset.range (N + 1)).filter
            (fun p => ∀ q ∈ S, q ∣ p * (p + h) * (p + 2 * k))).card : ℝ) -
          ((N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ S.card / ((∏ q ∈ S, q : ℕ) : ℝ))| ≤ (3 : ℝ) ^ S.card := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact herr
    have hle := (abs_le.mp habs).2
    have hrew : ((N + 1 : ℕ) : ℝ) * (3 : ℝ) ^ S.card / ((∏ q ∈ S, q : ℕ) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := by
      rw [← hprod_eq]; ring
    rw [hrew, mul_sub] at hle
    have hcomm : (-1 : ℝ) ^ S.card * (((N + 1 : ℕ) : ℝ) * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) =
        ((N + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) := by ring
    linarith
  have hsum_err : ∑ S ∈ F, (3 : ℝ) ^ S.card ≤ ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1) := by
    have hQcard : Q.card ≤ y := by
      have hsub : Q ⊆ Finset.Icc 1 y := fun q hq => by
        have := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    have hF_fib : ∑ S ∈ F, (3 : ℝ) ^ S.card =
        ∑ j ∈ Finset.range (2 * r + 1), ((Q.powersetCard j).card : ℝ) * (3 : ℝ) ^ j := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (2 * r + 1))
        (fun S hS => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfeq : F.filter (fun S => S.card = j) = Q.powersetCard j := by
        ext S
        simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hjle⟩, h2⟩
      rw [hfeq]
      have hconst : ∑ S ∈ Q.powersetCard j, (3 : ℝ) ^ S.card =
          ∑ _S ∈ Q.powersetCard j, (3 : ℝ) ^ j :=
        Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hF_fib]
    have hbin : ∑ j ∈ Finset.range (2 * r + 1), ((Q.powersetCard j).card : ℝ) * (3 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range (2 * r + 1), ((y + 1 : ℕ) : ℝ) ^ j * (3 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Finset.card_powersetCard]
      have hc : Q.card.choose j ≤ (y + 1) ^ j := by
        calc
          Q.card.choose j = Q.card.descFactorial j / j.factorial :=
            Nat.choose_eq_descFactorial_div_factorial Q.card j
          _ ≤ Q.card.descFactorial j := Nat.div_le_self _ _
          _ ≤ Q.card ^ j := Nat.descFactorial_le_pow Q.card j
          _ ≤ (y + 1) ^ j := Nat.pow_le_pow_left (by omega) j
      exact_mod_cast hc
    have hpow_sum : ∑ j ∈ Finset.range (2 * r + 1), ((y + 1 : ℕ) : ℝ) ^ j * (3 : ℝ) ^ j ≤
        ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1) := by
      have hge1 : (1 : ℝ) ≤ (3 * ((y + 1 : ℕ) : ℝ)) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) y]
      have hterm : ∀ j ∈ Finset.range (2 * r + 1),
          ((y + 1 : ℕ) : ℝ) ^ j * (3 : ℝ) ^ j ≤ (3 * ((y + 1 : ℕ) : ℝ)) ^ (2 * r) := by
        intro j hj
        have hjle : j ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← mul_pow, mul_comm]
        exact pow_le_pow_right₀ hge1 hjle
      calc
        ∑ j ∈ Finset.range (2 * r + 1), ((y + 1 : ℕ) : ℝ) ^ j * (3 : ℝ) ^ j
          ≤ ∑ _j ∈ Finset.range (2 * r + 1), (3 * ((y + 1 : ℕ) : ℝ)) ^ (2 * r) :=
            Finset.sum_le_sum hterm
        _ = ((2 * r + 1 : ℕ) : ℝ) * (3 * ((y + 1 : ℕ) : ℝ)) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (4 : ℝ) * (4 * ((y + 1 : ℕ) : ℝ)) ^ (2 * r) := by
            have h43 : ((2 * r + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (2 * r) ≤ 4 * (4 : ℝ) ^ (2 * r) := by
              have h4r : ((2 * r + 1 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) ^ (2 * r) * 4 := by
                have hber : (1 : ℝ) + (2 * r : ℕ) * (1 / 3 : ℝ) ≤ (1 + 1 / 3 : ℝ) ^ (2 * r) :=
                  one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) (2 * r)
                have h13 : (1 + 1 / 3 : ℝ) = 4 / 3 := by norm_num
                rw [h13] at hber
                push_cast at hber ⊢
                linarith
              have hmul := mul_le_mul_of_nonneg_right h4r (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * r))
              have hcancel : (4 / 3 : ℝ) ^ (2 * r) * 4 * (3 : ℝ) ^ (2 * r) = 4 * (4 : ℝ) ^ (2 * r) := by
                rw [mul_comm _ (4 : ℝ), mul_assoc, ← mul_pow]; norm_num
              linarith
            have hpos : (0 : ℝ) ≤ ((y + 1 : ℕ) : ℝ) ^ (2 * r) := by positivity
            have := mul_le_mul_of_nonneg_right h43 hpos
            rw [mul_pow, mul_pow]
            linarith
        _ ≤ ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1) := by
            rw [pow_succ']
            push_cast
            have hy1 : (1 : ℝ) ≤ (y : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) y]
            have hpow : (0 : ℝ) ≤ (4 * ((y : ℝ) + 1)) ^ (2 * r) := by positivity
            nlinarith
    exact hbin.trans hpow_sum
  have hmain_split :
      (∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) ≤
        Real.exp (-3 * U) + (1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U) := by
    let Ftail := Q.powerset.filter (fun S => ¬ S.card ≤ 2 * r)
    have hpow_add : (∑ S ∈ F, (-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) +
        (∑ S ∈ Ftail, (-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) =
        ∏ q ∈ Q, (1 - (3 : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      have hpa : ∏ q ∈ Q, ((-(3 : ℝ) / (q : ℝ)) + 1) =
          ∑ S ∈ Q.powerset, ∏ q ∈ S, (-(3 : ℝ) / (q : ℝ)) := by
        simpa using (Finset.prod_add (fun q : ℕ => -(3 : ℝ) / (q : ℝ)) (fun _ : ℕ => (1 : ℝ)) Q)
      have hsub : ∀ q ∈ Q, (1 : ℝ) - (3 : ℝ) / (q : ℝ) = (-(3 : ℝ) / (q : ℝ)) + 1 := fun _ _ => by ring
      rw [Finset.prod_congr rfl hsub, hpa]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hneg : ∀ q ∈ S, -(3 : ℝ) / (q : ℝ) = (-1 : ℝ) * ((3 : ℝ) / (q : ℝ)) := fun _ _ => by ring
      rw [Finset.prod_congr rfl hneg, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_le : ∏ q ∈ Q, (1 - (3 : ℝ) / (q : ℝ)) ≤ Real.exp (-3 * U) := by
      have h1 : ∏ q ∈ Q, (1 - (3 : ℝ) / (q : ℝ)) ≤ ∏ q ∈ Q, Real.exp (-(3 : ℝ) / (q : ℝ)) := by
        refine Finset.prod_le_prod (fun q hq => ?_) (fun q _ => ?_)
        · have hq45 : (45 : ℝ) ≤ (q : ℝ) := by
            have := (hQ_prop q hq).2
            exact_mod_cast (show 45 ≤ q by omega)
          have : (3 : ℝ) / (q : ℝ) ≤ 3 / 45 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq45
          linarith
        · have hle := Real.add_one_le_exp (-(3 : ℝ) / (q : ℝ))
          have hrew : (1 : ℝ) - (3 : ℝ) / (q : ℝ) = -(3 : ℝ) / (q : ℝ) + 1 := by ring
          linarith
      rw [← Real.exp_sum] at h1
      have hsum_eq : ∑ q ∈ Q, -(3 : ℝ) / (q : ℝ) = -3 * U := by
        dsimp only [U]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rwa [hsum_eq] at h1
    have htail_le : -(∑ S ∈ Ftail, (-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) ≤
        (1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U) := by
      have h1 : -(∑ S ∈ Ftail, (-1 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ)) ≤
          ∑ S ∈ Ftail, ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun S _ => ?_
        have hnn : 0 ≤ ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
        rcases neg_one_pow_eq_or ℝ S.card with h | h <;> rw [h] <;> linarith
      have h2 : ∑ S ∈ Ftail, ∏ q ∈ S, (3 : ℝ) / (q : ℝ) ≤
          (1 / 2 : ℝ) ^ (2 * r + 1) * ∑ S ∈ Q.powerset, ∏ q ∈ S, (6 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum]
        have hsub : ∑ S ∈ Ftail, (1 / 2 : ℝ) ^ (2 * r + 1) * ∏ q ∈ S, (6 : ℝ) / (q : ℝ) ≤
            ∑ S ∈ Q.powerset, (1 / 2 : ℝ) ^ (2 * r + 1) * ∏ q ∈ S, (6 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
        refine (Finset.sum_le_sum fun S hS => ?_).trans hsub
        have hge : 2 * r + 1 ≤ S.card := by
          have := (Finset.mem_filter.mp hS).2
          omega
        have h6 : ∏ q ∈ S, (6 : ℝ) / (q : ℝ) = (2 : ℝ) ^ S.card * ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := by
          have hpt : ∀ q ∈ S, (6 : ℝ) / (q : ℝ) = 2 * ((3 : ℝ) / (q : ℝ)) := fun _ _ => by ring
          rw [Finset.prod_congr rfl hpt, Finset.prod_mul_distrib, Finset.prod_const]
        rw [h6, ← mul_assoc]
        have hpow : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * r + 1) * (2 : ℝ) ^ S.card := by
          have hpow1 : (2 : ℝ) ^ (2 * r + 1) ≤ (2 : ℝ) ^ S.card :=
            pow_le_pow_right₀ (by norm_num) hge
          have hcancel : (1 / 2 : ℝ) ^ (2 * r + 1) * (2 : ℝ) ^ (2 * r + 1) = 1 := by
            rw [← mul_pow]; norm_num
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * r + 1)]
        have hnn : 0 ≤ ∏ q ∈ S, (3 : ℝ) / (q : ℝ) := Finset.prod_nonneg fun _ _ => by positivity
        nlinarith
      have h3 : ∑ S ∈ Q.powerset, ∏ q ∈ S, (6 : ℝ) / (q : ℝ) ≤ Real.exp (6 * U) := by
        have hpa : ∏ q ∈ Q, ((6 : ℝ) / (q : ℝ) + 1) =
            ∑ S ∈ Q.powerset, ∏ q ∈ S, (6 : ℝ) / (q : ℝ) := by
          simpa using (Finset.prod_add (fun q : ℕ => (6 : ℝ) / (q : ℝ)) (fun _ : ℕ => (1 : ℝ)) Q)
        rw [← hpa]
        have h4 : ∏ q ∈ Q, ((6 : ℝ) / (q : ℝ) + 1) ≤ ∏ q ∈ Q, Real.exp ((6 : ℝ) / (q : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun q _ => Real.add_one_le_exp ((6 : ℝ) / (q : ℝ)))
        rw [← Real.exp_sum] at h4
        have hsum_eq : ∑ q ∈ Q, (6 : ℝ) / (q : ℝ) = 6 * U := by
          dsimp only [U]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rwa [hsum_eq] at h4
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    linarith
  have hbig_le : (S_big.card : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * (Real.exp (-3 * U) + (1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U)) +
        ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1) := by
    have h1 := hbonf_sum.trans (Finset.sum_le_sum hterm_err)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left hmain_split (Nat.cast_nonneg (N + 1))
    linarith
  have hsplit_r : (S_good.card : ℝ) = (S_small.card : ℝ) + (S_big.card : ℝ) := by exact_mod_cast hsplit
  have hsmall_r : (S_small.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hsmall_le
  linarith

private lemma nat_pow4_le_two_pow (T : ℕ) (hT : 20 ≤ T) : T ^ 4 ≤ 2 ^ T := by
  induction T with
  | zero => omega
  | succ T ih =>
    by_cases h20 : T < 20
    · have : T = 19 := by omega
      subst this; decide
    · have hT20 : 20 ≤ T := by omega
      have hih := ih hT20
      have h2 : 20 * T ≤ T * T := Nat.mul_le_mul_right T hT20
      have h3 : 20 * (T * T) ≤ T * T * T := Nat.mul_le_mul_left (T * T) hT20 |> fun h => by linarith
      have hstep : (T + 1) ^ 4 ≤ 2 * T ^ 4 := by
        have hpow : T ^ 4 = T * (T * T * T) := by ring
        have hexp : (T + 1) ^ 4 = T * (T * T * T) + 4 * (T * T * T) + 6 * (T * T) + 4 * T + 1 := by ring
        have h4 : 20 * (T * T * T) ≤ T * (T * T * T) := Nat.mul_le_mul_right (T * T * T) hT20
        omega
      rw [pow_succ' 2 T]
      omega

private lemma nat_pow3_le_two_pow_half (T : ℕ) (hT : 40 ≤ T) : T ^ 3 ≤ 2 ^ (T / 2) := by
  set k := T / 2
  have hk : 20 ≤ k := by omega
  have h4 : k ^ 4 ≤ 2 ^ k := nat_pow4_le_two_pow k hk
  have hTle : T ≤ 2 * k + 1 := by omega
  have h1 : T ^ 3 ≤ (2 * k + 1) ^ 3 := Nat.pow_le_pow_left hTle 3
  have h2 : (2 * k + 1) ^ 3 ≤ k ^ 4 := by
    have hk2 : 20 * k ≤ k * k := Nat.mul_le_mul_right k hk
    have hk3 : 20 * (k * k) ≤ k * k * k := by
      have h := Nat.mul_le_mul_right (k * k) hk
      have hassoc : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
      omega
    have hk4 : 20 * (k * k * k) ≤ k * (k * k * k) := Nat.mul_le_mul_right (k * k * k) hk
    have he1 : (2 * k + 1) ^ 3 = 8 * (k * k * k) + 12 * (k * k) + 6 * k + 1 := by ring
    have he2 : k ^ 4 = k * (k * k * k) := by ring
    omega
  exact le_trans (le_trans h1 h2) h4

private lemma piece34_nat_bound {C L T N : ℕ}
    (hT4 : T ^ 4 ≤ L) (hT400 : 400 ≤ T) (hCT : C + 120 ≤ T)
    (hL_lt : L < 2 ^ (T + 1)) (h2L : 2 ^ L ≤ N) :
    let m := L / (100 * T)
    let y := 2 ^ m
    let r := 15 * T
    4 * C * L ^ 2 * (y + (4 * (y + 1)) ^ (2 * r + 1)) ≤ 2 * N := by
  intro m y r
  have h1000T : 1000 * T ≤ L := by
    have h2 : 400 * T ≤ T * T := Nat.mul_le_mul_right T hT400
    have h3 : 400 * (T * T) ≤ T * T * T := by
      have h := Nat.mul_le_mul_right (T * T) hT400
      have hassoc : T * (T * T) = T * T * T := (Nat.mul_assoc T T T).symm
      omega
    have h4 : T ^ 4 = T * (T * T * T) := by ring
    have h5 : 400 * (T * T * T) ≤ T * (T * T * T) := Nat.mul_le_mul_right (T * T * T) hT400
    omega
  have hy1_le : 4 * (y + 1) ≤ 2 ^ (m + 3) := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
    dsimp only [y]
    omega
  have herr_pow : (4 * (y + 1)) ^ (2 * r + 1) ≤ 2 ^ ((m + 3) * (30 * T + 1)) := by
    have hr_eq : 2 * r + 1 = 30 * T + 1 := by omega
    rw [hr_eq]
    calc
      (4 * (y + 1)) ^ (30 * T + 1) ≤ (2 ^ (m + 3)) ^ (30 * T + 1) :=
        Nat.pow_le_pow_left hy1_le (30 * T + 1)
      _ = 2 ^ ((m + 3) * (30 * T + 1)) := (pow_mul 2 (m + 3) (30 * T + 1)).symm
  have hm_mul : 100 * (T * m) ≤ L := by
    have := Nat.mul_div_le L (100 * T)
    rwa [Nat.mul_assoc] at this
  have hexp_half : (m + 3) * (30 * T + 1) ≤ L / 2 := by
    have h1 : (m + 3) * (30 * T + 1) ≤ 31 * (T * m) + 93 * T := by
      have hexp : (m + 3) * (30 * T + 1) = 30 * (T * m) + m + 90 * T + 3 := by ring
      have hm1 : m ≤ T * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have h2 : 31 * (T * m) ≤ 31 * L / 100 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 100)).mpr (by omega)
    have h3 : 93 * T ≤ L / 10 :=
      (Nat.le_div_iff_mul_le (by omega : 0 < 10)).mpr (by omega)
    omega
  have hy_le : y ≤ 2 ^ (L / 2) := by
    have hm_half : m ≤ L / 2 := by
      have h2m : 2 * m ≤ 100 * (T * m) := by
        have h1 : 2 ≤ 100 * T := by omega
        have h2 := Nat.mul_le_mul_right m h1
        rwa [Nat.mul_assoc] at h2
      omega
    exact Nat.pow_le_pow_right (by omega) hm_half
  have hboth : y + (4 * (y + 1)) ^ (2 * r + 1) ≤ 2 * 2 ^ (L / 2) := by
    have he_le : (4 * (y + 1)) ^ (2 * r + 1) ≤ 2 ^ (L / 2) :=
      le_trans herr_pow (Nat.pow_le_pow_right (by omega) hexp_half)
    omega
  have hC_pow : 4 * C ≤ 2 ^ (C + 3) := by
    have hlt : C < 2 ^ C := Nat.lt_two_pow_self
    have : 2 ^ (C + 3) = 8 * 2 ^ C := by rw [pow_add]; ring
    omega
  have hL2 : L ^ 2 ≤ 2 ^ (2 * T + 2) := by
    have h1 := Nat.pow_le_pow_left hL_lt.le 2
    rw [← pow_mul] at h1
    have heq : (T + 1) * 2 = 2 * T + 2 := by omega
    rwa [heq] at h1
  have hsum_exp : C + 3 + (2 * T + 2) + L / 2 ≤ L := by omega
  calc
    4 * C * L ^ 2 * (y + (4 * (y + 1)) ^ (2 * r + 1))
      ≤ 2 ^ (C + 3) * 2 ^ (2 * T + 2) * (2 * 2 ^ (L / 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hC_pow hL2) hboth
    _ = 2 * 2 ^ (C + 3 + (2 * T + 2) + L / 2) := by
        simp only [← pow_add]; ring
    _ ≤ 2 * 2 ^ L := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hsum_exp)
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 h2L

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

private theorem h3_proof :
    ∀ k : ℕ, 22 ≤ k → ∀ h : ℕ, 0 < h → h < 2 * k →
      ∀ C : ℕ, ∃ B : ℕ, ∀ N ≥ B,
        C * (Nat.log 2 N) ^ 2 *
          ((Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime ∧ (p + h).Prime)).card ≤ N := by
  intro k hk h hh hhk C
  by_cases hodd : h % 2 = 1
  · refine ⟨0, fun N _ => ?_⟩
    have hempty : (Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime ∧ (p + h).Prime) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpr := (Finset.mem_filter.mp hp).2
      have hp_odd : p % 2 = 1 := by
        have := hpr.1.eq_two_or_odd
        omega
      have hph_even : 2 ∣ p + h := by omega
      rcases (Nat.dvd_prime hpr.2.2).mp hph_even with h1 | h2
      · omega
      · omega
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le N
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨0, fun N _ => by simp⟩
  let K0 : ℕ := 12 * k + C + 120
  let T0 : ℕ := 4 * K0
  refine ⟨2 ^ (2 ^ T0), fun N hN => ?_⟩
  set L := Nat.log 2 N
  have hL_ge : 2 ^ T0 ≤ L := by
    have h1 : Nat.log 2 (2 ^ (2 ^ T0)) ≤ Nat.log 2 N := Nat.log_mono_right hN
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  set T := Nat.log 2 L
  have hT_ge : T0 ≤ T := by
    have h1 : Nat.log 2 (2 ^ T0) ≤ Nat.log 2 L := Nat.log_mono_right hL_ge
    rwa [Nat.log_pow (by omega : 1 < 2)] at h1
  have hT_pos : 0 < T := by omega
  have hL_pos : 0 < L := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 2)) hL_ge
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < 2)) hN
  have h2T_le_L : 2 ^ T ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt_2T1 : L < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) L
  have h2L_le_N : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  clear hN hL_ge
  set m := L / (100 * T)
  set y := 2 ^ m
  set r := 15 * T
  have hT4_le_L : T ^ 4 ≤ L := le_trans (nat_pow4_le_two_pow T (by omega)) h2T_le_L
  have h1000T : 1000 * T ≤ L := by
    have hT400 : 400 ≤ T := by omega
    have h2 : 400 * T ≤ T * T := Nat.mul_le_mul_right T hT400
    have h3 : 400 * (T * T) ≤ T * T * T := by
      have h := Nat.mul_le_mul_right (T * T) hT400
      have hassoc : T * (T * T) = T * T * T := (Nat.mul_assoc T T T).symm
      omega
    have h4 : T ^ 4 = T * (T * T * T) := by ring
    have h5 : 400 * (T * T * T) ≤ T * (T * T * T) := Nat.mul_le_mul_right (T * T * T) hT400
    omega
  have hm_ge : 10 ≤ m :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 100 * T)).mpr (by omega)
  have hbrun := brun_sieve_bound hh hhk hk N y r
  dsimp only at hbrun
  let Q := (Finset.Icc (2 * k + 1) y).filter Nat.Prime
  let U := ∑ q ∈ Q, (1 : ℝ) / (q : ℝ)
  let S_good := (Finset.Icc 3 N).filter (fun p => p.Prime ∧ (p + 2 * k).Prime ∧ (p + h).Prime)
  have hm_le_2T1 : m ≤ 2 ^ (T + 1) := le_trans (Nat.div_le_self L (100 * T)) hL_lt_2T1.le
  have hU_upper : U ≤ 5 + 2 * (T : ℝ) := by
    have hsub : Q ⊆ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime := fun q hq => by
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h1.2⟩, (Finset.mem_filter.mp hq).2⟩
    have h1 : U ≤ ∑ p ∈ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h2 := mertens_upper m (T + 1) hm_le_2T1
    push_cast at h2
    linarith
  have hU_lower_exp : 1 + (m : ℝ) / 2 ≤ Real.exp (U + (2 * k + 2 : ℕ)) := by
    have hPsub : (Finset.Icc 2 (2 ^ m)).filter Nat.Prime ⊆
        Q ∪ (Finset.Icc 2 (2 * k)).filter Nat.Prime := by
      intro p hp
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_union]
      by_cases hpk : p ≤ 2 * k
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1.1, hpk⟩, h2⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h1.2⟩, h2⟩)
    have hsmall_p : ∑ p ∈ (Finset.Icc 2 (2 * k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ (2 * k : ℕ) := by
      calc
        ∑ p ∈ (Finset.Icc 2 (2 * k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ (Finset.Icc 2 (2 * k)).filter Nat.Prime, (1 : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact_mod_cast (by omega : 1 ≤ p)
            exact div_le_one_of_le₀ hp1 (by positivity)
        _ = (((Finset.Icc 2 (2 * k)).filter Nat.Prime).card : ℝ) := by simp
        _ ≤ ((2 * k : ℕ) : ℝ) := by
            have hle : ((Finset.Icc 2 (2 * k)).filter Nat.Prime).card ≤ 2 * k :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
            exact_mod_cast hle
    have hsum_le : ∑ p ∈ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        U + (2 * k : ℕ) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        hPsub fun _ _ _ => by positivity
      have h2 := Finset.sum_union_inter (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        (s₁ := Q) (s₂ := (Finset.Icc 2 (2 * k)).filter Nat.Prime)
      have h3 : 0 ≤ ∑ p ∈ Q ∩ (Finset.Icc 2 (2 * k)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    calc
      1 + (m : ℝ) / 2 ≤ Real.exp ((∑ p ∈ (Finset.Icc 2 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 2) :=
        mertens_lower_exp m
      _ ≤ Real.exp (U + (2 * k + 2 : ℕ)) := by
        apply Real.exp_le_exp.mpr
        push_cast at hsum_le ⊢
        linarith
  have h1m_pos : (0 : ℝ) < 1 + (m : ℝ) / 2 := by positivity
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC0
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN_pos]
  -- Piece 1: Main term ≤ N / (4 * C * L^2)
  have hpiece1 : 4 * (C : ℝ) * (L : ℝ) ^ 2 * (((N + 1 : ℕ) : ℝ) * Real.exp (-3 * U)) ≤ (N : ℝ) := by
    have hexp_inv : Real.exp (-3 * U) ≤ Real.exp (6 * k + 6 : ℕ) / (1 + (m : ℝ) / 2) ^ 3 := by
      rw [le_div_iff₀ (pow_pos h1m_pos 3)]
      have h3 : (1 + (m : ℝ) / 2) ^ 3 ≤ Real.exp (U + (2 * k + 2 : ℕ)) ^ 3 :=
        pow_le_pow_left₀ h1m_pos.le hU_lower_exp 3
      rw [← Real.exp_nat_mul] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-3 * U)).le
      rw [← Real.exp_add] at hmul
      have heq : -3 * U + (3 : ℕ) * (U + ((2 * k + 2 : ℕ) : ℝ)) = ((6 * k + 6 : ℕ) : ℝ) := by
        push_cast; ring
      rwa [heq] at hmul
    have hexp_pow2 : Real.exp (6 * k + 6 : ℕ) ≤ ((2 ^ (12 * k + 12) : ℕ) : ℝ) := by
      have h1 : Real.exp (6 * k + 6 : ℕ) = (Real.exp 1) ^ (6 * k + 6) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [h1]
      have h2 : (Real.exp 1) ^ (6 * k + 6) ≤ (4 : ℝ) ^ (6 * k + 6) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [exp_one_le_three]) _
      have h4 : (4 : ℝ) ^ (6 * k + 6) = ((2 ^ (12 * k + 12) : ℕ) : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        push_cast
        congr 1; omega
      linarith
    have hm_low : (L : ℝ) ≤ 400 * (T : ℝ) * (1 + (m : ℝ) / 2) := by
      have hdm : 100 * T * m + L % (100 * T) = L := Nat.div_add_mod L (100 * T)
      have hmod := Nat.mod_lt L (by omega : 0 < 100 * T)
      have hLle : L ≤ 100 * T * m + 100 * T := by omega
      have hLler : (L : ℝ) ≤ 100 * (T : ℝ) * (m : ℝ) + 100 * (T : ℝ) := by exact_mod_cast hLle
      nlinarith
    have hcube : (L : ℝ) ^ 3 ≤ (400 * (T : ℝ)) ^ 3 * (1 + (m : ℝ) / 2) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hL_rpos.le hm_low 3
    have hmain_num : 8 * C * 2 ^ (12 * k + 12) * 400 ^ 3 * T ^ 3 ≤ L := by
      have hC_pow : 8 * C ≤ 2 ^ (C + 4) := by
        have hlt : C < 2 ^ C := Nat.lt_two_pow_self
        have : 2 ^ (C + 4) = 16 * 2 ^ C := by rw [pow_add]; ring
        omega
      have h400 : 400 ^ 3 ≤ 2 ^ 26 := by decide
      have hT3 : T ^ 3 ≤ 2 ^ (T / 2) := nat_pow3_le_two_pow_half T (by omega)
      calc
        8 * C * 2 ^ (12 * k + 12) * 400 ^ 3 * T ^ 3
          ≤ 2 ^ (C + 4) * 2 ^ (12 * k + 12) * 2 ^ 26 * 2 ^ (T / 2) := by gcongr
        _ = 2 ^ (C + 4 + (12 * k + 12) + 26 + T / 2) := by simp only [← pow_add]
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ L := h2T_le_L
    have hmain_num_r :
        8 * (C : ℝ) * ((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 ≤ (L : ℝ) := by
      have h1 : ((8 * C * 2 ^ (12 * k + 12) * 400 ^ 3 * T ^ 3 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast hmain_num
      push_cast at h1 ⊢
      linarith
    have h1 : 4 * (C : ℝ) * (L : ℝ) ^ 2 * (((N + 1 : ℕ) : ℝ) * Real.exp (-3 * U)) ≤
        8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 * (((2 ^ (12 * k + 12) : ℕ) : ℝ) / (1 + (m : ℝ) / 2) ^ 3) := by
      have hle : ((N + 1 : ℕ) : ℝ) * Real.exp (-3 * U) ≤
          2 * (N : ℝ) * (((2 ^ (12 * k + 12) : ℕ) : ℝ) / (1 + (m : ℝ) / 2) ^ 3) := by
        refine mul_le_mul hN1_le (hexp_inv.trans (div_le_div_of_nonneg_right hexp_pow2 (by positivity)))
          (Real.exp_pos _).le (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * (C : ℝ) * (L : ℝ) ^ 2)
      linarith
    refine h1.trans ?_
    have hdiv : ((2 ^ (12 * k + 12) : ℕ) : ℝ) / (1 + (m : ℝ) / 2) ^ 3 ≤
        ((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 / (L : ℝ) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos h1m_pos 3) (pow_pos hL_rpos 3)]
      have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ ((2 ^ (12 * k + 12) : ℕ) : ℝ))
      linarith
    have h2 : 8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 *
        (((2 ^ (12 * k + 12) : ℕ) : ℝ) / (1 + (m : ℝ) / 2) ^ 3) ≤
        8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 *
          (((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 / (L : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    refine h2.trans ?_
    have hsimp : 8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 *
        (((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 / (L : ℝ) ^ 3) =
        (N : ℝ) * (8 * (C : ℝ) * ((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 / (L : ℝ)) := by
      field_simp
    rw [hsimp]
    have hle1 : 8 * (C : ℝ) * ((2 ^ (12 * k + 12) : ℕ) : ℝ) * (400 * (T : ℝ)) ^ 3 / (L : ℝ) ≤ 1 :=
      (div_le_one hL_rpos).mpr hmain_num_r
    nlinarith
  -- Piece 2: Tail term ≤ N / (4 * C * L^2)
  have hpiece2 : 4 * (C : ℝ) * (L : ℝ) ^ 2 *
      (((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U))) ≤ (N : ℝ) := by
    have h6U : Real.exp (6 * U) ≤ ((2 ^ (60 + 18 * T) : ℕ) : ℝ) := by
      have h1 : Real.exp (6 * U) ≤ Real.exp (30 + 12 * (T : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (30 + 12 * (T : ℝ)) = Real.exp 30 * (Real.exp 2) ^ (6 * T) := by
        rw [Real.exp_add, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have h30 : Real.exp 30 ≤ (2 : ℝ) ^ 60 := by
        have : Real.exp 30 = (Real.exp 1) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have hle := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [exp_one_le_three] : Real.exp 1 ≤ 4) 30
        have h4 : (4 : ℝ) ^ 30 = (2 : ℝ) ^ 60 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        linarith
      have h12 : (Real.exp 2) ^ (6 * T) ≤ (2 : ℝ) ^ (18 * T) := by
        have hle := pow_le_pow_left₀ (Real.exp_pos 2).le exp_two_le_eight (6 * T)
        have h8 : (8 : ℝ) ^ (6 * T) = (2 : ℝ) ^ (18 * T) := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; congr 1; omega
        linarith
      rw [h2] at h1
      have hmul := mul_le_mul h30 h12 (by positivity) (by positivity)
      rw [← pow_add] at hmul
      exact h1.trans (by exact_mod_cast hmul)
    have htail_rat : (1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U) ≤
        ((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ) := by
      have h1 : (1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U) ≤
          (1 / 2 : ℝ) ^ (30 * T + 1) * ((2 ^ (60 + 18 * T) : ℕ) : ℝ) := by
        have hr_eq : 2 * r + 1 = 30 * T + 1 := by omega
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_left h6U (by positivity)
      refine h1.trans ?_
      have hpow_eq : (1 / 2 : ℝ) ^ (30 * T + 1) * ((2 ^ (60 + 18 * T) : ℕ) : ℝ) ≤
          ((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ) := by
        rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add, ← pow_add]
        have hexp : 60 + 18 * T + 12 * T ≤ 60 + (30 * T + 1) := by omega
        exact pow_le_pow_right₀ (by norm_num) hexp
      exact hpow_eq
    have hnat_bound : 8 * C * L ^ 2 * 2 ^ 60 ≤ 2 ^ (12 * T) := by
      have hC_pow : 8 * C ≤ 2 ^ (C + 4) := by
        have hlt : C < 2 ^ C := Nat.lt_two_pow_self
        have : 2 ^ (C + 4) = 16 * 2 ^ C := by rw [pow_add]; ring
        omega
      have hL2 : L ^ 2 ≤ 2 ^ (2 * T + 2) := by
        have := Nat.pow_le_pow_left hL_lt_2T1.le 2
        rw [← pow_mul] at this
        have heq : (T + 1) * 2 = 2 * T + 2 := by omega
        rwa [heq] at this
      calc
        8 * C * L ^ 2 * 2 ^ 60 ≤ 2 ^ (C + 4) * 2 ^ (2 * T + 2) * 2 ^ 60 := by gcongr
        _ = 2 ^ (C + 4 + (2 * T + 2) + 60) := by simp only [← pow_add]
        _ ≤ 2 ^ (12 * T) := Nat.pow_le_pow_right (by omega) (by omega)
    have hnat_r : 8 * (C : ℝ) * (L : ℝ) ^ 2 * ((2 ^ 60 : ℕ) : ℝ) ≤ ((2 ^ (12 * T) : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    have hstep1 : 4 * (C : ℝ) * (L : ℝ) ^ 2 *
        (((N + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (2 * r + 1) * Real.exp (6 * U))) ≤
        8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 * (((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ)) := by
      have hle := mul_le_mul hN1_le htail_rat (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * (C : ℝ) * (L : ℝ) ^ 2)
      linarith
    refine hstep1.trans ?_
    have hsimp : 8 * (C : ℝ) * (N : ℝ) * (L : ℝ) ^ 2 * (((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ)) =
        (N : ℝ) * (8 * (C : ℝ) * (L : ℝ) ^ 2 * ((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ)) := by
      ring
    rw [hsimp]
    have hle1 : 8 * (C : ℝ) * (L : ℝ) ^ 2 * ((2 ^ 60 : ℕ) : ℝ) / ((2 ^ (12 * T) : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr hnat_r
    nlinarith
  -- Piece 3+4: y + (4 * (y + 1))^(2 * r + 1) ≤ N / (2 * C * L^2)
  have hpiece34 : 4 * (C : ℝ) * (L : ℝ) ^ 2 *
      ((y : ℝ) + ((4 * (y + 1) : ℕ) : ℝ) ^ (2 * r + 1)) ≤ 2 * (N : ℝ) := by
    have hnat_bound := piece34_nat_bound (C := C) hT4_le_L (by omega) (by omega) hL_lt_2T1 h2L_le_N
    dsimp only at hnat_bound
    have hnat_r : ((4 * C * L ^ 2 * (y + (4 * (y + 1)) ^ (2 * r + 1)) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hnat_r
  have hfinal_r : 4 * (C : ℝ) * (L : ℝ) ^ 2 * (S_good.card : ℝ) ≤ 4 * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hbrun (by positivity : 0 ≤ 4 * (C : ℝ) * (L : ℝ) ^ 2)
    linarith
  have hres_r : (C : ℝ) * (L : ℝ) ^ 2 * (S_good.card : ℝ) ≤ (N : ℝ) := by linarith
  exact_mod_cast hres_r

end OMA.P_oeis_a111183_R1_H2_R2_H3

theorem OMA.solution : OMA.R_oeis_a111183_R1_H2_R2.H3 :=
  OMA.P_oeis_a111183_R1_H2_R2_H3.h3_proof
