import OMAStatements.S_oeis_a325237

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 8325adc21a6bf957ff87ac72e5f75bd2317b7d00).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a325237.lean
Changes: added source attribution and normalized line endings.
-/

open Finset Nat Real

abbrev R (k : ℕ) : ℚ := (k.totient : ℚ) / k

lemma L1 {a b : ℕ} (h : a.Coprime b) : R (a*b) = R a * R b := by
  unfold R
  simp only [totient_mul h, cast_mul, mul_div_mul_comm]

lemma L2 {p : ℕ} (h : p.Prime) : R p = ((p : ℚ) - 1) / p := by
  unfold R
  rw [totient_prime h, cast_sub h.one_le, cast_one]

lemma L3 {p k : ℕ} (hp : p.Prime) (K96 : 2 < p)
    (hk : 0 < k) (hs : Squarefree k) (K16 : p ∣ k) (he : Even k) :
    R k ≤ R p * (1/2 : ℚ) := by
  obtain ⟨a, rfl⟩ := even_iff_two_dvd.mp he
  have K46 : p ∣ a := ((hp.dvd_mul).mp K16).resolve_left (fun h => by
    have := le_of_dvd (by decide : 0 < 2) h
    omega)
  obtain ⟨b, rfl⟩ := K46
  have K47 := coprime_of_squarefree_mul hs
  have K2 := (Nat.squarefree_mul_iff.mp hs).2.2
  rw [L1 K47, L1 (coprime_of_squarefree_mul K2)]
  have hb : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by by_contra! h; interval_cases b; simp at hk)
  have hr : R b ≤ 1 := (div_le_iff₀ hb).2 (by simpa using (show (b.totient : ℚ) ≤ b by exact_mod_cast totient_le b))
  have ht : (0 : ℚ) ≤ R p := by positivity
  have K48 : R 2 = 1/2 := by norm_num [R]
  rw [K48]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]

abbrev W (p : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Squarefree m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧
    1/2 < R m ∧ R p * R m < 1/2

lemma L4 {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    let m := ∏ x ∈ s, x
    0 < m ∧ Squarefree m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q ∈ s) ∧
      R m = ∏ q ∈ s, ((q : ℚ) - 1) / q := by
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    simp [R]
    exact fun _ h => h.ne_one
  | insert q s hq ih =>
    have K1 := hp q (mem_insert_self q s)
    obtain ⟨hm, hs, hf, hr⟩ := ih (fun p h => hp p (mem_insert_of_mem h))
    have K5 := K1.coprime_iff_not_dvd.mpr (fun hd => hq (hf q K1 hd))
    rw [prod_insert hq, prod_insert hq, L1 K5, L2 K1, hr]
    refine ⟨mul_pos K1.pos hm, Nat.squarefree_mul_iff.mpr ⟨K5, K1.squarefree, hs⟩, ?_, rfl⟩
    intro p K7 K49
    rcases K7.dvd_mul.mp K49 with hd | hd
    · have he := (dvd_prime K1).mp hd
      exact mem_insert.mpr (Or.inl (he.resolve_left K7.ne_one))
    · exact mem_insert_of_mem (hf p K7 hd)

lemma L5 {p lo hi : ℕ} (hp : p.Prime) (K17 : lo ≤ p) (K18 : p ≤ hi)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ q < lo) (r : ℚ)
    (hr : (∏ q ∈ s, ((q : ℚ) - 1) / q) = r) (K10 : 1/2 < r)
    (K50 : ((hi : ℚ)-1)*r < hi/2) : W p := by
  obtain ⟨hm, K29, K19, K8⟩ := L4 (fun q hq => (hs q hq).1)
  rw [hr] at K8
  refine ⟨_, hm, K29, fun q hq K20 => ((hs q (K19 q hq K20)).2.trans_le K17), K8 ▸ K10, ?_⟩
  rw [K8, L2 hp, div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by exact_mod_cast hp.pos)).2
  have hP : (p : ℚ) ≤ hi := by exact_mod_cast K18
  nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (show 0 ≤ r - 1/2 by linarith), K50]

lemma L6 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (K9 : p ≤ 1048576) : W p := by
  by_cases h1 : p ≤ 15
  · refine L5 hp h7 h1 {3,5} (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num) (8/15) ?_ (by norm_num) (by norm_num)
    norm_num [prod_insert]
  by_cases h2 : p ≤ 17
  · refine L5 hp (show 16 ≤ p by omega) h2 {3,7,11} ?_ (40/77) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num [prod_insert]
  by_cases h3 : p ≤ 255
  · refine L5 hp (show 18 ≤ p by omega) h3 {3,5,17} ?_ (128/255) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl <;> norm_num
    · norm_num [prod_insert]
  by_cases h4 : p ≤ 257
  · refine L5 hp (show 256 ≤ p by omega) h4 {3,5,19,97} ?_ ((2/3)*(4/5)*(18/19)*(96/97)) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [prod_insert]
  by_cases h5 : p ≤ 65535
  · refine L5 hp (show 258 ≤ p by omega) h5 {3,5,17,257} ?_ (32768/65535) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [prod_insert]
  · refine L5 hp (show 65536 ≤ p by omega) K9 {3,5,17,263,9587} ?_
      ((2/3)*(4/5)*(16/17)*(262/263)*(9586/9587)) ?_ (by norm_num) (by norm_num)
    · intro q hq; simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · norm_num [prod_insert]

lemma L7 {n : ℕ} (hn : 2 < n) :
    let P := 2*n
    let S := (Ioc n P).filter Nat.Prime
    n.centralBinom ≤ P ^ (P.sqrt + S.card) * 4^(P/3) := by
  intro P S
  let f := fun x : ℕ => x ^ n.centralBinom.factorization x
  have hP : 0 < P := by dsimp [P]; omega
  have hs : S ⊆ range (P+1) := by
    intro p hp
    have ha := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact mem_range.mpr (by omega)
  have ht : range (P/3+1) ⊆ range (P+1) \ S := by
    intro p hp
    have ha := mem_range.mp hp
    refine mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun hx => ?_⟩
    have hb := (mem_Ioc.mp (mem_filter.mp hx).1).1
    dsimp [P] at ha
    omega
  have K51 : (∏ x ∈ range (P+1) \ S, f x) = ∏ x ∈ range (P/3+1), f x := by
    symm
    apply prod_subset ht
    intro p hp K30
    have hx := mem_sdiff.mp hp
    have K97 := mem_range.mp hx.1
    have K7 : P/3 < p := by simpa only [mem_range, not_lt, succ_le_iff] using K30
    by_cases K31 : p.Prime
    · have K52 : p ≤ n := by
        by_contra! h
        exact hx.2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, by omega⟩, K31⟩)
      have hh : 2*n < 3*p := by dsimp [P] at K7; omega
      simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hn K52 hh]
    · simp [f, factorization_eq_zero_of_not_prime _ K31]
  have hS : ∏ x ∈ S, f x ≤ P^S.card := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => zero_le _) (fun _ _ => pow_factorization_choose_le hP)
  have K53 : ∏ x ∈ range (P/3+1), f x ≤ P ^ P.sqrt * 4^(P/3) := by
    let T := (range (P/3+1)).filter Nat.Prime
    have ht : ∏ x ∈ T, f x = ∏ x ∈ range (P/3+1), f x := by
      refine prod_filter_of_ne (fun p _ h => ?_)
      contrapose h
      simp [f, factorization_eq_zero_of_not_prime _ h]
    rw [← ht, ← prod_filter_mul_prod_filter_not T (· ≤ P.sqrt)]
    apply mul_le_mul'
    · have hS : (T.filter (· ≤ P.sqrt)).card ≤ P.sqrt := by
        have K21 : T.filter (· ≤ P.sqrt) ⊆ Icc 1 P.sqrt := by
          intro p hp
          have hx := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(mem_filter.mp hx.1).2.one_le, hx.2⟩
        simpa using card_le_card K21
      refine le_trans (prod_le_prod (g := fun _ => P) (fun _ _ => zero_le _) (fun _ _ => pow_factorization_choose_le hP)) ?_
      rw [prod_const]
      exact pow_right_mono₀ hP hS
    · refine le_trans (prod_le_prod (g := id) (fun _ _ => zero_le _) (fun p hp => ?_)) ?_
      · have hx := mem_filter.mp hp
        exact (pow_right_mono₀ (mem_filter.mp hx.1).2.one_le
          (factorization_choose_le_one (sqrt_lt'.mp (not_le.mp hx.2)))).trans (pow_one p).le
      · refine le_trans (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun _ _ => zero_le _) ?_) (primorial_le_four_pow _)
        exact fun p hp _ => (mem_filter.mp hp).2.one_le
  calc
    n.centralBinom = (∏ x ∈ range (P+1) \ S, f x) * ∏ x ∈ S, f x := by
      rw [prod_sdiff hs]
      exact n.prod_pow_factorization_centralBinom.symm
    _ ≤ (P ^ P.sqrt * 4^(P/3)) * P^S.card := mul_le_mul' (K51 ▸ K53) hS
    _ = _ := by rw [pow_add]; ac_rfl

lemma L8 {n : ℕ} (hn : 2^20 ≤ 2*n) :
    8 * (2*n).sqrt < ((Ioc n (2*n)).filter Nat.Prime).card := by
  let P := 2*n
  let r := P.sqrt
  have hP : 2^20 ≤ P := hn
  have hr : 1024 ≤ r := by
    exact le_sqrt.mpr (by norm_num; omega)
  have K22 : r*r ≤ P := by simpa [r, pow_two] using sqrt_le' P
  have K54 : P < (r+1)*(r+1) := by simpa [r, pow_two] using lt_succ_sqrt' P
  have K55 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have K11 : (1024 : ℝ) ≤ r := by exact_mod_cast hr
  have K56 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have K57 : Real.log (P : ℝ) ≤ (r : ℝ) / 32 * Real.log 2 := by
    have h1 : Real.log (P : ℝ) ≤ Real.log (((r : ℝ)+1)^2) :=
      Real.log_le_log K56 (by exact_mod_cast (show P ≤ (r+1)^2 by simpa [pow_two] using K54.le))
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((r : ℝ)+1)/1024 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow] at h2
    rw [Real.log_pow] at h1
    have hh := mul_nonneg (show 0 ≤ (r : ℝ) - 1024 by linarith) (show 0 ≤ Real.log 2 - 1/2 by linarith)
    norm_num at h1 h2
    nlinarith only [h1, h2, hh, K11, K55]
  by_contra! hs
  change _ ≤ 8 * r at hs
  have K58 : 4 ≤ n := by dsimp [P] at hP; omega
  have hb := L7 (show 2 < n by omega)
  change n.centralBinom ≤ P ^ (r + _) * 4^(P/3) at hb
  have K12 : n.centralBinom ≤ P ^ (9*r) * 4^(P/3) := by
    apply hb.trans
    gcongr
    · omega
    · omega
  have K59 := four_pow_lt_mul_centralBinom n K58
  have K60 : 4^n < P^(9*r+1) * 4^(P/3) := by
    calc
      4^n < n * n.centralBinom := K59
      _ ≤ P * (P^(9*r) * 4^(P/3)) := mul_le_mul' (by dsimp [P]; omega) K12
      _ = _ := by rw [pow_succ]; ac_rfl
  have K61 : (0 : ℝ) < (4 : ℝ)^n := by positivity
  have hl : Real.log ((4 : ℝ)^n) < Real.log ((P : ℝ)^(9*r+1) * (4 : ℝ)^(P/3)) :=
    Real.log_lt_log K61 (by exact_mod_cast K60)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    show (4 : ℝ) = 2^2 by norm_num, Real.log_pow] at hl
  have K20 : ((P/3 : ℕ) : ℝ) ≤ (P : ℝ)/3 := by
    apply (le_div_iff₀ (by norm_num)).2
    exact_mod_cast (div_mul_le_self P 3)
  have K62 : (P : ℝ) = 2 * (n : ℝ) := by simp [P]
  have K29 : (r : ℝ)*(r : ℝ) ≤ P := by exact_mod_cast K22
  have he : ((9*r+1 : ℕ) : ℝ) * ((r : ℝ)/32) ≤ (P : ℝ)/3 := by
    push_cast
    nlinarith
  have K23 := mul_le_mul_of_nonneg_left K57 (show 0 ≤ ((9*r+1 : ℕ) : ℝ) by positivity)
  have K24 := mul_le_mul_of_nonneg_right he (show 0 ≤ Real.log 2 by linarith)
  have K32 := mul_le_mul_of_nonneg_right K20 (show 0 ≤ (2 : ℝ)*Real.log 2 by linarith)
  rw [← mul_assoc] at K23
  rw [K62] at K24 K32
  norm_num at hl K23 K24
  linarith only [hl,K23,K24,K32]

noncomputable abbrev w (q : ℕ) : ℝ := Real.log ((q : ℝ) / ((q : ℝ) - 1))

lemma L9 {q : ℕ} (hq : 2 ≤ q) : 0 < w q := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  exact Real.log_pos ((lt_div_iff₀ (by linarith)).2 (by linarith))

lemma L10 {q : ℕ} (hq : 2 ≤ q) : w q ≤ 1 / ((q : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h' : 0 < (q : ℝ) - 1 := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (q : ℝ)) h')
  have he : (q : ℝ) / ((q : ℝ) - 1) - 1 = 1 / ((q : ℝ) - 1) := by field_simp; ring
  exact hh.trans_eq he

lemma L11 {a b : ℕ} (ha : 2 ≤ a) (K13 : b < 2*a) (hb : a ≤ b) :
    w a ≤ 2 * w b := by
  have K33 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have K12 : (a:ℝ) ≤ b := by exact_mod_cast hb
  have K63 : (b:ℝ) + 1 ≤ 2 * (a:ℝ) := by exact_mod_cast (show b+1 ≤ 2*a by omega)
  have K3 : 0 < (a:ℝ)-1 := by linarith
  have K4 : 0 < (b:ℝ)-1 := by linarith
  have hh : (a:ℝ)/((a:ℝ)-1) ≤ ((b:ℝ)/((b:ℝ)-1))^2 := by
    rw [div_pow, div_le_div_iff₀ K3 (sq_pos_of_pos K4)]
    have h := mul_nonneg (show 0 ≤ (b:ℝ)-1/2 by linarith) (show 0 ≤ 2*(a:ℝ)-(b:ℝ)-1 by linarith)
    nlinarith only [h, K4]
  have K64 := Real.log_le_log (div_pos (by linarith : 0 < (a:ℝ)) K3) hh
  rwa [Real.log_pow, cast_two] at K64

lemma L12 {p a b : ℕ} (hp : 7 ≤ p) (ha : p < 2*a) (K13 : a < b) (hb : b ≤ p) :
    ((b : ℝ) - a) / (p : ℝ)^2 ≤ w a - w b ∧ w a - w b < w p := by
  have K30 : (7:ℝ) ≤ p := by exact_mod_cast hp
  have K33 : (p:ℝ)+1 ≤ 2*(a:ℝ) := by exact_mod_cast (show p+1 ≤ 2*a by omega)
  have K63 : (a:ℝ) < b := by exact_mod_cast K13
  have K12 : (b:ℝ) ≤ p := by exact_mod_cast hb
  have K3 : 0 < (a:ℝ)-1 := by linarith
  have K4 : 0 < (b:ℝ)-1 := by linarith
  have K34 : 0 < (p:ℝ)-1 := by linarith
  have hA : 0 < (a:ℝ)*((b:ℝ)-1) := mul_pos (by linarith) K4
  have hB : 0 < (b:ℝ)*((a:ℝ)-1) := mul_pos (by linarith) K3
  have he : w a - w b = Real.log ((a:ℝ)*((b:ℝ)-1) / ((b:ℝ)*((a:ℝ)-1))) := by
    unfold w
    rw [← Real.log_div (div_pos (by linarith : 0 < (a:ℝ)) K3).ne'
      (div_pos (by linarith : 0 < (b:ℝ)) K4).ne']
    congr 1
    field_simp [K3.ne', K4.ne', show (b:ℝ) ≠ 0 by linarith]
  rw [he]
  constructor
  · have K35 := one_sub_inv_le_log_of_pos (div_pos hA hB)
    rw [inv_div] at K35
    refine le_trans ?_ K35
    have K65 : 1 - ((b:ℝ)*((a:ℝ)-1)) / ((a:ℝ)*((b:ℝ)-1)) =
       ((b:ℝ)-a)/((a:ℝ)*((b:ℝ)-1)) := by
      apply (eq_div_iff hA.ne').2
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hA.ne']
      ring
    rw [K65]
    gcongr
    calc
      (a:ℝ)*((b:ℝ)-1) ≤ (p:ℝ)*(p:ℝ) := mul_le_mul (by linarith) (by linarith) K4.le (by linarith)
      _ = (p:ℝ)^2 := by ring
  · apply Real.log_lt_log (div_pos hA hB)
    have h1 : (a:ℝ)/((a:ℝ)-1) ≤ ((p:ℝ)+1)/((p:ℝ)-1) := by
      rw [div_le_div_iff₀ K3 K34]
      nlinarith only [K33]
    have h2 : ((b:ℝ)-1)/(b:ℝ) ≤ ((p:ℝ)-1)/(p:ℝ) := by
      rw [div_le_div_iff₀ (by linarith : 0 < (b:ℝ)) (by linarith : 0 < (p:ℝ))]
      nlinarith only [K12]
    calc
      _ = ((a:ℝ)/((a:ℝ)-1))*(((b:ℝ)-1)/(b:ℝ)) := by rw [_root_.div_mul_div_comm]; ring_nf
      _ ≤ (((p:ℝ)+1)/((p:ℝ)-1))*(((p:ℝ)-1)/(p:ℝ)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((p:ℝ)+1)/(p:ℝ) := by field_simp
      _ < (p:ℝ)/((p:ℝ)-1) := by
        rw [div_lt_div_iff₀ (by linarith : 0 < (p:ℝ)) K34]
        nlinarith

abbrev H (s : Finset ℕ) (z : ℝ) : Prop :=
  ∃ t : Finset ℕ, t ⊆ s ∧ ∑ q ∈ t, w q = z

abbrev M (s : Finset ℕ) (ε a b : ℝ) : Prop :=
  H s a ∧ a ≤ b ∧ ∀ x, a < x → x ≤ b → ∃ z, H s z ∧ x-ε < z ∧ z < x

lemma L13 {s t : Finset ℕ} {z : ℝ} (h : s ⊆ t) (hz : H s z) : H t z := by
  obtain ⟨u, hu, hz⟩ := hz
  exact ⟨u, hu.trans h, hz⟩

lemma L14 {s t : Finset ℕ} {q : ℕ} {z : ℝ} (h : s ⊆ t) (hq : q ∈ t)
    (K66 : q ∉ s) (hz : H s z) : H t (z+w q) := by
  obtain ⟨u, hu, hz⟩ := hz
  exact ⟨insert q u, insert_subset_iff.mpr ⟨hq, hu.trans h⟩, by
    rw [sum_insert (fun hh => K66 (hu hh)), hz, add_comm]⟩

lemma L15 {s t : Finset ℕ} {ε a b c d : ℝ} (h : M s ε a b) (K98 : c ≤ d)
    (hc : ∀ z, H s z → H t (z+c)) (hd : ∀ z, H s z → H t (z+d))
    (hg : d-c ≤ b-a ∨ d-c < ε) : M t ε (a+c) (b+d) := by
  refine ⟨hc a h.1, by linarith [h.2.1], ?_⟩
  intro x hx hy
  by_cases K99 : x ≤ b+c
  · obtain ⟨z, hz, K67, K68⟩ := h.2.2 (x-c) (by linarith) (by linarith)
    exact ⟨z+c, hc z hz, by linarith, by linarith⟩
  by_cases K100 : a+d < x
  · obtain ⟨z, hz, K67, K68⟩ := h.2.2 (x-d) (by linarith) (by linarith)
    exact ⟨z+d, hd z hz, by linarith, by linarith⟩
  exact ⟨a+c, hc a h.1, by rcases hg with hg | hg <;> linarith, hx⟩

lemma L16 {s : Finset ℕ} {ε a b : ℝ} {q : ℕ} (h : M s ε a b)
    (hq : q ∉ s) (K25 : 0 ≤ w q) (K6 : w q ≤ b-a) :
    M (insert q s) ε a (b+w q) := by
  simpa only [add_zero] using L15 h K25
    (fun z hz => by simpa only [add_zero] using L13 (subset_insert q s) hz)
    (fun z hz => L14 (subset_insert q s) (mem_insert_self q s) hq hz)
    (Or.inl (by linarith) : w q - 0 ≤ b-a ∨ w q - 0 < ε)

lemma L17 {p : ℕ} (hp : 7 ≤ p) (d j : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ s, p < 2*x ∧ x < p) (K69 : d+2*j ≤ s.card) :
    ∃ a b, M s (w p) a b ∧ a ≤ (j : ℝ)*(3/p) ∧ (j : ℝ)*d/(p : ℝ)^2 ≤ b-a := by
  induction j generalizing s with
  | zero =>
    refine ⟨0, 0, ⟨⟨∅, empty_subset _, by simp⟩, le_rfl, ?_⟩, by simp, by simp⟩
    intro x hx K70
    exact (hx.not_ge K70).elim
  | succ j ih =>
    have hn : s.Nonempty := card_pos.mp (by omega)
    let u := s.min' hn
    let v := s.max' hn
    have hu : u ∈ s := s.min'_mem hn
    have hv : v ∈ s := s.max'_mem hn
    have K101 : s.card ≤ v+1-u := by
      have K21 : s ⊆ Icc u v := fun x hx =>
        mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
      simpa using card_le_card K21
    have K71 : u < v := by omega
    let t := (s.erase u).erase v
    have K72 : u ∉ t := fun h => (notMem_erase u s) (mem_of_mem_erase h)
    have K73 : v ∉ t := notMem_erase v _
    have K26 : t ⊆ s := (erase_subset v _).trans (erase_subset u _)
    have K102 : t.card = s.card - 2 := by
      dsimp [t]
      rw [card_erase_of_mem (mem_erase.mpr ⟨by omega, hv⟩), card_erase_of_mem hu]
      omega
    obtain ⟨a,b,K13,K74,K75⟩ := ih t (fun x hx => hs x (K26 hx)) (by omega)
    obtain ⟨K17,K18⟩ := L12 hp (hs u hu).1 K71 (hs v hv).2.le
    have hd : (d : ℝ) ≤ (v:ℝ)-u := by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast (show d+u ≤ v by omega)
    have hδ : (d : ℝ)/(p : ℝ)^2 ≤ w u-w v :=
      (div_le_div_of_nonneg_right hd (by positivity)).trans K17
    have K27 := L15 K13 (show w v ≤ w u by
      have h0 : (0:ℝ) ≤ (d : ℝ)/(p : ℝ)^2 := by positivity
      linarith only [h0,hδ]) (fun _ => L14 K26 hv K73) (fun _ => L14 K26 hu K72) (Or.inr K18)
    have K76 : w v ≤ 3 / (p : ℝ) := by
      have K103 : p < 2*v := (hs v hv).1
      have hc : (p : ℝ)+1 ≤ 2*(v : ℝ) := by exact_mod_cast (show p+1 ≤ 2*v by omega)
      have K36 : (7 : ℝ) ≤ p := by exact_mod_cast hp
      apply (L10 (show 2 ≤ v by omega)).trans
      rw [div_le_div_iff₀ (by linarith : 0 < (v:ℝ)-1) (by linarith : 0 < (p:ℝ))]
      linarith
    refine ⟨a+w v, b+w u, K27, ?_, ?_⟩
    · push_cast
      linarith only [K74, K76]
    · push_cast
      rw [add_mul, add_div, one_mul]
      linarith only [K75, hδ]

lemma L18 {q : ℕ} (hq : q.Prime) (h7 : 7 < q) :
    ∃ t : ℕ, t.Prime ∧ 7 ≤ t ∧ t < q ∧ q < 2*t := by
  by_cases h : q < 14
  · exact ⟨7, by norm_num, le_rfl, h7, h⟩
  have ho : q % 2 = 1 := odd_iff.mp (hq.odd_of_ne_two (by omega))
  obtain ⟨t, ht, h1, h2⟩ := bertrand (q/2) (by omega)
  exact ⟨t, ht, by omega, by omega, by omega⟩

lemma L19 {p : ℕ} {ε a : ℝ} (q : ℕ) (s : Finset ℕ) (b : ℝ)
    (hq : q.Prime) (h7 : 7 ≤ q) (K1 : q < p)
    (hs : ∀ r ∈ s, r.Prime ∧ q < r ∧ r < p)
    (hm : M s ε a b) (K6 : w q ≤ b-a) :
    ∃ t c, (∀ r ∈ t, r.Prime ∧ r < p) ∧ M t ε a c ∧ b+w 7+w 5+w 3 ≤ c := by
  induction q using Nat.strong_induction_on generalizing s b with
  | h q ih =>
    have K37 := L9 (show 2 ≤ q by omega)
    have K38 := L16 hm (fun h => (lt_irrefl q) (hs q h).2.1) K37.le K6
    have K2 : ∀ r ∈ insert q s, r.Prime ∧ q ≤ r ∧ r < p := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact ⟨hq, le_rfl, K1⟩
      · exact ⟨(hs r hr).1, (hs r hr).2.1.le, (hs r hr).2.2⟩
    by_cases he : q = 7
    · subst q
      have K77 : 5 ∉ insert 7 s := fun h => by have := (K2 5 h).2.1; omega
      have h5 := L9 (by decide : 2 ≤ 5)
      have h3 := L9 (by decide : 2 ≤ 3)
      have K78 := L11 (by decide : 2 ≤ 5) (by decide : 7 < 2*5) (by decide : 5 ≤ 7)
      have K79 := L11 (by decide : 2 ≤ 3) (by decide : 5 < 2*3) (by decide : 3 ≤ 5)
      have K39 : w 5 ≤ b+w 7-a := by linarith only [K6,K78]
      have K80 := L16 K38 K77 h5.le K39
      have K81 : 3 ∉ insert 5 (insert 7 s) := by
        intro h
        rcases mem_insert.mp h with h | h
        · omega
        · have := (K2 3 h).2.1; omega
      refine ⟨_, b+w 7+w 5+w 3, ?_, L16 K80 K81 h3.le (by linarith only [K39,K79]), le_rfl⟩
      intro r hr
      simp only [mem_insert] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact ⟨by norm_num, by omega⟩
      · exact ⟨by norm_num, by omega⟩
      · exact ⟨hq,K1⟩
      · exact ⟨(hs r hr).1,(hs r hr).2.2⟩
    · obtain ⟨u, K82, K83, K14, K40⟩ := L18 hq (by omega)
      have K84 := L11 (by omega : 2 ≤ u) K40 K14.le
      obtain ⟨t,c,ht,K85,hc⟩ := ih u K14 (insert q s) (b+w q) K82 K83 (K14.trans K1)
        (fun r hr => ⟨(K2 r hr).1, K14.trans_le (K2 r hr).2.1, (K2 r hr).2.2⟩) K38
        (by linarith only [K84,K6])
      exact ⟨t,c,ht,K85,by linarith only [hc,K37]⟩

lemma L20 : Real.log 2 < w 7 + w 5 + w 3 := by
  simp only [w,cast_ofNat, show (7:ℝ)-1=6 by norm_num,
    show (5:ℝ)-1=4 by norm_num, show (3:ℝ)-1=2 by norm_num]
  rw [← Real.log_mul (by norm_num : (7/6 : ℝ) ≠ 0) (by norm_num : (5/4 : ℝ) ≠ 0),
    ← Real.log_mul (by norm_num : ((7/6)*(5/4) : ℝ) ≠ 0) (by norm_num : (3/2 : ℝ) ≠ 0)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

lemma L21 {p : ℕ} (hp : p.Prime) (K9 : 1048576 < p) :
    ∃ t : Finset ℕ, (∀ r ∈ t, r.Prime ∧ r < p) ∧
      Real.log 2-w p < ∑ q ∈ t, w q ∧ (∑ q ∈ t, w q) < Real.log 2 := by
  have ho : p % 2 = 1 := odd_iff.mp (hp.odd_of_ne_two (by omega))
  let n := p/2
  let P := 2*n
  let r := P.sqrt
  let s := (Ioc n P).filter Nat.Prime
  have hP : P+1 = p := by dsimp [P,n]; omega
  have hr : 1024 ≤ r := by apply le_sqrt.mpr; norm_num; omega
  have K69 : 8*r < s.card := L8 (show 2^20 ≤ P by norm_num; omega)
  have hs : ∀ x ∈ s, x.Prime ∧ p < 2*x ∧ x < p := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
    exact ⟨(mem_filter.mp hx).2, by dsimp [P,n] at *; omega, by omega⟩
  obtain ⟨a,b,hm,ha,hb⟩ := L17 (show 7 ≤ p by omega) (4*r) (2*r) s
    (fun x hx => (hs x hx).2) (by omega)
  obtain ⟨q,K1,K104,K40⟩ := bertrand (p/4) (by omega)
  have K15 : (1048576:ℝ) < p := by exact_mod_cast K9
  have K11 : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have K86 : (p:ℝ) ≤ 4*(q:ℝ) := by exact_mod_cast (show p ≤ 4*q by omega)
  have K105 : (2:ℝ) ≤ q := by exact_mod_cast K1.two_le
  have K87 : (r:ℝ)^2 ≤ p := by exact_mod_cast (show r^2 ≤ p from (sqrt_le' P).trans (by omega))
  have K88 : (p:ℝ) ≤ ((r:ℝ)+1)^2 := by exact_mod_cast (show p ≤ (r+1)^2 from by
    have h : P < (r+1)^2 := lt_succ_sqrt' P
    omega)
  have hh : 5*(p:ℝ) ≤ 8*(r:ℝ)^2 := by
    nlinarith only [K88, K11, sq_nonneg ((r:ℝ)-1024)]
  have K89 : w q ≤ 5/(p:ℝ) := by
    apply (L10 K1.two_le).trans
    rw [div_le_div_iff₀ (by linarith : 0 < (q:ℝ)-1) (by linarith : 0 < (p:ℝ))]
    linarith only [K15,K86]
  have K6 : w q ≤ b-a := by
    apply K89.trans
    apply le_trans _ hb
    push_cast
    have he : 5/(p:ℝ) = (5*(p:ℝ))/(p:ℝ)^2 := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  have K90 : a < Real.log 2 := by
    apply ha.trans_lt
    have K22 : 12*(r:ℝ) < (p:ℝ) := by nlinarith only [K11,K87,sq_nonneg ((r:ℝ)-1024)]
    apply lt_trans _ (show (1/2:ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9])
    push_cast
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith only [K22]
  obtain ⟨u,c,hu,K27,hc⟩ := L19 q s b K1 (by omega) (by omega)
    (fun x hx => ⟨(hs x hx).1, by have := (hs x hx).2.1; omega, (hs x hx).2.2⟩) hm K6
  have K91 : 0 ≤ a := by
    obtain ⟨t,ht,he⟩ := hm.1
    rw [←he]
    apply sum_nonneg
    exact fun x hx => (L9 (hs x (ht hx)).1.two_le).le
  have K92 : 0 ≤ b := K91.trans hm.2.1
  obtain ⟨z,⟨t,ht,he⟩,hl,hh⟩ := K27.2.2 (Real.log 2) K90 (by linarith only [hc,K92,L20])
  exact ⟨t,fun x hx => hu x (ht hx),he ▸ hl,he ▸ hh⟩

lemma L22 {q : ℕ} (hq : q.Prime) : w q = -Real.log ((R q : ℚ) : ℝ) := by
  rw [L2 hq]
  push_cast
  unfold w
  rw [← inv_div, Real.log_inv]

lemma L23 {p : ℕ} (hp : p.Prime) {s : Finset ℕ} (hs : ∀ x ∈ s, x.Prime ∧ x < p)
    {m : ℕ} (hm : 0 < m) (K8 : R m = ∏ q ∈ s, ((q : ℚ) - 1) / q)
    (hl : Real.log 2-w p < ∑ q ∈ s, w q) (hu : (∑ q ∈ s, w q) < Real.log 2) :
    1/2 < R m ∧ R p * R m < 1/2 := by
  have K25 : (0:ℚ) < R m := by positivity
  have K28 : (0:ℝ) < (R m : ℝ) := by exact_mod_cast K25
  have K106 := hp.pos
  have K15 : (0:ℝ) < (R p : ℝ) := by exact_mod_cast (show (0:ℚ) < R p by positivity)
  have K41 : (∑ q ∈ s, w q) = -Real.log (R m : ℝ) := by
    rw [K8]
    push_cast
    rw [Real.log_prod (by
      intro q hq
      have K107 : (2:ℝ) ≤ q := by exact_mod_cast (hs q hq).1.two_le
      exact (div_pos (by linarith : 0 < (q:ℝ)-1) (by linarith : 0 < (q:ℝ))).ne')]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro q hq
    simpa only [L2 (hs q hq).1, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using
      L22 (hs q hq).1
  rw [K41, L22 hp] at hl
  rw [K41] at hu
  have K42 : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have K43 : ((1/2:ℚ):ℝ) = (1/2:ℝ) := by norm_num
  constructor
  · have hh : Real.log (1/2:ℝ) < Real.log (R m : ℝ) := by linarith only [K42,hu]
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [K43]
    exact (Real.log_lt_log_iff (by norm_num) K28).mp hh
  · have hh : Real.log ((R p : ℝ)*(R m : ℝ)) < Real.log (1/2:ℝ) := by
      rw [Real.log_mul K15.ne' K28.ne', K42]
      linarith only [hl]
    apply (Rat.cast_lt (K := ℝ)).mp
    rw [Rat.cast_mul, K43]
    exact (Real.log_lt_log_iff (mul_pos K15 K28) (by norm_num)).mp hh

lemma L24 {p : ℕ} (hp : p.Prime) (K9 : 1048576 < p) : W p := by
  obtain ⟨t,ht,hl,hu⟩ := L21 hp K9
  obtain ⟨hm,hs,K19,K93⟩ := L4 (fun q hq => (ht q hq).1)
  obtain ⟨hr,K10⟩ := L23 hp ht hm K93 hl hu
  exact ⟨_, hm, hs, fun q hq hd => (ht q (K19 q hq hd)).2, hr, K10⟩


open OMA.S_oeis_a325237

theorem OMA.solution : type_of% @OMA.S_oeis_a325237.main := by
  intro n k hn hk K94
  let p := nth Nat.Prime (n - 1)
  have hp : p.Prime := nth_mem_of_infinite infinite_setOfPred_prime (n - 1)
  have h7 := (nth_strictMono infinite_setOfPred_prime).monotone (show 3 ≤ n - 1 by omega)
  rw [nth_prime_three_eq_seven] at h7
  change 7 ≤ p at h7
  obtain ⟨K44, K16, _, _⟩ := hk
  have K95 : 0 < k := pos_of_ne_zero K44.ne_zero
  obtain ⟨m, hm, hs, hb, hr, K10⟩ : W p := by
    by_cases hh : p ≤ 1048576
    · exact L6 hp h7 hh
    · exact L24 hp (lt_of_not_ge hh)
  have K5 : p.Coprime m := hp.coprime_iff_not_dvd.mpr (fun h => (lt_irrefl p) (hb p hp h))
  have K36 : (0 : ℚ) < R p := by have := hp.pos; positivity
  have ht : Cand n (p*m) := by
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨K5, hp.squarefree, hs⟩, dvd_mul_right p m, ?_, ?_⟩
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact le_of_dvd hp.pos hd
      · exact (hb q hq hd).le
    · change 0 < 1/2 - R (p*m)
      rw [L1 K5]
      linarith
  rcases even_or_odd k with he | ho
  · exfalso
    have hh := mul_lt_mul_of_pos_left hr K36
    have K108 := L3 hp (by omega) K95 K44 K16 he
    have K45 := K94 (p*m) ht
    change 1/2 - R k ≤ 1/2 - R (p*m) at K45
    rw [L1 K5] at K45
    linarith
  · exact ho
