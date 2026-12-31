import OMAStatements.S_mo_222324_c2
import Mathlib

/-! Proof of mo-222324-c2. The average of `N` over the box is
`Σ_p (B(p,s)/H)² (B(p,t)/H)²`, where `B(p,z)` counts `a` with `0 < a mod p < z`; residue class counts
give `z/(4p) ≤ B/H ≤ 2z/p`. Chebyshev's bounds give at least `X / log X` primes in `(X, 16X]` and
`Σ_{p ≥ X} p⁻⁴ ≤ 8/(X³ log X)` by dyadic blocks. For part 2, `⌈n^{αδ}⌉` primes in `(X, 16X]` and
the diagonal quadruples `(x, x, x, x)` with `x ≡ 1` modulo their product. -/
namespace OMA.P_mo_222324_c2
open OMA.S_mo_222324_c2 Finset Filter
open scoped Classical

lemma natdiv_bounds (b p : ℕ) (hp : 0 < p) :
    (b : ℝ) / p - 1 ≤ ((b / p : ℕ) : ℝ) ∧ ((b / p : ℕ) : ℝ) ≤ (b : ℝ) / p := by
  refine ⟨?_, Nat.cast_div_le⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (b : ℝ) = p * ((b / p : ℕ) : ℝ) + ((b % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b p).symm
  have h2 : ((b % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt b hp
  rw [h1, add_div, mul_div_cancel_left₀ _ hp'.ne']
  have : ((b % p : ℕ) : ℝ) / p < 1 := (div_lt_one hp').mpr h2
  linarith

/-- Number of `a < b` with `a % p = r`. -/
lemma count_range (b p r : ℕ) (hp : 0 < p) (hr : r < p) :
    (b : ℝ) / p - 1 ≤ (#((range b).filter fun a => a % p = r) : ℝ) ∧
      (#((range b).filter fun a => a % p = r) : ℝ) ≤ (b : ℝ) / p + 1 := by
  have e : #((range b).filter fun a => a % p = r) = b / p + if r % p < b % p then 1 else 0 := by
    rw [← Nat.count_modEq_card b hp r, Nat.count_eq_card_filter_range]
    congr 1; ext a; simp [Nat.ModEq, Nat.mod_eq_of_lt hr]
  obtain ⟨h1, h2⟩ := natdiv_bounds b p hp
  rw [e]; push_cast
  constructor
  · split_ifs <;> linarith
  · split_ifs <;> linarith

lemma count_Ico (L H p r : ℕ) (hp : 0 < p) (hr : r < p) :
    (H : ℝ) / p - 2 ≤ (#((Ico L (L + H)).filter fun a => a % p = r) : ℝ) ∧
      (#((Ico L (L + H)).filter fun a => a % p = r) : ℝ) ≤ (H : ℝ) / p + 2 := by
  have hu : (range (L + H)).filter (fun a => a % p = r)
      = (range L).filter (fun a => a % p = r) ∪ (Ico L (L + H)).filter (fun a => a % p = r) := by
    rw [← filter_union, range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)]
  have hd : Disjoint ((range L).filter (fun a => a % p = r))
      ((Ico L (L + H)).filter (fun a => a % p = r)) := by
    refine disjoint_filter_filter ?_
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 L (L + H)
  have hc := card_union_of_disjoint hd
  rw [← hu] at hc
  obtain ⟨a1, a2⟩ := count_range (L + H) p r hp hr
  obtain ⟨b1, b2⟩ := count_range L p r hp hr
  have hcR : (#((range (L + H)).filter fun a => a % p = r) : ℝ)
      = #((range L).filter fun a => a % p = r) + #((Ico L (L + H)).filter fun a => a % p = r) := by
    exact_mod_cast hc
  push_cast at a1 a2
  rw [add_div] at a1 a2
  constructor <;> linarith

/-- The residues `r` with `0 < r < z` below `p`. -/
lemma card_res (p : ℕ) (z : ℝ) (hz : 2 ≤ z) (hzp : z ≤ p) :
    z / 2 ≤ (#((range p).filter fun r : ℕ => 0 < r ∧ (r : ℝ) < z) : ℝ) ∧
      (#((range p).filter fun r : ℕ => 0 < r ∧ (r : ℝ) < z) : ℝ) ≤ z := by
  have e : (range p).filter (fun r : ℕ => 0 < r ∧ (r : ℝ) < z) = Ico 1 ⌈z⌉₊ := by
    ext r
    simp only [mem_filter, mem_range, mem_Ico, Nat.lt_ceil]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, h2⟩
      exact_mod_cast h2.trans_le hzp
  rw [e, Nat.card_Ico]
  have hc1 : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; linarith)
  rw [Nat.cast_sub hc1]
  have := Nat.le_ceil z
  have := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
  push_cast
  constructor <;> linarith

/-- `B(p, z)`: the number of `a` in `[lo, lo + H)` with `0 < a mod p < z`. -/
lemma B_bounds (p : ℕ) (z : ℝ) (L H : ℕ) (hz : 2 ≤ z) (hzp : z ≤ p) (hH : 4 * p ≤ H) :
    z / (4 * p) * H ≤ (#((Ico L (L + H)).filter (small p z)) : ℝ) ∧
      (#((Ico L (L + H)).filter (small p z)) : ℝ) ≤ 2 * z / p * H := by
  have hp : 0 < p := by
    have : (0 : ℝ) < p := by linarith
    exact_mod_cast this
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  set R := (range p).filter fun r : ℕ => 0 < r ∧ (r : ℝ) < z
  have hfib := card_eq_sum_card_fiberwise (f := fun a => a % p)
    (s := (Ico L (L + H)).filter (small p z)) (t := R) (by
      intro a ha
      have ha' : a ∈ (Ico L (L + H)).filter (small p z) := by simpa using ha
      rw [mem_filter] at ha'
      have : a % p ∈ R := by
        simp only [R, mem_filter, mem_range]
        exact ⟨Nat.mod_lt _ hp, ha'.2⟩
      simpa using this)
  have hfib' : ∀ r ∈ R, ((Ico L (L + H)).filter (small p z)).filter (fun a => a % p = r)
      = (Ico L (L + H)).filter (fun a => a % p = r) := by
    intro r hr
    simp only [R, mem_filter, mem_range] at hr
    rw [filter_filter]
    congr 1; funext a
    apply propext
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨⟨by rw [h]; exact hr.2.1, by rw [h]; exact hr.2.2⟩, h⟩
  rw [sum_congr rfl fun r hr => congrArg card (hfib' r hr)] at hfib
  have hH' : (4 : ℝ) * p ≤ H := by exact_mod_cast hH
  have hcls : ∀ r ∈ R, (H : ℝ) / (2 * p) ≤ (#((Ico L (L + H)).filter fun a => a % p = r) : ℝ) ∧
      (#((Ico L (L + H)).filter fun a => a % p = r) : ℝ) ≤ 2 * H / p := by
    intro r hr
    simp only [R, mem_filter, mem_range] at hr
    obtain ⟨c1, c2⟩ := count_Ico L H p r hp hr.1
    have k1 : (H : ℝ) / p ≥ 4 := by rw [ge_iff_le, le_div_iff₀ hp']; linarith
    constructor
    · have : (H : ℝ) / (2 * p) = (H / p) / 2 := by field_simp
      rw [this]; linarith
    · have : 2 * (H : ℝ) / p = 2 * (H / p) := by ring
      rw [this]; linarith
  obtain ⟨r1, r2⟩ := card_res p z hz hzp
  have hsumC : (#((Ico L (L + H)).filter (small p z)) : ℝ)
      = ∑ r ∈ R, (#((Ico L (L + H)).filter fun a => a % p = r) : ℝ) := by
    rw [hfib]; push_cast; rfl
  rw [hsumC]
  have hlo := sum_le_sum fun r hr => (hcls r hr).1
  have hhi := sum_le_sum fun r hr => (hcls r hr).2
  rw [sum_const, nsmul_eq_mul] at hlo hhi
  have hH0 : (0 : ℝ) ≤ H := by positivity
  constructor
  · calc z / (4 * p) * H = z / 2 * (H / (2 * p)) := by field_simp; ring
      _ ≤ (#R : ℝ) * (H / (2 * p)) := by gcongr
      _ ≤ _ := hlo
  · calc _ ≤ (#R : ℝ) * (2 * H / p) := hhi
      _ ≤ z * (2 * H / p) := by gcongr
      _ = 2 * z / p * H := by ring

lemma sum_hits (P : Finset ℕ) (s t : ℝ) (I : Finset ℕ) :
    ∑ q ∈ (I ×ˢ I) ×ˢ (I ×ˢ I), (hits P s t q : ℝ)
      = ∑ p ∈ P, (#(I.filter (small p s)) : ℝ) ^ 2 * (#(I.filter (small p t)) : ℝ) ^ 2 := by
  simp only [hits, card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole]
  have : ((I ×ˢ I) ×ˢ (I ×ˢ I)).filter (fun q : Quad => small p s q.1.1 ∧ small p s q.1.2 ∧
      small p t q.2.1 ∧ small p t q.2.2)
      = (I.filter (small p s) ×ˢ I.filter (small p s)) ×ˢ
        (I.filter (small p t) ×ˢ I.filter (small p t)) := by
    ext ⟨⟨a, b⟩, c, d⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [this, card_product, card_product, card_product]
  simp only [card_filter, Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  ring

open Real in
lemma theta_sub {A B : ℝ} (hAB : A ≤ B) :
    Chebyshev.theta B - Chebyshev.theta A
      = ∑ p ∈ (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc]
  have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_le_floor hAB
  have hu : Icc 0 ⌊B⌋₊ = Icc 0 ⌊A⌋₊ ∪ Ioc ⌊A⌋₊ ⌊B⌋₊ := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 0 ⌊A⌋₊) (Ioc ⌊A⌋₊ ⌊B⌋₊) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hu, filter_union, sum_union (disjoint_filter_filter hd)]
  ring

/-- The primes in `(X, 16 X]`. -/
noncomputable def P16 (X : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊16 * X⌋₊).filter Nat.Prime

lemma P16_sub {X Y : ℝ} (hX : 0 ≤ X) (hXY : 16 * X ≤ Y) : P16 X ⊆ primesIn X Y := by
  intro p hp
  simp only [P16, mem_filter, mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
  have hX' : X < p := (Nat.floor_lt hX).mp h1
  have hp16 : (p : ℝ) ≤ 16 * X := (Nat.le_floor_iff (by linarith)).mp h2
  simp only [primesIn, mem_filter, mem_range]
  refine ⟨?_, hpr, hX'.le, hp16.trans hXY⟩
  have : p ≤ ⌊Y⌋₊ := Nat.le_floor (hp16.trans hXY)
  omega

lemma mem_P16 {X : ℝ} (hX : 0 ≤ X) {p : ℕ} (hp : p ∈ P16 X) :
    p.Prime ∧ X < p ∧ (p : ℝ) ≤ 16 * X := by
  simp only [P16, mem_filter, mem_Ioc] at hp
  exact ⟨hp.2, (Nat.floor_lt hX).mp hp.1.1, (Nat.le_floor_iff (by linarith)).mp hp.1.2⟩

lemma log4_lt : Real.log 4 < 1.4 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]; linarith [Real.log_two_lt_d9]

lemma card_P16 {X : ℝ} (hX : 16 ≤ X) (hθ : 4 * X ≤ Chebyshev.theta (16 * X)) :
    X / Real.log X ≤ (#(P16 X) : ℝ) := by
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have h1 := theta_sub (show X ≤ 16 * X by linarith)
  have h2 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ X by linarith)
  have h3 : ∑ p ∈ P16 X, Real.log p ≤ #(P16 X) * (2 * Real.log X) := by
    have : ∀ p ∈ P16 X, Real.log p ≤ 2 * Real.log X := by
      intro p hp
      obtain ⟨-, hp1, hp2⟩ := mem_P16 (by linarith) hp
      calc Real.log p ≤ Real.log (X * X) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log X := by rw [Real.log_mul (by linarith) (by linarith)]; ring
    have := sum_le_sum this
    rwa [sum_const, nsmul_eq_mul] at this
  have h4 : 2 * X ≤ #(P16 X) * (2 * Real.log X) := by
    have := log4_lt
    have hP : Chebyshev.theta (16 * X) - Chebyshev.theta X = ∑ p ∈ P16 X, Real.log p := h1
    nlinarith
  rw [div_le_iff₀ hlX]; nlinarith

lemma W_lower {X Y : ℝ} (hX : 16 ≤ X) (hXY : 16 * X ≤ Y)
    (hθ : 4 * X ≤ Chebyshev.theta (16 * X)) :
    1 / (16 ^ 4 * X ^ 3 * Real.log X) ≤ ∑ p ∈ primesIn X Y, 1 / (p : ℝ) ^ 4 := by
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hX0 : 0 < X := by linarith
  calc 1 / (16 ^ 4 * X ^ 3 * Real.log X) = X / Real.log X * (1 / (16 * X) ^ 4) := by
        field_simp
    _ ≤ (#(P16 X) : ℝ) * (1 / (16 * X) ^ 4) := by gcongr; exact card_P16 hX hθ
    _ ≤ ∑ p ∈ P16 X, 1 / (p : ℝ) ^ 4 := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨-, hp1, hp2⟩ := mem_P16 hX0.le hp
        have : (0 : ℝ) < p := by linarith
        gcongr
    _ ≤ ∑ p ∈ primesIn X Y, 1 / (p : ℝ) ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (P16_sub hX0.le hXY) fun _ _ _ => by positivity

/-- The dyadic block of `p`: `2 ^ j X ≤ p < 2 ^ (j + 1) X`. -/
noncomputable def jf (X : ℝ) (p : ℕ) : ℕ := Nat.log 2 ⌊(p : ℝ) / X⌋₊

lemma jf_spec {X : ℝ} (hX : 0 < X) {p : ℕ} (hp : X ≤ p) :
    (2 : ℝ) ^ jf X p * X ≤ p ∧ (p : ℝ) < 2 ^ (jf X p + 1) * X := by
  set u := (p : ℝ) / X
  have hu : 1 ≤ u := by rw [le_div_iff₀ hX]; linarith
  have hfl : ⌊u⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
    omega
  have h1 := Nat.pow_log_le_self 2 hfl
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊u⌋₊
  have h1' : (2 : ℝ) ^ jf X p ≤ u := by
    calc (2 : ℝ) ^ jf X p = ((2 ^ jf X p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ⌊u⌋₊ := by exact_mod_cast h1
      _ ≤ u := Nat.floor_le (by linarith)
  have h2' : u < (2 : ℝ) ^ (jf X p + 1) := by
    have : ⌊u⌋₊ + 1 ≤ 2 ^ (jf X p + 1) := h2
    calc u < ⌊u⌋₊ + 1 := Nat.lt_floor_add_one u
      _ ≤ ((2 ^ (jf X p + 1) : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; rfl
  constructor
  · have := mul_le_mul_of_nonneg_right h1' hX.le
    rwa [div_mul_cancel₀ _ hX.ne'] at this
  · have := mul_lt_mul_of_pos_right h2' hX
    rwa [div_mul_cancel₀ _ hX.ne'] at this

lemma W_upper {X Y : ℝ} (hX : 16 ≤ X) :
    ∑ p ∈ primesIn X Y, 1 / (p : ℝ) ^ 4 ≤ 8 / (X ^ 3 * Real.log X) := by
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set P := primesIn X Y
  have hmem : ∀ p ∈ P, p.Prime ∧ X ≤ p := fun p hp => by
    simp only [P, primesIn, mem_filter] at hp; exact ⟨hp.2.1, hp.2.2.1⟩
  rw [← sum_fiberwise_of_maps_to (g := jf X) (t := P.image (jf X))
    (fun p hp => mem_image_of_mem _ hp)]
  have hblock : ∀ j, ∑ p ∈ P with jf X p = j, 1 / (p : ℝ) ^ 4
      ≤ 4 * (1 / 8) ^ j / (X ^ 3 * Real.log X) := by
    intro j
    set F := P.filter fun p => jf X p = j
    have hF : ∀ p ∈ F, p.Prime ∧ (2 : ℝ) ^ j * X ≤ p ∧ (p : ℝ) < 2 ^ (j + 1) * X := by
      intro p hp
      simp only [F, mem_filter] at hp
      obtain ⟨hpr, hXp⟩ := hmem p hp.1
      have := jf_spec hX0 hXp
      rw [hp.2] at this
      exact ⟨hpr, this⟩
    have hj0 : (0 : ℝ) < 2 ^ j * X := by positivity
    -- count of the block
    have hcnt : (#F : ℝ) * Real.log X ≤ Real.log 4 * (2 ^ (j + 1) * X) := by
      have hs1 : (#F : ℝ) * Real.log X ≤ ∑ p ∈ F, Real.log p := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨-, h1, -⟩ := hF p hp
        exact Real.log_le_log hX0 (by
          have : X ≤ 2 ^ j * X := le_mul_of_one_le_left hX0.le (one_le_pow₀ (by norm_num))
          linarith)
      have hs2 : ∑ p ∈ F, Real.log p ≤ Chebyshev.theta (2 ^ (j + 1) * X) := by
        rw [Chebyshev.theta_eq_sum_Icc]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
        · intro p hp
          obtain ⟨hpr, -, h2⟩ := hF p hp
          simp only [mem_filter, mem_Icc]
          exact ⟨⟨Nat.zero_le _, Nat.le_floor h2.le⟩, hpr⟩
        · simp only [mem_filter] at hp
          exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
      have hs3 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 2 ^ (j + 1) * X by positivity)
      linarith
    have hterm : ∀ p ∈ F, 1 / (p : ℝ) ^ 4 ≤ 1 / (2 ^ j * X) ^ 4 := by
      intro p hp
      obtain ⟨-, h1, -⟩ := hF p hp
      gcongr
    calc ∑ p ∈ F, 1 / (p : ℝ) ^ 4 ≤ #F * (1 / (2 ^ j * X) ^ 4) := by
          have := sum_le_sum hterm; rwa [sum_const, nsmul_eq_mul] at this
      _ ≤ (Real.log 4 * (2 ^ (j + 1) * X) / Real.log X) * (1 / (2 ^ j * X) ^ 4) := by
          gcongr; rw [le_div_iff₀ hlX]; exact hcnt
      _ ≤ (1.4 * (2 ^ (j + 1) * X) / Real.log X) * (1 / (2 ^ j * X) ^ 4) := by
          gcongr; exact log4_lt.le
      _ ≤ 4 * (1 / 8) ^ j / (X ^ 3 * Real.log X) := by
          rw [show (1 / 8 : ℝ) ^ j = 1 / (2 ^ j) ^ 3 by
            rw [one_div_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]]
          have h2j : (0 : ℝ) < 2 ^ j := by positivity
          have e : (1.4 * (2 ^ (j + 1) * X) / Real.log X) * (1 / (2 ^ j * X) ^ 4)
              = 2.8 * (1 / (2 ^ j) ^ 3) / (X ^ 3 * Real.log X) := by
            rw [pow_succ]; field_simp; ring
          rw [e]
          gcongr
          norm_num
  calc _ ≤ ∑ j ∈ P.image (jf X), 4 * (1 / 8 : ℝ) ^ j / (X ^ 3 * Real.log X) :=
        sum_le_sum fun j _ => hblock j
    _ = 4 / (X ^ 3 * Real.log X) * ∑ j ∈ P.image (jf X), (1 / 8 : ℝ) ^ j := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ 4 / (X ^ 3 * Real.log X) * (8 / 7) := by
        gcongr
        calc ∑ j ∈ P.image (jf X), (1 / 8 : ℝ) ^ j ≤ ∑' j, (1 / 8 : ℝ) ^ j :=
              Summable.sum_le_tsum _ (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          _ = 8 / 7 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ ≤ 8 / (X ^ 3 * Real.log X) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]; norm_num

lemma Icc_eq (n m : ℕ) (hnm : n < m) :
    Icc (2 ^ n) (2 ^ m) = Ico (2 ^ n) (2 ^ n + (2 ^ m + 1 - 2 ^ n)) := by
  have : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm.le
  ext x; simp only [mem_Icc, mem_Ico]; omega

lemma H_ge (n m : ℕ) (hnm : n < m) : 2 ^ n ≤ 2 ^ m + 1 - 2 ^ n := by
  have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
  rw [pow_succ] at this; omega

lemma term_bounds (p : ℕ) (s t : ℝ) (L H : ℕ) (hs : 2 ≤ s) (hsp : s ≤ p) (ht : 2 ≤ t)
    (htp : t ≤ p) (hH : 4 * p ≤ H) :
    s ^ 2 * t ^ 2 / 256 * (1 / (p : ℝ) ^ 4) ≤
      (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
        (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 / (H : ℝ) ^ 4 ∧
    (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
        (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 / (H : ℝ) ^ 4 ≤
      16 * s ^ 2 * t ^ 2 * (1 / (p : ℝ) ^ 4) := by
  obtain ⟨a1, a2⟩ := B_bounds p s L H hs hsp hH
  obtain ⟨b1, b2⟩ := B_bounds p t L H ht htp hH
  have hp : (0 : ℝ) < p := by linarith
  have hH0 : (0 : ℝ) < H := by
    have : (4 : ℝ) * p ≤ H := by exact_mod_cast hH
    linarith
  set Bs := (#((Ico L (L + H)).filter (small p s)) : ℝ)
  set Bt := (#((Ico L (L + H)).filter (small p t)) : ℝ)
  have hs0 : 0 ≤ s / (4 * p) * H := by positivity
  have ht0 : 0 ≤ t / (4 * p) * H := by positivity
  constructor
  · calc s ^ 2 * t ^ 2 / 256 * (1 / (p : ℝ) ^ 4)
        = (s / (4 * p) * H) ^ 2 * (t / (4 * p) * H) ^ 2 / (H : ℝ) ^ 4 := by
          field_simp; ring
      _ ≤ Bs ^ 2 * Bt ^ 2 / (H : ℝ) ^ 4 := by gcongr
  · calc Bs ^ 2 * Bt ^ 2 / (H : ℝ) ^ 4 ≤ (2 * s / p * H) ^ 2 * (2 * t / p * H) ^ 2 / (H : ℝ) ^ 4 := by
          have : 0 ≤ Bs := by positivity
          have : 0 ≤ Bt := by positivity
          gcongr
      _ = 16 * s ^ 2 * t ^ 2 * (1 / (p : ℝ) ^ 4) := by field_simp; ring

theorem core1 (X Y s t : ℝ) (n m : ℕ) (hnm : n < m) (hX : 16 ≤ X) (hXY : 16 * X ≤ Y)
    (hs : 2 ≤ s) (hsX : s ≤ X) (ht : 2 ≤ t) (htX : t ≤ X) (hY : 4 * Y ≤ 2 ^ n)
    (hθ : 4 * X ≤ Chebyshev.theta (16 * X)) :
    s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X) / 2 ^ 24 ≤
        (∑ q ∈ box n m, (hits (primesIn X Y) s t q : ℝ)) / #(box n m) ∧
      (∑ q ∈ box n m, (hits (primesIn X Y) s t q : ℝ)) / #(box n m) ≤
        128 * (s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X)) ∧
      (#((box n m).filter fun q => 0 < hits (primesIn X Y) s t q) : ℝ) / #(box n m) ≤
        128 * (s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X)) := by
  set H := 2 ^ m + 1 - 2 ^ n
  set L := 2 ^ n
  set P := primesIn X Y
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hbox : box n m = (Ico L (L + H) ×ˢ Ico L (L + H)) ×ˢ (Ico L (L + H) ×ˢ Ico L (L + H)) := by
    rw [OMA.S_mo_222324_c2.box, Icc_eq n m hnm]
  have hcard : (#(box n m) : ℝ) = (H : ℝ) ^ 4 := by
    rw [hbox]; simp only [card_product, Nat.card_Ico, Nat.add_sub_cancel_left]; push_cast; ring
  have hHn : L ≤ H := H_ge n m hnm
  have hH0 : (0 : ℝ) < H := by
    have : 0 < L := by positivity
    exact_mod_cast (show 0 < H by omega)
  have hsum : ∑ q ∈ box n m, (hits P s t q : ℝ)
      = ∑ p ∈ P, (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
          (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 := by
    rw [hbox, sum_hits]
  have hmean : (∑ q ∈ box n m, (hits P s t q : ℝ)) / #(box n m)
      = ∑ p ∈ P, (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
          (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 / (H : ℝ) ^ 4 := by
    rw [hsum, hcard, sum_div]
  have hTB : ∀ p ∈ P, s ^ 2 * t ^ 2 / 256 * (1 / (p : ℝ) ^ 4) ≤
      (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
        (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 / (H : ℝ) ^ 4 ∧
      (#((Ico L (L + H)).filter (small p s)) : ℝ) ^ 2 *
        (#((Ico L (L + H)).filter (small p t)) : ℝ) ^ 2 / (H : ℝ) ^ 4 ≤
      16 * s ^ 2 * t ^ 2 * (1 / (p : ℝ) ^ 4) := by
    intro p hp
    simp only [P, primesIn, mem_filter] at hp
    obtain ⟨-, -, hXp, hpY⟩ := hp
    have h4 : 4 * p ≤ H := by
      have : (4 : ℝ) * p ≤ 2 ^ n := by linarith
      have : 4 * p ≤ 2 ^ n := by exact_mod_cast this
      omega
    exact term_bounds p s t L H hs (hsX.trans hXp) ht (htX.trans hXp) h4
  have hW1 := W_lower hX hXY hθ
  have hW2 := W_upper (Y := Y) hX
  have hlow : s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X) / 2 ^ 24 ≤
      (∑ q ∈ box n m, (hits P s t q : ℝ)) / #(box n m) := by
    rw [hmean]
    calc s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X) / 2 ^ 24
        = s ^ 2 * t ^ 2 / 256 * (1 / (16 ^ 4 * X ^ 3 * Real.log X)) := by field_simp; ring
      _ ≤ s ^ 2 * t ^ 2 / 256 * ∑ p ∈ P, 1 / (p : ℝ) ^ 4 := by gcongr
      _ = ∑ p ∈ P, s ^ 2 * t ^ 2 / 256 * (1 / (p : ℝ) ^ 4) := by rw [mul_sum]
      _ ≤ _ := sum_le_sum fun p hp => (hTB p hp).1
  have hup : (∑ q ∈ box n m, (hits P s t q : ℝ)) / #(box n m) ≤
      128 * (s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X)) := by
    rw [hmean]
    calc _ ≤ ∑ p ∈ P, 16 * s ^ 2 * t ^ 2 * (1 / (p : ℝ) ^ 4) := sum_le_sum fun p hp => (hTB p hp).2
      _ = 16 * s ^ 2 * t ^ 2 * ∑ p ∈ P, 1 / (p : ℝ) ^ 4 := by rw [mul_sum]
      _ ≤ 16 * s ^ 2 * t ^ 2 * (8 / (X ^ 3 * Real.log X)) := by gcongr
      _ = 128 * (s ^ 2 * t ^ 2 / (X ^ 3 * Real.log X)) := by ring
  refine ⟨hlow, hup, le_trans ?_ hup⟩
  have hb0 : (0 : ℝ) < #(box n m) := by rw [hcard]; positivity
  gcongr
  calc (#((box n m).filter fun q => 0 < hits P s t q) : ℝ)
      = ∑ q ∈ (box n m).filter (fun q => 0 < hits P s t q), (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ (box n m).filter (fun q => 0 < hits P s t q), (hits P s t q : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        simp only [mem_filter] at hq
        exact_mod_cast hq.2
    _ ≤ ∑ q ∈ box n m, (hits P s t q : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem core2 (X Y s t : ℝ) (n m : ℕ) (hnm : n < m) (hX : 16 ≤ X) (hXY : 16 * X ≤ Y)
    (hs : 1 < s) (ht : 1 < t) (hθ : 4 * X ≤ Chebyshev.theta (16 * X)) (r : ℕ)
    (hr : (r : ℝ) ≤ X / Real.log X) (hD : (16 * X) ^ r * (X + 2) ≤ 2 ^ n) :
    X ≤ (#((box n m).filter fun q => (r : ℝ) ≤ hits (primesIn X Y) s t q) : ℝ) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨S, hS, hSr⟩ := exists_subset_card_eq (s := P16 X) (n := r) (by
    have := card_P16 hX hθ
    exact_mod_cast hr.trans this)
  set D := ∏ p ∈ S, p
  have hSmem : ∀ p ∈ S, p.Prime ∧ X < p ∧ (p : ℝ) ≤ 16 * X := fun p hp => mem_P16 hX0.le (hS hp)
  have hD0 : 0 < D := prod_pos fun p hp => (hSmem p hp).1.pos
  have hDle : (D : ℝ) ≤ (16 * X) ^ r := by
    rw [← hSr]; push_cast [D]
    calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, 16 * X :=
          prod_le_prod (fun p _ => by positivity) fun p hp => (hSmem p hp).2.2
      _ = (16 * X) ^ #S := prod_const _
  set L := 2 ^ n
  set A := (Ico L (L + L)).filter fun x => x % D = 1 % D
  have hA : X ≤ (#A : ℝ) := by
    obtain ⟨c1, -⟩ := count_Ico L L D (1 % D) hD0 (Nat.mod_lt _ hD0)
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
    have : X + 2 ≤ (L : ℝ) / D := by
      rw [le_div_iff₀ hD']
      calc (X + 2) * D ≤ (X + 2) * (16 * X) ^ r := by gcongr
        _ = (16 * X) ^ r * (X + 2) := by ring
        _ ≤ 2 ^ n := hD
        _ = L := by simp [L]
    linarith
  set d : ℕ → Quad := fun x => ((x, x), (x, x))
  have hdinj : Function.Injective d := fun x y h => by
    simp only [d, Prod.mk.injEq] at h; exact h.1.1
  have hsub : A.image d ⊆ (box n m).filter fun q => (r : ℝ) ≤ hits (primesIn X Y) s t q := by
    intro q hq
    simp only [mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    simp only [A, mem_filter, mem_Ico] at hx
    obtain ⟨⟨hx1, hx2⟩, hxD⟩ := hx
    have hxm : x ≤ 2 ^ m := by
      have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hnm
      rw [pow_succ] at this; simp only [L] at hx2; omega
    have hxI : x ∈ Icc (2 ^ n) (2 ^ m) := mem_Icc.mpr ⟨hx1, hxm⟩
    rw [mem_filter]
    refine ⟨by simp [OMA.S_mo_222324_c2.box, d, hxI], ?_⟩
    have hmod : ∀ p ∈ S, x % p = 1 := by
      intro p hp
      have hpD : p ∣ D := dvd_prod_of_mem _ hp
      have h1 : x ≡ 1 [MOD D] := hxD
      have h2 := h1.of_dvd hpD
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hSmem p hp).1.one_lt] at h2
      exact h2
    have hsm : ∀ p ∈ S, ∀ z : ℝ, 1 < z → small p z x := by
      intro p hp z hz
      rw [small, hmod p hp]; exact ⟨one_pos, by exact_mod_cast hz⟩
    have : S ⊆ (primesIn X Y).filter fun p =>
        small p s (d x).1.1 ∧ small p s (d x).1.2 ∧ small p t (d x).2.1 ∧ small p t (d x).2.2 := by
      intro p hp
      rw [mem_filter]
      exact ⟨P16_sub hX0.le hXY (hS hp), hsm p hp s hs, hsm p hp s hs, hsm p hp t ht,
        hsm p hp t ht⟩
    have := card_le_card this
    rw [hSr] at this
    simp only [hits]
    exact_mod_cast this
  calc X ≤ (#A : ℝ) := hA
    _ = (#(A.image d) : ℝ) := by rw [card_image_of_injective _ hdinj]
    _ ≤ _ := by exact_mod_cast card_le_card hsub

lemma theta_big {y : ℝ} (hy : 10 ^ 8 ≤ y) : 4 * (y / 16) ≤ Chebyshev.theta y := by
  have hy0 : 0 < y := by linarith
  have hθ := Chebyshev.theta_ge' (show 1 ≤ y by linarith)
  set w := y ^ (1 / 4 : ℝ)
  have hw4 : w ^ 4 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hw0 : 0 < w := Real.rpow_pos_of_pos hy0 _
  have hw100 : 100 ≤ w := by
    by_contra h
    push_neg at h
    have : w ^ 4 < 100 ^ 4 := by gcongr
    rw [hw4] at this; norm_num at this; linarith
  have hlog : Real.log y ≤ 4 * w := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    simpa [w, div_eq_mul_inv, mul_comm] using this
  have hsqrt : √y = w ^ 2 := by
    rw [← hw4, show w ^ 4 = (w ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog2 : Real.log (y + 2) ≤ 8 * w := by
    have : Real.log (y + 2) ≤ Real.log (y ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl2 := Real.log_two_gt_d9
  rw [hsqrt] at hθ
  have hsl : 2 * w ^ 2 * Real.log y ≤ 8 * w ^ 3 := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * w ^ 2 by positivity)
    nlinarith
  have h1 : (y - 1) * 0.6931471803 ≤ (y - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by linarith)
  have hA : 100 * w ^ 3 ≤ y := by
    rw [← hw4]; nlinarith [pow_pos hw0 3]
  have hB : 10000 * w ≤ w ^ 3 := by nlinarith
  linarith

lemma ev_nat {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) : ∀ᶠ n : ℕ in atTop, P (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

lemma ev_rpow_ge {c : ℝ} (hc : 0 < c) (K : ℝ) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ c :=
  (tendsto_rpow_atTop hc).eventually_ge_atTop K

/-- `A * x ^ (1 - ε) ≤ x * log 2` eventually. -/
lemma ev_sub_lin {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A * x ^ (1 - ε) ≤ x * Real.log 2 := by
  filter_upwards [ev_rpow_ge hε (A / Real.log 2), eventually_gt_atTop 0] with x hx hx0
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : x = x ^ (1 - ε) * x ^ ε := by
    rw [← Real.rpow_add hx0]; norm_num
  have hp : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hx0 _
  rw [div_le_iff₀ hl] at hx
  calc A * x ^ (1 - ε) ≤ (x ^ ε * Real.log 2) * x ^ (1 - ε) := by nlinarith
    _ = (x ^ (1 - ε) * x ^ ε) * Real.log 2 := by ring
    _ = x * Real.log 2 := by rw [← e]

lemma log_le_eps {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε :=
  Real.log_le_rpow_div hx hε

/-- `4 x ^ β ≤ 2 ^ n`. -/
lemma ev_pow_two (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ β ≤ 2 ^ n := by
  have h := ev_nat (ev_sub_lin (ε := 1 / 2) (by norm_num) (Real.log 4 + 2 * β))
  filter_upwards [h, ev_nat (eventually_ge_atTop (1 : ℝ))] with n hn hn1
  set x := (n : ℝ)
  have hx0 : 0 < x := by linarith
  have h4 : 0 < 4 * x ^ β := by positivity
  rw [← Real.log_le_log_iff h4 (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hx0, Real.log_pow]
  have hl := log_le_eps hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have hs1 : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  norm_num at hn hl ⊢
  nlinarith

lemma sq_rpow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (j : ℕ) : (x ^ a) ^ j = x ^ (a * j) :=
  (Real.rpow_mul_natCast hx a j).symm

lemma order_eq {α k l : ℝ} {n : ℕ} (hn : 0 < n) :
    order α k l n = (n : ℝ) ^ (2 * (α / k) + 2 * (α / l) - 3 * α) / Real.log (pw α n) := by
  have hx : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [order, pw]
  rw [sq_rpow hx.le, sq_rpow hx.le, sq_rpow hx.le, ← Real.rpow_add hx, Real.rpow_sub hx]
  push_cast
  rw [div_div, mul_comm (α / k) 2, mul_comm (α / l) 2, mul_comm α 3]

lemma order_tendsto {α k l : ℝ} (hα : 1 < α) (hk : 2 < k) (hl : 2 < l) :
    Tendsto (order α k l) atTop (nhds 0) := by
  set c := 2 * (α / k) + 2 * (α / l) - 3 * α
  have hc : c < 0 := by
    have h1 : α / k < α / 2 := div_lt_div_of_pos_left (by linarith) (by norm_num) hk
    have h2 : α / l < α / 2 := div_lt_div_of_pos_left (by linarith) (by norm_num) hl
    simp only [c]; linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < -c by linarith)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (pw α n) := by
    have := ev_nat (ev_rpow_ge (show 0 < α by linarith) (Real.exp 1))
    filter_upwards [this] with n hn
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hn
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    rw [order_eq hn0]; exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    rw [order_eq hn0]
    exact div_le_self (by positivity) hn

lemma ratio_tendsto {α β k l : ℝ} (hα : 1 < α) (hαβ : α < β) :
    Tendsto (fun n => order α k l n / heuristic α β k l n) atTop atTop := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set ε := (β - α) / 2 with hεdef
  have hε : 0 < ε := by simp only [ε]; linarith
  set C := ε ^ 4 / (8 * α * β ^ 3)
  have hC : 0 < C := by positivity
  have hg : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (β - α)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hC
  refine tendsto_atTop_mono' _ ?_ hg
  have h16 := ev_nat (ev_rpow_ge (show 0 < α by linarith) 16)
  have h16b := ev_nat (ev_rpow_ge (show 0 < β - α by linarith) 16)
  have hs := ev_nat (eventually_ge_atTop (1 : ℝ))
  filter_upwards [h16, h16b, hs] with n hX hYX hn1
  set x := (n : ℝ)
  have hx0 : 0 < x := by linarith
  set X := x ^ α
  set Y := x ^ β
  have hYeq : Y = x ^ (β - α) * X := by
    simp only [X, Y]; rw [← Real.rpow_add hx0]; ring_nf
  have hX0 : 0 < X := by linarith
  have hY16 : 16 * X ≤ Y := by rw [hYeq]; nlinarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hlx : 0 < Real.log x := by
    have : Real.log X = α * Real.log x := Real.log_rpow hx0 α
    rw [this] at hlX; exact pos_of_mul_pos_right hlX (by linarith)
  have hD : 0 < Y - X := by linarith
  have hlD : 0 < Real.log (Y - X) := Real.log_pos (by linarith)
  have hlDle : Real.log (Y - X) ≤ β * Real.log x := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log hD (by linarith)
  set S := pw (α / k) n ^ 2 * pw (α / l) n ^ 2
  have hS : 0 < S := by
    have h1 : 0 < pw (α / k) n := Real.rpow_pos_of_pos hx0 _
    have h2 : 0 < pw (α / l) n := Real.rpow_pos_of_pos hx0 _
    positivity
  have hratio : order α k l n / heuristic α β k l n
      = ((Y - X) / Real.log (Y - X)) ^ 3 / (X ^ 3 * Real.log X) := by
    simp only [order, heuristic]
    change S / (X ^ 3 * Real.log X) / (S / ((Y - X) / Real.log (Y - X)) ^ 3) = _
    field_simp
  rw [hratio]
  have hq : Y / 2 / (β * Real.log x) ≤ (Y - X) / Real.log (Y - X) := by
    have hβl : 0 < β * Real.log x := by positivity
    calc Y / 2 / (β * Real.log x) ≤ (Y - X) / (β * Real.log x) := by gcongr; linarith
      _ ≤ (Y - X) / Real.log (Y - X) := div_le_div_of_nonneg_left hD.le hlD hlDle
  have hlogX : Real.log X = α * Real.log x := Real.log_rpow hx0 α
  have hle := log_le_eps hx0.le hε
  set u := x ^ (β - α)
  set v := x ^ ε
  have hv2 : v ^ 2 = u := by
    simp only [v, u]; rw [sq_rpow hx0.le]; congr 1; simp only [ε]; push_cast; ring
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hlx' : Real.log x ≤ v / ε := hle
  have hl4 : Real.log x ^ 4 ≤ u ^ 2 / ε ^ 4 := by
    calc Real.log x ^ 4 ≤ (v / ε) ^ 4 := pow_le_pow_left₀ hlx.le hlx' 4
      _ = u ^ 2 / ε ^ 4 := by rw [div_pow, ← hv2]; ring
  calc C * u = u ^ 3 / (8 * α * β ^ 3 * (u ^ 2 / ε ^ 4)) := by
        simp only [C]; field_simp
    _ ≤ u ^ 3 / (8 * α * β ^ 3 * Real.log x ^ 4) := by
        have : 0 < 8 * α * β ^ 3 * Real.log x ^ 4 := by
          have : 0 < β := by linarith
          have : 0 < α := by linarith
          positivity
        gcongr
    _ = (Y / 2 / (β * Real.log x)) ^ 3 / (X ^ 3 * (α * Real.log x)) := by
        rw [hYeq]; field_simp; ring
    _ ≤ ((Y - X) / Real.log (Y - X)) ^ 3 / (X ^ 3 * Real.log X) := by
        rw [hlogX]
        have : 0 ≤ Y / 2 / (β * Real.log x) := by positivity
        gcongr

lemma part2_ev {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (hδα : δ < 1 / α) :
    ∀ᶠ n : ℕ in atTop,
      ((⌈pw (α * δ) n⌉₊ : ℕ) : ℝ) ≤ pw α n / Real.log (pw α n) ∧
      (16 * pw α n) ^ ⌈pw (α * δ) n⌉₊ * (pw α n + 2) ≤ 2 ^ n := by
  have hα0 : 0 < α := by linarith
  set a := α * δ
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by
    have := mul_lt_mul_of_pos_left hδα hα0
    rwa [mul_one_div_cancel hα0.ne'] at this
  set ε := (1 - a) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hgap : 0 < α - a - ε := by simp only [ε]; linarith
  set A := 6 * α / ε
  filter_upwards [ev_nat (ev_rpow_ge hgap (2 * α / ε)), ev_nat (ev_sub_lin hε A),
    ev_nat (ev_rpow_ge hα0 16), ev_nat (ev_rpow_ge ha0 1), ev_nat (eventually_ge_atTop (1 : ℝ))]
    with n h1 h2 h3 h4 h5
  set x := (n : ℝ)
  have hx0 : 0 < x := by linarith
  set X := x ^ α
  have hX0 : 0 < X := by linarith
  have hlogX : Real.log X = α * Real.log x := Real.log_rpow hx0 α
  have hlx : 0 ≤ Real.log x := Real.log_nonneg h5
  have hlXle : Real.log X ≤ α * (x ^ ε / ε) := by
    rw [hlogX]; exact mul_le_mul_of_nonneg_left (log_le_eps hx0.le hε) hα0.le
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set r := ⌈x ^ a⌉₊
  have hr : (r : ℝ) ≤ 2 * x ^ a := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x ^ a by positivity)
    linarith
  have hsplit : x ^ α = x ^ a * x ^ ε * x ^ (α - a - ε) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
  have hsplit2 : x ^ a * x ^ ε = x ^ (1 - ε) := by
    rw [← Real.rpow_add hx0]; congr 1; simp only [ε]; ring
  have hxa : 0 < x ^ a := by positivity
  have hxe : 0 < x ^ ε := by positivity
  show (r : ℝ) ≤ X / Real.log X ∧ (16 * X) ^ r * (X + 2) ≤ 2 ^ n
  constructor
  · rw [le_div_iff₀ hlX]
    calc (r : ℝ) * Real.log X ≤ 2 * x ^ a * (α * (x ^ ε / ε)) := by
          gcongr
      _ = 2 * α / ε * (x ^ a * x ^ ε) := by field_simp
      _ ≤ x ^ (α - a - ε) * (x ^ a * x ^ ε) := by gcongr
      _ = X := by show _ = x ^ α; rw [hsplit]; ring
  · have hpos : 0 < (16 * X) ^ r * (X + 2) := by positivity
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hl16 : Real.log (16 * X) ≤ 2 * α * (x ^ ε / ε) := by
      calc Real.log (16 * X) ≤ Real.log (X * X) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log X := by rw [Real.log_mul hX0.ne' hX0.ne']; ring
        _ ≤ 2 * α * (x ^ ε / ε) := by linarith
    have hl2 : Real.log (X + 2) ≤ Real.log (16 * X) := Real.log_le_log (by positivity) (by linarith)
    have hl16pos : 0 ≤ Real.log (16 * X) := Real.log_nonneg (by linarith)
    calc (r : ℝ) * Real.log (16 * X) + Real.log (X + 2) ≤ (2 * x ^ a + 1) * Real.log (16 * X) := by
          nlinarith
      _ ≤ (3 * x ^ a) * (2 * α * (x ^ ε / ε)) := by
          gcongr; linarith
      _ = A * (x ^ a * x ^ ε) := by simp only [A]; field_simp; ring
      _ = A * x ^ (1 - ε) := by rw [hsplit2]
      _ ≤ x * Real.log 2 := h2
      _ = (n : ℝ) * Real.log 2 := rfl

lemma ev_base {α β k l : ℝ} (hα : 1 < α) (hαβ : α < β) (hk : 2 < k) (hl : 2 < l) :
    ∀ᶠ n : ℕ in atTop, 16 ≤ pw α n ∧ 16 * pw α n ≤ pw β n ∧ 2 ≤ pw (α / k) n ∧
      pw (α / k) n ≤ pw α n ∧ 2 ≤ pw (α / l) n ∧ pw (α / l) n ≤ pw α n ∧
      4 * pw β n ≤ 2 ^ n ∧ 4 * pw α n ≤ Chebyshev.theta (16 * pw α n) := by
  have hα0 : 0 < α := by linarith
  have hk0 : 0 < α / k := div_pos hα0 (by linarith)
  have hl0 : 0 < α / l := div_pos hα0 (by linarith)
  filter_upwards [ev_nat (ev_rpow_ge hα0 (10 ^ 8)), ev_nat (ev_rpow_ge (show 0 < β - α by linarith) 16),
    ev_nat (ev_rpow_ge hk0 2), ev_nat (ev_rpow_ge hl0 2), ev_pow_two β (by linarith),
    ev_nat (eventually_ge_atTop (1 : ℝ))] with n h1 h2 h3 h4 h5 h6
  have hx0 : (0 : ℝ) < n := by linarith
  have hY : pw β n = (n : ℝ) ^ (β - α) * pw α n := by
    simp only [pw]; rw [← Real.rpow_add hx0]; ring_nf
  have hX0 : 0 < pw α n := by simp only [pw]; positivity
  have h1' : 10 ^ 8 ≤ pw α n := h1
  refine ⟨by linarith, by rw [hY]; nlinarith, h3, ?_, h4, ?_, h5, ?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le h6 (div_le_self hα0.le (by linarith))
  · exact Real.rpow_le_rpow_of_exponent_le h6 (div_le_self hα0.le (by linarith))
  · have := theta_big (y := 16 * pw α n) (by simp only [pw] at h1 ⊢; linarith)
    linarith

theorem main_stmt :
    (∀ α β k l : ℝ, 1 < α → α < β → 2 < k → 2 < l →
      (∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
        order α k l n / 2 ^ 24 ≤ mean α β k l n m ∧
        mean α β k l n m ≤ 128 * order α k l n ∧
        (((box n m).filter fun q => 0 < count α β k l n q).card : ℝ) / (box n m).card ≤
          128 * order α k l n) ∧
      Tendsto (order α k l) atTop (nhds 0) ∧
      Tendsto (fun n => order α k l n / heuristic α β k l n) atTop atTop) ∧
    (∀ α β k l δ : ℝ, 1 < α → α < β → 2 < k → 2 < l → 0 < δ → δ < 1 / α →
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n < m →
        pw α n ≤
          (((box n m).filter fun q => pw (α * δ) n ≤ (count α β k l n q : ℝ)).card : ℝ)) := by
  refine ⟨fun α β k l hα hαβ hk hl => ⟨?_, order_tendsto hα hk hl, ratio_tendsto hα hαβ⟩,
    fun α β k l δ hα hαβ hk hl hδ hδα => ?_⟩
  · filter_upwards [ev_base hα hαβ hk hl] with n ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ m hnm
    exact core1 _ _ _ _ n m hnm h1 h2 h3 h4 h5 h6 h7 h8
  · filter_upwards [ev_base hα hαβ hk hl, part2_ev hα hδ hδα]
      with n ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨h9, h10⟩ m hnm
    have := core2 (pw α n) (pw β n) (pw (α / k) n) (pw (α / l) n) n m hnm h1 h2
      (by linarith) (by linarith) h8 _ h9 h10
    refine this.trans ?_
    have hsub : ((box n m).filter fun q => ((⌈pw (α * δ) n⌉₊ : ℕ) : ℝ) ≤
          hits (primesIn (pw α n) (pw β n)) (pw (α / k) n) (pw (α / l) n) q) ⊆
        (box n m).filter fun q => pw (α * δ) n ≤ (count α β k l n q : ℝ) := by
      intro q hq
      simp only [mem_filter] at hq ⊢
      exact ⟨hq.1, (Nat.le_ceil _).trans hq.2⟩
    exact_mod_cast card_le_card hsub

end OMA.P_mo_222324_c2

theorem OMA.solution : type_of% @OMA.S_mo_222324_c2.main :=
  OMA.P_mo_222324_c2.main_stmt
