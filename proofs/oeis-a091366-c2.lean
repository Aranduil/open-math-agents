import OMAStatements.S_oeis_a091366_c2

/-!
A091366-c2. Relative density within the primes whose decimal digit cube sum is prime.
The corrected statement is used throughout. The final proof supplies every
hypothesis of the intermediate implications in this file. For the central
mass, the arguments below only treat the particular level needed here.
The two digital estimates share a single Fourier and bilinear argument.

The written argument by @vick33 and the underlying sources are cited below.
The file incorporates adaptations of code from Left to Solve. The original
contributions are distributed under Apache-2.0. Copyright 2026 Guillaume
Baud and the Left to Solve contributors. Source links and the changes made
are documented in the corresponding sections.
-/

section
/-!
A091366, corrected relative density question of Charles R. Greathouse IV.
This reduction leaves two analytic statements, H1 and H2. It proves the
finite Fourier extraction, the estimates needed to pass to the conditional
distribution, and the second moment sieve.

H1 follows on paper from Martin, Mauduit and Rivat, Propriétés locales des
chiffres des nombres premiers, Thm 1, and PNT in residue classes modulo 3.
H2 follows on paper from their Nombres premiers avec contraintes digitales
multiples, Prop 3.1. Both are additional hypotheses here.

Earlier written argument by @vick33, including the central choice in H1:
https://github.com/vick33/open-math-agents/blob/4fd832b30c4a59e85d260bc3815aedd3ddb09359/handoffs/greathouse-digit-sums/README.md
The second moment argument adapts the project's previous R05 sieve.
-/

namespace OMA.R_oeis_a091366_c2_R1

open Filter Topology Finset ZMod OMA.S_oeis_a091366_c2
noncomputable section

/-- Lower bound from the local theorem at a central prime cubic sum. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) ≤ ((((range (x + 1)).filter fun p => p.Prime ∧ (s3 p).Prime)).card : ℝ)

/-- The two terms of the digital prime bound needed here. At frequency
θ = arg z / (2π), the lower bound on the squared errors ensures a fixed
power saving. The constant in that saving can depend on m and j. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m], ∀ j : ZMod m, ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ x : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
      (let θ := Complex.arg z / (2 * Real.pi)
       ∀ a b : ℤ, 1 ≤ 13 * (m : ℝ) ^ 2 *
         ((9 * (θ + j.val / (m : ℝ)) - a) ^ 2 + (6 * θ - b) ^ 2)) →
      ‖∑ p ∈ ((range (x + 1)).filter Nat.Prime), z ^ s3 p * stdAddChar j ^ s1 p‖ ≤ (x : ℝ) ^ (1 - δ)

section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091366_c2.main := by
  let pool (x : ℕ) : Finset ℕ := (range (x + 1)).filter Nat.Prime
  let sample (x : ℕ) : Finset ℕ := (range (x + 1)).filter fun p => p.Prime ∧ (s3 p).Prime

  have verbal_separation (m : ℕ) (hm : m.Coprime 6) (h : ℕ) (hh : 0 < h)
      (hhm : h < m) (θ : ℝ) (a b : ℤ) :
      1 ≤ 13 * (m : ℝ) ^ 2 * ((9 * (θ + h / (m : ℝ)) - a) ^ 2 +
        (6 * θ - b) ^ 2) := by
    let z : ℤ := 18 * h + m * (3 * b - 2 * a)
    have hz : z ≠ 0 := by
      intro hz0
      have hd : (m : ℤ) ∣ 18 * (h : ℤ) := by
        refine ⟨2 * a - 3 * b, ?_⟩
        dsimp [z] at hz0
        linarith
      have hd' : m ∣ 18 * h := by exact_mod_cast hd
      have hc : m.Coprime 18 :=
        Nat.Coprime.of_dvd_right (by decide : 18 ∣ 6 ^ 2) (hm.pow_right 2)
      exact (not_le_of_gt hhm) (Nat.le_of_dvd hh (hc.dvd_of_dvd_mul_left hd'))
    have hzpos : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    have hzint : (1 : ℤ) ≤ z ^ 2 := by omega
    have hzreal : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hzint
    let u : ℝ := 9 * (θ + h / (m : ℝ)) - a
    let v : ℝ := 6 * θ - b
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_trans hh hhm)
    have he : (z : ℝ) = (m : ℝ) * (2*u - 3*v) := by
      dsimp [z, u, v]
      push_cast
      field_simp
      ring
    rw [he] at hzreal
    change 1 ≤ 13 * (m : ℝ) ^ 2 * (u ^ 2 + v ^ 2)
    nlinarith [sq_nonneg ((m : ℝ) * (3*u + 2*v))]

  let width (x : ℕ) : ℕ := 729 * (Nat.log 10 x + 1) + 1

  have cubic_lt {x p : ℕ} (hp : p ∈ pool x) : s3 p < width x := by
    obtain ⟨hpx, hpr⟩ := mem_filter.mp hp
    have hle : p ≤ x := Nat.le_of_lt_succ (mem_range.mp hpx)
    have hd : s3 p ≤ ((Nat.digits 10 p).map fun d => d ^ 3).length • (729 : ℕ) := by
      refine List.sum_le_card_nsmul _ _ ?_
      intro a h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      have h9 := Nat.digits_lt_base (by decide : 1 < 10) hd
      exact Nat.pow_le_pow_left (show d ≤ 9 by omega) 3
    rw [List.length_map, Nat.length_digits _ _ (by decide) hpr.ne_zero, smul_eq_mul] at hd
    have hl := Nat.log_mono_right (b := 10) hle
    unfold width
    omega

  have width_small (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x : ℕ => (width x : ℝ) / (x : ℝ) ^ r) atTop (𝓝 0) := by
    have hrp := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
    have hconst : Tendsto (fun x : ℝ => (730 : ℝ) / x ^ r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr)
    have hlim := ((hrp.const_mul (729 / Real.log 10)).add hconst).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simp only [mul_zero, zero_add, Function.comp_def] at hlim
    refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hlim
    filter_upwards [eventually_gt_atTop (0:ℕ)] with x hx
    have hp : (10:ℝ) ^ Nat.log 10 x ≤ x := by
      exact_mod_cast Nat.pow_log_le_self 10 hx.ne'
    have hh := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hh
    have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
    rw [← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold width
    push_cast
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have hm := (le_div_iff₀ hl).mpr hh
    linarith

  have phase_eval {m : ℕ} [NeZero m] (j : ZMod m) (a : ℕ) :
      stdAddChar j ^ a = stdAddChar (j * (a : ZMod m)) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

  have extract_level {x M : ℕ} [NeZero M] (hx : ∀ p ∈ pool x, s3 p < M)
      {k : ℕ} (hk : k < M) (w : ℂ) :
      (M : ℂ) * (∑ p ∈ pool x with s3 p = k, w ^ s1 p) =
      ∑ j : ZMod M, stdAddChar (j * (-(k : ZMod M))) *
        (∑ p ∈ pool x, stdAddChar j ^ s3 p * w ^ s1 p) := by
    simp only [sum_filter, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hh : ((s3 p : ZMod M) - (k : ZMod M)) = 0 ↔ s3 p = k := by
      rw [sub_eq_zero]
      constructor
      · intro he
        simpa only [ZMod.val_natCast_of_lt (hx p hp), ZMod.val_natCast_of_lt hk] using
          congrArg ZMod.val he
      · exact fun he => by rw [he]
    simp only [phase_eval, ← mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add, neg_add_eq_sub]
    rw [← sum_mul, AddChar.sum_mulShift _ (isPrimitive_stdAddChar M), ZMod.card]
    by_cases he : s3 p = k <;> simp [hh, he]

  have level_bound {x M : ℕ} [NeZero M] (hx : ∀ p ∈ pool x, s3 p < M)
      {k : ℕ} (hk : k < M) (w : ℂ) (B : ℝ)
      (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ p ∈ pool x, z ^ s3 p * w ^ s1 p‖ ≤ B) :
      ‖∑ p ∈ pool x with s3 p = k, w ^ s1 p‖ ≤ B := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by exact_mod_cast NeZero.pos M)
    rw [← Complex.norm_natCast, ← norm_mul, extract_level hx hk, Complex.norm_natCast]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ZMod M, B := by
        apply sum_le_sum
        intro j _
        rw [norm_mul, stdAddChar_apply (j * _), Circle.norm_coe, one_mul]
        exact h (stdAddChar j) (by rw [stdAddChar_apply, Circle.norm_coe])
      _ = _ := by simp [ZMod.card]

  have sample_bound (x : ℕ) (w : ℂ) (B : ℝ) (hB : 0 ≤ B)
      (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ p ∈ pool x, z ^ s3 p * w ^ s1 p‖ ≤ B) :
      ‖∑ p ∈ sample x, w ^ s1 p‖ ≤ (width x : ℝ) * B := by
    let t := (range (width x)).filter Nat.Prime
    have hmaps : ∀ p ∈ sample x, s3 p ∈ t := by
      intro p hp
      obtain ⟨hpx, hpr, hpc⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (cubic_lt (mem_filter.mpr ⟨hpx, hpr⟩)), hpc⟩
    let _ : NeZero (width x) := ⟨by unfold width; omega⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ ∈ t, B := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hkr,hkp⟩ := mem_filter.mp hk
        have he : (sample x).filter (fun p => s3 p = k) = (pool x).filter (fun p => s3 p = k) := by
          ext p
          by_cases hpk : s3 p = k <;> simp [sample, pool, hpk, hkp]
        rw [he]
        exact level_bound (M := width x) (fun _ hp => cubic_lt hp) (mem_range.mp hkr) w B h
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have ht : t.card ≤ width x := (card_filter_le _ _).trans_eq (card_range (width x))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hB
  let event (q p : ℕ) : ℝ := if q ∣ s1 p then 1 else 0
  let admissible (F : Finset ℕ) : Prop :=
    ∀ q ∈ F, q.Prime ∧ 3 < q

  let mass (F : Finset ℕ) : ℝ := ∑ q ∈ F, 1 / (q : ℝ)

  let hits (F : Finset ℕ) (p : ℕ) : ℝ := ∑ q ∈ F, event q p

  let hitPrime (p : ℕ) : ℝ := if (s1 p).Prime then 1 else 0

  /- Cada bloque de primos añadido aporta al menos 1/2 de masa. -/
  have plenty (n : ℕ) : ∃ F : Finset ℕ, admissible F ∧ (n : ℝ) / 2 ≤ mass F := by
    induction n with
    | zero =>
        exact ⟨∅, by simp [admissible], by simp [mass]⟩
    | succ n ih =>
        obtain ⟨F, hF, hn⟩ := ih
        let k := F.sup id + 4
        let G := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
        have hG : ∀ q ∈ G, q.Prime ∧ k ≤ q := by
          intro q hq
          obtain ⟨h, h'⟩ := mem_sdiff.mp hq
          have hp := Nat.prime_of_mem_primesBelow h
          exact ⟨hp, le_of_not_gt fun hlt => h' (Nat.mem_primesBelow.mpr ⟨hlt, hp⟩)⟩
        have hd : Disjoint F G := by
          refine Finset.disjoint_left.mpr ?_
          intro q hq hq'
          have hqle : q ≤ F.sup id := Finset.le_sup (f := id) hq
          have hk := (hG q hq').2
          dsimp [k] at hk
          omega
        refine ⟨F ∪ G, ?_, ?_⟩
        · intro q hq
          rcases mem_union.mp hq with h | h
          · exact hF q h
          · obtain ⟨hp,hk⟩ := hG q h
            dsimp [k] at hk
            exact ⟨hp, by omega⟩
        · have hG' : (1 : ℝ) / 2 ≤ mass G := one_half_le_sum_primes_ge_one_div k
          rw [show mass (F ∪ G) = mass F + mass G from Finset.sum_union hd]
          push_cast
          linarith

  have prime_hits (F : Finset ℕ) (hF : admissible F) {p : ℕ}
      (hp : (s1 p).Prime) : hits F p ≤ 1 := by
    have hle : hits F p ≤ ∑ q ∈ F, (if q = s1 p then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      by_cases h : q ∣ s1 p
      · have heq := (Nat.prime_dvd_prime_iff_eq (hF q hq).1 hp).mp h
        simp [event, heq]
      · simp only [event, if_neg h]
        split <;> norm_num
    exact hle.trans (by simp; split <;> norm_num)

  /- La desigualdad puntual evita tratar por separado las sumas de cifras pequeñas. -/
  have sieve_point (F : Finset ℕ) (hF : admissible F) (hb : 2 ≤ mass F)
      (p : ℕ) :
      (mass F - 1)^2 * hitPrime p ≤ (hits F p)^2 - 2 * mass F * hits F p + (mass F)^2 := by
    by_cases hp : (s1 p).Prime
    · unfold hitPrime; rw [if_pos hp, mul_one]
      have hh := prime_hits F hF hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2 * mass F - 1 - hits F p by linarith)]
    · unfold hitPrime; rw [if_neg hp, mul_zero]
      nlinarith [sq_nonneg (hits F p - mass F)]

  let pairLimit (q r : ℕ) : ℝ :=
    if q = r then 1 / (q : ℝ) else 1 / (q : ℝ) * (1 / (r : ℝ))

  let upperLimit (F : Finset ℕ) : ℝ :=
    (∑ q ∈ F, ∑ r ∈ F, pairLimit q r) - 2 * mass F * mass F + (mass F)^2

  have upper_limit_le (F : Finset ℕ) : upperLimit F ≤ mass F := by
    have hq : (∑ q ∈ F, ∑ r ∈ F, pairLimit q r) ≤ mass F * mass F + mass F := by
      unfold mass
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro q hq
      have h : (∑ r ∈ F, (if q = r then 1 / (q : ℝ) else 0)) = 1 / (q : ℝ) := by
        simp [hq]
      calc
        _ ≤ ∑ r ∈ F, ((1 / (q : ℝ)) * (1 / (r : ℝ)) +
                       (if q = r then 1 / (q : ℝ) else 0)) := by
            refine Finset.sum_le_sum ?_
            intro r _
            by_cases hqr : q = r
            · unfold pairLimit; rw [if_pos hqr, if_pos hqr]
              exact le_add_of_nonneg_left (by positivity)
            · simp [pairLimit, hqr]
        _ = _ := by rw [Finset.sum_add_distrib, h]
    unfold upperLimit
    linarith

  have cop {q : ℕ} (h : q.Prime ∧ 3 < q) : q.Coprime 6 := by
    obtain ⟨hp,h⟩ := h
    exact (show q.Coprime 2 from (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)).mul_right
      ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega))

  have identity (F : Finset ℕ) (p : ℕ) :
      (hits F p)^2 - 2 * mass F * hits F p + (mass F)^2 =
      (∑ q ∈ F, ∑ r ∈ F, (event q p * event r p - pairLimit q r)) -
      2 * mass F * (∑ q ∈ F, (event q p - 1 / (q:ℝ))) + upperLimit F := by
    simp only [sum_sub_distrib, ← sum_mul_sum, upperLimit, hits, mass]
    ring

  have moving (W : ℕ → ℕ → ℝ) (hw : ∀ k n, 0 ≤ W k n) (X : ℕ → ℕ)
      (h : ∀ m : ℕ, 0 < m → m.Coprime 6 → Tendsto (fun k =>
        ∑ n ∈ range (X k), W k n * (event m n - 1 / (m:ℝ))) atTop (𝓝 0))
      (hb : ∀ k, (∑ n ∈ range (X k), W k n) ≤ 2) :
      Tendsto (fun k => ∑ n ∈ range (X k), W k n *
        (if (s1 n).Prime then (1:ℝ) else 0)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * (2 + 6 / ε))
    obtain ⟨F, hF, hnF⟩ := plenty n
    have hh : 2 + 6 / ε < mass F := by linarith
    have hpos : 0 < 6 / ε := by positivity
    have hm : 2 ≤ mass F := by linarith
    have hlt : 2 * mass F < (mass F - 1)^2 * ε := by
      have h4 : 6 < (mass F - 1) * ε := (div_lt_iff₀ hε).mp (by linarith)
      have h5 := mul_lt_mul_of_pos_left h4 (show 0 < mass F - 1 by linarith)
      nlinarith
    let E := fun (_k p : ℕ) =>
      (∑ q ∈ F, ∑ r ∈ F, (event q p * event r p - pairLimit q r)) -
      2 * mass F * (∑ q ∈ F, (event q p - 1 / (q:ℝ)))
    have hjoint (q : ℕ) (hq : q ∈ F) (r : ℕ) (hr : r ∈ F) :
        Tendsto (fun k => ∑ p ∈ range (X k), W k p *
          (event q p * event r p - pairLimit q r)) atTop (𝓝 0) := by
      have hp := (hF q hq).1
      have hrp := (hF r hr).1
      by_cases he : q = r
      · subst r
        have heq : ∀ p, event q p * event q p = event q p := by
          intro p
          unfold event
          split <;> norm_num
        simp only [heq, pairLimit]
        exact h q hp.pos (cop (hF q hq))
      · have hc := (Nat.coprime_primes hp hrp).mpr he
        have heq : ∀ p, event q p * event r p = event (q*r) p := by
          intro p
          have hd : q * r ∣ s1 p ↔ q ∣ s1 p ∧ r ∣ s1 p :=
            ⟨fun ha => ⟨dvd_trans (dvd_mul_right q r) ha, dvd_trans (dvd_mul_left r q) ha⟩,
              fun ha => hc.mul_dvd_of_dvd_of_dvd ha.1 ha.2⟩
          by_cases hq0 : q ∣ s1 p <;> by_cases hr0 : r ∣ s1 p <;>
            simp [event, hd, hq0, hr0]
        have hqr := h (q*r) (Nat.mul_pos hp.pos hrp.pos) ((cop (hF q hq)).mul_left (cop (hF r hr)))
        simp only [heq, pairLimit, if_neg he]
        rwa [Nat.cast_mul, ← one_div_mul_one_div] at hqr
    have lim : Tendsto (fun k => ∑ p ∈ range (X k), W k p * E k p) atTop (𝓝 0) := by
      have hA := tendsto_finsetSum F fun q hq =>
        tendsto_finsetSum F fun r hr => hjoint q hq r hr
      have hB := tendsto_finsetSum F fun q hq => h q (hF q hq).1.pos (cop (hF q hq))
      have hC := hA.sub (hB.const_mul (2 * mass F))
      simp only [sum_const_zero, mul_zero, sub_zero] at hC
      apply hC.congr'
      filter_upwards with k
      dsimp only [E]
      simp_rw [show ∀ (a b c : ℝ), a * (b - 2 * mass F * c) = a*b - 2*mass F*(a*c) from fun a b c => by ring]
      rw [sum_sub_distrib, ← mul_sum]
      congr 1
      · simp only [mul_sum]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      · congr 1
        simp only [mul_sum]
        exact sum_comm

    filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with k hk
    have hnonneg : 0 ≤ ∑ p ∈ range (X k), W k p * hitPrime p :=
      sum_nonneg fun p _ => mul_nonneg (hw k p) (by unfold hitPrime; split <;> norm_num)
    change dist (∑ p ∈ range (X k), W k p * hitPrime p) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (mass F - 1))
    calc
      _ ≤ ∑ p ∈ range (X k), W k p * (E k p + upperLimit F) := by
        rw [mul_sum]
        refine sum_le_sum fun p _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((sieve_point F hF hm p).trans_eq (identity F p)) (hw k p)
      _ < _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
        have hu := (mul_le_mul_of_nonneg_left (upper_limit_le F) (sum_nonneg (s := range (X k)) fun p _ => hw k p)).trans (mul_le_mul_of_nonneg_right (hb k) (by linarith))
        exact (add_le_add le_rfl hu).trans_lt ((lt_sub_iff_add_lt).mp hk)

  have phase_sum {m : ℕ} [NeZero m] (n : ℕ) :
      (∑ j ∈ (univ : Finset (ZMod m)).erase 0, stdAddChar j ^ s1 n) =
        (event m n : ℂ) * m - 1 := by
    rw [sum_erase_eq_sub (mem_univ _)]
    simp_rw [phase_eval]
    rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar m), ZMod.card]
    by_cases hd : m ∣ s1 n <;> simp [hd, event, ZMod.natCast_eq_zero_iff]

  have phase (W : ℕ → ℕ → ℝ) (X : ℕ → ℕ)
      (h : ∀ (m : ℕ) [NeZero m], m.Coprime 6 → ∀ j : ZMod m, j ≠ 0 → Tendsto
        (fun k => ∑ n ∈ range (X k), stdAddChar j ^ s1 n * (W k n : ℂ)) atTop (𝓝 0))
      (m : ℕ) (hm : 0 < m) (hc : m.Coprime 6) :
      Tendsto (fun k => ∑ n ∈ range (X k), W k n *
        (event m n - 1 / (m:ℝ))) atTop (𝓝 0) := by
    let : NeZero m := ⟨hm.ne'⟩
    let S := (univ : Finset (ZMod m)).erase 0
    have hsum := (tendsto_finsetSum S fun j hj =>
      h m hc j (mem_erase.mp hj).1).div_const (m : ℂ)
    simp only [sum_const_zero, zero_div] at hsum
    have hcomplex : Tendsto (fun k =>
        ((∑ n ∈ range (X k), W k n * (event m n - 1 / (m:ℝ)) : ℝ) : ℂ))
        atTop (𝓝 (0:ℂ)) := by
      apply hsum.congr'
      filter_upwards with k
      rw [sum_comm, sum_div, Complex.ofReal_sum]
      apply sum_congr rfl
      intro n _
      rw [← sum_mul, phase_sum]
      push_cast
      have hm' : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
      (Complex.continuous_re.tendsto (0:ℂ)).comp hcomplex
  let weight (x p : ℕ) : ℝ :=
    if p.Prime ∧ (s3 p).Prime then ((sample x).card : ℝ)⁻¹ else 0

  have weight_nonneg (x p : ℕ) : 0 ≤ weight x p := by
    unfold weight
    split <;> positivity

  have weight_mass (x : ℕ) : (∑ p ∈ range (x + 1), weight x p) ≤ 2 := by
    unfold weight
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change ((sample x).card : ℝ) * ((sample x).card : ℝ)⁻¹ ≤ 2
    by_cases hz : (sample x).card = 0
    · simp [hz]
    · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hz)]
      norm_num

  have sample_limit (h1 : H1) (h2 : H2) (m : ℕ) [NeZero m]
      (hc : m.Coprime 6) (j : ZMod m) (hj : j ≠ 0) :
      Tendsto (fun x : ℕ => ∑ p ∈ range (x + 1), stdAddChar j ^ s1 p * (weight x p : ℂ))
        atTop (𝓝 0) := by
    obtain ⟨δ, hδ, hb⟩ := h2 m j
    have hp : 0 < δ / 2 := by positivity
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ (width_small _ hp)
    filter_upwards [eventually_gt_atTop (0:ℕ), h1 _ hp, hb] with x hx hd h
    have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
    have hcanc : ∀ z : ℂ, ‖z‖ = 1 →
        ‖∑ p ∈ pool x, z ^ s3 p * stdAddChar j ^ s1 p‖ ≤ (x:ℝ) ^ (1 - δ) := by
      intro z hz
      exact h z hz (verbal_separation m hc j.val (Nat.pos_of_ne_zero (j.val_ne_zero.mpr hj))
        j.val_lt (Complex.arg z / (2 * Real.pi)))
    have hs := sample_bound x (stdAddChar j) _ (by positivity) hcanc
    have he : (∑ p ∈ range (x + 1), stdAddChar j ^ s1 p * (weight x p : ℂ)) =
        (∑ p ∈ sample x, stdAddChar j ^ s1 p) / ((sample x).card : ℂ) := by
      rw [sum_div]
      simp only [sample, sum_filter, weight, apply_ite Complex.ofReal, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_zero, mul_ite, mul_zero, div_eq_mul_inv]
    rw [he, norm_div, Complex.norm_natCast]
    have hd' : 0 < (x:ℝ) ^ (1 - δ / 2) := by positivity
    calc
      _ ≤ (width x : ℝ) * (x : ℝ) ^ (1 - δ) / (x:ℝ) ^ (1 - δ / 2) :=
        div_le_div₀ (by positivity) hs hd' hd
      _ = _ := by
        rw [mul_div_assoc, ← Real.rpow_sub hx', show 1 - δ - (1 - δ / 2) = -(δ / 2) by ring,
          Real.rpow_neg hx'.le, ← div_eq_mul_inv]

  intro h1 h2
  have hm := moving weight weight_nonneg (fun k => k + 1)
    (phase weight (fun k => k + 1) (sample_limit h1 h2)) weight_mass
  apply hm.congr'
  filter_upwards with x
  let J := (range (x + 1)).filter fun p => p.Prime ∧ (s3 p).Prime ∧ (s1 p).Prime
  change _ = (J.card : ℝ) / ((sample x).card : ℝ)
  rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const]
  unfold J
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> by_cases h3 : (s3 p).Prime <;> by_cases h5 : (s1 p).Prime <;>
    simp [weight, hp, h3, h5]
end
end
end OMA.R_oeis_a091366_c2_R1
end

section
/-!
A091366, relative density question of Charles R. Greathouse IV.
Lower bound for the number of primes with prime cubic digit sum.
We select an exact central level as in the written argument by @vick33:
https://github.com/vick33/open-math-agents/blob/4fd832b30c4a59e85d260bc3815aedd3ddb09359/handoffs/greathouse-digit-sums/README.md
The three explicit inputs are PNT, a fixed-modulus consequence of PNT in
progressions, and the one-sided central case of Martin, Mauduit and Rivat,
Propriétés locales des chiffres des nombres premiers, Theorem 1, ε = 1/4.
-/

namespace OMA.R_oeis_a091366_c2_R1_H1_R1
open Filter Topology Finset OMA.S_oeis_a091366_c2

/-- Ordinary prime number theorem. -/
def H1 : Prop :=
  Tendsto (fun t : ℝ => (((range (⌊t⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
    Real.log t / t) atTop (𝓝 1)

/-- Weak form of equidistribution of primes in the two reduced classes modulo three. -/
def H2 : Prop :=
  ∀ᶠ y : ℝ in atTop, ∀ c : ℕ, c.Prime → 3 < c →
    (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
      3 * (((range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ)

/-- MMR local estimate at the exact mean, multiplied by √(log y).
Only a one-sided bound is needed. -/
def H3 : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ y : ℝ in atTop, ∀ c : ℕ,
    (c : ℝ) = Real.log y / (2 * Real.log 10 / 405) →
    A * (((range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ) ≤
      (((range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ s3 p = c).card : ℝ) *
        Real.log y ^ (1/2 : ℝ) +
      B / Real.log y ^ (1/4 : ℝ) * (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)

lemma close_prime (pnt : Tendsto (fun t : ℝ =>
    (((Finset.range (⌊t⌋₊+1)).filter Nat.Prime).card : ℝ) * Real.log t / t) atTop (𝓝 1))
    (η : ℝ) (hη : 0 < η) (hle : η < 1) :
    ∀ᶠ t : ℝ in atTop, ∃ c : ℕ, c.Prime ∧ (1 - η) * t < (c : ℝ) ∧ (c : ℝ) ≤ t := by
  let a := 1 - η
  let primes (t : ℝ) := (Finset.range (⌊t⌋₊+1)).filter Nat.Prime
  let P (t : ℝ) := ((primes t).card : ℝ)
  let f (t : ℝ) := P t * Real.log t / t
  have ha : 0 < a := sub_pos.mpr hle
  have ha1 : a < 1 := sub_lt_self _ hη
  change Tendsto f atTop (𝓝 1) at pnt
  have hat : Tendsto (fun t : ℝ => a * t) atTop atTop := tendsto_id.const_mul_atTop ha
  have loglim : Tendsto (fun t : ℝ => Real.log a / Real.log t + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  have hlim := ((pnt.comp hat).mul_const a).sub (pnt.mul loglim)
  have hneg : 1 * a - 1 * (0 + 1) < 0 := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds hneg), eventually_gt_atTop (1:ℝ),
    hat.eventually (eventually_gt_atTop (1:ℝ))] with t ht ht1 hat1
  change f (a*t) * a - f t * (Real.log a / Real.log t + 1) < 0 at ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog := Real.log_pos ht1
  have hlog' := Real.log_pos hat1
  have hlt : P (a*t) * (Real.log (a*t) / t) < P t * (Real.log (a*t) / t) := by
    calc
      _ = f (a*t) * a := by unfold f; field_simp
      _ < f t * (Real.log a / Real.log t + 1) := sub_neg.mp ht
      _ = _ := by
        unfold f
        rw [Real.log_mul ha.ne' ht0.ne']
        field_simp
  have hP : P (a*t) < P t := lt_of_mul_lt_mul_right hlt (div_pos hlog' ht0).le
  have hcard : (primes (a*t)).card < (primes t).card := by
    unfold P at hP
    exact_mod_cast hP
  obtain ⟨c, hc, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hcm, hcp⟩ := Finset.mem_filter.mp hc
  refine ⟨c, hcp, lt_of_not_ge ?_, ?_⟩
  · intro hc'
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hc')), hcp⟩)
  · have hcast : (c : ℝ) ≤ ↑⌊t⌋₊ := by
      exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hcm)
    exact hcast.trans (Nat.floor_le ht0.le)

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a091366_c2_R1.H1 := by
  intro h1 h2 h3 ε hε
  obtain ⟨A, B, hA, hB, hlocal⟩ := h3
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht : 0 < 1 - η := by linarith
  let P (y : ℝ) := (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)
  let G (y : ℝ) (c : ℕ) :=
    (((range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ)
  let N (y : ℝ) (c : ℕ) :=
    (((range (⌊y⌋₊ + 1)).filter fun p => p.Prime ∧ s3 p = c).card : ℝ)
  have hπ : ∀ᶠ y : ℝ in atTop, 1/2 < P y * Real.log y / y :=
    (show Tendsto (fun t : ℝ => P t * Real.log t / t) atTop (𝓝 1) from h1).eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  have he : Tendsto (fun y : ℝ => B / Real.log y ^ (1/4:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp Real.tendsto_log_atTop)
  have hsm := (isLittleO_log_rpow_rpow_atTop (3/2) hη).bound (by positivity : 0 < A/12)
  have hcentral : ∀ᶠ y : ℝ in atTop, ∀ c : ℕ, c.Prime → 3 < c →
      (c:ℝ) = Real.log y / (2 * Real.log 10 / 405) → y ^ (1 - η) ≤ N y c := by
    filter_upwards [eventually_gt_atTop (1:ℝ), h2, hlocal, hπ, hsm,
      he.eventually (gt_mem_nhds (by positivity : 0 < A/6))] with y hy hmod hloc hpy hsy her
    intro c hc h3c hcmean
    have hy' : 0 < y := by linarith
    have hlog := Real.log_pos hy
    have hpn : 0 ≤ P y := by unfold P; positivity
    have hpg : P y ≤ 3 * G y c := hmod c hc h3c
    have hgn : A * G y c ≤ N y c * Real.log y ^ (1/2 : ℝ) +
        B / Real.log y ^ (1/4 : ℝ) * P y := hloc c hcmean
    have hnum : A/6 * P y ≤ N y c * Real.log y ^ (1/2 : ℝ) := by
      have haux := mul_le_mul_of_nonneg_right (le_of_lt her) hpn
      linarith [mul_le_mul_of_nonneg_left hpg hA.le]
    have hlow : A/12 * y ≤ N y c * Real.log y ^ (3/2 : ℝ) := by
      rw [show (3/2:ℝ) = 1/2+1 by ring, Real.rpow_add hlog, Real.rpow_one, ← mul_assoc]
      have py := (lt_div_iff₀ hy').mp hpy
      linarith [mul_le_mul_of_nonneg_left py.le hA.le,
        mul_le_mul_of_nonneg_right hnum hlog.le]
    have hsy' : Real.log y ^ (3/2:ℝ) ≤ A/12 * y ^ η := by
      simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le (3/2)),
        Real.norm_of_nonneg (Real.rpow_nonneg hy'.le η)] using hsy
    apply le_of_mul_le_mul_right _ (show 0 < Real.log y ^ (3/2:ℝ) by positivity)
    calc
      _ ≤ y ^ (1-η) * (A/12 * y ^ η) :=
        mul_le_mul_of_nonneg_left hsy' (by positivity)
      _ = A/12 * y := by
        rw [mul_left_comm, ← Real.rpow_add hy', sub_add_cancel, Real.rpow_one]
      _ ≤ _ := hlow
  let κ := 2 * Real.log 10 / 405
  have hk : 0 < κ := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 10)
    unfold κ
    positivity
  have hlu : Tendsto (fun x : ℕ => Real.log (x:ℝ) / κ) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hk
  have hgrowth := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hcentral
  filter_upwards [eventually_gt_atTop (1:ℕ), hlu.eventually (close_prime h1 η hη hη1),
    hlu.eventually (eventually_gt_atTop (3 / (1 - η))), hgrowth.eventually_ge_atTop Y]
    with x hx hcp hx2 hx3
  obtain ⟨c, hc, hcl, hcu⟩ := hcp
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hxp : 0 < (x:ℝ) := by linarith
  have h3c : 3 < c := by
    have h3 : (3 : ℝ) < c := ((div_lt_iff₀ ht).mp hx2).trans (by rwa [mul_comm])
    exact_mod_cast h3
  let y := Real.exp ((c:ℝ) * κ)
  have hy : y ≤ x := by
    exact (Real.exp_le_exp.mpr ((le_div_iff₀ hk).mp hcu)).trans_eq (Real.exp_log hxp)
  have hxy : (x:ℝ) ^ (1 - η) ≤ y := by
    rw [Real.rpow_def_of_pos hxp]
    apply Real.exp_le_exp.mpr
    rw [← mul_div_assoc, mul_comm (1 - η)] at hcl
    exact (div_lt_iff₀ hk).mp hcl |>.le
  have hcen := hY y (le_trans hx3 hxy) c hc h3c (by
    change (c:ℝ) = Real.log (Real.exp ((c:ℝ) * κ)) / κ
    rw [Real.log_exp, mul_div_cancel_right₀ _ hk.ne'])
  calc
    _ ≤ (x:ℝ) ^ ((1 - η) * (1 - η)) := by
      apply Real.rpow_le_rpow_of_exponent_le hx'.le
      have hm : η ≤ ε / 2 := min_le_left _ _
      nlinarith [sq_nonneg η]
    _ ≤ y ^ (1 - η) := by
      rw [Real.rpow_mul hxp.le]
      exact Real.rpow_le_rpow (by positivity) hxy ht.le
    _ ≤ N y c := hcen
    _ ≤ _ := by
      unfold N
      apply Nat.cast_le.mpr
      apply card_le_card
      intro p hp
      obtain ⟨hr, hpr, hs⟩ := mem_filter.mp hp
      have hfloor : ⌊y⌋₊ ≤ x := Nat.floor_le_of_le hy
      have hr' := mem_range.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, hs.symm ▸ hc⟩

end OMA.R_oeis_a091366_c2_R1_H1_R1
end

section
/-!
A091366. Central cubic digit sum over the primes.

The inverse Fourier integral is folded into three equal intervals.
Only a lower bound on a short subinterval of each peak is used.
The two inputs are localized versions of the estimates in B. Martin,
C. Mauduit and J. Rivat, Propriétés locales des chiffres des nombres premiers,
Proposition 1 (η = 1/32, ν = 1/8) and Theorem A.
For the latter, use the two terms from the quantitative version in
Martin, Mauduit and Rivat, Nombres premiers avec contraintes digitales
multiples, Proposition 3.1, https://www.numdam.org/item/10.24033/bsmf.2781.pdf
https://www-lmpa.univ-littoral.fr/~martin/mmrp3-v7.pdf

The displayed bounds on the two arcs are hypotheses, not proved here.
-/

namespace OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1
open Filter Topology Finset OMA.S_oeis_a091366_c2

/-- The one-sided real parts of the three central approximations after
centering. The Gaussian width constant need not be evaluated. -/
def H1 : Prop :=
  ∃ κ B : ℝ, 0 < κ ∧ 0 < B ∧ ∀ᶠ y : ℝ in atTop, ∀ c : ℕ,
    (c : ℝ) = Real.log y / (2 * Real.log 10 / 405) →
    ∀ t : ℝ, |t| ≤ Real.log y ^ (-(15/32) : ℝ) →
    ∀ z : ℝ, (z = -(1/3) ∨ z = 0 ∨ z = 1/3) →
    let P := (range (⌊y⌋₊+1)).filter Nat.Prime
    let F (u : ℝ) := ∑ p ∈ P, Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi))
    F z * Real.exp (-κ * (t^2 * Real.log y)) - B * P.card * Real.log y ^ (-(9/32) : ℝ) ≤
      F (t + z)

/-- The untwisted cubic instance of the digital bound. In Proposition 3.1
one may retain only the two nonnegative contributions 9u and 8u - 2u. -/
def H2 : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ∀ u : ℝ,
    let ρ := fun v : ℝ => (v - (round v : ℤ)) ^ 2
    ‖∑ p ∈ (range (x+1)).filter Nat.Prime,
      Complex.exp (2 * Real.pi * Complex.I * ((u * (s3 p:ℝ)):ℂ))‖ ≤
    C * (Real.log x)^3 * (x : ℝ) ^ (1 - δ * (ρ (9*u) + ρ (6*u)))

lemma delta_cos (n c : ℕ) :
    (∫ t : ℝ in (-1/2)..(1/2), Real.cos (t * (2 * ((n : ℝ) - c) * Real.pi))) =
      if n = c then (1 : ℝ) else 0 := by
  by_cases h : n = c
  · subst c
    norm_num [intervalIntegral.integral_const]
  rw [if_neg h]
  have hd : ((n : ℝ) - c) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hq : 2 * ((n : ℝ) - c) * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hd) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_right Real.cos hq, integral_cos,
    show (1/2 : ℝ) * (2 * ((n : ℝ) - c) * Real.pi) = (↑((n : ℤ) - c) : ℝ) * Real.pi
      by push_cast; ring,
    show (-1/2 : ℝ) * (2 * ((n : ℝ) - c) * Real.pi) = (↑((c : ℤ) - n) : ℝ) * Real.pi
      by push_cast; ring, Real.sin_int_mul_pi, Real.sin_int_mul_pi, sub_zero, smul_zero]

lemma three_intervals (F : ℝ → ℝ) (hf : Continuous F) :
    (∫ t : ℝ in (-1/6)..(1/6), F (t - 1/3) + F t + F (t + 1/3)) =
      ∫ t : ℝ in (-1/2)..(1/2), F t := by
  have h₁ : Continuous (fun t => F (t - 1/3)) := hf.comp (continuous_id.sub continuous_const)
  have h₂ : Continuous (fun t => F (t + 1/3)) := hf.comp (continuous_id.add continuous_const)
  have h₃ : Continuous (fun t => F (t - 1/3) + F t) := h₁.add hf
  rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right F, intervalIntegral.integral_comp_add_right F,
    show (-1/6 : ℝ) - 1/3 = -1/2 by norm_num,
    show (1/6 : ℝ) - 1/3 = -1/6 by norm_num,
    show (-1/6 : ℝ) + 1/3 = 1/6 by norm_num,
    show (1/6 : ℝ) + 1/3 = 1/2 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]

lemma extract_level (y : ℝ) (c : ℕ) :
    let F (t : ℝ) := ∑ p ∈ (range (⌊y⌋₊+1)).filter Nat.Prime,
      Real.cos (t * (2 * ((s3 p : ℝ) - c) * Real.pi))
    (∫ t : ℝ in (-1/6)..(1/6), F (t - 1/3) + F t + F (t + 1/3)) =
      (((range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ s3 p = c).card : ℝ) := by
  intro F
  have hf (p : ℕ) : Continuous (fun t : ℝ => Real.cos (t * (2 * ((s3 p : ℝ) - c) * Real.pi))) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  rw [three_intervals F (continuous_finsetSum _ (fun p _ => hf p))]
  dsimp only [F]
  rw [intervalIntegral.integral_finsetSum
    (f := fun p t => Real.cos (t * (2 * ((s3 p : ℝ) - c) * Real.pi)))
    (fun p _ => (hf p).intervalIntegrable _ _)]
  simp_rw [delta_cos]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp

lemma interval_bound (F : ℝ → ℝ) (hf : Continuous F)
    {a b C : ℝ} (hab : a ≤ b) (hb : ∀ t : ℝ, a ≤ t → t ≤ b → C ≤ F t) :
    (b-a)*C ≤ ∫ t in a..b, F t := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => C) hab
    (continuous_const.intervalIntegrable a b) (hf.intervalIntegrable a b)
    (fun t ht => hb t ht.1 ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

lemma integrate_five (F : ℝ → ℝ) (hf : Continuous F)
    (w r M E T : ℝ) (hw : 0 ≤ w) (hwr : w ≤ r) (hr : r ≤ 1/6) (hT : 0 ≤ T)
    (hmid : ∀ t : ℝ, |t| ≤ w → M - E ≤ F t)
    (hinner : ∀ t : ℝ, |t| ≤ r → -E ≤ F t)
    (houter : ∀ t : ℝ, r ≤ |t| → |t| ≤ 1/6 → -T ≤ F t) :
    2 * w * M - 2 * r * E - T ≤ ∫ t in (-1/6)..(1/6), F t := by
  have h₁ := interval_bound F hf (show -1/6 ≤ -r by linarith)
    (C := -T) (fun t ht ht' => houter t (le_trans (by linarith : r ≤ -t) (neg_le_abs t))
      (abs_le.mpr ⟨by linarith, by linarith⟩))
  have h₂ := interval_bound F hf (neg_le_neg hwr)
    (C := -E) (fun t ht ht' => hinner t (abs_le.mpr ⟨ht, by linarith⟩))
  have h₃ := interval_bound F hf (neg_le_self hw)
    (C := M-E) (fun t ht ht' => hmid t (abs_le.mpr ⟨ht, ht'⟩))
  have h₄ := interval_bound F hf hwr
    (C := -E) (fun t ht ht' => hinner t (abs_le.mpr ⟨by linarith, ht'⟩))
  have h₅ := interval_bound F hf hr
    (C := -T) (fun t ht ht' => houter t (ht.trans (le_abs_self t))
      (abs_le.mpr ⟨by linarith, ht'⟩))
  have h := add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅
  have adj (a b c : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)
  rw [adj, adj, adj, adj] at h
  refine le_trans ?_ h
  linarith only [mul_nonneg (hw.trans hwr) hT, hT]

lemma integrated (F : ℝ → ℝ) (hf : Continuous F)
    (L κ N E T : ℝ) (hL : 1 ≤ L) (hκ : 0 ≤ κ) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hr : L ^ (-(15/32) : ℝ) ≤ 1/6)
    (hnear : ∀ t : ℝ, |t| ≤ L ^ (-(15/32) : ℝ) →
      N * Real.exp (-κ * (t^2 * L)) - E ≤ F t)
    (hfar : ∀ t : ℝ, L ^ (-(15/32) : ℝ) ≤ |t| → |t| ≤ 1/6 → -T ≤ F t) :
    2 * L ^ (-(1/2) : ℝ) * (N * Real.exp (-κ)) -
      2 * L ^ (-(15/32) : ℝ) * E - T ≤ ∫ t in (-1/6)..(1/6), F t := by
  have hl : 0 < L := by linarith
  have hwr : L ^ (-(1/2) : ℝ) ≤ L ^ (-(15/32) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  apply integrate_five F hf _ _ _ _ _ (by positivity) hwr hr hT _ _ hfar
  · intro t ht
    have hpow : t^2 * L ≤ 1 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg t) ht 2
      rw [sq_abs, ← Real.rpow_mul_natCast hl.le] at hsq
      apply le_trans (mul_le_mul_of_nonneg_right hsq hl.le)
      rw [show (-(1/2) : ℝ) * ↑(2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, inv_mul_cancel₀ hl.ne']
    apply le_trans _ (hnear t (ht.trans hwr))
    refine sub_le_sub ?_ le_rfl
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hN
  · intro t ht
    exact le_trans (by linarith only [mul_nonneg hN (Real.exp_pos (-κ * (t^2 * L))).le]) (hnear t ht)

lemma remove_powers (L κ N P B D Q : ℝ) (hl : 0 < L)
    (h : 2 * L ^ (-(1/2) : ℝ) * (3 * N * Real.exp (-κ)) -
      2 * L ^ (-(15/32) : ℝ) * (B * P * L ^ (-(9/32) : ℝ)) -
      D * P * L ^ (-(3/4) : ℝ) ≤ Q) :
    6 * Real.exp (-κ) * N ≤ Q * L ^ (1/2 : ℝ) + (2*B+D) / L ^ (1/4 : ℝ) * P := by
  have hw : L ^ (-(1/2) : ℝ) * L ^ (1/2 : ℝ) = 1 := by
    rw [← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero]
  have hr : L ^ (-(15/32) : ℝ) * L ^ (-(9/32) : ℝ) = L ^ (-(3/4) : ℝ) := by
    rw [← Real.rpow_add hl]
    congr 1
    norm_num
  have ht : L ^ (-(3/4) : ℝ) * L ^ (1/2 : ℝ) = (L ^ (1/4 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hl, ← Real.rpow_neg hl.le]
    congr 1
    norm_num
  rw [div_eq_mul_inv (2*B+D), ← ht]
  apply sub_le_iff_le_add.mp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ L ^ (1/2 : ℝ)))
  calc
    _ = 6 * Real.exp (-κ) * N * (L ^ (-(1/2) : ℝ) * L ^ (1/2 : ℝ)) -
          (2*B+D) * (L ^ (-(3/4) : ℝ) * L ^ (1/2 : ℝ)) * P := by rw [hw, mul_one]
    _ = _ := by rw [← hr]; ring

lemma prime_lower :
    ∀ᶠ y : ℝ in atTop, y * Real.log 2 / 2 ≤
      (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) * Real.log y := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall := Real.isLittleO_log_id_atTop.def (show 0 < Real.log 2 / 8 by positivity)
  filter_upwards [eventually_ge_atTop (4 : ℝ), hsmall] with y hy hs
  have hy0 : 0 < y := by linarith
  have hl : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  change ‖Real.log y‖ ≤ Real.log 2 / 8 * ‖y‖ at hs
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg hy0.le] at hs
  have hinc : Real.log (y+2) ≤ Real.log (y^2) := Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at hinc
  norm_num at hinc
  have hπ : ((range (⌊y⌋₊ + 1)).filter Nat.Prime).card = (⌊y⌋₊).primeCounting :=
    Nat.primesLE_card_eq_primeCounting _
  rw [hπ]
  exact le_trans (by linarith only [hs, hinc, mul_le_mul_of_nonneg_right hy h2.le])
    ((Chebyshev.psi_ge' hy0.le).trans (Chebyshev.psi_le_primeCounting_mul_log' y))

lemma power_saving (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℝ, Real.log y ^ (-(15/32) : ℝ) ≤ |t| →
    Real.log y ^ (5 : ℕ) ≤ y ^ (δ * t^2) := by
  have hsmall := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).comp_tendsto
    Real.tendsto_log_atTop).def (show 0 < δ / 5 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), hsmall] with y hy hL hs
  intro t ht
  have hy0 : 0 < y := by linarith
  change 1 ≤ Real.log y at hL
  have hl : 0 < Real.log y := zero_lt_one.trans_le hL
  change ‖Real.log (Real.log y)‖ ≤ δ / 5 * ‖Real.log y ^ (1/16 : ℝ)‖ at hs
  rw [Real.norm_of_nonneg (Real.log_nonneg hL), Real.norm_of_nonneg (by positivity)] at hs
  have hsq := pow_le_pow_left₀ (by positivity) ht 2
  rw [sq_abs] at hsq
  have hc : Real.log y ^ (1/16 : ℝ) ≤ t^2 * Real.log y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsq hl.le)
    rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add_one hl.ne']
    norm_num
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hy0]
  norm_num
  linarith only [hs, mul_le_mul_of_nonneg_left hc hd.le]

lemma minor_scale (δ C : ℝ) (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℝ, Real.log y ^ (-(15/32) : ℝ) ≤ |t| →
      C * Real.log y ^ 3 * y ^ (1 - δ * t^2) ≤
        (2*C / Real.log 2) * (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) *
          Real.log y ^ (-(3/4) : ℝ) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [prime_lower, power_saving δ hd, eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with y hπ hs hy hL
  intro t ht
  change 1 ≤ Real.log y at hL
  have hl := zero_lt_one.trans_le hL
  have hy0 : 0 < y := by linarith
  let P := (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ)
  have hs' : Real.log y ^ (5 : ℕ) * y ^ (1 - δ * t^2) ≤ y := by
    refine le_trans (mul_le_mul_of_nonneg_right (hs t ht) (by positivity : 0 ≤ y ^ (1 - δ * t^2))) ?_
    rw [← Real.rpow_add hy0, show δ * t^2 + (1 - δ * t^2) = 1 by ring, Real.rpow_one]
  have hP : C * y ≤ 2 * C / Real.log 2 * P * Real.log y := by
    rw [mul_assoc _ P, div_mul_eq_mul_div, le_div_iff₀ h2]
    change y * Real.log 2 / 2 ≤ P * Real.log y at hπ
    linarith only [mul_le_mul_of_nonneg_left hπ hc.le]
  have hcomp : Real.log y ^ (-(1:ℝ)) ≤ Real.log y ^ (-(3/4):ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ 2*C / Real.log 2 * P))
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hl]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = C * (Real.log y ^ (5 : ℕ) * y ^ (1 - δ * t^2)) := by ring
    _ ≤ C * y := mul_le_mul_of_nonneg_left hs' hc.le
    _ ≤ _ := hP

lemma cubes_mod_three (p : ℕ) : s3 p % 3 = p % 3 := by
  have hall (l : List ℕ) : (l.map (fun d => d^3)).sum ≡ l.sum [MOD 3] := by
    induction l with
    | nil => exact Nat.ModEq.refl _
    | cons a l ih =>
      have hd : a ^ 3 ≡ a [MOD 3] := by
        change a ^ 3 % 3 = a % 3
        rw [Nat.pow_mod]
        have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases ha with h | h | h <;> rw [h]
      simpa only [List.map_cons, List.sum_cons] using hd.add ih
  exact (hall (Nat.digits 10 p)).trans (Nat.modEq_three_digits_sum p).symm

lemma three_modes (p c : ℕ) :
    let f (u : ℝ) := Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi))
    f (-(1/3)) + f 0 + f (1/3) = if p % 3 = c % 3 then (3:ℝ) else 0 := by
  intro f
  let d := ((s3 p : ℤ) - c) % 3
  let q := ((s3 p : ℤ) - c) / 3
  have h₀ := cubes_mod_three p
  have h : (s3 p : ℝ) - c = (d : ℝ) + 3 * (q : ℝ) := by
    have hd : (s3 p : ℤ) - c = d + 3 * q := by unfold d q; omega
    exact_mod_cast hd
  have hfst : f (-(1/3)) = f (1/3) := by unfold f; rw [neg_mul, Real.cos_neg]
  have hmid : f 0 = 1 := by simp [f]
  have hlast : f (1/3) = Real.cos (d * (2 * Real.pi) / 3) := by
    unfold f
    rw [h, show (1/3:ℝ) * (2 * ((d : ℝ) + 3 * (q : ℝ)) * Real.pi) =
       d * (2 * Real.pi) / 3 + q * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
  rw [hfst, hmid, hlast]
  have hd0 : d = 0 ↔ p % 3 = c % 3 := by unfold d; omega
  simp only [← hd0]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by unfold d; omega
  rcases hd with h' | h' | h'
  · norm_num [h']
  · rw [h', Int.cast_one, one_mul, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · rw [h', show (↑(2:ℤ) : ℝ) * (2 * Real.pi) / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num

lemma three_classes (y : ℝ) (c : ℕ) :
    let F (t : ℝ) := ∑ p ∈ (range (⌊y⌋₊+1)).filter Nat.Prime,
      Real.cos (t * (2 * ((s3 p : ℝ) - c) * Real.pi))
    F (-(1/3)) + F 0 + F (1/3) =
      3 * (((range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ) := by
  intro F
  dsimp only [F]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl (fun p _ => three_modes p c)) ?_
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp [mul_comm]

lemma near_three (F : ℝ → ℝ) (E U t : ℝ)
    (h : ∀ z : ℝ, (z = -(1/3) ∨ z = 0 ∨ z = 1/3) → F z * U - E ≤ F (t + z)) :
    (F (-(1/3)) + F 0 + F (1/3)) * U - 3*E ≤ F (t - 1/3) + F t + F (t + 1/3) := by
  have h₁ := h _ (Or.inl rfl)
  have h₂ := h _ (Or.inr (Or.inl rfl))
  have h₃ := h _ (Or.inr (Or.inr rfl))
  rw [add_zero] at h₂
  rw [sub_eq_add_neg t]
  linarith only [h₁, h₂, h₃]

lemma square_loss (t : ℝ) (ht : |t| ≤ 1/6) (j : ℤ) :
    let u := t + (j : ℝ)/3
    let ρ := fun v : ℝ => (v - (round v : ℤ)) ^ 2
    t^2 ≤ ρ (9*u) + ρ (6*u) := by
  intro u ρ
  let a := round (9*u)
  let b := round (6*u)
  have h : |3*t| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    linarith
  have dist (k : ℤ) : |3*t| ≤ |3*t - k| := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hl : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      refine h.trans (le_trans ?_ (le_abs_self _))
      linarith [(abs_le.mp h).1]
    · simp [hk]
    · have hl : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      refine h.trans (le_trans ?_ (neg_le_abs _))
      linarith [(abs_le.mp h).2]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (dist (a-b-j)) 2
  rw [sq_abs, sq_abs] at hsq
  push_cast at hsq
  have hu : u = t + (j:ℝ)/3 := rfl
  rw [show (3*t - ((a : ℝ) - b - j)) = (9*u - a) - (6*u - b) by rw [hu]; ring] at hsq
  change t^2 ≤ (9*u - (a:ℝ))^2 + (6*u - (b:ℝ))^2
  linarith only [hsq, sq_nonneg t, sq_nonneg ((9*u - (a:ℝ)) + (6*u - b))]

lemma project_phase (P : Finset ℕ) (u : ℝ) (c : ℕ) :
    -(‖∑ p ∈ P, Complex.exp (2 * Real.pi * Complex.I * ((u * (s3 p:ℝ)):ℂ))‖) ≤
      ∑ p ∈ P, Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi)) := by
  let S := ∑ p ∈ P, Complex.exp (2 * Real.pi * Complex.I * ((u * (s3 p:ℝ)):ℂ))
  let z := Complex.exp (((-2 * Real.pi * u * (c:ℝ):ℝ):ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hre : (z*S).re = ∑ p ∈ P, Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi)) := by
    unfold S
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    unfold z
    rw [← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    ring
  rw [← hre]
  have hs := (abs_le.mp (Complex.abs_re_le_norm (z*S))).1
  rwa [norm_mul, hz, one_mul] at hs

lemma pass_floor {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (bound : ∀ x : ℕ, 2 ≤ x → ∀ u : ℝ,
      let ρ := fun v : ℝ => (v - (round v : ℤ)) ^ 2
      ‖∑ p ∈ (range (x+1)).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * ((u * (s3 p:ℝ)):ℂ))‖ ≤
      C * (Real.log x)^3 * (x : ℝ) ^ (1 - δ * (ρ (9*u) + ρ (6*u))))
    (y : ℝ) (hy : 2 ≤ y) (c : ℕ) (t : ℝ) (ht : |t| ≤ 1/6) :
    let P := (range (⌊y⌋₊+1)).filter Nat.Prime
    let F (u : ℝ) := ∑ p ∈ P, Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi))
    (-(3 * C * Real.log y ^ 3 * y ^ (1 - min δ 1 * t^2))) ≤ F (t - 1/3) + F t + F (t + 1/3) := by
  intro P F
  let x := ⌊y⌋₊
  have hx : 2 ≤ x := Nat.le_floor (by simpa using hy)
  have hxt : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x:ℝ) := by linarith
  have hx1 : 1 ≤ (x:ℝ) := by linarith
  have hxy : (x:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hpow : 0 ≤ 1 - min δ 1 * t^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hh
    linarith [mul_le_mul_of_nonneg_right (min_le_right δ (1:ℝ)) (sq_nonneg t)]
  have hphase (j : ℤ) :
      -(C * Real.log y ^ 3 * y ^ (1 - min δ 1 * t^2)) ≤ F (t + (j:ℝ)/3) := by
    let u := t + (j:ℝ)/3
    refine le_trans (neg_le_neg ((bound x hx u).trans ?_)) (project_phase P u c)
    apply mul_le_mul _ _ (by positivity)
      (mul_nonneg hC.le (pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ y)) 3))
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hx1) (Real.log_le_log hx0 hxy) 3) hC.le
    · refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (Real.rpow_le_rpow hx0.le hxy hpow)
      refine sub_le_sub le_rfl ?_
      exact mul_le_mul (min_le_left _ _) (square_loss t ht j) (sq_nonneg _) hδ.le
  have h₁ := hphase (-1)
  have h₂ := hphase 0
  have h₃ := hphase 1
  norm_num [neg_div, ← sub_eq_add_neg] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_oeis_a091366_c2_R1_H1_R1.H3 := by
  rintro ⟨κ, B, hk, hb, hnear⟩ ⟨δ₀, C₀, hδ₀, hC₀, hsave⟩
  let δ := min δ₀ 1
  let C := 3 * C₀
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  have hC : 0 < C := mul_pos (by norm_num) hC₀
  have hfar := pass_floor hδ₀ hC₀ hsave
  let D := 2*C / Real.log 2
  have hd : 0 < D := div_pos (by positivity) (Real.log_pos (by norm_num))
  refine ⟨6 * Real.exp (-κ), 2 * (3 * B) + D, by positivity, by positivity, ?_⟩
  have hl := (tendsto_rpow_neg_atTop (show (0:ℝ) < 15/32 by norm_num)).comp Real.tendsto_log_atTop
  filter_upwards [hnear, minor_scale δ C hδ hC, eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/6 by norm_num))] with y hy₁ hy₂ hy hy₃ hy₄
  intro c hc
  let P := (range (⌊y⌋₊+1)).filter Nat.Prime
  let F (u : ℝ) := ∑ p ∈ P, Real.cos (u * (2 * ((s3 p : ℝ) - c) * Real.pi))
  let G (u : ℝ) := F (u - 1/3) + F u + F (u + 1/3)
  have hf : Continuous F := continuous_finsetSum _ (fun p _ =>
    Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hg : Continuous G :=
    ((hf.comp (continuous_id.sub continuous_const)).add hf).add
      (hf.comp (continuous_id.add continuous_const))
  have hlog : 0 < Real.log y := lt_of_lt_of_le zero_lt_one hy₃
  apply remove_powers _ _ _ P.card _ _ _ hlog
  have hinv : (∫ t in (-1/6)..(1/6), G t) =
      (((range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ s3 p = c).card : ℝ) := extract_level y c
  rw [← hinv]
  have hnear' (t : ℝ) (ht : |t| ≤ Real.log y ^ (-(15/32) : ℝ)) :
      3 * (((range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ) *
      Real.exp (-κ * (t^2 * Real.log y)) - 3*B*P.card*Real.log y ^ (-(9/32) : ℝ) ≤ G t := by
    have h := near_three F (B * P.card * Real.log y ^ (-(9/32) : ℝ))
      (Real.exp (-κ * (t^2 * Real.log y))) t (hy₁ c hc t ht)
    have hclass : F (-(1/3)) + F 0 + F (1/3) =
      3 * (((range (⌊y⌋₊+1)).filter fun p => p.Prime ∧ p % 3 = c % 3).card : ℝ) :=
      three_classes y c
    rw [hclass, ← mul_assoc 3 (B * (P.card : ℝ)), ← mul_assoc 3 B] at h
    exact h
  exact integrated G hg (Real.log y) κ _ _ _ hy₃ hk.le (by positivity) (by positivity)
    (le_of_lt hy₄) hnear'
    (fun t hlow hupp => (neg_le_neg (hy₂ t hlow)).trans (hfar y hy c t hupp))

end OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1
end

section
/-!
Greathouse's A091366, corrected formulation. First input to the central-level bound.
The proof of the prime number theorem is adapted from Left to Solve, mo-334161
https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/mo-334161.lean
under Apache 2.0. We retain the real-variable conclusion there and transfer its
count to the precise inclusive finset used in this step.
-/

-- Upstream Lean proof by @artnoage (https://github.com/lefttosolve2/open-math-agents/pull/209877).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/mo-334161.lean#L1550-L1599 (via LTS Wiki)
open Filter Topology MeasureTheory Complex Set
open scoped Chebyshev ArithmeticFunction.vonMangoldt Nat.Prime

namespace A091366PNT

private lemma hasDerivAt_arctan_div (a : ℝ) (ha : 0 < a) (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
  have hpos : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
  have h1 := ((hasDerivAt_id y).div_const a).arctan
  refine h1.congr_deriv ?_
  simp only [id_eq]
  have e1 : 1 + (y / a) ^ 2 = (y ^ 2 + a ^ 2) / a ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 ha.ne'), add_mul, one_mul,
      div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    ring
  rw [e1, one_div_div, div_mul_div_comm, mul_one,
    div_eq_div_iff (mul_ne_zero hpos.ne' ha.ne') hpos.ne']
  ring

private lemma inv_aux (A Y D : ℂ) (hD : D ≠ 0) (h : Y ^ 2 + A ^ 2 = D) :
    (A + Y * I) * (A / D + -Y / D * I) = 1 := by
  have e : (A + Y * I) * (A / D + -Y / D * I) = (Y ^ 2 + A ^ 2 - Y ^ 2 * (I ^ 2 + 1)) / D := by
    ring
  rw [e, Complex.I_sq, neg_add_cancel, mul_zero, sub_zero, h, div_self hD]

/-! ### Part 1: Rectangular Newman Tauberian Theorem -/

private lemma integral_inv_rect (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
      I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      2 * Real.pi * I := by
  have h_bot_top :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) =
        ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub]
    · have h_eq : ∀ x : ℝ, ((x : ℂ) - R * I)⁻¹ - ((x : ℂ) + R * I)⁻¹ =
          ((2 * R / (x ^ 2 + R ^ 2) : ℝ) : ℂ) * I := by
        intro x
        have h1 : (x : ℂ) - R * I ≠ 0 := by
          intro h
          have := congr_arg Complex.im h
          simp at this
          linarith
        have h2 : (x : ℂ) + R * I ≠ 0 := by
          intro h
          have := congr_arg Complex.im h
          simp at this
          linarith
        have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
          have : ((x ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
          simpa using this
        rw [inv_sub_inv h1 h2]
        push_cast
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h2) h3]
        linear_combination (2 * (R : ℂ) ^ 3 * I) * Complex.I_sq
      simp_rw [h_eq]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      congr 1
      norm_cast
      have hderiv : ∀ x ∈ Set.uIcc (-δ) R,
          HasDerivAt (fun t : ℝ => 2 * Real.arctan (t / R)) (2 * R / (x ^ 2 + R ^ 2)) x := by
        intro x _
        have h2 := (hasDerivAt_arctan_div R hR x).const_mul 2
        refine h2.congr_deriv ?_
        ring
      have hint : IntervalIntegrable (fun x : ℝ => 2 * R / (x ^ 2 + R ^ 2)) volume (-δ) R := by
        refine ContinuousOn.intervalIntegrable ?_
        refine Continuous.continuousOn ?_
        exact continuous_const.div (by fun_prop) (fun x => by positivity)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      rw [div_self hR.ne', neg_div, Real.arctan_neg]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
    · refine ContinuousOn.intervalIntegrable ?_
      refine Continuous.continuousOn ?_
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
  have h_vert : ∀ a : ℝ, 0 < a →
      I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + y * I)⁻¹) =
        ((2 * Real.arctan (R / a) : ℝ) : ℂ) * I := by
    intro a ha
    have h_eq : ∀ y : ℝ, ((a : ℂ) + y * I)⁻¹ =
        ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + a ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have h1 : (a : ℂ) + y * I ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      have h2 : (y : ℂ) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
        have : ((y ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + a ^ 2).ne'
        simpa using this
      apply inv_eq_of_mul_eq_one_right
      push_cast
      exact inv_aux _ _ _ h2 rfl
    simp_rw [h_eq]
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
      have h_odd : ∫ y : ℝ in (-R)..R, (-y / (y ^ 2 + a ^ 2)) = 0 := by
        have hd : ∀ y ∈ Set.uIcc (-R) R,
            HasDerivAt (fun t : ℝ => -(1 / 2) * Real.log (t ^ 2 + a ^ 2))
              (-y / (y ^ 2 + a ^ 2)) y := by
          intro y _
          have hpos : y ^ 2 + a ^ 2 ≠ 0 := by positivity
          have h1 := ((hasDerivAt_pow 2 y).add_const (a ^ 2)).log hpos
          have h2 := h1.const_mul (-(1 / 2 : ℝ))
          refine h2.congr_deriv ?_
          have e : ((2 : ℕ) : ℝ) * y ^ (2 - 1) = 2 * y := by norm_num
          first | (rw [e]; ring) | (norm_num <;> ring)
        have hint : IntervalIntegrable (fun y : ℝ => -y / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        simp
      rw [h_odd]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have h_even : ∫ y : ℝ in (-R)..R, (a / (y ^ 2 + a ^ 2)) = 2 * Real.arctan (R / a) := by
        have hd : ∀ y ∈ Set.uIcc (-R) R,
            HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (y ^ 2 + a ^ 2)) y := by
          intro y _
          exact hasDerivAt_arctan_div a ha y
        have hint : IntervalIntegrable (fun y : ℝ => a / (y ^ 2 + a ^ 2)) volume (-R) R :=
          (Continuous.div (by fun_prop) (by fun_prop) (fun y => by positivity)).continuousOn.intervalIntegrable
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
        rw [neg_div, Real.arctan_neg]
        ring
      rw [h_even]
      ring
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity))).continuousOn.intervalIntegrable
    · exact ((Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun y : ℝ => -y).div (by fun_prop) (fun y => by positivity))).mul
        continuous_const).continuousOn.intervalIntegrable
  have h_right := h_vert R hR
  have h_left : - (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹)) =
      ((2 * Real.arctan (R / δ) : ℝ) : ℂ) * I := by
    have h_neg : ∀ y : ℝ, ((-δ : ℂ) + y * I)⁻¹ = - (((δ : ℂ) + (-y : ℝ) * I)⁻¹) := by
      intro y
      have : (-δ : ℂ) + (y : ℂ) * I = - ((δ : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this, inv_neg]
    simp_rw [h_neg]
    rw [intervalIntegral.integral_neg, mul_neg, neg_neg]
    have h_sub := intervalIntegral.integral_comp_neg (f := fun y : ℝ => ((δ : ℂ) + y * I)⁻¹)
      (a := -R) (b := R)
    simp only [neg_neg] at h_sub
    rw [h_sub]
    exact h_vert δ hδ
  have h_sum :
      (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) +
        I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) -
        I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) =
      ((∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) -
        (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹)) +
        (I * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹)) +
        (- (I * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹))) := by ring
  rw [h_sum, h_bot_top, h_right, h_left, div_self hR.ne']
  have harctan : Real.arctan (δ / R) + Real.arctan (R / δ) = Real.pi / 2 := by
    have h1 : δ / R = (R / δ)⁻¹ := by field_simp [hδ.ne', hR.ne']
    rw [h1, Real.arctan_inv_of_pos (div_pos hR hδ)]
    ring
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have hreal : (2 * (Real.arctan 1 + Real.arctan (δ / R)) +
      2 * Real.arctan 1 + 2 * Real.arctan (R / δ) : ℝ) = 2 * Real.pi := by
    linarith
  calc ((2 * (Real.arctan 1 + Real.arctan (δ / R)) : ℝ) : ℂ) * I +
        ((2 * Real.arctan 1 : ℝ) : ℂ) * I +
        ((2 * Real.arctan (R / δ) : ℝ) : ℂ) * I
      = (((2 * (Real.arctan 1 + Real.arctan (δ / R)) +
          2 * Real.arctan 1 + 2 * Real.arctan (R / δ) : ℝ) : ℂ)) * I := by
        push_cast; ring
    _ = ((2 * Real.pi : ℝ) : ℂ) * I := by rw [hreal]
    _ = 2 * Real.pi * I := by push_cast; ring

private lemma cauchy_rect_origin {F : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    {U : Set ℂ} (hU : IsOpen U) (hrect : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U)
    (hF : DifferentiableOn ℂ F U) :
    2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      I * (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) := by
  have h0_mem : (0 : ℂ) ∈ U := hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simp; first | linarith | (constructor <;> linarith)⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hF
  have hrect' : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact hrect
  have hcg := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope F 0)
    ((-δ : ℝ) + (-R : ℝ) * I) ((R : ℝ) + (R : ℝ) * I) (by
      simpa using hdslope.mono hrect')
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hcg
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hcg
  have h_on_nz : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = F z / z - F 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]
  have hcont_F : ContinuousOn F U := hF.continuousOn
  have h_bot : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I) =
      (∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) - R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) - R * I) =
        F (x - R * I) / (x - R * I) - F 0 * ((x : ℂ) - R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) - R * I) (Set.uIcc (-δ) R) U := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg Complex.im h; simp at this; linarith)).continuousOn)
  have h_top : ∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I) =
      (∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I)) -
        F 0 * (∫ x : ℝ in (-δ)..R, ((x : ℂ) + R * I)⁻¹) := by
    have heq : ∀ x : ℝ, dslope F 0 ((x : ℂ) + R * I) =
        F (x + R * I) / (x + R * I) - F 0 * ((x : ℂ) + R * I)⁻¹ := fun x =>
      h_on_nz _ (fun h => by have := congr_arg Complex.im h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun x : ℝ => (x : ℂ) + R * I) (Set.uIcc (-δ) R) U := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact hrect ⟨by simpa using hx, by simp; first | linarith | (constructor <;> linarith)⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun x h => by have := congr_arg Complex.im h; simp at this; linarith)).continuousOn)
  have h_right : ∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((R : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((R : ℂ) + y * I) =
        F (R + y * I) / (R + y * I) - F 0 * ((R : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (R : ℂ) + y * I) (Set.uIcc (-R) R) U := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg Complex.re h; simp at this; linarith)).continuousOn)
  have h_left : ∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I)) -
        F 0 * (∫ y : ℝ in (-R)..R, ((-δ : ℂ) + y * I)⁻¹) := by
    have heq : ∀ y : ℝ, dslope F 0 ((-δ : ℂ) + y * I) =
        F (-δ + y * I) / (-δ + y * I) - F 0 * ((-δ : ℂ) + y * I)⁻¹ := fun y =>
      h_on_nz _ (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    simp_rw [heq]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · refine ContinuousOn.intervalIntegrable ?_
      have hmap : MapsTo (fun y : ℝ => (-δ : ℂ) + y * I) (Set.uIcc (-R) R) U := by
        intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hrect ⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩
      exact (hcont_F.comp (by fun_prop) hmap).div (by fun_prop)
        (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((Continuous.inv₀ (by fun_prop)
        (fun y h => by have := congr_arg Complex.re h; simp at this; linarith)).continuousOn)
  have hcg' :
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-δ)..R, dslope F 0 ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((R : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, dslope F 0 ((-δ : ℂ) + y * I)) = 0 := by
    first
      | exact hcg
      | simpa [sub_eq_add_neg] using hcg
  rw [h_bot, h_top, h_right, h_left] at hcg'
  have hinv := integral_inv_rect δ R hδ hR
  linear_combination -hcg' - F 0 * hinv

private lemma differentiable_laplace_trunc {f : ℝ → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)) := by
  intro z₀
  let s : Set ℂ := Metric.ball z₀ 1
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) * Complex.exp (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * t)
  let M : ℝ := (|B| + 1) * (T + 1) * Real.exp ((‖z₀‖ + 1) * T)
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 T)) := by
    intro z
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T := by
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)) (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hT] at ht
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
      have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
      rw [h1]
      have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (Complex.abs_re_le_norm z₀)
      calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hf_bound t ht.1.le)
    calc |f t| * Real.exp (-z₀ * (t : ℂ)).re
        ≤ B * Real.exp (‖z₀‖ * T) :=
          mul_le_mul (hf_bound t ht.1.le) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB0
      _ ≤ (|B| + 1) * (T + 1) * Real.exp ((‖z₀‖ + 1) * T) := by
          have hB1 : B ≤ (|B| + 1) * (T + 1) := by
            nlinarith [mul_nonneg (abs_nonneg B) hT, le_abs_self B, abs_nonneg B]
          have hexp : Real.exp (‖z₀‖ * T) ≤ Real.exp ((‖z₀‖ + 1) * T) :=
            Real.exp_le_exp.mpr (by nlinarith [norm_nonneg z₀])
          exact mul_le_mul hB1 hexp (Real.exp_pos _).le (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 T)) := by
    exact ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict)).mul
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z₀ * t)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s, ‖F' z t‖ ≤ M := by
    filter_upwards with t ht z hz
    rw [Set.uIoc_of_le hT] at ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := Metric.mem_ball.mp hz
      have htri := norm_sub_norm_le z z₀
      rw [dist_eq_norm] at this
      linarith
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [h1]
      have h2 : -z.re ≤ ‖z₀‖ + 1 :=
        le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm z)) hz_norm
      calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have hft : |f t| ≤ |B| + 1 := le_trans (hf_bound t ht.1.le) (by linarith [le_abs_self B])
    have ht_abs : |t| ≤ T + 1 := by rw [abs_of_pos ht.1]; linarith [ht.2]
    calc |t| * |f t| * Real.exp (-z * (t : ℂ)).re
        ≤ (T + 1) * (|B| + 1) * Real.exp ((‖z₀‖ + 1) * T) := by
          gcongr
      _ = M := by ring
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ z ∈ s,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards with t _ z _
    have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
      have h0 := (hasDerivAt_id z).neg.mul_const (t : ℂ)
      refine h0.congr_deriv ?_
      ring
    have h2 := (h1.cexp).const_mul (f t : ℂ)
    refine h2.congr_deriv ?_
    show _ = -(t : ℂ) * (f t : ℂ) * Complex.exp (-z * t)
    ring
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  exact hres.2.differentiableAt

private lemma norm_quad_factor_horiz {x R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have heq : 1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2 =
      ((x : ℂ) / (R : ℂ) ^ 2) * ((x : ℂ) + 2 * (s * R : ℝ) * I) := by
    field_simp [hR_ne]
    push_cast
    have : ((s : ℂ) ^ 2) = 1 := by exact_mod_cast hs2
    ring_nf
    simp [Complex.I_sq, this]
  rw [heq, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
  have hnorm : ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * (s * R : ℝ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |s * R| := by
          simp [Complex.norm_real, Real.norm_eq_abs, norm_mul]
      _ = |x| + 2 * R := by
          rw [abs_mul, abs_of_pos hR]
          have : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [this, one_mul]
      _ ≤ R + 2 * R := by linarith
      _ = 3 * R := by ring
  calc |x| / R ^ 2 * ‖(x : ℂ) + 2 * (s * R : ℝ) * I‖
      ≤ |x| / R ^ 2 * (3 * R) := by gcongr
    _ = 3 * |x| / R := by field_simp [hR.ne']

private lemma norm_quad_factor_vert {y R : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    ‖1 + ((s * R : ℝ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_z : ‖((s * R : ℝ) : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖((s * R : ℝ) : ℂ) + y * I‖
        ≤ ‖((s * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |s * R| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ = R + |y| := by rw [abs_mul, hs_abs, one_mul, abs_of_pos hR]
      _ ≤ 2 * R := by linarith
  have hsq : ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    have h1 : (s * R) * (s * R) = R ^ 2 := by
      rcases hs with rfl | rfl <;> ring
    have h2 : y * y ≤ R ^ 2 := by nlinarith [abs_le.mp hy]
    linarith
  calc ‖1 + (((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖(((s * R : ℝ) : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖((s * R : ℝ) : ℂ) + y * I‖ ^ 2 / R ^ 2 := by
        simp [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by gcongr
    _ = 3 := by field_simp [hR.ne']; ring

set_option maxHeartbeats 4000000 in
private lemma newman_tauberian {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ t ≥ 0, |f t| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re →
      g z = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, (f t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (Real.pi * ε))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  -- Compact vertical segment {0} x [-R, R] lies in open U, so some [-δ, 0] x [-R, R] ⊆ U
  have hK_compact : IsCompact (Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    exact hU_half (by simpa using hz.1.1)
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
  let δ : ℝ := min (r / 2) R
  have hδ_pos : 0 < δ := lt_min (by positivity) hR_pos
  have hδ_le_R : δ ≤ R := min_le_right _ _
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_half hre
    · push Not at hre
      apply hr_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℝ) + z.im * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : z - ((0 : ℝ) + z.im * I) = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre]
      have h1 : -δ ≤ z.re := hz.1.1
      have h2 : δ ≤ r / 2 := min_le_left _ _
      linarith
  -- Bound |g(z) * (1 + z^2 / R^2) / z| on the 3 left edges of [-δ, 0] x [-R, R]
  let Q : ℂ → ℂ := fun z => g z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hQ_cont : ContinuousOn Q ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) := by
    refine ((hg_diff.continuousOn.mono (diff_subset.trans hrect_sub)).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz.2)
  have h_edge_bound : ∃ M : ℝ, 0 < M ∧
      (∀ y ∈ Set.Icc (-R) R, ‖Q ((-δ : ℂ) + y * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) + R * I)‖ ≤ M) ∧
      (∀ x ∈ Set.Icc (-δ) 0, ‖Q ((x : ℂ) - R * I)‖ ≤ M) := by
    have h1 : IsCompact ((fun y : ℝ => ‖Q ((-δ : ℂ) + y * I)‖) '' Set.Icc (-R) R) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro y hy
      refine ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩, ?_⟩
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have h2 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) + R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    have h3 : IsCompact ((fun x : ℝ => ‖Q ((x : ℂ) - R * I)‖) '' Set.Icc (-δ) 0) := by
      refine isCompact_Icc.image_of_continuousOn ?_
      refine (hQ_cont.comp (by fun_prop) ?_).norm
      intro x hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]),
        by simp; first | linarith | (constructor <;> linarith)⟩, ?_⟩
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    obtain ⟨M1, hM1⟩ := h1.isBounded.subset_closedBall 0
    obtain ⟨M2, hM2⟩ := h2.isBounded.subset_closedBall 0
    obtain ⟨M3, hM3⟩ := h3.isBounded.subset_closedBall 0
    refine ⟨max 1 (max M1 (max M2 M3)), by positivity, ?_, ?_, ?_⟩
    · intro y hy
      have := hM1 (mem_image_of_mem _ hy)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    · intro x hx
      have := hM2 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    · intro x hx
      have := hM3 (mem_image_of_mem _ hx)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  obtain ⟨M, hM_pos, hM_left, hM_top, hM_bot⟩ := h_edge_bound
  -- Choose T₀ large enough so 2 R M exp(-T δ) + 2 M / T < π ε
  have h_small : ∀ᶠ T : ℝ in atTop, 2 * R * M * Real.exp (-T * δ) + 2 * M / T < Real.pi * ε := by
    have h1 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have h0 : Tendsto (fun T : ℝ => T * δ) atTop atTop :=
          tendsto_id.atTop_mul_const hδ_pos
        refine (tendsto_neg_atTop_atBot.comp h0).congr (fun T => ?_)
        simp
      simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (2 * R * M)
    have h2 : Tendsto (fun T : ℝ => 2 * M / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun T : ℝ => 2 * R * M * Real.exp (-T * δ) + 2 * M / T) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact h3.eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at h_small
  obtain ⟨T₀, hT₀⟩ := h_small
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT_pos : 0 < T := by linarith [le_max_left 1 T₀]
  have hT_ge : T₀ ≤ T := le_trans (le_max_right 1 T₀) hT
  have hT_small := hT₀ T hT_ge
  let gT : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)
  have hgT_diff : Differentiable ℂ gT := differentiable_laplace_trunc hf_meas hf_bound hT_pos.le
  let F : ℂ → ℂ := fun z => (g z - gT z) * Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hF_diff : DifferentiableOn ℂ F U := by
    refine ((hg_diff.sub hgT_diff.differentiableOn).mul ?_).mul ?_
    · exact (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).differentiableOn
    · exact (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn
  have hF0 : F 0 = g 0 - ∫ t in (0 : ℝ)..T, (f t : ℂ) := by
    simp [F, gT]
  -- Bound on tail integral for Re(z) > 0
  have h_tail_bound : ∀ z : ℂ, 0 < z.re → ‖(g z - gT z) * Complex.exp (T * z)‖ ≤ B / z.re := by
    intro z hz
    have hint_Ioi : IntegrableOn (fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) volume := by
      have hexp_int : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul B
      refine hexp_int.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
      rw [hre]
      gcongr
      exact hf_bound t ht.le
    have hsplit : g z - gT z = ∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t) := by
      rw [hg_eq z hz]
      have h1 : gT z = ∫ t in Set.Ioc 0 T, (f t : ℂ) * Complex.exp (-z * t) :=
        intervalIntegral.integral_of_le hT_pos.le
      rw [h1]
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_Ioi.mono_set (Set.Ioc_subset_Ioi_self))
        (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
      ring
    rw [hsplit, norm_mul, Complex.norm_exp]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have hint_norm : ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ ≤
        ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
      calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖
          ≤ ∫ t in Set.Ioi T, ‖(f t : ℂ) * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
            · exact (hint_Ioi.mono_set (Set.Ioi_subset_Ioi hT_pos.le)).norm
            · exact (integrableOn_exp_mul_Ioi (by linarith) T).const_mul B
            · intro t ht
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
              have : (-z * (t : ℂ)).re = -z.re * t := by simp
              rw [this]
              gcongr
              exact hf_bound t (le_trans hT_pos.le ht.le)
    have heval : ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) = B * Real.exp (-z.re * T) / z.re := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) T]
      ring
    calc ‖∫ t in Set.Ioi T, (f t : ℂ) * Complex.exp (-z * t)‖ * Real.exp (T * z.re)
        ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) := by
          gcongr
          rw [← heval]; exact hint_norm
      _ = B / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
      _ = B / z.re := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]
  -- Bound on gT(z) * exp(T z) for Re(z) < 0
  have h_head_bound : ∀ z : ℂ, z.re < 0 → ‖gT z * Complex.exp (T * z)‖ ≤ B / (-z.re) := by
    intro z hz
    rw [norm_mul, Complex.norm_exp]
    have hre_Tz : ((T : ℂ) * z).re = T * z.re := by simp
    rw [hre_Tz]
    have h1 : ‖gT z‖ ≤ ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hT_pos.le
        (f := fun t : ℝ => (f t : ℂ) * Complex.exp (-z * t))
      refine le_trans hle ?_
      refine intervalIntegral.integral_mono_on hT_pos.le ?_ ?_ ?_
      · exact (intervalIntegrable_iff.mpr (by
          rw [Set.uIoc_of_le hT_pos.le]
          refine (Integrable.norm ?_)
          refine Integrable.mono' (integrableOn_const (C := B * Real.exp (-z.re * T)) (hs := measure_Ioc_lt_top.ne))
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas.restrict).mul
              (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [this]
          calc |f t| * Real.exp (-z.re * t) ≤ B * Real.exp (-z.re * T) :=
                mul_le_mul (hf_bound t ht.1.le)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
                  (Real.exp_pos _).le hB.le))
      · exact (Continuous.const_mul (by fun_prop) B).continuousOn.intervalIntegrable
      · intro t ht
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [this]
        gcongr
        exact hf_bound t ht.1
    have heval : ∫ t in (0 : ℝ)..T, B * Real.exp (-z.re * t) =
        B * (Real.exp (-z.re * T) - 1) / (-z.re) := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ t ∈ Set.uIcc 0 T,
          HasDerivAt (fun u : ℝ => Real.exp (-z.re * u) / (-z.re)) (Real.exp (-z.re * t)) t := by
        intro t _
        have hpos : -z.re ≠ 0 := by linarith
        have h0 := ((hasDerivAt_id t).const_mul (-z.re)).exp.div_const (-z.re)
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hpos | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => Real.exp (-z.re * t)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    have hpos : 0 < -z.re := by linarith
    calc ‖gT z‖ * Real.exp (T * z.re)
        ≤ (B * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re) := by
          gcongr
          rw [← heval]; exact h1
      _ ≤ (B * Real.exp (-z.re * T) / (-z.re)) * Real.exp (T * z.re) := by
          gcongr
          linarith
      _ = B / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
      _ = B / (-z.re) := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]
  -- Apply Cauchy rectangle formula at 0 on [-δ, R] x [-R, R]
  have hcauchy := cauchy_rect_origin hδ_pos hR_pos hU hrect_sub hF_diff
  -- Also apply Cauchy-Goursat to HT(z) = gT(z) * exp(T z) * (1 + z^2 / R^2) / z on [-R, -δ] x [-R, R]
  let HT : ℂ → ℂ := fun z => gT z * Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hHT_diff : DifferentiableOn ℂ HT (Set.uIcc (-R) (-δ) ×ℂ Set.uIcc (-R) R) := by
    refine (((hgT_diff.differentiableOn.mul
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).differentiableOn).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).differentiableOn).div
      differentiableOn_id ?_)
    intro z hz h0
    rw [h0] at hz
    have hre : (0 : ℝ) ∈ Set.uIcc (-R) (-δ) := hz.1
    rw [Set.uIcc_of_le (by linarith)] at hre
    linarith [hre.2]
  have hHT_rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn HT
    ((-R : ℝ) + (-R : ℝ) * I) ((-δ : ℝ) + (R : ℝ) * I) (by simpa using hHT_diff)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at hHT_rect
  simp only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at hHT_rect
  have hHT_rect' :
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) - R * I)) -
      (∫ x : ℝ in (-R)..(-δ), HT ((x : ℂ) + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT ((-δ : ℂ) + y * I)) -
      I * (∫ y : ℝ in (-R)..R, HT ((-R : ℂ) + y * I)) = 0 := by
    first
      | exact hHT_rect
      | simpa [sub_eq_add_neg] using hHT_rect
  -- Split integrals along [-δ, R] into [-δ, 0] and [0, R], and split F/z = Q*exp(Tz) - HT on left
  have hF_split : ∀ z : ℂ, F z / z = Q z * Complex.exp (T * z) - HT z := by
    intro z; simp only [F, Q, HT]; ring
  have h_cont_Fdiv : ContinuousOn (fun z : ℂ => F z / z) ((Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) \ {0}) :=
    (hF_diff.continuousOn.mono (diff_subset.trans hrect_sub)).div continuousOn_id (fun z hz => hz.2)
  have h_cont_HT : ContinuousOn HT ({0}ᶜ) := by
    refine (((hgT_diff.continuous.continuousOn.mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (by fun_prop : Continuous fun z : ℂ => 1 + z ^ 2 / (R : ℂ) ^ 2).continuousOn).div
      continuousOn_id (fun z hz => hz))
  have h_bot_split :
      ∫ x : ℝ in (-δ)..R, F (x - R * I) / (x - R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x - R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have h_top_split :
      ∫ x : ℝ in (-δ)..R, F (x + R * I) / (x + R * I) =
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))) -
      (∫ x : ℝ in (-δ)..0, HT (x + R * I)) +
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)]
    · congr 1
      simp_rw [hF_split]
      rw [intervalIntegral.integral_sub]
      · refine ContinuousOn.intervalIntegrable ?_
        refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
        intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
        exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
          fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
      · refine ContinuousOn.intervalIntegrable ?_
        exact h_cont_HT.comp (by fun_prop) (fun x _ h => by
          have := congr_arg Complex.im h; simp at this; linarith)
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine h_cont_Fdiv.comp (by fun_prop) ?_
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      exact ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), by simp; first | linarith | (constructor <;> linarith)⟩,
        fun h => by have := congr_arg Complex.im h; simp at this; linarith⟩
  have h_left_split :
      ∫ y : ℝ in (-R)..R, F (-δ + y * I) / (-δ + y * I) =
      (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))) -
      (∫ y : ℝ in (-R)..R, HT (-δ + y * I)) := by
    simp_rw [hF_split]
    rw [intervalIntegral.integral_sub]
    · refine ContinuousOn.intervalIntegrable ?_
      refine (hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)
      intro y hy; rw [Set.uIcc_of_le (by linarith)] at hy
      exact ⟨⟨by simp; first | linarith | (constructor <;> linarith), by simpa using hy⟩,
        fun h => by have := congr_arg Complex.re h; simp at this; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      exact h_cont_HT.comp (by fun_prop) (fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith)
  -- Combine [-R, -δ] and [-δ, 0] for HT
  have hHT_bot_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x - R * I)) + (∫ x : ℝ in (-δ)..0, HT (x - R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x - R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
  have hHT_top_merge :
      (∫ x : ℝ in (-R)..(-δ), HT (x + R * I)) + (∫ x : ℝ in (-δ)..0, HT (x + R * I)) =
      ∫ x : ℝ in (-R)..0, HT (x + R * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
      (h_cont_HT.comp (by fun_prop) (fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith)).intervalIntegrable
  -- Assemble the identity for 2 * pi * I * F 0
  have h_id : 2 * Real.pi * I * F 0 =
      (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))) -
      I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))) := by
    rw [h_bot_split, h_top_split, h_left_split] at hcauchy
    linear_combination hcauchy + hHT_rect' - hHT_bot_merge + hHT_top_merge
  -- Now bound each of the 9 terms!
  -- 1 & 2: F on [0, R] ± iR: each ≤ 3 B / R
  have h_F_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have hnorm : ∀ x ∈ Set.Ioc (0 : ℝ) R,
        ‖F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [Complex.abs_im_le_norm ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx.1)
      rw [hz_re] at h1
      have h2 := norm_quad_factor_horiz hR_pos (by rw [abs_of_pos hx.1]; exact hx.2) s hs
      rw [abs_of_pos hx.1] at h2
      calc ‖g ((x : ℂ) + (s * R : ℝ) * I) - gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖Complex.exp (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / x) * (3 * x / R) / R := by
            rw [norm_mul] at h1
            gcongr
            all_goals first
              | exact div_nonneg hB.le hx.1.le
              | exact mul_nonneg (div_nonneg hB.le hx.1.le)
                  (div_nonneg (mul_nonneg (by norm_num) hx.1.le) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [hx.1.ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (0 : ℝ)..R, F (x + (s * R : ℝ) * I) / (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
          rw [Set.uIoc_of_le hR_pos.le] at hx; exact hnorm x hx)
      _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 3: F on R + iy: ≤ 6 B / R
  have h_F_right : ‖I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖F (R + y * I) / (R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((R : ℂ) + y * I).re = R := by simp
      have hz_norm : R ≤ ‖(R : ℂ) + y * I‖ := by
        have := Complex.abs_re_le_norm ((R : ℂ) + y * I)
        rw [hz_re, abs_of_pos hR_pos] at this; exact this
      simp only [F, norm_div, norm_mul]
      have h1 := h_tail_bound ((R : ℂ) + y * I) (by rw [hz_re]; exact hR_pos)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) 1 (Or.inl rfl)
      simp only [one_mul] at h2
      calc ‖g ((R : ℂ) + y * I) - gT ((R : ℂ) + y * I)‖ *
            ‖Complex.exp (T * ((R : ℂ) + y * I))‖ *
            ‖1 + ((R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 4 & 5: HT on [-R, 0] ± iR: each ≤ 3 B / R
  have h_HT_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R := by
    intro s hs
    have h_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-R) 0 →
        ‖HT (x + (s * R : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hne] with x hx0 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
      have hz_re : ((x : ℂ) + (s * R : ℝ) * I).re = x := by simp
      have hz_norm : R ≤ ‖(x : ℂ) + (s * R : ℝ) * I‖ := by
        have him : |((x : ℂ) + (s * R : ℝ) * I).im| = R := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [abs_mul, abs_of_pos hR_pos]
          rcases hs with rfl | rfl <;> simp
        linarith [Complex.abs_im_le_norm ((x : ℂ) + (s * R : ℝ) * I)]
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((x : ℂ) + (s * R : ℝ) * I) (by rw [hz_re]; exact hx_neg)
      rw [hz_re, norm_mul] at h1
      have h2 := norm_quad_factor_horiz hR_pos (abs_le.mpr ⟨hx.1.le, by linarith⟩) s hs
      rw [abs_of_neg hx_neg] at h2
      calc ‖gT ((x : ℂ) + (s * R : ℝ) * I)‖ *
            ‖Complex.exp (T * ((x : ℂ) + (s * R : ℝ) * I))‖ *
            ‖1 + ((x : ℂ) + (s * R : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ /
            ‖(x : ℂ) + (s * R : ℝ) * I‖
          ≤ (B / (-x)) * (3 * (-x) / R) / R := by
            gcongr
            all_goals first
              | exact div_nonneg hB.le (neg_nonneg.mpr hx_neg.le)
              | exact mul_nonneg (div_nonneg hB.le (neg_nonneg.mpr hx_neg.le))
                  (div_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hx_neg.le)) hR_pos.le)
        _ = 3 * B / R ^ 2 := by field_simp [(neg_pos.mpr hx_neg).ne', hR_pos.ne']
    calc ‖∫ x : ℝ in (-R)..0, HT (x + (s * R : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const_ae h_ae
      _ = 3 * B / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- 6: HT on -R + iy: ≤ 6 B / R
  have h_HT_left : ‖I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))‖ ≤ 6 * B / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hnorm : ∀ y ∈ Set.Ioc (-R) R, ‖HT (-R + y * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      have hz_re : ((-R : ℂ) + y * I).re = -R := by simp
      have hz_norm : R ≤ ‖(-R : ℂ) + y * I‖ := by
        have := Complex.abs_re_le_norm ((-R : ℂ) + y * I)
        rw [hz_re, abs_neg, abs_of_pos hR_pos] at this; exact this
      simp only [HT, norm_div, norm_mul]
      have h1 := h_head_bound ((-R : ℂ) + y * I) (by rw [hz_re]; linarith)
      rw [hz_re, neg_neg, norm_mul] at h1
      have h2 := norm_quad_factor_vert hR_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩) (-1) (Or.inr rfl)
      simp only [neg_one_mul, Complex.ofReal_neg] at h2
      calc ‖gT ((-R : ℂ) + y * I)‖ *
            ‖Complex.exp (T * ((-R : ℂ) + y * I))‖ *
            ‖1 + ((-R : ℂ) + y * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(-R : ℂ) + y * I‖
          ≤ (B / R) * 3 / R := by gcongr
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y : ℝ in (-R)..R, HT (-R + y * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
          rw [Set.uIoc_of_le (by linarith)] at hy; exact hnorm y hy)
      _ = 6 * B / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]
          field_simp [hR_pos.ne']; ring
  -- 7 & 8: Q * exp(Tz) on [-δ, 0] ± iR: each ≤ M / T
  have h_Q_horiz : ∀ s : ℝ, s = 1 ∨ s = -1 →
      ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖ ≤
        M / T := by
    intro s hs
    have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := -δ) (b := 0) (by linarith)
      (f := fun x : ℝ => Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I)))
    have hint1 : IntervalIntegrable (fun x : ℝ =>
        ‖Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖) volume (-δ) 0 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((hQ_cont.comp (by fun_prop) ?_).mul (by fun_prop)).norm
      intro x hx; rw [Set.uIcc_of_le (by linarith)] at hx
      refine ⟨⟨by simp; first | linarith [hx.1, hx.2] | (constructor <;> linarith [hx.1, hx.2]), ?_⟩, ?_⟩
      · rcases hs with rfl | rfl <;> simp <;> first | linarith | (constructor <;> linarith)
      · intro h; have := congr_arg Complex.im h
        rcases hs with rfl | rfl <;> simp at this <;> linarith
    have hint2 : IntervalIntegrable (fun x : ℝ => M * Real.exp (T * x)) volume (-δ) 0 :=
      (Continuous.const_mul (by fun_prop) M).continuousOn.intervalIntegrable
    have hmono : ∫ x : ℝ in (-δ)..0,
        ‖Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖ ≤
        ∫ x : ℝ in (-δ)..0, M * Real.exp (T * x) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint1 hint2 ?_
      intro x hx
      rw [norm_mul, Complex.norm_exp]
      have hre : ((T : ℂ) * ((x : ℂ) + (s * R : ℝ) * I)).re = T * x := by simp
      rw [hre]
      gcongr
      rcases hs with rfl | rfl
      · simpa using hM_top x hx
      · have : (x : ℂ) + ((-1 * R : ℝ) : ℂ) * I = (x : ℂ) - R * I := by push_cast; ring
        rw [this]; exact hM_bot x hx
    have heval : ∫ x : ℝ in (-δ)..0, M * Real.exp (T * x) = M * (1 - Real.exp (T * (-δ))) / T := by
      rw [intervalIntegral.integral_const_mul]
      have hd : ∀ x ∈ Set.uIcc (-δ) 0,
          HasDerivAt (fun u : ℝ => Real.exp (T * u) / T) (Real.exp (T * x)) x := by
        intro x _
        have h0 := ((hasDerivAt_id x).const_mul T).exp.div_const T
        refine h0.congr_deriv ?_
        simp only [id_eq, mul_one]
        first | exact mul_div_cancel_right₀ _ hT_pos.ne' | field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun x : ℝ => Real.exp (T * x)).continuousOn.intervalIntegrable]
      simp [sub_div, mul_div_assoc]
    calc ‖∫ x : ℝ in (-δ)..0, Q (x + (s * R : ℝ) * I) * Complex.exp (T * (x + (s * R : ℝ) * I))‖
        ≤ M * (1 - Real.exp (T * (-δ))) / T := by rw [← heval]; exact le_trans hle hmono
      _ ≤ M / T := by
          have : 0 < Real.exp (T * (-δ)) := Real.exp_pos _
          have h1 : M * (1 - Real.exp (T * (-δ))) ≤ M := by nlinarith [mul_pos hM_pos this]
          exact div_le_div_of_nonneg_right h1 hT_pos.le
  -- 9: Q * exp(Tz) on -δ + iy: ≤ 2 R M exp(-T δ)
  have h_Q_left : ‖I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I)))‖ ≤
      2 * R * M * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))‖
        ≤ (M * Real.exp (-T * δ)) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => by
            rw [Set.uIoc_of_le (by linarith)] at hy
            rw [norm_mul, Complex.norm_exp]
            have hre : ((T : ℂ) * ((-δ : ℂ) + y * I)).re = -T * δ := by simp
            rw [hre]
            gcongr
            exact hM_left y ⟨hy.1.le, hy.2⟩)
      _ = 2 * R * M * Real.exp (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]; ring
  -- Combine all 9 bounds!
  have h_F_bot : ‖∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) - R * I) / ((x : ℂ) - R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz (-1) (Or.inr rfl)
  have h_F_top : ‖∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => F ((x : ℂ) + R * I) / ((x : ℂ) + R * I)) =
        (fun x : ℝ => F ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) / ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1 <;> (push_cast; ring)
    rw [heq]; exact h_F_horiz 1 (Or.inl rfl)
  have h_HT_bot : ‖∫ x : ℝ in (-R)..0, HT (x - R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) - R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz (-1) (Or.inr rfl)
  have h_HT_top : ‖∫ x : ℝ in (-R)..0, HT (x + R * I)‖ ≤ 3 * B / R := by
    have heq : (fun x : ℝ => HT ((x : ℂ) + R * I)) =
        (fun x : ℝ => HT ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I)) := by
      ext x; congr 1; push_cast; ring
    rw [heq]; exact h_HT_horiz 1 (Or.inl rfl)
  have h_Q_bot : ‖∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) - R * I) * Complex.exp (T * ((x : ℂ) - R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I) * Complex.exp (T * ((x : ℂ) + ((-1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz (-1) (Or.inr rfl)
  have h_Q_top : ‖∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))‖ ≤ M / T := by
    have heq : (fun x : ℝ => Q ((x : ℂ) + R * I) * Complex.exp (T * ((x : ℂ) + R * I))) =
        (fun x : ℝ => Q ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I) * Complex.exp (T * ((x : ℂ) + ((1 * R : ℝ) : ℂ) * I))) := by
      ext x; congr 1 <;> (congr 1; push_cast; ring)
    rw [heq]; exact h_Q_horiz 1 (Or.inl rfl)
  have h_total : ‖2 * Real.pi * I * F 0‖ ≤ 24 * B / R + (2 * R * M * Real.exp (-T * δ) + 2 * M / T) := by
    rw [h_id]
    have htri := norm_sub_le
      ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
      (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
      (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
      I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
      (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))) -
      (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))))
      (I * (∫ y : ℝ in (-R)..R, Q (-δ + y * I) * Complex.exp (T * (-δ + y * I))))
    linarith [htri,
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)) +
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))))
        (∫ x : ℝ in (-δ)..0, Q (x + R * I) * Complex.exp (T * (x + R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, HT (-R + y * I)))
        (∫ x : ℝ in (-δ)..0, Q (x - R * I) * Complex.exp (T * (x - R * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)) +
        (∫ x : ℝ in (-R)..0, HT (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, HT (-R + y * I))),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)) -
        (∫ x : ℝ in (-R)..0, HT (x - R * I)))
        (∫ x : ℝ in (-R)..0, HT (x + R * I)),
      norm_sub_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I)))
        (∫ x : ℝ in (-R)..0, HT (x - R * I)),
      norm_add_le
        ((∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)))
        (I * (∫ y : ℝ in (-R)..R, F (R + y * I) / (R + y * I))),
      norm_sub_le
        (∫ x : ℝ in (0 : ℝ)..R, F (x - R * I) / (x - R * I))
        (∫ x : ℝ in (0 : ℝ)..R, F (x + R * I) / (x + R * I)),
      h_F_bot, h_F_top, h_F_right, h_HT_bot, h_HT_top, h_HT_left, h_Q_bot, h_Q_top, h_Q_left,
      (by ring : 24 * B / R = 24 * (B / R)), (by ring : 3 * B / R = 3 * (B / R)),
      (by ring : 6 * B / R = 6 * (B / R)), (by ring : 2 * M / T = 2 * (M / T))]
  have h24 : 24 * B / R ≤ Real.pi * ε := by
    rw [div_le_iff₀ hR_pos]
    have hR2 : 24 * B / (Real.pi * ε) ≤ R := le_max_right _ _
    have hpi : 0 < Real.pi * ε := by positivity
    calc 24 * B = (Real.pi * ε) * (24 * B / (Real.pi * ε)) := by field_simp [hpi.ne']
      _ ≤ (Real.pi * ε) * R := by gcongr
  have hlhs : ‖2 * Real.pi * I * F 0‖ = 2 * Real.pi * dist (∫ t in (0 : ℝ)..T, (f t : ℂ)) (g 0) := by
    rw [hF0, dist_eq_norm, norm_sub_rev, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hlhs] at h_total
  nlinarith [Real.pi_pos]

/-! ### Part 2: Prime Number Theorem via Newman Tauberian Theorem -/

private lemma riemannZeta_mul_sub_one_differentiable :
    Differentiable ℂ (Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1) := by
  intro s
  by_cases hs : s = 1
  · subst hs
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 1 := ht
      have h_eq : Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 t]
          (fun s : ℂ => (s - 1) * riemannZeta s) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        exact Function.update_of_ne hu _ _
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hne)).congr_of_eventuallyEq h_eq)
    · simpa [continuousAt_update_same] using riemannZeta_residue_one
  · have h_eq : Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 =ᶠ[𝓝 s]
        (fun s : ℂ => (s - 1) * riemannZeta s) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with u hu
      exact Function.update_of_ne hu _ _
    exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq h_eq)

private lemma exists_analytic_continuation_psi_laplace :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ g U ∧
      ∀ z : ℂ, 0 < z.re →
        g z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let h : ℂ → ℂ := fun z => Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 (z + 1)
  have hh_diff : Differentiable ℂ h :=
    riemannZeta_mul_sub_one_differentiable.comp (differentiable_id.add (differentiable_const 1))
  have hh_ne : ∀ z : ℂ, 0 ≤ z.re → h z ≠ 0 := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0; simp [h]
    · have h1 : z + 1 ≠ 1 := by intro he; apply h0; linear_combination he
      simp only [h, Function.update_of_ne h1, add_sub_cancel_right]
      exact mul_ne_zero h0 (riemannZeta_ne_zero_of_one_le_re (by simp; linarith))
  let U : Set ℂ := {z : ℂ | h z ≠ 0 ∧ z + 1 ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_ne.preimage hh_diff.continuous).inter
      (isOpen_ne.preimage (continuous_id.add continuous_const))
  have hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    refine ⟨hh_ne z hz, ?_⟩
    intro h0
    have := congr_arg Complex.re h0
    simp at this
    have hz' : 0 ≤ z.re := hz
    linarith
  let g : ℂ → ℂ := fun z => -1 / (z + 1) - deriv h z / (h z * (z + 1))
  have hg_diff : DifferentiableOn ℂ g U := by
    have hh'_diff : Differentiable ℂ (deriv h) := hh_diff.deriv
    refine ((differentiableOn_const (-1 : ℂ)).div
      (differentiableOn_id.add (differentiableOn_const 1)) (fun z hz => hz.2)).sub ?_
    exact hh'_diff.differentiableOn.div
      (hh_diff.differentiableOn.mul (differentiableOn_id.add (differentiableOn_const 1)))
      (fun z hz => mul_ne_zero hz.1 hz.2)
  refine ⟨g, U, hU_open, hU_half, hg_diff, ?_⟩
  intro z hz
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this; linarith
  have hζ_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have h_eq_nhds : h =ᶠ[𝓝 z] (fun w : ℂ => w * riemannZeta (w + 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hz_ne] with w hw
    have hw1 : w + 1 ≠ 1 := by intro he; apply hw; linear_combination he
    simp [h, Function.update_of_ne hw1]
  have h_val : h z = z * riemannZeta (z + 1) := h_eq_nhds.eq_of_nhds
  have h_deriv : deriv h z = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
    rw [h_eq_nhds.deriv_eq]
    have hd1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have hz1 : z + 1 ≠ 1 := by intro he; apply hz_ne; linear_combination he
    have hd2 : HasDerivAt (fun w : ℂ => riemannZeta (w + 1)) (deriv riemannZeta (z + 1)) z :=
      HasDerivAt.comp_add_const z 1 (differentiableAt_riemannZeta hz1).hasDerivAt
    have hd3 : HasDerivAt (fun w : ℂ => w * riemannZeta (w + 1))
        (1 * riemannZeta (z + 1) + z * deriv riemannZeta (z + 1)) z := hd1.mul hd2
    rw [hd3.deriv, one_mul]
  simp only [g, h_val, h_deriv]
  field_simp [hz_ne, hz1_ne, hζ_ne]
  ring

private lemma psi_laplace_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ),
      (((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
      (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  let s : ℂ := z + 1
  have hs : 1 < s.re := by simp [s]; linarith
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 : s.re = 0 := by rw [h0, Complex.zero_re]
    linarith
  -- Split into ∫ ψ(e^t) e^{-st} dt - ∫ e^{-zt} dt
  have h_exp_int : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Set.Ioi 0) volume := by
    have := integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0
    refine this.mono' (by fun_prop : Continuous fun t : ℝ => Complex.exp (-z * t)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Complex.norm_exp]; simp
  have h_exp_val : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * t) = 1 / z := by
    rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
    simp [div_neg, neg_div]
  -- Define F n t = Λ(n) * 1_{log n ≤ t} * e^{-st} (for n ≥ 1)
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else Set.indicator (Set.Ici (Real.log n))
      (fun u => (Λ n : ℂ) * Complex.exp (-s * u)) t
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) volume := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · have h_log_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have h_int_s : IntegrableOn (fun u : ℝ => (Λ n : ℂ) * Complex.exp (-s * u)) (Set.Ioi 0) volume := by
        have := (integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).const_mul (Λ n)
        refine this.mono' (by fun_prop : Continuous fun u : ℝ => (Λ n : ℂ) * Complex.exp (-s * u)).aestronglyMeasurable ?_
        filter_upwards with u
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Complex.norm_exp]
        simp
      simp only [F, hn, ↓reduceIte]
      exact h_int_s.indicator measurableSet_Ici
  have hF_norm_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        if n = 0 then 0 else Λ n * (n : ℝ) ^ (-s.re) / s.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte]
      have h_log_nonneg : 0 ≤ Real.log n :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have heq : ∀ t : ℝ, ‖Set.indicator (Set.Ici (Real.log n))
          (fun u => (Λ n : ℂ) * Complex.exp (-s * u)) t‖ =
          Set.indicator (Set.Ici (Real.log n)) (fun u => Λ n * Real.exp (-s.re * u)) t := by
        intro t
        by_cases ht : t ∈ Set.Ici (Real.log n)
        · simp [Set.indicator_of_mem ht, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
        · simp [Set.indicator_of_notMem ht]
      simp_rw [heq]
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] (Set.Ioi (Real.log n) : Set ℝ) := by
        have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) :=
          fun t ht => ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt h_log_nonneg (Set.mem_Ioi.mp ht)),
            Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n)) \ Set.Ioi (Real.log n) ⊆ {Real.log n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.mpr (le_antisymm hnot (Set.mem_Ici.mp hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul, integral_exp_mul_Ioi (by linarith) (Real.log n)]
      have hpow : Real.exp (-s.re * Real.log n) = (n : ℝ) ^ (-s.re) := by
        rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), mul_comm]
      rw [hpow]
      ring
  have hF_sum : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    have hL : LSeriesSummable (fun n => (Λ n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    have hL' : Summable (fun n : ℕ => ‖LSeries.term (fun m => (Λ m : ℂ)) s n‖ / s.re) :=
      hL.norm.div_const s.re
    refine hL'.congr (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hF_eval : ∀ n : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), F n t = LSeries.term (fun m => (Λ m : ℂ)) s n / s := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn]
    · simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have h_log_nonneg : 0 ≤ Real.log n :=
        Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      rw [setIntegral_indicator measurableSet_Ici]
      have hset : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) : Set ℝ) =ᵐ[volume] (Set.Ioi (Real.log n) : Set ℝ) := by
        have hsub : Set.Ioi (Real.log n) ⊆ Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) :=
          fun t ht => ⟨Set.mem_Ioi.mpr (lt_of_le_of_lt h_log_nonneg (Set.mem_Ioi.mp ht)),
            Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht))⟩
        have hdiff : (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n)) \ Set.Ioi (Real.log n) ⊆ {Real.log n} := by
          intro t ⟨⟨_, hge⟩, hnot⟩
          simp only [Set.mem_Ioi, not_lt] at hnot
          exact Set.mem_singleton_iff.mpr (le_antisymm hnot (Set.mem_Ici.mp hge))
        exact EventuallyEq.symm (ae_eq_set.mpr ⟨by simp [Set.diff_eq_empty.mpr hsub],
          measure_mono_null hdiff (measure_singleton _)⟩)
      rw [setIntegral_congr_set hset, integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) (Real.log n)]
      have hpow : Complex.exp (-s * (Real.log n : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg]
        congr 1
        rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]
        ring
      rw [hpow]
      field_simp [hs_ne]
  have htsum_eq : ∀ t : ℝ, 0 < t →
      ∑' n : ℕ, F n t = (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) := by
    intro t ht
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp t⌋₊)]
    · rw [Chebyshev.psi, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hle : Real.log n ≤ t := by
        rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
        exact (Nat.le_floor_iff (Real.exp_pos t).le).mp (Finset.mem_Ioc.mp hn).2
      simp [F, hn0, Set.indicator_of_mem (Set.mem_Ici.mpr hle)]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [Finset.mem_Ioc, not_and, not_le] at hn
        have hgt : ⌊Real.exp t⌋₊ < n := hn (Nat.pos_of_ne_zero hn0)
        have hlt : Real.exp t < n := (Nat.floor_lt (Real.exp_pos t).le).mp hgt
        have hnot : ¬ (Real.log n ≤ t) := by
          rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
          linarith
        simp only [F, hn0, ↓reduceIte, Set.indicator_of_notMem (show t ∉ Set.Ici (Real.log n) from hnot)]
  have h_psi_int_eq :
      ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) =
        (-deriv riemannZeta s / riemannZeta s) / s := by
    have h1 := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have h2 : ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t =
        ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => htsum_eq t ht)
    rw [← h2, ← h1]
    simp_rw [hF_eval]
    rw [tsum_div_const, ← LSeries, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have h_psi_integrable :
      IntegrableOn (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t))
        (Set.Ioi 0) volume := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t))
        (volume.restrict (Set.Ioi 0)) := by
      have hpsi_mono : Monotone (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
        fun a b hab => Chebyshev.psi_mono (Real.exp_le_exp.mpr hab)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hpsi_mono.measurable.aestronglyMeasurable.restrict).mul
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * t)).aestronglyMeasurable
    have hdom : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
      Complex.norm_exp]
    have hre : (-s * (t : ℂ)).re = -z.re * t - t := by simp [s]; ring
    rw [hre, sub_eq_add_neg, Real.exp_add]
    calc Chebyshev.psi (Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t))
        ≤ ((Real.log 4 + 4) * Real.exp t) * (Real.exp (-z.re * t) * Real.exp (-t)) := by
          gcongr
          exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) * (Real.exp t * Real.exp (-t)) := by ring
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h_integrand : ∀ t : ℝ,
      (((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) =
        (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-s * t) - Complex.exp (-z * t) := by
    intro t
    push_cast
    rw [sub_mul, one_mul]
    congr 1
    have : Complex.exp (-s * (t : ℂ)) = (Real.exp (-t) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [s]
      push_cast; ring
    rw [this, Complex.ofReal_exp]; push_cast; ring
  simp_rw [h_integrand]
  rw [integral_sub h_psi_integrable h_exp_int, h_psi_int_eq, h_exp_val]

private lemma psi_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
  have hf_meas : AEStronglyMeasurable f volume := by
    have hmono : Monotone (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
      fun a b hab => Chebyshev.psi_mono (Real.exp_le_exp.mpr hab)
    exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
      hmono.measurable).sub measurable_const |>.aestronglyMeasurable
  have hf_bound : ∀ t ≥ 0, |f t| ≤ Real.log 4 + 5 := by
    intro t _
    have h1 : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
      mul_nonneg (Real.exp_pos _).le (Chebyshev.psi_nonneg _)
    have h2 : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
      calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
          ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) := by
            gcongr; exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
        _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
        _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨g, U, hU, hU_half, hg_diff, hg_eq⟩ := exists_analytic_continuation_psi_laplace
  have hconv_c := newman_tauberian (B := Real.log 4 + 5) (by positivity) hf_meas hf_bound
    hU hU_half hg_diff (fun z hz => by rw [hg_eq z hz, psi_laplace_eq hz])
  have hconv : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0).re) := by
    have := Complex.continuous_re.continuousAt.tendsto.comp hconv_c
    refine this.congr (fun T => ?_)
    simp [intervalIntegral.integral_ofReal]
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff]
    refine Integrable.mono' (integrableOn_const (C := Real.log 4 + 5) (hs := measure_Ioc_lt_top.ne)) hf_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [Real.norm_eq_abs]
    exact hf_bound t (le_trans ha ht.1.le)
  -- Deduce ψ(x)/x → 1 from convergence of ∫_0^T f(t) dt
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Cauchy condition on ∫_0^T f(t) dt
  have hcauchy := Metric.tendsto_atTop.mp hconv (δ ^ 2 / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := hcauchy
  have h_int_small : ∀ A B : ℝ, max 0 T₀ ≤ A → A ≤ B →
      |∫ t in A..B, f t| < δ ^ 2 / 4 := by
    intro A B hA hAB
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA
    have hAT : T₀ ≤ A := le_trans (le_max_right 0 T₀) hA
    have hBT : T₀ ≤ B := le_trans hAT hAB
    have hsub : ∫ t in A..B, f t = (∫ t in (0 : ℝ)..B, f t) - (∫ t in (0 : ℝ)..A, f t) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 A le_rfl hA0) (hf_int A B hA0 hAB)
      linarith
    rw [hsub]
    have h1 := hT₀ B hBT
    have h2 := hT₀ A hAT
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le (∫ t in (0 : ℝ)..B, f t) (g 0).re (∫ t in (0 : ℝ)..A, f t)
    rw [abs_sub_comm (g 0).re] at htri
    linarith
  refine ⟨Real.exp (max 0 T₀ + 1), fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : max 0 T₀ + 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx_pos]; exact hx
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: 1 - ε < ψ(x) / x
    by_contra hle
    push Not at hle
    have hψ_le : Chebyshev.psi x ≤ (1 - δ) * x := by
      have : Chebyshev.psi x / x ≤ 1 - δ := by linarith
      exact (div_le_iff₀ hx_pos).mp this
    let A : ℝ := Real.log x - δ
    let B : ℝ := Real.log x
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    -- On [A, B], e^{-t} ψ(e^t) - 1 ≤ e^{-t} (1 - δ) e^B - 1 = (1 - δ) e^{B - t} - 1
    have hupper : ∫ t in A..B, f t ≤
        ∫ t in A..B, ((1 - δ) * Real.exp (B - t) - 1) := by
      refine intervalIntegral.integral_mono_on hAB (hf_int A B hA0 hAB)
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * Real.exp (B - t) - 1).continuousOn.intervalIntegrable ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi x := by
        apply Chebyshev.psi_mono
        calc Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht.2
          _ = x := Real.exp_log hx_pos
      calc Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1
          ≤ Real.exp (-t) * ((1 - δ) * x) - 1 := by
            gcongr; exact le_trans hmono hψ_le
        _ = (1 - δ) * (Real.exp (-t) * Real.exp B) - 1 := by rw [Real.exp_log hx_pos]; ring
        _ = (1 - δ) * Real.exp (B - t) - 1 := by rw [← Real.exp_add, show -t + B = B - t by ring]
    have heval : ∫ t in A..B, ((1 - δ) * Real.exp (B - t) - 1) =
        (1 - δ) * (Real.exp δ - 1) - δ := by
      have hd : ∀ t ∈ Set.uIcc A B,
          HasDerivAt (fun u : ℝ => -(1 - δ) * Real.exp (B - u) - u)
            ((1 - δ) * Real.exp (B - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => B - u) (0 - 1) t :=
          (hasDerivAt_const t B).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 - δ) * Real.exp (B - u) - u)
            (-(1 - δ) * (Real.exp (B - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 - δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 - δ) * Real.exp (B - t) - 1).continuousOn.intervalIntegrable]
      have hBA : B - A = δ := by simp [A, B]
      rw [sub_self, Real.exp_zero, hBA]
      ring
    -- Use exp(δ) ≤ 1 + δ + 5/8 * δ^2 for 0 < δ ≤ 1/2
    have hexp_ub : Real.exp δ ≤ 1 + δ + (5 / 8) * δ ^ 2 := by
      have h1 := Real.exp_bound (x := δ) (n := 3) (by rw [abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Nat.factorial_two,
        Nat.cast_ofNat] at h1
      rw [abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num [Nat.factorial] at h2
      nlinarith [sq_nonneg δ]
    have hneg : (1 - δ) * (Real.exp δ - 1) - δ ≤ -(3 / 8) * δ ^ 2 := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).1
    nlinarith [sq_pos_of_pos hδ_pos]
  · -- Upper bound: ψ(x) / x < 1 + ε
    by_contra hge
    push Not at hge
    have hψ_ge : (1 + δ) * x ≤ Chebyshev.psi x := by
      have : 1 + δ ≤ Chebyshev.psi x / x := by linarith
      exact (le_div_iff₀ hx_pos).mp this
    let A : ℝ := Real.log x
    let B : ℝ := Real.log x + δ
    have hA_ge : max 0 T₀ ≤ A := by linarith
    have hAB : A ≤ B := by linarith
    have hA0 : 0 ≤ A := le_trans (le_max_left 0 T₀) hA_ge
    have hlower : ∫ t in A..B, ((1 + δ) * Real.exp (A - t) - 1) ≤ ∫ t in A..B, f t := by
      refine intervalIntegral.integral_mono_on hAB
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * Real.exp (A - t) - 1).continuousOn.intervalIntegrable
        (hf_int A B hA0 hAB) ?_
      intro t ht
      simp only [f]
      have hmono : Chebyshev.psi x ≤ Chebyshev.psi (Real.exp t) := by
        apply Chebyshev.psi_mono
        calc x = Real.exp A := (Real.exp_log hx_pos).symm
          _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
      calc (1 + δ) * Real.exp (A - t) - 1
          = Real.exp (-t) * ((1 + δ) * x) - 1 := by
            rw [← Real.exp_log hx_pos, show A - t = -t + Real.log x by simp [A]; ring, Real.exp_add]
            ring
        _ ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 := by
            gcongr; exact le_trans hψ_ge hmono
    have heval : ∫ t in A..B, ((1 + δ) * Real.exp (A - t) - 1) =
        (1 + δ) * (1 - Real.exp (-δ)) - δ := by
      have hd : ∀ t ∈ Set.uIcc A B,
          HasDerivAt (fun u : ℝ => -(1 + δ) * Real.exp (A - u) - u)
            ((1 + δ) * Real.exp (A - t) - 1) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ => A - u) (0 - 1) t :=
          (hasDerivAt_const t A).sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun u : ℝ => -(1 + δ) * Real.exp (A - u) - u)
            (-(1 + δ) * (Real.exp (A - t) * (0 - 1)) - 1) t :=
          (h1.exp.const_mul (-(1 + δ))).sub (hasDerivAt_id t)
        convert h2 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (by fun_prop : Continuous fun t : ℝ => (1 + δ) * Real.exp (A - t) - 1).continuousOn.intervalIntegrable]
      have hAB' : A - B = -δ := by simp [A, B]
      rw [sub_self, Real.exp_zero, hAB']
      ring
    -- Use exp(-δ) ≤ 1 - δ + δ^2 / 2 (since 1 - δ + δ^2/2 - exp(-δ) ≥ 0, or Taylor bound)
    have hexp_ub : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
      have h1 := Real.exp_bound (x := -δ) (n := 2) (by rw [abs_neg, abs_of_pos hδ_pos]; linarith) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h1
      rw [abs_neg, abs_of_pos hδ_pos] at h1
      have h2 := (abs_le.mp h1).2
      norm_num at h2
      -- Actually n=2 gives error ≤ δ^2 * 3 / 4; use exp(-δ) = 1 / exp(δ) and exp(δ) ≥ 1 + δ + δ^2/2!
      have h3 : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ := by
        have := Real.sum_le_exp_of_nonneg hδ_pos.le 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h4 : Real.exp (-δ) = (Real.exp δ)⁻¹ := Real.exp_neg δ
      rw [h4]
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos δ)]
      calc (1 : ℝ) ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
            have : (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) - 1 = δ ^ 4 / 4 := by ring
            nlinarith [sq_nonneg (δ ^ 2)]
        _ ≤ (1 - δ + δ ^ 2 / 2) * Real.exp δ := by
            gcongr; nlinarith [sq_nonneg δ]
    have hpos : δ ^ 2 / 4 ≤ (1 + δ) * (1 - Real.exp (-δ)) - δ := by
      nlinarith [sq_nonneg δ]
    have hsm := (abs_lt.mp (h_int_small A B hA_ge hAB)).2
    linarith

private lemma prime_number_theorem :
    Tendsto (fun X : ℝ => (Nat.primeCounting ⌊X⌋₊ : ℝ) * Real.log X / X) atTop (𝓝 1) := by
  have htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun x : ℝ => 2 * Real.log x / Real.sqrt x) atTop (𝓝 0) from ?_)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hxpos : 0 < x := by linarith
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpos]
        calc |Chebyshev.psi x - Chebyshev.theta x| / x
            ≤ (2 * Real.sqrt x * Real.log x) / x := by
              gcongr; exact Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
          _ = 2 * Real.log x / Real.sqrt x := by
              field_simp [Real.sqrt_ne_zero'.mpr hxpos]
              rw [Real.sq_sqrt hxpos.le]; ring
      · have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
        have h2 := h1.tendsto_div_nhds_zero.const_mul (2 : ℝ)
        simp only [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow]
        ring
    have h := psi_asymptotic.sub hdiff
    simp only [sub_zero] at h
    refine h.congr (fun x => by ring)
  have hpi_real : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have hO := Chebyshev.primeCounting_sub_theta_div_log_isBigO
    have hdiff : Tendsto (fun x : ℝ =>
        ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x) * (Real.log x / x))
        atTop (𝓝 0) := by
      obtain ⟨C, hC⟩ := hO.bound
      refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
        Tendsto (fun x : ℝ => C / Real.log x) atTop (𝓝 0))
      filter_upwards [hC, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hlog : 0 < Real.log x := Real.log_pos hx1
      have hxpos : 0 < x := by linarith
      rw [norm_mul, Real.norm_eq_abs (Real.log x / x), abs_of_pos (div_pos hlog hxpos)]
      rw [Real.norm_eq_abs (x / Real.log x ^ 2), abs_of_pos (div_pos hxpos (sq_pos_of_pos hlog))] at hx
      calc ‖(Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x‖ * (Real.log x / x)
          ≤ (C * (x / Real.log x ^ 2)) * (Real.log x / x) := by gcongr
        _ = C / Real.log x := by field_simp [hxpos.ne', hlog.ne']
    have h := htheta.add hdiff
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have hx : x ≠ 0 := by linarith
    field_simp [hlog, hx]; ring

  exact hpi_real

end A091366PNT

theorem GreathouseC2.pnt : OMA.R_oeis_a091366_c2_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a091366_c2_R1_H1_R1.H1
  simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] using
    A091366PNT.prime_number_theorem
end

section
/-!
Greathouse's A091366, corrected formulation. Second input to the central-level bound.
The relative PNT in arithmetic progressions below is adapted from Left to Solve,
https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a300399.lean
under the Apache License, Version 2.0. We use it only for 1, 2 modulo three.
-/

-- Upstream Lean proof by @Air-crypto (https://github.com/lefttosolve2/open-math-agents/pull/78019).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a300399.lean#L915-L994 (via LTS Wiki)
namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### a Tauberian theorem for bounded coefficients -/

section taub
variable (c : ℕ → ℂ) (hc1 : ∀ n, ‖c n‖ ≤ 1) (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 ≤ s.re → ContinuousAt g s)
  (hL : ∀ s : ℂ, 1 < s.re → LSeries c s = g s)

noncomputable def Gz (p : ℝ × ℝ) : ℂ := g (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

include hg in
lemma Gz_cont : Continuous (Gz g) := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (hg _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

noncomputable def Mx (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, c k

include hc1 in
lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : ‖Mx c x‖ ≤ x := by
  unfold Mx
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

include hc1 in
lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : ‖Mx c y - Mx c x‖ ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx c y - Mx c x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, c k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℂ := Mx c (Real.exp u) * (Real.exp (-u) : ℝ)

include hc1 in
lemma hh_abs (u : ℝ) : ‖hh c u‖ ≤ 1 := by
  unfold hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_right (Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh c u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

include hc1 in
lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : ‖hh c t - hh c u‖ ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh c t - hh c u = (Mx c (Real.exp t) - Mx c (Real.exp u)) * (Real.exp (-t) : ℝ) - Mx c (Real.exp u) * ((Real.exp (-u) - Real.exp (-t) : ℝ) : ℂ) := by
    unfold hh; push_cast; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff c hc1 (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.norm_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

include hc1 in
lemma hh_osc (u t : ℝ) : ‖hh c t - hh c u‖ ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 c hc1 u t h
  · have := hh_osc1 c hc1 t u h
    rw [norm_sub_rev, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable (hh c) := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, c k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

include hc1 hL in
lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => hh c u * (Real.exp (-(σ * u)) : ℝ)) w = Gz g (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => hc1 k).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' c zero_le_one hs1 hO
  rw [hL s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg c v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) = Mx c (Real.exp v) := rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (Mx c (Real.exp v) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        Mx c (Real.exp v) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (Mx c (Real.exp v) * Complex.exp (v * (-(s + 1)))) = Mx c (Real.exp v) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs, h1]
  field_simp

include hc1 hg hL in
lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, hh c u * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz g (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, (hh c u * (Real.exp (-(σ * u)) : ℝ)) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) := by
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs c hc1 u)
        · rw [hh_neg c u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • (hh c u * (Real.exp (-(σ * u)) : ℝ)) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace c hc1 g hL σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, (hh c u * (Real.exp (-(sg n * u)) : ℝ)) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, hh c u * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs c hc1 u) (Real.exp_pos _).le this
        · rw [hh_neg c u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        have h9 : Tendsto (fun n => Real.exp (-(sg n * u))) atTop (𝓝 (Real.exp (-(0 * u)))) := (hsg0.mul_const u).neg.rexp
        rw [zero_mul, neg_zero, Real.exp_zero] at h9
        have := ((Complex.continuous_ofReal.tendsto _).comp h9).const_mul (hh c u)
        rw [Complex.ofReal_one, mul_one] at this
        exact this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz g (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz g (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn (Gz_cont g hg).continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul ((Gz_cont g hg).comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact ((Gz_cont g hg).tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz g (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

include hc1 hg hL in
theorem hh_lim : Tendsto (hh c) atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, hh c (t + v / L) * K v) atTop (𝓝 0) := by
    intro L hLp
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hLp, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hLp.ne').const_mul _
    have h := smooth c hc1 g hg hL ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => hh c (t + v) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, hh c u * (L * K (L * (u - t))) = ∫ v : ℝ, hh c (t + v) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => hh c (t + v) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hLp, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
    have e3 : ∫ x : ℝ, hh c (t + x / L) * (L * K (L * (x / L))) = L * ∫ x : ℝ, hh c (t + x / L) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hLp.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hLp, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hLp).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right]
  have hhi : Integrable (fun v : ℝ => hh c (t + v / L) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact ((hh_meas c).comp (by fun_prop)).aestronglyMeasurable
    · exact hh_abs c hc1 _
  have e : hh c t = ∫ v : ℝ, hh c t * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul]
    have := hh_osc c hc1 (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hLp]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖hh c t‖ ≤ ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ + ‖∫ v : ℝ, hh c (t + v / L) * K v‖ := by
    have := norm_add_le (hh c t - ∫ v : ℝ, hh c (t + v / L) * K v) (∫ v : ℝ, hh c (t + v / L) * K v)
    rwa [sub_add_cancel] at this
  linarith


include hc1 hg hL in
theorem Mx_lim : Tendsto (fun x : ℝ => Mx c x / x) atTop (𝓝 0) := by
  have h := (hh_lim c hc1 g hg hL).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx, Complex.ofReal_inv]; rfl

include hc1 hg hL in
theorem A_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, c k‖ / N) atTop (𝓝 0) := by
  have h := ((Mx_lim c hc1 g hg hL).comp tendsto_natCast_atTop_atTop (α := ℕ)).norm
  rw [norm_zero] at h
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [norm_div, Complex.norm_real, Real.norm_natCast]
  unfold Mx
  rw [Nat.floor_natCast]

end taub
end PNTg

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### Abel summation -/

lemma abelC (a : ℕ → ℂ) (g : ℕ → ℂ) (D : ℝ) (x : ℕ) : ∀ b, x < b → (∀ n, n ≤ b → ‖∑ k ∈ Icc 1 n, a k‖ ≤ D) →
    ‖∑ n ∈ Ioc x b, a n * g n‖ ≤ D * (‖g (x+1)‖ + ‖g b‖ + ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖) := by
  intro b hb hA
  set A : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, a k with hAd
  have key : ∀ b, x < b → ∑ n ∈ Ioc x b, a n * g n = A b * g b - A x * g (x+1) - ∑ n ∈ Ioo x b, A n * (g (n+1) - g n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo x (x+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty, Nat.Ioc_succ_singleton, sum_singleton]
      simp only [hAd]
      rw [sum_Icc_succ_top (by omega)]; ring
    | succ b hb ih =>
      have h1 : Ioc x (b+1) = insert (b+1) (Ioc x b) := by ext y; simp only [mem_Ioc, mem_insert]; omega
      have h2 : Ioo x (b+1) = insert b (Ioo x b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih]
      have : A (b+1) = A b + a (b+1) := by simp only [hAd]; rw [sum_Icc_succ_top (by omega)]
      rw [this]; ring
  rw [key b hb]
  have t1 : ‖A b * g b‖ ≤ D * ‖g b‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA b le_rfl) (norm_nonneg _)
  have t2 : ‖A x * g (x+1)‖ ≤ D * ‖g (x+1)‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA x hb.le) (norm_nonneg _)
  have t3 : ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ ≤ D * ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA n (mem_Ioo.1 hn).2.le) (norm_nonneg _)
  calc _ ≤ ‖A b * g b‖ + ‖A x * g (x+1)‖ + ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma inner_sumC (h : ℕ → ℂ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma inv_sqrt_sum (a : ℕ) : ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ 2 * Real.sqrt a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have h1 : 0 < Real.sqrt ((a+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have e0 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
    have e1 : Real.sqrt ((a+1 : ℕ):ℝ) ^ 2 = a + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have : 1 / Real.sqrt ((a+1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((a+1 : ℕ):ℝ) - 2 * Real.sqrt a := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((a+1 : ℕ):ℝ) - Real.sqrt a)]
    linarith

lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have e : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
  rw [e]; linarith

section chars
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)

noncomputable def cχ (n : ℕ) : ℂ := χ n * (ArithmeticFunction.moebius n : ℂ)

lemma chi_norm (n : ℕ) : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _

lemma c_norm (n : ℕ) : ‖cχ χ n‖ ≤ 1 := by
  unfold cχ
  rw [norm_mul, Complex.norm_intCast]
  refine mul_le_one₀ (chi_norm χ n) (abs_nonneg _) ?_
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

include hχ in
lemma c_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, cχ χ k‖ / N) atTop (𝓝 0) := by
  refine A_lim (cχ χ) (c_norm χ) (fun s => (DirichletCharacter.LFunction χ s)⁻¹) (fun s hs => ?_) (fun s hs => ?_)
  · exact ((DirichletCharacter.differentiable_LFunction hχ) s).continuousAt.inv₀ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
  · have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    show LSeries (cχ χ) s = (DirichletCharacter.LFunction χ s)⁻¹
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact eq_inv_of_mul_eq_one_right h

include hχ in
lemma c_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ ε * N := by
  obtain ⟨K, hK⟩ := ((c_lim χ hχ).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun N : ℕ => ε * (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h1.eventually_ge_atTop (K:ℝ)] with N hN n hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
  by_cases h : n ≤ K
  · have h2 : (n:ℝ) ≤ K := by exact_mod_cast h
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => c_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp; linarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := hK n (by omega)
    rw [div_lt_iff₀ hn0] at h2
    nlinarith

/-! ### character sums -/

lemma range_chi : ∑ m ∈ range q, χ (m : ZMod q) = ∑ x : ZMod q, χ x := by
  refine sum_nbij' (fun m => (m : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro m hm; exact ZMod.val_cast_of_lt (mem_range.1 hm)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro m _; rfl

include hχ in
lemma period (a : ℕ) : ∑ m ∈ range (q * a), χ (m : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    have : ∀ m ∈ range q, χ ((q * a + m : ℕ) : ZMod q) = χ (m : ZMod q) := by
      intro m _; push_cast; simp
    rw [sum_congr rfl this, range_chi, MulChar.sum_eq_zero_of_ne_one hχ]

include hχ in
lemma char_sum (K : ℕ) : ‖∑ m ∈ Icc 1 K, χ (m : ZMod q)‖ ≤ q + 1 := by
  have h1 : ∑ m ∈ range (K+1), χ (m : ZMod q) = ∑ m ∈ Icc 1 K, χ (m : ZMod q) + χ ((0:ℕ) : ZMod q) := by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (fun m : ℕ => χ (m : ZMod q)) 0 K 1]
    congr 1
  have h2 : ‖∑ m ∈ range (K+1), χ (m : ZMod q)‖ ≤ q := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hle : q * ((K+1) / q) ≤ K + 1 := Nat.mul_div_le _ _
    rw [← sum_range_add_sum_Ico _ hle, period χ hχ, zero_add]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => chi_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have := Nat.mod_lt (K+1) hq
    have h3 := Nat.div_add_mod (K+1) q
    exact_mod_cast (by omega : K + 1 - q * ((K+1) / q) ≤ q)
  have h3 : ∑ m ∈ Icc 1 K, χ (m : ZMod q) = ∑ m ∈ range (K+1), χ (m : ZMod q) - χ ((0:ℕ) : ZMod q) := by rw [h1]; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have := chi_norm χ 0
  linarith

noncomputable def Bc (K : ℕ) : ℂ := ∑ m ∈ Icc 1 K, χ (m : ZMod q) * (Real.log m : ℂ)
noncomputable def Wl (K : ℕ) : ℝ := ∑ m ∈ Icc 1 K, Real.log m

lemma Wl_mono : Monotone Wl := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) fun m _ _ => Real.log_natCast_nonneg m

lemma Wl_le (K : ℕ) : Wl K ≤ (K:ℝ) ^ 2 := by
  unfold Wl
  have : ∀ m ∈ Icc 1 K, Real.log m ≤ K := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    have h3 : (m:ℝ) ≤ K := by exact_mod_cast h2
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by exact_mod_cast h1)
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; nlinarith

lemma Bc_le_W (K : ℕ) : ‖Bc χ K‖ ≤ Wl K := by
  unfold Bc Wl
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

lemma Bc_diff (u v : ℕ) (huv : u ≤ v) : ‖Bc χ u - Bc χ v‖ ≤ Wl v - Wl u := by
  have hs : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 u) (Ioc u v) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have e1 : Bc χ v = Bc χ u + ∑ m ∈ Ioc u v, χ (m : ZMod q) * (Real.log m : ℂ) := by unfold Bc; rw [hs, sum_union hd]
  have e2 : Wl v = Wl u + ∑ m ∈ Ioc u v, Real.log m := by unfold Wl; rw [hs, sum_union hd]
  rw [e1, e2, sub_add_cancel_left, norm_neg, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

include hχ in
lemma Bc_log (K : ℕ) (hK : 1 ≤ K) : ‖Bc χ K‖ ≤ (q + 1) * (2 * Real.log K) := by
  have h := abelC (fun m => χ (m : ZMod q)) (fun m => (Real.log m : ℂ)) (q+1) 0 K hK (fun n _ => char_sum χ hχ n)
  have e : Ioc 0 K = Icc 1 K := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : ∀ b, 0 < b → ∑ n ∈ Ioo 0 b, ‖((Real.log ((n+1 : ℕ):ℝ) : ℝ) : ℂ) - ((Real.log (n:ℝ) : ℝ) : ℂ)‖ ≤ Real.log b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo 0 1 = (∅ : Finset ℕ) := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo 0 (b+1) = insert b (Ioo 0 b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have hb0 : (0:ℝ) < b := by exact_mod_cast hb
      have hm : Real.log b ≤ Real.log ((b+1 : ℕ):ℝ) := Real.log_le_log hb0 (by push_cast; linarith)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have h3 := hv K hK
  have h4 : ‖((Real.log ((0 + 1 : ℕ):ℝ) : ℝ) : ℂ)‖ = 0 := by simp
  have h5 : ‖((Real.log (K:ℝ) : ℝ) : ℂ)‖ = Real.log K := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg K)]
  rw [h4, h5]
  linarith

/-! ### `ψ(x, χ) = o(x)` -/

noncomputable def Ps (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma Ps_eq (N : ℕ) : Ps χ N = ∑ d ∈ Icc 1 N, cχ χ d * Bc χ (N / d) := by
  have h1 : ∀ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then cχ χ d * (χ ((n / d : ℕ) : ZMod q) * (Real.log ((n / d : ℕ):ℝ) : ℂ)) else 0 := by
    intro n hn
    obtain ⟨n1, n2⟩ := mem_Icc.1 hn
    have h : (ArithmeticFunction.vonMangoldt n : ℝ) = (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
      rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)] at h
    have hset : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h n1, (Nat.le_of_dvd n1 h).trans n2⟩, h⟩
    rw [← sum_filter, hset, h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdn := (Nat.mem_divisors.1 hd).1
    have e : χ (n : ZMod q) = χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdn]
    rw [e]
    unfold cχ
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    push_cast
    ring
  unfold Ps
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h2 := inner_sumC (fun k => cχ χ d * (χ (k : ZMod q) * (Real.log (k:ℝ) : ℂ))) N d (mem_Icc.1 hd).1
  rw [sum_filter] at h2
  rw [h2, ← mul_sum]; rfl

lemma tail_bd (N a : ℕ) (ha : 1 ≤ a) (haN : a < N) (D : ℝ) (hD : 0 ≤ D) (hA : ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ D) :
    ‖∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d)‖ ≤ D * (3 * Wl (N / a)) := by
  refine (abelC (cχ χ) (fun d => Bc χ (N / d)) D a N haN hA).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have m1 : N / (a+1) ≤ N / a := Nat.div_le_div_left (by omega) (by omega)
  have m2 : N / N ≤ N / a := Nat.div_le_div_left haN.le (by omega)
  have e1 := (Bc_le_W χ (N / (a+1))).trans (Wl_mono m1)
  have e2 := (Bc_le_W χ (N / N)).trans (Wl_mono m2)
  have hv : ∀ b, a < b → ∑ d ∈ Ioo a b, ‖Bc χ (N / (d+1)) - Bc χ (N / d)‖ ≤ Wl (N / (a+1)) - Wl (N / b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have := Bc_diff χ (N / (b+1)) (N / b) (Nat.div_le_div_left (by omega) (by omega))
      linarith
  have e3 := hv N haN
  have e4 : 0 ≤ Wl (N / N) := sum_nonneg fun m _ => Real.log_natCast_nonneg m
  have e5 := Wl_mono m1
  linarith

include hχ in
lemma head_bd (N a : ℕ) (haN : a ≤ N) : ‖∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (8 * (Real.sqrt N * Real.sqrt a)) := by
  have hterm : ∀ d ∈ Icc 1 a, ‖cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) := by
    intro d hd
    obtain ⟨d1, d2⟩ := mem_Icc.1 hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast d1
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk : 1 ≤ N / d := Nat.div_pos (by omega) d1
    have hk0 : (0:ℝ) < ((N / d : ℕ):ℝ) := by exact_mod_cast hk
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (c_norm χ d)).trans ((Bc_log χ hχ _ hk).trans ?_)
    have h1 : Real.log ((N / d : ℕ):ℝ) ≤ Real.log ((N:ℝ) / d) := Real.log_le_log hk0 Nat.cast_div_le
    have h2 := log_le_sqrt ((N:ℝ) / d) (by positivity)
    rw [Real.sqrt_div hN0.le] at h2
    have h3 : (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) = ((q:ℝ)+1) * (2 * (2 * (Real.sqrt N / Real.sqrt d))) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc (q+1) * (4 * Real.sqrt N) * ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ (q+1) * (4 * Real.sqrt N) * (2 * Real.sqrt a) := mul_le_mul_of_nonneg_left (inv_sqrt_sum a) (by positivity)
    _ = _ := by ring

include hχ in
lemma Ps_lim : Tendsto (fun N : ℕ => ‖Ps χ N‖ / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- choose K with 8(q+1)/√K < ε/4
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((32 * ((q:ℝ)+1) / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hK2 : 2 < K := by exact_mod_cast hK2r
  have hKr : (0:ℝ) < K := by linarith
  have hKs : 32 * ((q:ℝ)+1) / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  set η : ℝ := ε / (4 * (3 * (2 * K) ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := ((c_unif χ hχ η hη0).and (eventually_ge_atTop (2 * K + 2))).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := N / K with ha
  have ha1 : 1 ≤ a := Nat.div_pos (by omega) (by omega)
  have haN : a < N := Nat.div_lt_self (by omega) (by omega)
  have ha2 : (a:ℝ) ≤ N / K := Nat.cast_div_le
  have hdiv : N / a ≤ 2 * K := by
    have h := Nat.lt_div_mul_add (a := N) (b := K) (by omega)
    rw [← ha] at h
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    nlinarith
  have hsplit : Ps χ N = ∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d) + ∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d) := by
    rw [Ps_eq]
    have : Icc 1 N = Icc 1 a ∪ Ioc a N := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have hh := head_bd χ hχ N a haN.le
  have ht := tail_bd χ N a ha1 haN (η * N) (by positivity) h1
  have b1 : ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ε / 4 * N := by
    have h3 : Real.sqrt a ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt a ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt a ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ((q:ℝ)+1) * (8 * (N / Real.sqrt K)) := by gcongr
      _ = 32 * ((q:ℝ)+1) * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : η * N * (3 * Wl (N / a)) ≤ ε / 4 * N := by
    have h3 : Wl (N / a) ≤ (2 * (K:ℝ)) ^ 2 := by
      refine (Wl_mono hdiv).trans ((Wl_le _).trans (le_of_eq ?_))
      push_cast; ring
    calc η * N * (3 * Wl (N / a)) ≤ η * N * (3 * (2 * (K:ℝ)) ^ 2) := by gcongr
      _ = ε / 4 * N := by rw [hη]; field_simp
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_natCast, div_lt_iff₀ hNr, hsplit]
  have := norm_add_le (∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)) (∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d))
  have : 0 < ε * N := by positivity
  linarith

/-! ### primes -/

noncomputable def Tp (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)
noncomputable def Np (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)

lemma Ps_Tp (N : ℕ) : ‖Ps χ N - Tp χ N‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have e : Ps χ N - Tp χ N = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    unfold Ps Tp
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
    have : ∑ n ∈ (Icc 1 N).filter Nat.Prime, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) :=
      sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
    rw [this]; ring
  have hs : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi_norm χ n)

include hχ in
lemma Tp_lim : Tendsto (fun N : ℕ => ‖Tp χ N‖ / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : Tendsto (fun N : ℕ => C * (1 / Real.sqrt N)) atTop (𝓝 (C * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  have h := (Ps_lim χ hχ).add hb
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h1 := (Ps_Tp χ N).trans (hC N)
  have h2 : ‖Tp χ N‖ ≤ ‖Ps χ N‖ + C * Real.sqrt N := by
    have := norm_sub_norm_le (Tp χ N) (Ps χ N)
    rw [norm_sub_rev] at this
    linarith
  have e : C * (1 / Real.sqrt N) = C * Real.sqrt N / N := by
    have := Real.mul_self_sqrt hN0.le
    rw [mul_one_div, div_eq_div_iff hs.ne' hN0.ne']
    rw [mul_assoc, this]
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right h2 hN0.le

end chars

noncomputable def pc (N : ℕ) : ℝ := (((Icc 1 N).filter Nat.Prime).card : ℝ)

lemma pc_eq (N : ℕ) : pc N = Nat.primeCounting N := by
  unfold pc
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩

lemma pc_small : Tendsto (fun N : ℕ => pc N / N) atTop (𝓝 0) := by
  have h1 := (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : Tendsto (fun N : ℕ => (Real.log 4 + 1) * (1 / Real.log N)) atTop (𝓝 ((Real.log 4 + 1) * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun N => by unfold pc; positivity) ?_ h2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1, eventually_gt_atTop 0] with N h3 hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_natCast] at h3
  rw [pc_eq, div_le_iff₀ hN0]
  refine h3.trans (le_of_eq (by ring))

lemma pc_big : ∀ᶠ N : ℕ in atTop, (N:ℝ) / 2 ≤ pc N * Real.log N := by
  have h1 : Tendsto (fun N : ℕ => Real.log ((N:ℝ) + 1) / ((N:ℝ) + 1)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)), eventually_ge_atTop 1] with N h2 hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  rw [← pc_eq] at h3
  have := Real.log_two_gt_d9
  nlinarith

lemma Q_lim : Tendsto (fun N : ℕ => (∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((16 / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hKr : (0:ℝ) < K := by linarith
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hKs : 16 / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  obtain ⟨N0, hN0⟩ := ((pc_small.eventually (gt_mem_nhds (show 0 < ε / (4 * Real.log K) by positivity))).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hNr] at h1
  have hterm0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ Real.log N - Real.log p := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
  have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime, Real.log N - Real.log p ≤ (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) + Real.log K := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast p1
    rw [← Real.log_div hNr.ne' hp0.ne']
    split_ifs with h
    · have := log_le_sqrt ((N:ℝ) / p) (by positivity)
      rw [Real.sqrt_div hNr.le] at this
      have e : 2 * Real.sqrt N * (1 / Real.sqrt p) = 2 * (Real.sqrt N / Real.sqrt p) := by ring
      rw [e]; linarith
    · rw [zero_add]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hp0]
      have h3 : N < K * p := by
        have := Nat.lt_of_not_le h
        rw [Nat.div_lt_iff_lt_mul hK0] at this
        rw [mul_comm]; exact this
      exact_mod_cast h3.le
  have hsum : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) ≤ 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) + pc N * Real.log K := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have hsub : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) ≤ ∑ p ∈ Icc 1 (N / K), 2 * Real.sqrt N * (1 / Real.sqrt p) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h3).1).1, h4⟩
    refine hsub.trans ?_
    rw [← mul_sum]
    calc 2 * Real.sqrt N * ∑ d ∈ Icc 1 (N / K), 1 / Real.sqrt d ≤ 2 * Real.sqrt N * (2 * Real.sqrt ((N / K : ℕ):ℝ)) := mul_le_mul_of_nonneg_left (inv_sqrt_sum _) (by positivity)
      _ = _ := by ring
  have b1 : 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ ε / 4 * N := by
    have ha2 : ((N / K : ℕ):ℝ) ≤ N / K := Nat.cast_div_le
    have h3 : Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ 4 * (N / Real.sqrt K) := by gcongr
      _ = 16 * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : pc N * Real.log K ≤ ε / 4 * N := by
    have := mul_le_mul_of_nonneg_right h1.le hlK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [dist_zero_right, norm_div, Real.norm_natCast, Real.norm_of_nonneg (sum_nonneg hterm0), div_lt_iff₀ hNr]
  have : 0 < ε * N := by positivity
  linarith

lemma Np_lim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : Tendsto (fun N : ℕ => Np χ N / pc N) atTop (𝓝 0) := by
  have h := ((Tp_lim χ hχ).add Q_lim).const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [pc_big, eventually_ge_atTop 2] with N h1 hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0:ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hpc : 0 < pc N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hl.le
    linarith
  have e : (Real.log N : ℂ) * Np χ N = Tp χ N + ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * ((Real.log N - Real.log p : ℝ) : ℂ) := by
    unfold Np Tp
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    push_cast; ring
  have h2 : Real.log N * ‖Np χ N‖ ≤ ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) := by
    have e2 : Real.log N * ‖Np χ N‖ = ‖(Real.log N : ℂ) * Np χ N‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    rw [e2, e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)))
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have h3 : 0 ≤ Real.log N - Real.log p := sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact mul_le_of_le_one_left h3 (chi_norm χ p)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpc.le, div_le_iff₀ hpc, ← add_div]
  set R := ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) with hR
  have hR0 : 0 ≤ R := le_trans (mul_nonneg hl.le (norm_nonneg _)) h2
  have h4 : R ≤ 2 * (R / N) * (pc N * Real.log N) := by
    calc R = 2 * (R / N) * (N / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Real.log N * ‖Np χ N‖ ≤ Real.log N * (2 * (R / N) * pc N) := by
    refine h2.trans (h4.trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h5 hl

/-- the prime number theorem in arithmetic progressions, relative form -/
theorem pnt_ap (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) / pc N) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi.ne'
  have e : ∀ N : ℕ, (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℂ) = (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * Np χ N := by
    intro N
    unfold Np
    simp only [mul_sum]
    rw [sum_comm]
    have h1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ∑ χ : DirichletCharacter ℂ q, 1 / (q.totient : ℂ) * (χ (a : ZMod q)⁻¹ * χ (p : ZMod q)) = if (p : ZMod q) = a then 1 else 0 := by
      intro p _
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      by_cases h : (p : ZMod q) = a
      · rw [if_pos h.symm, if_pos h]; field_simp
      · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]
    rw [sum_congr rfl h1, sum_boole, filter_filter]
  have hone : Tendsto (fun N : ℕ => Np (1 : DirichletCharacter ℂ q) N / pc N) atTop (𝓝 1) := by
    have hpctop : Tendsto pc atTop atTop := by
      have h2 := Nat.tendsto_primeCounting
      refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2).congr fun N => (pc_eq N).symm
    have hb : Tendsto (fun N : ℕ => ((q:ℝ) + 1) / pc N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpctop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hpctop.eventually_gt_atTop 0] with N hN
    have hNC : (pc N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_sub_one hNC, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have e2 : Np (1 : DirichletCharacter ℂ q) N - (pc N : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((1 : DirichletCharacter ℂ q) (p : ZMod q) - 1) := by
      unfold Np pc
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [e2]
    have h3 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) - 1‖ ≤ if p ≤ q then 1 else 0 := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      by_cases hc : Nat.Coprime p q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 hc), sub_self, norm_zero]
        split_ifs <;> norm_num
      · have hdvd : p ∣ q := by
          by_contra h
          exact hc ((Nat.Prime.coprime_iff_not_dvd hpp).2 h)
        rw [if_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd), MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime p q).1 h))]
        norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans ?_)
    rw [sum_boole]
    have : (((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card ≤ q := by
      have hsub : ((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q) ⊆ Icc 1 q := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h1).1).1, h2⟩
      have := card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have : ((((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hall : Tendsto (fun N : ℕ => (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N)) atTop
      (𝓝 ((1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun χ _ => Tendsto.const_mul _ ?_)
    by_cases h : χ = 1
    · rw [if_pos h, h]; exact hone
    · rw [if_neg h]; exact Np_lim χ h
  have hval : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0) = ((1 / (q.totient : ℝ) : ℝ) : ℂ) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    have hu' : IsUnit (a : ZMod q)⁻¹ := by
      rw [isUnit_iff_exists_inv]
      exact ⟨(a : ZMod q), ZMod.inv_mul_of_unit _ hu⟩
    rw [MulChar.one_apply hu']
    push_cast; ring
  rw [hval] at hall
  have hre := (Complex.continuous_re.tendsto _).comp hall
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun N => ?_
  simp only [Function.comp]
  have e3 : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N) =
      ((((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card / pc N : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, e N, mul_div_assoc, sum_div]
    congr 1
    exact sum_congr rfl fun χ _ => by rw [mul_div_assoc]
  rw [e3, Complex.ofReal_re]


end PNTg

open PNTg Finset Filter Topology

/-- For a fixed reduced residue, the required constant 3 follows from 1/3 < 1/2. -/
private theorem lowerClass (a : ℕ) (ha : a.Coprime 3) :
    ∀ᶠ y : ℝ in atTop,
      (((range (⌊y⌋₊ + 1)).filter Nat.Prime).card : ℝ) ≤
        3 * (((range (⌊y⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ p % 3 = a % 3).card : ℝ) := by
  have hlim := (pnt_ap 3 a ha).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hfrac : (1:ℝ) / 3 < 1 / (Nat.totient 3 : ℝ) := by
    rw [Nat.totient_prime (by decide : Nat.Prime 3)]
    norm_num
  filter_upwards [hlim.eventually (lt_mem_nhds hfrac)] with y h
  let N := ⌊y⌋₊
  let A := ((Icc 1 N).filter fun p : ℕ => p.Prime ∧ (p : ZMod 3) = a).card
  change (1:ℝ) / 3 < (A : ℝ) / pc N at h
  have hpos : 0 < pc N := by
    have hnn : 0 ≤ pc N := by unfold pc; positivity
    by_contra! hle
    rw [le_antisymm hle hnn, div_zero] at h
    norm_num at h
  have hi := (lt_div_iff₀ hpos).mp h
  have heq : ((range (N + 1)).filter fun p : ℕ => p.Prime ∧ p % 3 = a % 3) =
      ((Icc 1 N).filter fun p : ℕ => p.Prime ∧ (p : ZMod 3) = a) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_range, ZMod.natCast_eq_natCast_iff']
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h2.one_lt.le, by omega⟩,h2,h3⟩
    · rintro ⟨⟨_,h1⟩,h2,h3⟩
      exact ⟨by omega,h2,h3⟩
  have heq' := PNTg.pc_eq N
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] at heq'
  change (((range (N + 1)).filter Nat.Prime).card : ℝ) ≤
    3 * (((range (N + 1)).filter fun p : ℕ => p.Prime ∧ p % 3 = a % 3).card : ℝ)
  rw [heq, ← heq']
  change pc N ≤ 3 * (A : ℝ)
  linarith

theorem GreathouseC2.modThree : OMA.R_oeis_a091366_c2_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a091366_c2_R1_H1_R1.H2
  filter_upwards [lowerClass 1 (by decide), lowerClass 2 (by decide)] with y h₁ h₂
  intro c hc hc3
  have hcop : c.Coprime 3 :=
    hc.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr hc3) (Nat.le_of_dvd (by decide) hd))
  have hn : ¬ 3 ∣ c := Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm
  have hc' : c % 3 = 1 % 3 ∨ c % 3 = 2 % 3 := by omega
  rcases hc' with h | h
  · simpa only [h] using h₁
  · simpa only [h] using h₂
end

section
/-!
A091366-c2. The three central frequencies of the cubic decimal sum on primes.
The proof cuts off k digits at both ends, bounds the tails of two
exponential series, and estimates a finite Taylor polynomial at rational
frequencies. Averaging over 3*H^21 shifts handles the small denominators.
The analytic methods are motivated by B. Martin, C. Mauduit and J. Rivat,
Propriétés locales des chiffres des nombres premiers, Proposition 1 and Lemma 5,
https://www-lmpa.univ-littoral.fr/~martin/mmrp3-v7.pdf
The Lean adaptations of A284049 and A397047 are identified below.
-/


/-!
A091366-c2. Rational frequencies for the Fourier expansion of digit indicators.
The finite Vaughan estimate is adapted from @avivorly under Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/proofs/oeis-a284049.lean#L1039-L1050 (via LTS Wiki)
Revision used
https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a284049.lean
Only the part concerning geometric sums, Vaughan and the minor arcs is used.
-/
section
namespace CubicDigits.Vaughan
open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev Torus := AddCircle (1 : ℝ)

noncomputable def trigSum (S : Finset ℤ) (w : ℤ → ℝ) (t : Torus) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * fourier i t

private def truncateArithmetic (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- Vaughan's identity with independent cutoffs for the Möbius and von Mangoldt functions. -/
theorem vaughan_identity (U V : ℕ) :
    let u := truncateArithmetic U (μ : ArithmeticFunction ℝ)
    let v := truncateArithmetic V Λ
    Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ := by
  dsimp only
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    Λ = truncateArithmetic V Λ + ((μ : ArithmeticFunction ℝ) * ζ) *
        (Λ - truncateArithmetic V Λ) := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
      ring
    _ = _ := by ring

noncomputable def mangoldtSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun q => Λ q.toNat)

noncomputable def unweightedSum (N : ℕ) : Torus → ℂ :=
  trigSum (Finset.Icc 1 (N : ℤ)) (fun _ => 1)

private theorem norm_fourier_one (i : ℤ) (t : Torus) : ‖fourier i t‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem fourier_one_eq_exp (β : ℝ) :
    fourier 1 (β : Torus) = Complex.exp (Complex.I * (↑(2 * Real.pi * β) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem norm_fourier_one_sub_one_le (β : ℝ) :
    ‖fourier 1 (β : Torus) - 1‖ ≤ 2 * Real.pi * |β| := by
  rw [fourier_one_eq_exp]
  have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * β)
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using h

private theorem fourier_natCast_eq_pow (n : ℕ) (t : Torus) :
    fourier (n : ℤ) t = fourier 1 t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, pow_succ, ih]

private theorem trigSum_eq_range (N : ℕ) (w : ℤ → ℝ) (t : Torus) :
    trigSum (Finset.Icc 1 (N : ℤ)) w t =
      ∑ i ∈ Finset.range N, (w ((i : ℤ) + 1) : ℂ) * fourier ((i : ℤ) + 1) t := by
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ) + 1, fun i j he => by
    change (i : ℤ) + 1 = (j : ℤ) + 1 at he
    omega⟩
  have hI : (Finset.range N).map e = Finset.Icc (1 : ℤ) (N : ℤ) := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hq
      have hiN := Finset.mem_range.mp hi
      change (i : ℤ) + 1 ∈ Finset.Icc 1 (N : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hq
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hq
      refine Finset.mem_map.mpr ⟨(q - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change ((q - 1).toNat : ℤ) + 1 = q
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

private theorem unweightedSum_eq_geomSum (N : ℕ) (t : Torus) :
    unweightedSum N t = (∑ i ∈ Finset.range N, fourier 1 t ^ i) * fourier 1 t := by
  rw [unweightedSum, trigSum_eq_range, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (1 : ℂ) * fourier ((i : ℤ) + 1) t = _
  rw [one_mul, fourier_add, fourier_natCast_eq_pow]

theorem norm_unweightedSum_le_inv (N : ℕ) {β : ℝ} (hβ₀ : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖unweightedSum N (β : Torus)‖ ≤ 1 / (2 * |β|) := by
  let t : Torus := β
  let z := fourier 1 t
  have hz : ‖z‖ = 1 := norm_fourier_one 1 t
  have hsep : 4 * |β| ≤ ‖z - 1‖ := by
    change 4 * |β| ≤ ‖fourier 1 (β : Torus) - 1‖
    rw [fourier_one_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
    rw [show 2 * Real.pi * β / 2 = Real.pi * β by ring]
    have hangle : |Real.pi * β| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left hβ Real.pi_pos.le]
    have hsin := Real.mul_abs_le_abs_sin hangle
    rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
    have hid : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
      field_simp
    rw [hid] at hsin
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hprod : ‖unweightedSum N t‖ * ‖z - 1‖ ≤ 2 := by
    rw [unweightedSum_eq_geomSum, norm_mul, hz, mul_one, ← norm_mul, geom_sum_mul]
    change ‖z ^ N - 1‖ ≤ 2
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using
      norm_sub_le (z ^ N) (1 : ℂ)
  have hβpos : 0 < |β| := abs_pos.mpr hβ₀
  apply (le_div_iff₀ (by positivity)).2
  have hmul := mul_le_mul_of_nonneg_left hsep (norm_nonneg (unweightedSum N t))
  change ‖unweightedSum N t‖ * (2 * |β|) ≤ 1
  nlinarith


private theorem fourier_at_sum (i : ℤ) (a β : ℝ) :
    fourier i ((a + β : ℝ) : Torus) = fourier i (a : Torus) * fourier i (β : Torus) := by
  rw [AddCircle.coe_add]
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem norm_unweightedSum_le_card (N : ℕ) (t : Torus) : ‖unweightedSum N t‖ ≤ (N : ℝ) := by
  rw [unweightedSum, trigSum_eq_range]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖(↑(1 : ℝ) : ℂ) * fourier ((i : ℤ) + 1) t‖ := norm_sum_le _ _
    _ = _ := by simp only [Complex.ofReal_one, one_mul, norm_fourier_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]

private theorem rational_separation {a b : ℚ} (hab : a ≠ b) :
    1 / ((a.den : ℝ) * (b.den : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  let z : ℤ := a.num * (b.den : ℤ) - b.num * (a.den : ℤ)
  have hz : z ≠ 0 := by
    intro h
    have he : (a : ℝ) = (b : ℝ) := by
      rw [Rat.cast_def, Rat.cast_def, div_eq_div_iff ha₀.ne' hb₀.ne']
      exact_mod_cast sub_eq_zero.mp h
    exact hab (by exact_mod_cast he)
  have hz₁ : (1 : ℤ) ≤ |z| := by have := abs_pos.mpr hz; omega
  have hsub : (a : ℝ) - (b : ℝ) = (z : ℝ) / ((a.den : ℝ) * (b.den : ℝ)) := by
    rw [Rat.cast_def, Rat.cast_def]
    dsimp [z]
    push_cast
    field_simp
  rw [hsub, abs_div, abs_of_pos (mul_pos ha₀ hb₀)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hz₁) (by positivity)

/-- Frequencies with a good rational approximation are separated within blocks of half its denominator. -/
theorem rationalApprox_mul_sub_int_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {n : ℕ}
    (hn : 0 < n) (hnq : 2 * n ≤ a.den) (m : ℤ) :
    1 / (2 * (a.den : ℝ)) ≤ |(n : ℝ) * α - (m : ℝ)| := by
  let b : ℚ := (m : ℚ) / (n : ℚ)
  have hden_dvd : b.den ∣ n := by
    have hb : b = Rat.divInt m (n : ℤ) := by
      simpa only [b, Int.cast_natCast] using Rat.intCast_div_eq_divInt m (n : ℤ)
    rw [hb]
    exact_mod_cast Rat.den_dvd m (n : ℤ)
  have hbden : b.den ≤ n := Nat.le_of_dvd hn hden_dvd
  have hab : a ≠ b := by
    intro hab
    have h := hab ▸ hnq
    omega
  have ha₀ : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hb₀ : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast b.den_pos
  have hn₀ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnq' : 2 * (n : ℝ) ≤ (a.den : ℝ) := by exact_mod_cast hnq
  have hsep : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ |(a : ℝ) - (b : ℝ)| := by
    apply le_trans _ (rational_separation hab)
    apply one_div_le_one_div_of_le (mul_pos ha₀ hb₀)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbden) ha₀.le
  have htri := abs_sub_le (a : ℝ) α (b : ℝ)
  have hnear : |(a : ℝ) - α| ≤ 1 / (a.den : ℝ) ^ 2 := by rwa [abs_sub_comm]
  have hdist : 1 / ((a.den : ℝ) * (n : ℝ)) ≤ 1 / (a.den : ℝ) ^ 2 + |α - (b : ℝ)| := by
    linarith
  have hr : (n : ℝ) * |α - (b : ℝ)| = |(n : ℝ) * α - (m : ℝ)| := by
    have hb : (b : ℝ) = (m : ℝ) / (n : ℝ) := by simp [b]
    calc
      _ = |(n : ℝ) * (α - (b : ℝ))| := by rw [abs_mul, abs_of_pos hn₀]
      _ = _ := by
        congr 1
        rw [hb]
        field_simp
  have hmul := mul_le_mul_of_nonneg_left hdist hn₀.le
  rw [mul_add, hr] at hmul
  have hcancel : (n : ℝ) * (1 / ((a.den : ℝ) * (n : ℝ))) = 1 / (a.den : ℝ) := by
    field_simp
  rw [hcancel, mul_one_div] at hmul
  have hsmall : (n : ℝ) / (a.den : ℝ) ^ 2 ≤ 1 / (2 * (a.den : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hnq' ha₀.le]
  have hhalf : 1 / (a.den : ℝ) = 2 * (1 / (2 * (a.den : ℝ))) := by field_simp
  linarith

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The representative of a frequency after subtracting its nearest integer. -/
noncomputable def centeredFrequency (β : ℝ) : ℝ := β - (round β : ℤ)

theorem abs_centeredFrequency_le_half (β : ℝ) : |centeredFrequency β| ≤ 1 / 2 :=
  abs_sub_round β

theorem coe_centeredFrequency (β : ℝ) : (centeredFrequency β : Torus) = (β : Torus) := by
  have hz : (((round β : ℤ) : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round β, by simp [zsmul_eq_mul]⟩
  rw [centeredFrequency, AddCircle.coe_sub, hz, sub_zero]

/-- A geometric sum is bounded by both its cardinality and the inverse distance to the integers. -/
theorem norm_unweightedSum_centered_le (N : ℕ) {β : ℝ} (hβ : centeredFrequency β ≠ 0) :
    ‖unweightedSum N (β : Torus)‖ ≤ min (N : ℝ) (1 / (2 * |centeredFrequency β|)) := by
  refine le_min (norm_unweightedSum_le_card N _) ?_
  rw [← coe_centeredFrequency β]
  exact norm_unweightedSum_le_inv N hβ (abs_centeredFrequency_le_half β)

/-- Shifting the summation interval multiplies the geometric sum by a unit character. -/
theorem norm_shiftedUnweightedSum_eq (N : ℕ) (m : ℤ) (t : Torus) :
    ‖∑ j ∈ Finset.Icc 1 (N : ℤ), fourier (m + j) t‖ = ‖unweightedSum N t‖ := by
  simp_rw [fourier_add, ← Finset.mul_sum, norm_mul]
  have h : ‖fourier m t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  rw [h, one_mul]
  simp only [unweightedSum, trigSum, Complex.ofReal_one, one_mul]

/-- Centered frequencies in a short block are separated by the reciprocal Dirichlet denominator. -/
theorem centeredFrequency_mul_separation {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {u v : ℕ}
    (huv : u < v) (hblock : 2 * (v - u) ≤ a.den) :
    1 / (2 * (a.den : ℝ)) ≤ |centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α)| := by
  let m : ℤ := round ((v : ℝ) * α) - round ((u : ℝ) * α)
  have h := rationalApprox_mul_sub_int_separation a happrox (Nat.sub_pos_of_lt huv) hblock m
  have he : ((v - u : ℕ) : ℝ) * α - (m : ℝ) =
      centeredFrequency ((v : ℝ) * α) - centeredFrequency ((u : ℝ) * α) := by
    simp only [Nat.cast_sub huv.le, m, Int.cast_sub, centeredFrequency]
    ring
  rwa [← he]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_geometricSums_of_absolute_separation {α : ℝ} {q : ℕ} (hq : 0 < q)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      1 / (2 * (q : ℝ)) ≤
        abs (|centeredFrequency ((u : ℝ) * α)| - |centeredFrequency ((v : ℝ) * α)|)) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      N + (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let b (n : ℕ) := ⌊2 * (q : ℝ) * |f n|⌋₊
  let g (j : ℕ) : ℝ := if j = 0 then N else (q : ℝ) / (j : ℝ)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hscaled (n : ℕ) : 0 ≤ 2 * (q : ℝ) * |f n| := by positivity
  have hb (n : ℕ) : (b n : ℝ) ≤ 2 * (q : ℝ) * |f n| := Nat.floor_le (hscaled n)
  have hlt (n : ℕ) : 2 * (q : ℝ) * |f n| < (b n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcap (n : ℕ) : b n ≤ q := by
    apply Nat.floor_le_of_le
    calc
      _ ≤ 2 * (q : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (abs_centeredFrequency_le_half _) (by positivity)
      _ = _ := by ring
  have hinj : Set.InjOn b ↑S := by
    intro u hu v hv he
    by_contra hne
    have hlo := hb u
    have hhi := hlt u
    rw [he] at hlo hhi
    have hvlo := hb v
    have hvhi := hlt v
    have hclose : abs (2 * (q : ℝ) * |f u| - 2 * (q : ℝ) * |f v|) < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (q : ℝ))] at hclose
    have hfar := mul_le_mul_of_nonneg_left (hsep u hu v hv hne) (by positivity : 0 ≤ 2 * (q : ℝ))
    change 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) ≤ 2 * (q : ℝ) * abs (|f u| - |f v|) at hfar
    have hone : 2 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by field_simp
    linarith
  have hterm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ g (b n) := by
    by_cases hb₀ : b n = 0
    · simp only [g, if_pos hb₀]
      exact hN n hn
    · simp only [g, if_neg hb₀]
      have hbpos : 0 < (b n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb₀
      have hf₀ : f n ≠ 0 := by
        intro he
        have h := hb n
        rw [he, abs_zero, mul_zero] at h
        linarith
      refine (norm_unweightedSum_centered_le (M n) hf₀).trans ((min_le_right _ _).trans ?_)
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * |f n|) hbpos).2
      nlinarith only [hb n]
  have himage : S.image b ⊆ insert 0 (Finset.Icc 1 q) := by
    intro j hj
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hj
    by_cases hn : b n = 0
    · simp [hn]
    · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, hcap n⟩)
  calc
    _ ≤ ∑ n ∈ S, g (b n) := Finset.sum_le_sum hterm
    _ = ∑ j ∈ S.image b, g j := (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ insert 0 (Finset.Icc 1 q), g j :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun j _ _ => by dsimp [g]; split_ifs <;> positivity)
    _ = _ := by
      have hz : g 0 = N := by simp [g]
      rw [Finset.sum_insert (by simp), hz, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj₀ : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [g, if_neg hj₀]
      ring

private theorem sum_norm_unweightedSum_shortBlock_of_bound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℝ) (M : ℕ → ℕ) (hN₀ : 0 ≤ N)
    (hN : ∀ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * N + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) := by
  classical
  let f (n : ℕ) := centeredFrequency ((n : ℝ) * α)
  let P : Finset ℕ := S.filter (fun n => 0 ≤ f n)
  let C : Finset ℕ := S.filter (fun n => ¬ 0 ≤ f n)
  have hsep (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) (hne : u ≠ v) :
      1 / (2 * (a.den : ℝ)) ≤ |f u - f v| := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_sub_comm]
      exact centeredFrequency_mul_separation a happrox h (hblock u hu v hv h)
    · exact centeredFrequency_mul_separation a happrox h (hblock v hv u hu h)
  have hP := sum_geometricSums_of_absolute_separation (α := α) a.den_pos P N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_nonneg hu₀, abs_of_nonneg hv₀]
      exact hsep u huS v hvS hne)
  have hC := sum_geometricSums_of_absolute_separation (α := α) a.den_pos C N M hN₀
    (fun n hn => hN n (Finset.mem_filter.mp hn).1)
    (fun u hu v hv hne => by
      obtain ⟨huS, hu₀⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvS, hv₀⟩ := Finset.mem_filter.mp hv
      change _ ≤ abs (|f u| - |f v|)
      rw [abs_of_neg (lt_of_not_ge hu₀), abs_of_neg (lt_of_not_ge hv₀)]
      rw [show -f u - -f v = -(f u - f v) by ring, abs_neg]
      exact hsep u huS v hvS hne)
  have hsum := add_le_add hP hC
  dsimp only [P, C] at hsum
  rw [Finset.sum_filter_add_sum_filter_not] at hsum
  exact hsum.trans_eq (by ring)

/-- A short block of geometric sums costs two peak terms and a harmonic sum. -/
theorem sum_norm_unweightedSum_shortBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (N : ℕ) (M : ℕ → ℕ) (hM : ∀ n ∈ S, M n ≤ N)
    (hblock : ∀ u ∈ S, ∀ v ∈ S, u < v → 2 * (v - u) ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (N : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
  sum_norm_unweightedSum_shortBlock_of_bound a happrox S N M (by positivity)
    (fun n hn => (norm_unweightedSum_le_card _ _).trans (by exact_mod_cast hM n hn)) hblock

private theorem sum_reciprocal_le_one_add_log (q : ℕ) :
    (∑ j ∈ Finset.Icc 1 q, 1 / (j : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
  have h := harmonic_le_one_add_log q
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h

/-- Short blocks of positive multiples next to zero have no large peak term. -/
theorem sum_norm_unweightedSum_initialBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (M : ℕ → ℕ) (hsmall : ∀ n ∈ S, 0 < n ∧ 2 * n ≤ a.den) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      2 * (a.den : ℝ) * (2 + Real.log (a.den : ℝ)) := by
  have hq : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have hnorm (n : ℕ) (hn : n ∈ S) :
      ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖ ≤ (a.den : ℝ) := by
    obtain ⟨hp, hb⟩ := hsmall n hn
    have hgap := centeredFrequency_mul_separation a happrox hp (by simpa only [Nat.sub_zero] using hb)
    have hzero : centeredFrequency 0 = 0 := by simp [centeredFrequency]
    simp only [Nat.cast_zero, zero_mul, hzero, sub_zero] at hgap
    have hne : centeredFrequency ((n : ℝ) * α) ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hgap
      exact (not_lt_of_ge hgap) (by positivity)
    have hmain := (norm_unweightedSum_centered_le (M n) hne).trans (min_le_right _ _)
    refine hmain.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (a.den : ℝ))).1 hgap
    nlinarith only [h]
  have hblock (u : ℕ) (_ : u ∈ S) (v : ℕ) (hv : v ∈ S) (_ : u < v) :
      2 * (v - u) ≤ a.den :=
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hsmall v hv).2
  calc
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * ∑ j ∈ Finset.Icc 1 a.den, 1 / (j : ℝ) :=
      sum_norm_unweightedSum_shortBlock_of_bound a happrox S a.den M hq.le hnorm hblock
    _ ≤ 2 * (a.den : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)) := by
      gcongr
      exact sum_reciprocal_le_one_add_log a.den
    _ = _ := by ring

/-- Splitting an interval into blocks of half the denominator gives a uniform geometric-sum bound. -/
theorem sum_norm_unweightedSum_le_of_dirichlet {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (U N : ℕ) (M : ℕ → ℕ)
    (hU : ∀ n ∈ S, n ≤ U) (hM : ∀ n ∈ S, M n ≤ N) :
    (∑ n ∈ S, ‖unweightedSum (M n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((U / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let w := a.den / 2 + 1
  let B := Finset.range (U / w + 1)
  let g (n : ℕ) := n / w
  have hw : 0 < w := by dsimp [w]; omega
  have hmaps (n : ℕ) (hn : n ∈ S) : g n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hU n hn)))
  have hblock (b u v : ℕ) (hu : u ∈ S.filter (fun n => g n = b))
      (hv : v ∈ S.filter (fun n => g n = b)) (huv : u < v) : 2 * (v - u) ≤ a.den := by
    have he : u / w = v / w := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
    have hu' := Nat.mod_add_div u w
    have hv' := Nat.mod_add_div v w
    rw [he] at hu'
    have hrem := Nat.mod_lt v hw
    have hdiff : v - u ≤ w - 1 := by omega
    have hwidth : 2 * (w - 1) ≤ a.den := by dsimp [w]; omega
    exact (Nat.mul_le_mul_left 2 hdiff).trans hwidth
  have hharm := sum_reciprocal_le_one_add_log a.den
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _b ∈ B, (2 * (N : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ))) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      refine (sum_norm_unweightedSum_shortBlock_le a happrox _ N M
        (fun n hn => hM n (Finset.mem_filter.mp hn).1)
        (fun u hu v hv huv => hblock b u v hu hv huv)).trans ?_
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, w]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A dyadic block in a Type I sum has a uniform bound even when each prefix
length is chosen independently. -/
theorem sum_norm_unweightedSum_dyadicBlock_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T L : ℕ) (hL : 0 < L) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, L ≤ n ∧ n ≤ 2 * L) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      16 * ((T : ℝ) / (a.den : ℝ)) +
        (8 * (L : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ)) := by
  let q := a.den
  let w := q / 2 + 1
  let H := 1 + Real.log (q : ℝ)
  have hq : 0 < (q : ℝ) := by exact_mod_cast a.den_pos
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast a.den_pos)
  have hH : 0 ≤ H := by dsimp [H]; linarith
  by_cases hsmall : 4 * L ≤ q
  · have hs (n : ℕ) (hn : n ∈ S) : 0 < n ∧ 2 * n ≤ a.den := by
      obtain ⟨hnL, hnU⟩ := hS n hn
      exact ⟨hL.trans_le hnL, by change _ ≤ q; omega⟩
    calc
      _ ≤ 2 * (q : ℝ) * (2 + Real.log (q : ℝ)) :=
        sum_norm_unweightedSum_initialBlock_le a happrox S P hs
      _ ≤ 4 * (q : ℝ) * H := by dsimp [H]; nlinarith only [mul_nonneg hq.le hlog]
      _ ≤ _ := by
        change 4 * (q : ℝ) * H ≤ 16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        have h₁ : 0 ≤ (T : ℝ) / (q : ℝ) := by positivity
        have h₂ : 0 ≤ (L : ℝ) * H := by positivity
        nlinarith only [h₁, h₂]
  · have hP' (n : ℕ) (hn : n ∈ S) : P n ≤ T / L :=
      (hP n hn).trans (Nat.div_le_div_left (hS n hn).1 hL)
    have hraw := sum_norm_unweightedSum_le_of_dirichlet a happrox S (2 * L) (T / L) P
      (fun n hn => (hS n hn).2) hP'
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hnum : ((2 * L) / w) * q ≤ 4 * L := by
      calc
        _ ≤ ((2 * L) / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * (((2 * L) / w) * w) := by ring
        _ ≤ _ := by
          have h := Nat.div_mul_le_self (2 * L) w
          omega
    have hcount : (((2 * L) / w + 1 : ℕ) : ℝ) ≤ 4 * (L : ℝ) / (q : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
      exact (le_div_iff₀ hq).2 (by exact_mod_cast hnum)
    have hlen : ((T / L : ℕ) : ℝ) ≤ (T : ℝ) / (L : ℝ) :=
      (le_div_iff₀ hL').2 (by exact_mod_cast Nat.div_mul_le_self T L)
    have hpeak : 4 * (L : ℝ) / (q : ℝ) + 1 ≤ 8 * (L : ℝ) / (q : ℝ) := by
      have hlt : (q : ℝ) < 4 * (L : ℝ) := by exact_mod_cast lt_of_not_ge hsmall
      have hone := (le_div_iff₀ hq).2 (show (1 : ℝ) * (q : ℝ) ≤ 4 * (L : ℝ) by linarith)
      calc
        _ ≤ 4 * (L : ℝ) / (q : ℝ) + 4 * (L : ℝ) / (q : ℝ) := add_le_add le_rfl hone
        _ = _ := by ring
    change _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) at hraw
    calc
      _ ≤ (((2 * L) / w + 1 : ℕ) : ℝ) * (2 * ((T / L : ℕ) : ℝ) + 2 * (q : ℝ) * H) := hraw
      _ ≤ (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ)) + 2 * (q : ℝ) * H) := by
        gcongr
      _ = (4 * (L : ℝ) / (q : ℝ) + 1) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 2 * (q : ℝ)) * H := by
        field_simp; ring
      _ ≤ (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
            (8 * (L : ℝ) + 4 * (q : ℝ)) * H := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hpeak (by positivity)
        · apply mul_le_mul_of_nonneg_right _ hH
          linarith
      _ = _ := by
        change (8 * (L : ℝ) / (q : ℝ)) * (2 * ((T : ℝ) / (L : ℝ))) +
          (8 * (L : ℝ) + 4 * (q : ℝ)) * H =
          16 * ((T : ℝ) / (q : ℝ)) + (8 * (L : ℝ) + 4 * (q : ℝ)) * H
        field_simp; ring

/-- Summing the dyadic block estimate gives a Type I bound for arbitrary prefix lengths. -/
theorem sum_norm_unweightedSum_typeI_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) (P : ℕ → ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ D) (hP : ∀ n ∈ S, P n ≤ T / n) :
    (∑ n ∈ S, ‖unweightedSum (P n) (((n : ℝ) * α : ℝ) : Torus)‖) ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) *
        (16 * ((T : ℝ) / (a.den : ℝ)) +
          (8 * (D : ℝ) + 4 * (a.den : ℝ)) * (1 + Real.log (a.den : ℝ))) := by
  classical
  let B := Finset.range (Nat.log 2 D + 1)
  let H := 1 + Real.log (a.den : ℝ)
  let C := 16 * ((T : ℝ) / (a.den : ℝ)) + (8 * (D : ℝ) + 4 * (a.den : ℝ)) * H
  have hH : 0 ≤ H := by
    have h := Real.log_nonneg (show (1 : ℝ) ≤ a.den by exact_mod_cast a.den_pos)
    dsimp [H]
    linarith
  by_cases hD : D = 0
  · have hS₀ : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun n hn => by
      have := hS n hn
      omega
    rw [hS₀, Finset.sum_empty]
    positivity
  have hmaps (n : ℕ) (hn : n ∈ S) : Nat.log 2 n ∈ B :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS n hn).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc
    _ ≤ ∑ _k ∈ B, C := by
      apply Finset.sum_le_sum
      intro k hk
      let L := 2 ^ k
      have hL : 0 < L := by dsimp [L]; positivity
      have hLD : L ≤ D := by
        have hk' : k ≤ Nat.log 2 D := by
          have h := Finset.mem_range.mp hk
          omega
        exact (Nat.pow_le_pow_right (by decide) hk').trans (Nat.pow_log_le_self 2 hD)
      have hb (n : ℕ) (hn : n ∈ S.filter (fun n => Nat.log 2 n = k)) :
          L ≤ n ∧ n ≤ 2 * L := by
        obtain ⟨hnS, he⟩ := Finset.mem_filter.mp hn
        have h₁ := Nat.pow_log_le_self 2 (Nat.ne_of_gt (hS n hnS).1)
        have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
        rw [he] at h₁ h₂
        exact ⟨h₁, by rw [Nat.pow_succ, Nat.mul_comm] at h₂; exact h₂.le⟩
      refine (sum_norm_unweightedSum_dyadicBlock_le a happrox _ T L hL P hb
        (fun n hn => hP n (Finset.mem_filter.mp hn).1)).trans ?_
      change 16 * _ + (8 * (L : ℝ) + 4 * (a.den : ℝ)) * H ≤ C
      dsimp [C]
      gcongr
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, B, Finset.card_range, C, H]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def arithmeticExpSum (T : ℕ) (f : ArithmeticFunction ℝ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 T, (f n : ℂ) * fourier (n : ℤ) t

private theorem natSum_eq_trigSum (T : ℕ) (w : ℕ → ℝ) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 T, (w n : ℂ) * fourier (n : ℤ) t) =
      trigSum (Finset.Icc 1 (T : ℤ)) (fun n => w n.toNat) t := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hI : (Finset.Icc 1 T).map e = Finset.Icc (1 : ℤ) (T : ℤ) := by
    ext n
    constructor
    · intro hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hk
      change (k : ℤ) ∈ Finset.Icc 1 (T : ℤ)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hn
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
      refine Finset.mem_map.mpr ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change (n.toNat : ℤ) = n
      omega
  rw [trigSum, ← hI, Finset.sum_map]
  rfl

theorem arithmeticExpSum_vonMangoldt (T : ℕ) (t : Torus) :
    arithmeticExpSum T Λ t = mangoldtSum T t :=
  natSum_eq_trigSum T _ t

theorem unweightedSum_eq_natSum (T : ℕ) (t : Torus) :
    unweightedSum T t = ∑ n ∈ Finset.Icc 1 T, fourier (n : ℤ) t := by
  simpa only [Complex.ofReal_one, one_mul, unweightedSum] using
    (natSum_eq_trigSum T (fun _ => 1) t).symm

theorem arithmeticExpSum_add (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f + g) t = arithmeticExpSum T f t + arithmeticExpSum T g t := by
  simp only [arithmeticExpSum, ArithmeticFunction.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib]

theorem arithmeticExpSum_sub (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f - g) t = arithmeticExpSum T f t - arithmeticExpSum T g t := by
  have h (n : ℕ) : (f - g) n = f n - g n := rfl
  simp only [arithmeticExpSum, h, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib]

/-- Dirichlet convolution under a finite exponential sum becomes a sum over a hyperbola. -/
theorem arithmeticExpSum_mul (T : ℕ) (f g : ArithmeticFunction ℝ) (t : Torus) :
    arithmeticExpSum T (f * g) t =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) *
        ∑ e ∈ Finset.Icc 1 (T / d), (g e : ℂ) * fourier ((d : ℤ) * (e : ℤ)) t := by
  let S := (Finset.Icc 1 T).sigma (fun n => n.divisorsAntidiagonal)
  let R := (Finset.Icc 1 T).sigma (fun d => Finset.Icc 1 (T / d))
  let φ (p : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.2.1, p.2.2⟩
  have hS (p : Σ _ : ℕ, ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ T ∧ p.2.1 * p.2.2 = p.1 := by
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hl, hu, (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
  calc
    _ = ∑ p ∈ S, ((f p.2.1 : ℂ) * (g p.2.2 : ℂ)) * fourier (p.1 : ℤ) t := by
      dsimp only [arithmeticExpSum, S]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro n _
      simp only [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    _ = ∑ p ∈ R, ((f p.1 : ℂ) * (g p.2 : ℂ)) * fourier ((p.1 : ℤ) * (p.2 : ℤ)) t := by
      refine Finset.sum_bij (fun p _ => φ p) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hn, hT, heq⟩ := hS p hp
        have hprod : 0 < p.2.1 * p.2.2 := by rwa [heq]
        have hd := Nat.pos_of_mul_pos_right hprod
        have he := Nat.pos_of_mul_pos_left hprod
        have hdT : p.2.1 ≤ T := (Nat.le_mul_of_pos_right _ he).trans (heq ▸ hT)
        apply Finset.mem_sigma.mpr
        refine ⟨Finset.mem_Icc.mpr ⟨hd, hdT⟩, Finset.mem_Icc.mpr ⟨he, ?_⟩⟩
        apply (Nat.le_div_iff_mul_le hd).2
        change p.2.2 * p.2.1 ≤ T
        simpa only [mul_comm p.2.2 p.2.1, heq] using hT
      · intro p hp z hz he
        have hpair₁ := congrArg (fun s : Σ _ : ℕ, ℕ => s.1) he
        have hpair₂ := congrArg (fun s : Σ _ : ℕ, ℕ => s.2) he
        change p.2.1 = z.2.1 at hpair₁
        change p.2.2 = z.2.2 at hpair₂
        have hfirst : p.1 = z.1 := by
          rw [← (hS p hp).2.2, ← (hS z hz).2.2, hpair₁, hpair₂]
        exact Sigma.ext hfirst (heq_of_eq (Prod.ext hpair₁ hpair₂))
      · intro p hp
        obtain ⟨hd, he⟩ := Finset.mem_sigma.mp hp
        have hd₀ := (Finset.mem_Icc.mp hd).1
        obtain ⟨he₀, heT⟩ := Finset.mem_Icc.mp he
        have hprod : 0 < p.1 * p.2 := Nat.mul_pos hd₀ he₀
        have hT : p.1 * p.2 ≤ T := by
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hd₀).mp heT
        refine ⟨⟨p.1 * p.2, p.1, p.2⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Finset.mem_Icc.mpr ⟨hprod, hT⟩
        · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod.ne'⟩
      · intro p hp
        dsimp only [φ]
        rw [← Nat.cast_mul, (hS p hp).2.2]
    _ = _ := by
      dsimp only [R]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Truncate the support of an arithmetic function at a natural-number cutoff. -/
def vaughanCutoff (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

/-- The four sums in Vaughan's identity with their exact finite cutoffs. -/
theorem mangoldtSum_vaughan (T U V : ℕ) (t : Torus) :
    let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
    let v := vaughanCutoff V Λ
    mangoldtSum T t =
      arithmeticExpSum T v t +
      arithmeticExpSum T (u * ArithmeticFunction.log) t -
      arithmeticExpSum T (u * v * ζ) t +
      arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t := by
  intro u v
  rw [← arithmeticExpSum_vonMangoldt]
  have hv : Λ = v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ :=
    vaughan_identity U V
  calc
    _ = arithmeticExpSum T (v + u * ArithmeticFunction.log - u * v * ζ + (μ - u) * (Λ - v) * ζ) t :=
      congrArg (fun f => arithmeticExpSum T f t) hv
    _ = _ := by
      simp only [arithmeticExpSum_add, arithmeticExpSum_sub, mul_assoc]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle
open scoped ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def hyperbolaLinearAt (T : ℕ) (R : Finset ℕ) (b : ℕ → ℂ)
    (t : Torus) (m : ℕ) : ℂ :=
  ∑ n ∈ R, if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0

noncomputable def hyperbolaKernel (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) : ℂ :=
  ∑ m ∈ S with m * n ≤ T ∧ m * r ≤ T,
    fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t

private theorem norm_sum_weighted_sq_le {ι : Type*} (S : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖b i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖b i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (ha i hi) (norm_nonneg (b i))
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => ‖b i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa using h)

private theorem sum_hyperbolaNormSq_eq (T : ℕ) (S R : Finset ℕ) (b : ℕ → ℂ) (t : Torus) :
    (↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ R, ∑ r ∈ R, b n * conj (b r) * hyperbolaKernel T S t n r := by
  classical
  let c (m n : ℕ) : ℂ := if m * n ≤ T then b n * fourier ((m : ℤ) * (n : ℤ)) t else 0
  have hLin (m : ℕ) : hyperbolaLinearAt T R b t m = ∑ n ∈ R, c m n := rfl
  calc
    _ = ∑ m ∈ S, ∑ n ∈ R, ∑ r ∈ R, c m n * conj (c m r) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', hLin, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ n ∈ R, ∑ r ∈ R, ∑ m ∈ S, c m n * conj (c m r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      rw [hyperbolaKernel, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hn : m * n ≤ T <;> by_cases hr : m * r ≤ T
      · simp only [c, hn, hr, and_self, if_true, map_mul]
        have hf : fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t) =
            fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) t := by
          rw [← fourier_neg, ← fourier_add]
          apply congrArg (fun z : ℤ => fourier z t)
          ring
        calc
          _ = b n * conj (b r) *
              (fourier ((m : ℤ) * (n : ℤ)) t * conj (fourier ((m : ℤ) * (r : ℤ)) t)) := by ring
          _ = _ := by rw [hf]
      · simp [c, hn, hr]
      · simp [c, hn, hr]
      · simp [c, hn, hr]

/-- Cauchy–Schwarz reduces a weighted Type II sum to its geometric kernels. -/
theorem norm_hyperbolaBilinear_sq_le (T : ℕ) (S R : Finset ℕ) (a b : ℕ → ℂ)
    (t : Torus) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B) :
    ‖∑ m ∈ S, a m * hyperbolaLinearAt T R b t m‖ ^ 2 ≤
      (S.card : ℝ) * (B ^ 2 * ∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T S t n r‖) := by
  refine (norm_sum_weighted_sq_le S ha).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hnonneg : (0 : ℝ) ≤ ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ‖(↑(∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 : ℝ) : ℂ)‖ =
      ∑ m ∈ S, ‖hyperbolaLinearAt T R b t m‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [← he, sum_hyperbolaNormSq_eq]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun r hr => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hb n hn) (hb r hr) (norm_nonneg _) hB) (norm_nonneg _)

private theorem norm_Ioc_fourier_eq (L U : ℕ) (t : Torus) :
    ‖∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t‖ = ‖unweightedSum (U - L) t‖ := by
  have hindex :
      (∑ m ∈ Finset.Ioc L U, fourier (m : ℤ) t) =
        ∑ j ∈ Finset.Icc 1 ((U - L : ℕ) : ℤ), fourier ((L : ℤ) + j) t := by
    refine Finset.sum_bij (fun m _ => (m : ℤ) - (L : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmL, hmU⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m _ n _ h
      omega
    · intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      refine ⟨((L : ℤ) + j).toNat, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m _
      apply congrArg (fun z : ℤ => fourier z t)
      omega
  rw [hindex, norm_shiftedUnweightedSum_eq]

theorem norm_hyperbolaKernel_swap (T : ℕ) (S : Finset ℕ) (t : Torus) (n r : ℕ) :
    ‖hyperbolaKernel T S t n r‖ = ‖hyperbolaKernel T S t r n‖ := by
  have h : hyperbolaKernel T S t n r = conj (hyperbolaKernel T S t r n) := by
    unfold hyperbolaKernel
    have hfilter : S.filter (fun m => m * r ≤ T ∧ m * n ≤ T) =
        S.filter (fun m => m * n ≤ T ∧ m * r ≤ T) :=
      Finset.filter_congr fun _ _ => and_comm
    rw [hfilter, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← fourier_neg]
    apply congrArg (fun z : ℤ => fourier z t)
    ring
  rw [h, Complex.norm_conj]

/-- The product constraints cut out an interval, whose Fourier sum depends on the index gap. -/
theorem norm_hyperbolaKernel_Ioc_eq (T L U n r : ℕ) (hn : 0 < n)
    (hrn : r ≤ n) (α : ℝ) :
    ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖ =
      ‖unweightedSum (min U (T / n) - L) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus)‖ := by
  let V := min U (T / n)
  have hindex : (Finset.Ioc L U).filter (fun m => m * n ≤ T ∧ m * r ≤ T) =
      Finset.Ioc L V := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, V, le_min_iff, Nat.le_div_iff_mul_le hn]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.1⟩,
      fun h => ⟨⟨h.1, h.2.1⟩, h.2.2, (Nat.mul_le_mul_left m hrn).trans h.2.2⟩⟩
  dsimp only [hyperbolaKernel]
  rw [hindex]
  have hphase (m : ℕ) : fourier ((m : ℤ) * ((n : ℤ) - (r : ℤ))) (α : Torus) =
      fourier (m : ℤ) ((((n - r : ℕ) : ℝ) * α : ℝ) : Torus) := by
    rw [fourier_coe_apply, fourier_coe_apply]
    push_cast [Nat.cast_sub hrn]
    apply congrArg Complex.exp
    ring
  simp_rw [hphase]
  exact norm_Ioc_fourier_eq L V _

/-- Summing the kernels with one fixed index reduces to two sums of geometric progressions. -/
theorem sum_norm_hyperbolaKernel_left_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T L U M n : ℕ) (R : Finset ℕ) (hn : 0 < n) (hnM : n ≤ M)
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ M) :
    (∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      2 * (((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
        (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))) := by
  let P := R.filter (fun r => r ≤ n)
  let Q := R.filter (fun r => ¬ r ≤ n)
  let gap₁ (r : ℕ) := n - r
  let gap₂ (r : ℕ) := r - n
  let len (r : ℕ) := min U (T / r) - L
  let value (r d : ℕ) := ‖unweightedSum (len r) ((((d : ℝ) * α : ℝ) : Torus))‖
  let K := ((M / (a.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a.den : ℝ) * (1 + Real.log (a.den : ℝ)))
  have hlen (r : ℕ) : len r ≤ U - L := Nat.sub_le_sub_right (min_le_left _ _) _
  have hinj₁ : Set.InjOn gap₁ ↑P := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change n - x = n - y at he
    omega
  have hinj₂ : Set.InjOn gap₂ ↑Q := by
    intro x hx y hy he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change x - n = y - n at he
    omega
  have hcap₁ (d : ℕ) (hd : d ∈ P.image gap₁) : d ≤ M := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans hnM
  have hcap₂ (d : ℕ) (hd : d ∈ Q.image gap₂) : d ≤ M := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact (Nat.sub_le _ _).trans (hR r (Finset.mem_filter.mp hr).1).2
  have hP : (∑ r ∈ P, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ P, value n (gap₁ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        exact norm_hyperbolaKernel_Ioc_eq T L U n r hn (Finset.mem_filter.mp hr).2 α
      _ = ∑ d ∈ P.image gap₁, value n d := (Finset.sum_image hinj₁).symm
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (P.image gap₁) M (U - L)
        (fun _ => len n) hcap₁ (fun _ _ => hlen n)
  have hQ : (∑ r ∈ Q, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤ K := by
    calc
      _ = ∑ r ∈ Q, value (n + gap₂ r) (gap₂ r) := by
        refine Finset.sum_congr rfl (fun r hr => ?_)
        obtain ⟨hrR, hrn⟩ := Finset.mem_filter.mp hr
        have he : n + gap₂ r = r := by dsimp [gap₂]; omega
        rw [he, norm_hyperbolaKernel_swap]
        exact norm_hyperbolaKernel_Ioc_eq T L U r n (hR r hrR).1 (by omega) α
      _ = ∑ d ∈ Q.image gap₂, value (n + d) d := by rw [Finset.sum_image hinj₂]
      _ ≤ K := sum_norm_unweightedSum_le_of_dirichlet a happrox (Q.image gap₂) M (U - L)
        (fun d => len (n + d)) hcap₂ (fun d _ => hlen (n + d))
  have h := add_le_add hP hQ
  dsimp only [P, Q] at h
  rw [Finset.sum_filter_add_sum_filter_not] at h
  exact h.trans_eq (by change K + K = 2 * K; ring)

/-- A quantitative Type II estimate for a block of the first variable. -/
theorem norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T L U M : ℕ) (R : Finset ℕ) (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L U, ‖a m‖ ≤ 1) (hb : ∀ n ∈ R, ‖b n‖ ≤ B)
    (hR : ∀ n ∈ R, 0 < n ∧ n ≤ M) :
    ‖∑ m ∈ Finset.Ioc L U, a m * hyperbolaLinearAt T R b (α : Torus) m‖ ^ 2 ≤
      ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) *
        (2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
          (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))) := by
  let H := 2 * (((M / (a₀.den / 2 + 1) + 1 : ℕ) : ℝ) *
    (2 * ((U - L : ℕ) : ℝ) + 2 * (a₀.den : ℝ) * (1 + Real.log (a₀.den : ℝ))))
  have hsum : (∑ n ∈ R, ∑ r ∈ R, ‖hyperbolaKernel T (Finset.Ioc L U) (α : Torus) n r‖) ≤
      (R.card : ℝ) * H := by
    calc
      _ ≤ ∑ _n ∈ R, H := Finset.sum_le_sum fun n hn =>
        sum_norm_hyperbolaKernel_left_le a₀ happrox T L U M n R (hR n hn).1 (hR n hn).2 hR
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  refine (norm_hyperbolaBilinear_sq_le T (Finset.Ioc L U) R a b (α : Torus) hB ha hb).trans ?_
  rw [Nat.card_Ioc]
  calc
    _ ≤ ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) := by gcongr
    _ = _ := by
      change ((U - L : ℕ) : ℝ) * (B ^ 2 * ((R.card : ℝ) * H)) =
        ((U - L : ℕ) : ℝ) * B ^ 2 * (R.card : ℝ) * H
      ring

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIIBlockBound (T U V q : ℕ) (B : ℝ) : ℝ :=
  8 * (T : ℝ) * B ^ 2 *
    (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem cast_nat_div_le (T n : ℕ) (hn : 0 < n) :
    ((T / n : ℕ) : ℝ) ≤ (T : ℝ) / (n : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn)).2 (by exact_mod_cast Nat.div_mul_le_self T n)

/-- Type II on a short interval, with the bounds imposed by the two Vaughan cutoffs. -/
theorem norm_typeII_block_sq_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V L P : ℕ) (hU : 0 < U) (hV : 0 < V) (hUL : U ≤ L)
    (hP : P ≤ T / (V + 1)) (hspan : P - L ≤ 2 * L)
    (a b : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ m ∈ Finset.Ioc L P, ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Finset.Ioc V (T / L), ‖b n‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc L P, a m * hyperbolaLinearAt T (Finset.Ioc V (T / L)) b (α : Torus) m‖ ^ 2 ≤
      typeIIBlockBound T U V a₀.den B := by
  let q := a₀.den
  let w := q / 2 + 1
  let M := T / L
  let S := P - L
  let H := 1 + Real.log (q : ℝ)
  let R := Finset.Ioc V M
  have hL : 0 < L := hU.trans_le hUL
  have hq : 0 < (q : ℝ) := by exact_mod_cast a₀.den_pos
  have hH : 0 ≤ H := by
    dsimp [H]
    have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast a₀.den_pos)
    linarith
  have hR (n : ℕ) (hn : n ∈ R) : 0 < n ∧ n ≤ M := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
    exact ⟨hV.trans hl, hu⟩
  have hraw := norm_hyperbolaBilinear_Ioc_sq_le_of_dirichlet a₀ happrox T L P M R a b hB ha hb hR
  have hRC : (R.card : ℝ) ≤ M := by
    rw [show R.card = M - V by exact Nat.card_Ioc V M]
    exact_mod_cast Nat.sub_le M V
  have hSM : (S : ℝ) * (M : ℝ) ≤ 2 * (T : ℝ) := by
    have hNat : S * M ≤ 2 * T := by
      calc
        _ ≤ (2 * L) * M := Nat.mul_le_mul_right _ hspan
        _ = 2 * (M * L) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T L)
    exact_mod_cast hNat
  have hS : (S : ℝ) ≤ (T : ℝ) / (V : ℝ) := by
    have hNat : S ≤ T / V :=
      ((Nat.sub_le P L).trans hP).trans (Nat.div_le_div_left (Nat.le_succ V) hV)
    exact (show (S : ℝ) ≤ ((T / V : ℕ) : ℝ) by exact_mod_cast hNat).trans (cast_nat_div_le T V hV)
  have hM : (M : ℝ) ≤ (T : ℝ) / (U : ℝ) :=
    (show (M : ℝ) ≤ ((T / U : ℕ) : ℝ) by exact_mod_cast Nat.div_le_div_left hUL hU).trans
      (cast_nat_div_le T U hU)
  have hcount : (((M / w + 1 : ℕ) : ℝ)) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    gcongr
    refine (le_div_iff₀ hq).2 ?_
    have hwidth : q ≤ 2 * w := by dsimp [w]; omega
    have hn : (M / w) * q ≤ 2 * M := by
      calc
        _ ≤ (M / w) * (2 * w) := Nat.mul_le_mul_left _ hwidth
        _ = 2 * ((M / w) * w) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self M w)
    exact_mod_cast hn
  have hfactor : 2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) ≤
      4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
        (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H) := by
    calc
      _ ≤ 2 * ((2 * (M : ℝ) / (q : ℝ) + 1) * (2 * (S : ℝ) + 2 * (q : ℝ) * H)) := by gcongr
      _ = 4 * (2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) + (S : ℝ) + (2 * (M : ℝ) + (q : ℝ)) * H) := by
        field_simp
        ring
      _ ≤ _ := by
        have ht : 2 * ((S : ℝ) * (M : ℝ)) / (q : ℝ) ≤ 4 * ((T : ℝ) / (q : ℝ)) := by
          calc
            _ ≤ 2 * (2 * (T : ℝ)) / (q : ℝ) := by gcongr
            _ = _ := by ring
        gcongr
  have houter : (S : ℝ) * B ^ 2 * (R.card : ℝ) ≤ 2 * (T : ℝ) * B ^ 2 := by
    calc
      _ ≤ (S : ℝ) * B ^ 2 * (M : ℝ) := by gcongr
      _ = ((S : ℝ) * (M : ℝ)) * B ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine hraw.trans ?_
  change (S : ℝ) * B ^ 2 * (R.card : ℝ) *
      (2 * ((((M / w + 1 : ℕ) : ℝ)) * (2 * (S : ℝ) + 2 * (q : ℝ) * H))) ≤ _
  calc
    _ ≤ (2 * (T : ℝ) * B ^ 2) * (4 * (4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (V : ℝ) +
      (2 * ((T : ℝ) / (U : ℝ)) + (q : ℝ)) * H)) := by gcongr
    _ = _ := by dsimp [typeIIBlockBound, H, q]; ring

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    vaughanCutoff U f n = if n ≤ U then f n else 0 := rfl

theorem sub_vaughanCutoff_apply (U : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f - vaughanCutoff U f) n = if n ≤ U then 0 else f n := by
  change f n - (if n ≤ U then f n else 0) = _
  split <;> simp

private theorem abs_real_moebius_le_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem abs_cutoff_moebius_le_one (U n : ℕ) :
    |vaughanCutoff U (μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [vaughanCutoff_apply]
  split
  · exact abs_real_moebius_le_one n
  · simp

theorem abs_sub_cutoff_moebius_le_one (U n : ℕ) :
    |((μ : ArithmeticFunction ℝ) - vaughanCutoff U μ) n| ≤ 1 := by
  rw [sub_vaughanCutoff_apply]
  split
  · simp
  · exact abs_real_moebius_le_one n

theorem cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ vaughanCutoff V Λ n ∧ vaughanCutoff V Λ n ≤ Λ n := by
  rw [vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem sub_cutoff_vonMangoldt_bounds (V n : ℕ) :
    0 ≤ (Λ - vaughanCutoff V Λ) n ∧ (Λ - vaughanCutoff V Λ) n ≤ Λ n := by
  rw [sub_vaughanCutoff_apply]
  split <;> simp [ArithmeticFunction.vonMangoldt_nonneg]

theorem cutoff_moebius_mul_vonMangoldt_support (U V n : ℕ) (hn : U * V < n) :
    (vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases hu : p.1 ≤ U
  · have hv : ¬p.2 ≤ V := by
      intro hv
      have h := Nat.mul_le_mul hu hv
      omega
    simp only [vaughanCutoff_apply V, if_neg hv, mul_zero]
  · simp only [vaughanCutoff_apply U, if_neg hu, zero_mul]

theorem abs_cutoff_moebius_mul_vonMangoldt_le (U V n : ℕ) :
    |(vaughanCutoff U (μ : ArithmeticFunction ℝ) * vaughanCutoff V Λ) n| ≤
      Real.log (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖vaughanCutoff U (μ : ArithmeticFunction ℝ) p.1 *
        vaughanCutoff V Λ p.2‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, Λ p.2 := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hv := cutoff_vonMangoldt_bounds V p.2
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv.1]
      simpa only [one_mul] using
        (mul_le_mul (abs_cutoff_moebius_le_one U p.1) hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 1))
    _ = Real.log (n : ℝ) := by
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d => Λ d), ArithmeticFunction.vonMangoldt_sum]

theorem sub_cutoff_vonMangoldt_mul_zeta_bounds (V n : ℕ) :
    0 ≤ ((Λ - vaughanCutoff V Λ) * ζ) n ∧
      ((Λ - vaughanCutoff V Λ) * ζ) n ≤ Real.log (n : ℝ) := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, ← ArithmeticFunction.vonMangoldt_sum]
  exact ⟨Finset.sum_nonneg fun d _ => (sub_cutoff_vonMangoldt_bounds V d).1,
    Finset.sum_le_sum fun d _ => (sub_cutoff_vonMangoldt_bounds V d).2⟩

theorem sub_cutoff_vonMangoldt_mul_zeta_support (V n : ℕ) (hn : n ≤ V) :
    ((Λ - vaughanCutoff V Λ) * ζ) n = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨hdiv, hn₀⟩ := Nat.mem_divisors.mp hd
  have hdV := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn₀) hdiv).trans hn
  rw [sub_vaughanCutoff_apply, if_pos hdV]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem inner_eq_hyperbola (T V L m : ℕ) (hL : 0 < L) (hm : L < m)
    (g : ArithmeticFunction ℝ) (hg : ∀ n ≤ V, g n = 0) (t : Torus) :
    (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t) =
      hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) t m := by
  let S := Finset.Ioc V (T / m)
  let R := Finset.Ioc V (T / L)
  let a (n : ℕ) := (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) t
  have h₁ : (∑ n ∈ S, a n) = ∑ n ∈ Finset.Icc 1 (T / m), a n := by
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.zero_lt_of_lt hl, hu⟩
    · have hnV : n ≤ V := by
        have hu := (Finset.mem_Icc.mp hn).2
        by_contra! hl
        exact hmiss (Finset.mem_Ioc.mpr ⟨hl, hu⟩)
      simp [a, hg n hnV]
  have h₂ : R.filter (fun n => m * n ≤ T) = S := by
    have hm₀ := hL.trans hm
    have hq := Nat.div_le_div_left hm.le hL (a := T)
    ext n
    simp only [S, R, Finset.mem_filter, Finset.mem_Ioc]
    rw [mul_comm m n, ← Nat.le_div_iff_mul_le hm₀]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hq⟩, h.2⟩⟩
  change (∑ n ∈ Finset.Icc 1 (T / m), a n) = ∑ n ∈ R, if m * n ≤ T then a n else 0
  rw [← Finset.sum_filter, h₂, h₁]

/-- Finite Type II estimate summed over dyadic intervals of the outside variable. -/
theorem norm_arithmeticExpSum_mul_typeII_le {α : ℝ} (a₀ : ℚ)
    (happrox : |α - (a₀ : ℝ)| ≤ 1 / (a₀.den : ℝ) ^ 2)
    (T U V : ℕ) (hU : 0 < U) (hV : 0 < V) (f g : ArithmeticFunction ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n ≤ T, |g n| ≤ B)
    (hfs : ∀ n ≤ U, f n = 0) (hgs : ∀ n ≤ V, g n = 0) :
    ‖arithmeticExpSum T (f * g) (α : Torus)‖ ≤
      ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
        Real.sqrt (typeIIBlockBound T U V a₀.den B) := by
  let E := T / (V + 1)
  let S := Finset.Ioc U E
  let D := Finset.range (Nat.log 2 E + 1)
  let F (m : ℕ) := (f m : ℂ) * ∑ n ∈ Finset.Icc 1 (T / m),
    (g n : ℂ) * fourier ((m : ℤ) * (n : ℤ)) (α : Torus)
  have hfull : arithmeticExpSum T (f * g) (α : Torus) = ∑ m ∈ Finset.Icc 1 T, F m :=
    arithmeticExpSum_mul T f g _
  have hcut : (∑ m ∈ S, F m) = ∑ m ∈ Finset.Icc 1 T, F m := by
    refine Finset.sum_subset (fun m hm => ?_) (fun m hm hmiss => ?_)
    · obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hm
      exact Finset.mem_Icc.mpr ⟨hU.trans hl, hu.trans (Nat.div_le_self _ _)⟩
    · by_cases hmu : m ≤ U
      · simp [F, hfs m hmu]
      · have hmE : E < m := by
          by_contra! hmE
          exact hmiss (Finset.mem_Ioc.mpr ⟨lt_of_not_ge hmu, hmE⟩)
        have hm₀ := (Finset.mem_Icc.mp hm).1
        have hmul : T < m * (V + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos V)).mp hmE
        have hdiv : T / m < V + 1 :=
          (Nat.div_lt_iff_lt_mul hm₀).mpr (by simpa only [mul_comm] using hmul)
        have hzero : (∑ n ∈ Finset.Icc 1 (T / m), (g n : ℂ) *
            fourier ((m : ℤ) * (n : ℤ)) (α : Torus)) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn' : n ≤ V := (Finset.mem_Icc.mp hn).2.trans (Nat.le_of_lt_succ hdiv)
          simp [hgs n hn']
        simp only [F, hzero, mul_zero]
  rw [hfull, ← hcut]
  have hmaps (m : ℕ) (hm : m ∈ S) : Nat.log 2 m ∈ D :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.mem_Ioc.mp hm).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans ?_
  let C := Real.sqrt (typeIIBlockBound T U V a₀.den B)
  calc
    _ ≤ ∑ _k ∈ D, C := by
      refine Finset.sum_le_sum fun k _ => ?_
      let L := max U (2 ^ k - 1)
      let P := min E (2 ^ (k + 1) - 1)
      have hUL : U ≤ L := le_max_left _ _
      have hL := hU.trans_le hUL
      have hP : P ≤ E := min_le_left _ _
      have hspan : P - L ≤ 2 * L := by
        have hPow : 0 < 2 ^ k := by positivity
        have h₂ : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
        have hPl : P ≤ 2 ^ (k + 1) - 1 := min_le_right _ _
        have hLl : 2 ^ k - 1 ≤ L := le_max_right _ _
        omega
      have hblock : S.filter (fun m => Nat.log 2 m = k) = Finset.Ioc L P := by
        ext m
        simp only [S, Finset.mem_filter, Finset.mem_Ioc, L, P, max_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨hmU, hmE⟩, hlog⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have h := (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mp hlog
          have hpow : 0 < 2 ^ k := by positivity
          omega
        · rintro ⟨⟨hmU, hmlo⟩, hmE, hmhi⟩
          have hmn : m ≠ 0 := (hU.trans hmU).ne'
          have hpow : 0 < 2 ^ (k + 1) := by positivity
          exact ⟨⟨hmU, hmE⟩, (Nat.log_eq_iff (Or.inr ⟨by decide, hmn⟩)).mpr ⟨by omega, by omega⟩⟩
      rw [hblock]
      have heq : (∑ m ∈ Finset.Ioc L P, F m) = ∑ m ∈ Finset.Ioc L P,
          (f m : ℂ) * hyperbolaLinearAt T (Finset.Ioc V (T / L)) (fun n => (g n : ℂ)) (α : Torus) m := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [F, inner_eq_hyperbola T V L m hL (Finset.mem_Ioc.mp hm).1 g hgs]
      rw [heq]
      refine le_trans (le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm) (Real.sqrt_le_sqrt ?_)
      refine norm_typeII_block_sq_le a₀ happrox T U V L P hU hV hUL hP hspan
        (fun m => (f m : ℂ)) (fun n => (g n : ℂ)) hB ?_ ?_
      · intro m _
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hf m
      · intro n hn
        simpa only [Complex.norm_real, Real.norm_eq_abs] using
          hg n ((Finset.mem_Ioc.mp hn).2.trans (Nat.div_le_self _ _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, D, Finset.card_range, E, C]

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem sum_Icc_one_eq_range {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → R) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (i + 1) := by
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n hn m hm he
    have hl := (Finset.mem_Icc.mp hn).1
    have hl' := (Finset.mem_Icc.mp hm).1
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]

noncomputable def logExpSum (N : ℕ) (t : Torus) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * fourier (n : ℤ) t

private theorem log_increment_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, (Real.log (((i + 1 + 1 : ℕ) : ℝ)) -
      Real.log (((i + 1 : ℕ) : ℝ)))) = Real.log (((N + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change Real.log (((N + 1 : ℕ) : ℝ)) +
      (Real.log (((N + 1 + 1 : ℕ) : ℝ)) - Real.log (((N + 1 : ℕ) : ℝ))) =
        Real.log (((N + 1 + 1 : ℕ) : ℝ))
    ring

/-- Monotone logarithmic weights cost at most twice the logarithm times the largest prefix. -/
theorem norm_logExpSum_le_of_prefix (N : ℕ) (t : Torus) {W : ℝ}
    (hprefix : ∀ n ≤ N, ‖unweightedSum n t‖ ≤ W) :
    ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * W := by
  by_cases hN : N = 0
  · subst N
    simp [logExpSum]
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  let f (i : ℕ) : ℂ := (Real.log (((i + 1 : ℕ) : ℝ)) : ℂ)
  let g (i : ℕ) : ℂ := fourier ((i + 1 : ℕ) : ℤ) t
  let F (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, g i
  let a (i : ℕ) : ℝ := Real.log (((i + 1 + 1 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))
  have hF (n : ℕ) : F n = unweightedSum n t := by
    rw [unweightedSum_eq_natSum, sum_Icc_one_eq_range]
  have hLast : ‖f (N - 1)‖ = Real.log (N : ℝ) := by
    simp only [f, Nat.sub_add_cancel hpos, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpos))
  have hinc (i : ℕ) : ‖f (i + 1) - f i‖ = a i := by
    dsimp only [f, a]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply abs_of_nonneg
    apply sub_nonneg.mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (i + 1))
  have habel : logExpSum N t = f (N - 1) * F N -
      ∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1) := by
    rw [logExpSum, sum_Icc_one_eq_range]
    simpa only [f, g, F, smul_eq_mul] using Finset.sum_range_by_parts f g N
  rw [habel]
  calc
    _ ≤ ‖f (N - 1) * F N‖ +
          ‖∑ i ∈ Finset.range (N - 1), (f (i + 1) - f i) * F (i + 1)‖ := norm_sub_le _ _
    _ ≤ Real.log (N : ℝ) * W + ∑ i ∈ Finset.range (N - 1), a i * W := by
      apply add_le_add
      · rw [norm_mul, hLast, hF]
        exact mul_le_mul_of_nonneg_left (hprefix N le_rfl) (Real.log_nonneg (by exact_mod_cast hpos))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' : i + 1 ≤ N := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul, hF, ← hinc]
        exact mul_le_mul_of_nonneg_left (hprefix _ hi') (norm_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, log_increment_sum, Nat.sub_add_cancel hpos]
      ring

theorem exists_prefix_for_logExpSum (N : ℕ) (t : Torus) :
    ∃ p ≤ N, ‖logExpSum N t‖ ≤ 2 * Real.log (N : ℝ) * ‖unweightedSum p t‖ := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.Icc 0 N)
    (fun j => ‖unweightedSum j t‖) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩
  refine ⟨i, (Finset.mem_Icc.mp hi).2, norm_logExpSum_le_of_prefix N t ?_⟩
  exact fun p hp => hmax p (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp⟩)

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle
open scoped ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def typeIBound (T D q : ℕ) : ℝ :=
  ((Nat.log 2 D + 1 : ℕ) : ℝ) *
    (16 * ((T : ℝ) / (q : ℝ)) +
      (8 * (D : ℝ) + 4 * (q : ℝ)) * (1 + Real.log (q : ℝ)))

private theorem fourier_mul_frequency (d n : ℕ) (α : ℝ) :
    fourier ((d : ℤ) * (n : ℤ)) (α : Torus) =
      fourier (n : ℤ) (((d : ℝ) * α : ℝ) : Torus) := by
  rw [fourier_coe_apply, fourier_coe_apply]
  push_cast
  apply congrArg Complex.exp
  ring

/-- A Type I estimate when each inner sum is controlled by one unweighted prefix. -/
private theorem norm_sum_le_typeIBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (S : Finset ℕ) (T D : ℕ) {C : ℝ} (hC : 0 ≤ C) (F : ℕ → ℂ)
    (hS : ∀ d ∈ S, 0 < d ∧ d ≤ D)
    (hF : ∀ d : ℕ, ∃ p ≤ T / d,
      ‖F d‖ ≤ C * ‖unweightedSum p (((d : ℝ) * α : ℝ) : Torus)‖) :
    ‖∑ d ∈ S, F d‖ ≤ C * typeIBound T D a.den := by
  choose P hP hbound using hF
  calc
    _ ≤ ∑ d ∈ S, ‖F d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ S, C * ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      Finset.sum_le_sum fun d _ => hbound d
    _ = C * ∑ d ∈ S, ‖unweightedSum (P d) (((d : ℝ) * α : ℝ) : Torus)‖ :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_norm_unweightedSum_typeI_le a happrox S T D P hS (fun d _ => hP d)) hC

private theorem sum_Icc_mul_cutoff (T D : ℕ) (f g : ℕ → ℂ)
    (hD : ∀ n, D < n → f n = 0) :
    (∑ d ∈ Finset.Icc 1 (min T D), f d * g d) = ∑ d ∈ Finset.Icc 1 T, f d * g d := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) ?_
  intro d hd hmiss
  simp only [Finset.mem_Icc, le_min_iff, not_and] at hmiss
  obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
  rw [hD d (lt_of_not_ge (hmiss hdlo hdhi)), zero_mul]

/-- The logarithmically weighted Type I term, with arbitrary outer coefficients. -/
theorem norm_arithmeticExpSum_mul_log_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n, |f n| ≤ A) (hD : ∀ n, D < n → f n = 0) (hT : 0 < T) :
    ‖arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus)‖ ≤
      (2 * A * Real.log (T : ℝ)) * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let F (d : ℕ) := (f d : ℂ) * logExpSum (T / d) (((d : ℝ) * α : ℝ) : Torus)
  have hfull : arithmeticExpSum T (f * ArithmeticFunction.log) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, F d := by
    rw [arithmeticExpSum_mul]
    simp only [F, logExpSum, ArithmeticFunction.log_apply, fourier_mul_frequency]
  have heq : (∑ d ∈ S, F d) = ∑ d ∈ Finset.Icc 1 T, F d :=
    sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])
  rw [hfull, ← heq]
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
  apply norm_sum_le_typeIBound a happrox S T D (by positivity) F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    let t : Torus := (((d : ℝ) * α : ℝ) : Torus)
    obtain ⟨p, hp, hmax⟩ := exists_prefix_for_logExpSum (T / d) t
    refine ⟨p, hp, ?_⟩
    have hlog : Real.log ((T / d : ℕ) : ℝ) ≤ Real.log (T : ℝ) := by
      by_cases hq : T / d = 0
      · simpa [hq] using hlogT
      · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq)
          (by exact_mod_cast Nat.div_le_self T d)
    change ‖(f d : ℂ) * logExpSum (T / d) t‖ ≤
      2 * A * Real.log (T : ℝ) * ‖unweightedSum p t‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ A * (2 * Real.log ((T / d : ℕ) : ℝ) * ‖unweightedSum p t‖) := by
        gcongr
        exact hf d
      _ ≤ A * (2 * Real.log (T : ℝ) * ‖unweightedSum p t‖) := by gcongr
      _ = _ := by ring

/-- The Type I term with constant inner weights on the positive integers. -/
theorem norm_arithmeticExpSum_mul_zeta_le {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T D : ℕ) (f : ArithmeticFunction ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n ∈ Finset.Icc 1 (min T D), |f n| ≤ A)
    (hD : ∀ n, D < n → f n = 0) :
    ‖arithmeticExpSum T (f * ζ) (α : Torus)‖ ≤ A * typeIBound T D a.den := by
  let S := Finset.Icc 1 (min T D)
  let t (d : ℕ) : Torus := (((d : ℝ) * α : ℝ) : Torus)
  let F (d : ℕ) : ℂ := if d ∈ S then (f d : ℂ) * unweightedSum (T / d) (t d) else 0
  have hfull : arithmeticExpSum T (f * ζ) (α : Torus) =
      ∑ d ∈ Finset.Icc 1 T, (f d : ℂ) * unweightedSum (T / d) (t d) := by
    rw [arithmeticExpSum_mul]
    refine Finset.sum_congr rfl fun d _ => congrArg ((f d : ℂ) * ·) ?_
    rw [unweightedSum_eq_natSum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn₀ : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hn₀]
    simpa only [Nat.cast_one, Complex.ofReal_one, one_mul] using fourier_mul_frequency d n α
  rw [hfull, ← sum_Icc_mul_cutoff T D (fun d => (f d : ℂ)) _ (fun d hd => by simp [hD d hd])]
  have heq : (∑ d ∈ Finset.Icc 1 (min T D), (f d : ℂ) * unweightedSum (T / d) (t d)) =
      ∑ d ∈ S, F d := Finset.sum_congr rfl fun d hd => (if_pos hd).symm
  rw [heq]
  apply norm_sum_le_typeIBound a happrox S T D hA F
  · intro d hd
    obtain ⟨hdlo, hdhi⟩ := Finset.mem_Icc.mp hd
    exact ⟨hdlo, hdhi.trans (min_le_right _ _)⟩
  · intro d
    refine ⟨T / d, le_rfl, ?_⟩
    by_cases hd : d ∈ S
    · dsimp only [F]
      rw [if_pos hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hf d hd) (norm_nonneg _)
    · simpa only [F, if_neg hd, norm_zero] using mul_nonneg hA (norm_nonneg (unweightedSum (T / d) (t d)))

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_mangoldtCutoff_le (T V : ℕ) (hT : 0 < T) (t : Torus) :
    ‖arithmeticExpSum T (vaughanCutoff V Λ) t‖ ≤ (V : ℝ) * Real.log (T : ℝ) := by
  let S := Finset.Icc 1 (min T V)
  let A (n : ℕ) := (vaughanCutoff V Λ n : ℂ) * fourier (n : ℤ) t
  have hs : (∑ n ∈ S, A n) = ∑ n ∈ Finset.Icc 1 T, A n := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun n hn hmiss => ?_)
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    have hnV : V < n := by
      by_contra! h
      exact hmiss (Finset.mem_Icc.mpr ⟨hnl, le_min hnu h⟩)
    simp [A, vaughanCutoff_apply, if_neg hnV.not_ge]
  change ‖∑ n ∈ Finset.Icc 1 T, A n‖ ≤ _
  rw [← hs]
  calc
    _ ≤ ∑ n ∈ S, ‖A n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log (T : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
      have hF : ‖fourier (n : ℤ) t‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      dsimp only [A]
      rw [norm_mul, hF, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_vonMangoldt_bounds V n).1]
      exact (cutoff_vonMangoldt_bounds V n).2.trans
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T V))))
    _ = (S.card : ℝ) * Real.log (T : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hc : S.card ≤ V := by simpa only [S, Nat.card_Icc, Nat.add_sub_cancel] using min_le_right T V
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.log_nonneg (by exact_mod_cast hT))

noncomputable def vaughanMinorArcBound (T U V q : ℕ) : ℝ :=
  (V : ℝ) * Real.log (T : ℝ) +
    (2 * Real.log (T : ℝ)) * typeIBound T U q +
    Real.log (T : ℝ) * typeIBound T (U * V) q +
    ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V q (Real.log (T : ℝ)))

/-- Vaughan's identity and the Type I and II estimates give a finite minor-arc bound. -/
theorem norm_mangoldtSum_le_vaughanMinorArcBound {α : ℝ} (a : ℚ)
    (happrox : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2)
    (T U V : ℕ) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V) :
    ‖mangoldtSum T (α : Torus)‖ ≤ vaughanMinorArcBound T U V a.den := by
  let u := vaughanCutoff U (μ : ArithmeticFunction ℝ)
  let v := vaughanCutoff V Λ
  let t : Torus := (α : Torus)
  let L := Real.log (T : ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hT)
  let S := arithmeticExpSum T v t
  let I₁ := arithmeticExpSum T (u * ArithmeticFunction.log) t
  let I₂ := arithmeticExpSum T (u * v * ζ) t
  let II := arithmeticExpSum T ((μ - u) * ((Λ - v) * ζ)) t
  have heq : mangoldtSum T t = S + I₁ - I₂ + II := mangoldtSum_vaughan T U V t
  have h₀ : ‖S‖ ≤ (V : ℝ) * L := norm_mangoldtCutoff_le T V hT t
  have h₁ : ‖I₁‖ ≤ (2 * L) * typeIBound T U a.den := by
    simpa only [mul_one] using norm_arithmeticExpSum_mul_log_le a happrox T U u zero_le_one
      (abs_cutoff_moebius_le_one U) (fun n hn => by simp [u, vaughanCutoff_apply, if_neg hn.not_ge]) hT
  have h₂ : ‖I₂‖ ≤ L * typeIBound T (U * V) a.den := by
    refine norm_arithmeticExpSum_mul_zeta_le a happrox T (U * V) (u * v) hL ?_
      (cutoff_moebius_mul_vonMangoldt_support U V)
    intro n hn
    obtain ⟨hnl, hnu⟩ := Finset.mem_Icc.mp hn
    exact (abs_cutoff_moebius_mul_vonMangoldt_le U V n).trans
      (Real.log_le_log (by exact_mod_cast hnl) (by exact_mod_cast hnu.trans (min_le_left T (U * V))))
  have h₃ : ‖II‖ ≤ ((Nat.log 2 (T / (V + 1)) + 1 : ℕ) : ℝ) *
      Real.sqrt (typeIIBlockBound T U V a.den L) := by
    refine norm_arithmeticExpSum_mul_typeII_le a happrox T U V hU hV (μ - u) ((Λ - v) * ζ) hL
      (abs_sub_cutoff_moebius_le_one U) ?_ ?_ (sub_cutoff_vonMangoldt_mul_zeta_support V)
    · intro n hn
      have h := sub_cutoff_vonMangoldt_mul_zeta_bounds V n
      rw [abs_of_nonneg h.1]
      by_cases hn₀ : n = 0
      · simpa [hn₀] using hL
      · exact h.2.trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn₀) (by exact_mod_cast hn))
    · intro n hn
      dsimp only [u]
      rw [sub_vaughanCutoff_apply, if_pos hn]
  calc
    _ = ‖S + I₁ - I₂ + II‖ := congrArg norm heq
    _ ≤ ‖S + I₁ - I₂‖ + ‖II‖ := norm_add_le _ _
    _ ≤ ‖S + I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖S‖ + ‖I₁‖ + ‖I₂‖ + ‖II‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ _ := add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃

end CubicDigits.Vaughan

end

section

namespace CubicDigits.Vaughan

open AddCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def arcDenominatorCutoff (k : ℕ) : ℕ := (k + 2) ^ 20

theorem vaughanMinorArcBound_le_of_scales (T Q q : ℕ)
    (X H W : ℝ) (hX : 0 < X) (hH₁ : 1 ≤ H) (hW : 0 < W)
    (hWdef : W = X / H ^ 20) (hTr : (T : ℝ) = 2 * X)
    (hQW : ((Q * Q : ℕ) : ℝ) ≤ W) (hQW₁ : (Q : ℝ) ≤ W) (hqW : (q : ℝ) ≤ W)
    (hdivQ : (T : ℝ) / (Q : ℝ) = 2 * W) (hdivq : (T : ℝ) / (q : ℝ) ≤ 2 * W)
    (hlogq₀ : 0 ≤ Real.log (q : ℝ)) (hlogq : 1 + Real.log (q : ℝ) ≤ 3 * H)
    (hL₀ : 0 ≤ Real.log (T : ℝ)) (hL : Real.log (T : ℝ) ≤ 2 * H)
    (hdyadic : ∀ n : ℕ, n ≤ T → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * H) :
    vaughanMinorArcBound T Q Q q ≤ 900 * X / H ^ 3 := by
  let L := Real.log (T : ℝ)
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hlog₁ : 0 ≤ 1 + Real.log (q : ℝ) := by linarith only [hlogq₀]
  have hWT : W ≤ T := by
    have hW' : W ≤ X := hWdef ▸ div_le_self hX.le (one_le_pow₀ hH₁)
    rw [hTr]
    linarith
  have hI (n : ℕ) (hn : (n : ℝ) ≤ W) : typeIBound T n q ≤ 136 * H ^ 2 * W := by
    have hnT : n ≤ T := Nat.cast_le.mp (hn.trans hWT)
    calc
      _ ≤ (2 * H) * (16 * (2 * W) + (8 * W + 4 * W) * (3 * H)) := by
        dsimp only [typeIBound]
        refine mul_le_mul (hdyadic n hnT) ?_ (by positivity) (by positivity)
        apply add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num))
        refine mul_le_mul ?_ hlogq hlog₁ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hqW (by norm_num))
      _ ≤ _ := by
        have hdiff : 0 ≤ H * W * (H - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hH₁)
        nlinarith only [hdiff]
  have hII : typeIIBlockBound T Q Q q L ≤ 1600 * X * H ^ 3 * W := by
    have hinner : 4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (Q : ℝ) +
        (2 * ((T : ℝ) / (Q : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤ 25 * H * W := by
      rw [hdivQ]
      calc
        _ ≤ 4 * (2 * W) + 2 * W + (2 * (2 * W) + W) * (3 * H) := by
          apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num)) le_rfl)
          exact mul_le_mul (add_le_add le_rfl hqW) hlogq hlog₁ (by positivity)
        _ ≤ _ := by
          have hdiff : 0 ≤ W * (H - 1) := mul_nonneg hW.le (sub_nonneg.mpr hH₁)
          nlinarith only [hdiff]
    calc
      _ ≤ 8 * (2 * X) * (2 * H) ^ 2 * (25 * H * W) := by
        dsimp only [typeIIBlockBound]
        refine mul_le_mul ?_ hinner ?_ ?_
        · rw [hTr]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL 2) (by positivity)
        · positivity
        · positivity
      _ = _ := by ring
  have hdecay (i j : ℕ) (hij : i + j ≤ 20) : H ^ i * W ≤ X / H ^ j := by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      _ = H ^ (i + j) * X / H ^ 20 := by rw [pow_add, hWdef]; ring
      _ ≤ H ^ 20 * X / H ^ 20 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ hij) hX.le) (by positivity)
      _ = _ := by field_simp
  have hroot : Real.sqrt (typeIIBlockBound T Q Q q L) ≤ 40 * X / H ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ 1600 * X * H ^ 3 * W := hII
      _ = 1600 * X * (H ^ 3 * W) := by ring
      _ ≤ 1600 * X * (X / H ^ 8) := mul_le_mul_of_nonneg_left (hdecay 3 8 (by decide)) (by positivity)
      _ = _ := by field_simp; ring
  calc
    _ ≤ W * (2 * H) + (2 * (2 * H)) * (136 * H ^ 2 * W) + (2 * H) * (136 * H ^ 2 * W) +
        (2 * H) * (40 * X / H ^ 4) := by
      dsimp only [vaughanMinorArcBound]
      have hcount := hdyadic (T / (Q + 1)) (Nat.div_le_self _ _)
      have h₁ := hI Q hQW₁
      have h₂ := hI (Q * Q) hQW
      have hInonneg (n : ℕ) : 0 ≤ typeIBound T n q := by
        dsimp only [typeIBound]
        positivity
      apply add_le_add _ (mul_le_mul hcount hroot (Real.sqrt_nonneg _) (by positivity))
      apply add_le_add _ (mul_le_mul hL h₂ (hInonneg _) (by positivity))
      apply add_le_add (mul_le_mul hQW₁ hL hL₀ hW.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) h₁ (hInonneg _) (by positivity)
    _ = 2 * (H ^ 1 * W) + 816 * (H ^ 3 * W) + 80 * (X / H ^ 3) := by field_simp; ring
    _ ≤ _ := by
      have h₁ := hdecay 1 3 (by decide)
      have h₃ := hdecay 3 3 (by decide)
      have hpositive : 0 ≤ X / H ^ 3 := by positivity
      rw [mul_div_assoc (900 : ℝ) X (H ^ 3)]
      calc
        _ ≤ 2 * (X / H ^ 3) + 816 * (X / H ^ 3) + 80 * (X / H ^ 3) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
            (mul_le_mul_of_nonneg_left h₃ (by norm_num))) le_rfl
        _ ≤ _ := by linarith only [hpositive]

end CubicDigits.Vaughan
end

/- Rational approximation lemma for the central frequencies in A091366-c2.
The prefix estimate adapts the cited scaling argument from A284049.
-/
namespace CubicDigits.Vaughan
open AddCircle Finset
open scoped ArithmeticFunction.vonMangoldt
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem vaughan_prefix (T Q q : ℕ)
    (X H W : ℝ) (hX : 0 < X) (hH₁ : 1 ≤ H) (hW : 0 < W)
    (hWdef : W = X / H ^ 20) (hTr : (T : ℝ) ≤ 2 * X)
    (hQW : ((Q * Q : ℕ) : ℝ) ≤ W) (hQW₁ : (Q : ℝ) ≤ W) (hqW : (q : ℝ) ≤ W)
    (hdivQ : (T : ℝ) / (Q : ℝ) ≤ 2 * W) (hdivq : (T : ℝ) / (q : ℝ) ≤ 2 * W)
    (hlogq₀ : 0 ≤ Real.log (q : ℝ)) (hlogq : 1 + Real.log (q : ℝ) ≤ 3 * H)
    (hL₀ : 0 ≤ Real.log (T : ℝ)) (hL : Real.log (T : ℝ) ≤ 2 * H)
    (hdyadic : ∀ n : ℕ, (n : ℝ) ≤ 2 * X → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * H) :
    vaughanMinorArcBound T Q Q q ≤ 900 * X / H ^ 3 := by
  let L := Real.log (T : ℝ)
  have hH : 0 < H := zero_lt_one.trans_le hH₁
  have hlog₁ : 0 ≤ 1 + Real.log (q : ℝ) := by linarith only [hlogq₀]
  have hWT : W ≤ 2 * X := by
    have hW' : W ≤ X := hWdef ▸ div_le_self hX.le (one_le_pow₀ hH₁)
    linarith
  have hI (n : ℕ) (hn : (n : ℝ) ≤ W) : typeIBound T n q ≤ 136 * H ^ 2 * W := by
    have hnT := hn.trans hWT
    calc
      _ ≤ (2 * H) * (16 * (2 * W) + (8 * W + 4 * W) * (3 * H)) := by
        dsimp only [typeIBound]
        refine mul_le_mul (hdyadic n hnT) ?_ (by positivity) (by positivity)
        apply add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num))
        refine mul_le_mul ?_ hlogq hlog₁ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num))
          (mul_le_mul_of_nonneg_left hqW (by norm_num))
      _ ≤ _ := by
        have hdiff : 0 ≤ H * W * (H - 1) := mul_nonneg (by positivity) (sub_nonneg.mpr hH₁)
        nlinarith only [hdiff]
  have hII : typeIIBlockBound T Q Q q L ≤ 1600 * X * H ^ 3 * W := by
    have hinner : 4 * ((T : ℝ) / (q : ℝ)) + (T : ℝ) / (Q : ℝ) +
        (2 * ((T : ℝ) / (Q : ℝ)) + (q : ℝ)) * (1 + Real.log (q : ℝ)) ≤ 25 * H * W := by
      calc
        _ ≤ 4 * (2 * W) + 2 * W + (2 * (2 * W) + W) * (3 * H) := by
          apply add_le_add (add_le_add (mul_le_mul_of_nonneg_left hdivq (by norm_num)) hdivQ)
          exact mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hdivQ (by norm_num)) hqW) hlogq hlog₁ (by positivity)
        _ ≤ _ := by
          have hdiff : 0 ≤ W * (H - 1) := mul_nonneg hW.le (sub_nonneg.mpr hH₁)
          nlinarith only [hdiff]
    calc
      _ ≤ 8 * (2 * X) * (2 * H) ^ 2 * (25 * H * W) := by
        dsimp only [typeIIBlockBound]
        refine mul_le_mul ?_ hinner ?_ ?_
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hTr (by norm_num)) (pow_le_pow_left₀ hL₀ hL 2) (by positivity) (by positivity)
        · positivity
        · positivity
      _ = _ := by ring
  have hdecay (i j : ℕ) (hij : i + j ≤ 20) : H ^ i * W ≤ X / H ^ j := by
    refine (le_div_iff₀ (pow_pos hH _)).2 ?_
    calc
      _ = H ^ (i + j) * X / H ^ 20 := by rw [pow_add, hWdef]; ring
      _ ≤ H ^ 20 * X / H ^ 20 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ hij) hX.le) (by positivity)
      _ = _ := by field_simp
  have hroot : Real.sqrt (typeIIBlockBound T Q Q q L) ≤ 40 * X / H ^ 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ 1600 * X * H ^ 3 * W := hII
      _ = 1600 * X * (H ^ 3 * W) := by ring
      _ ≤ 1600 * X * (X / H ^ 8) := mul_le_mul_of_nonneg_left (hdecay 3 8 (by decide)) (by positivity)
      _ = _ := by field_simp; ring
  calc
    _ ≤ W * (2 * H) + (2 * (2 * H)) * (136 * H ^ 2 * W) + (2 * H) * (136 * H ^ 2 * W) +
        (2 * H) * (40 * X / H ^ 4) := by
      dsimp only [vaughanMinorArcBound]
      have hcount := hdyadic (T / (Q + 1)) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hTr)
      have h₁ := hI Q hQW₁
      have h₂ := hI (Q * Q) hQW
      have hInonneg (n : ℕ) : 0 ≤ typeIBound T n q := by
        dsimp only [typeIBound]
        positivity
      apply add_le_add _ (mul_le_mul hcount hroot (Real.sqrt_nonneg _) (by positivity))
      apply add_le_add _ (mul_le_mul hL h₂ (hInonneg _) (by positivity))
      apply add_le_add (mul_le_mul hQW₁ hL hL₀ hW.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) h₁ (hInonneg _) (by positivity)
    _ = 2 * (H ^ 1 * W) + 816 * (H ^ 3 * W) + 80 * (X / H ^ 3) := by field_simp; ring
    _ ≤ _ := by
      have h₁ := hdecay 1 3 (by decide)
      have h₃ := hdecay 3 3 (by decide)
      have hpositive : 0 ≤ X / H ^ 3 := by positivity
      rw [mul_div_assoc (900 : ℝ) X (H ^ 3)]
      calc
        _ ≤ 2 * (X / H ^ 3) + 816 * (X / H ^ 3) + 80 * (X / H ^ 3) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num))
            (mul_le_mul_of_nonneg_left h₃ (by norm_num))) le_rfl
        _ ≤ _ := by linarith only [hpositive]

theorem card_nonprime_prime_powers_le (X : ℕ) (H : Finset ℕ)
    (hH : ∀ n ∈ H, n ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime) :
    H.card ≤ (X.sqrt + 1) * (Nat.log 2 X + 1) := by
  let P := Finset.range (X.sqrt + 1) ×ˢ Finset.range (Nat.log 2 X + 1)
  have hsub : H ⊆ P.image (fun t : ℕ × ℕ => t.1 ^ t.2) := by
    intro n hn
    obtain ⟨hnX, hpow, hnp⟩ := hH n hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpow
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have h₁ : k = 1 := by omega
      have he : p = n := by simpa [h₁] using hpk
      exact hnp (he ▸ hp)
    have hpX : p ^ k ≤ X := hpk.le.trans hnX
    have hsqrt : p ≤ X.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk₂).trans hpX)
    have hlog : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le k).trans hpX)
    refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  calc
    H.card ≤ (P.image (fun t : ℕ × ℕ => t.1 ^ t.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = _ := by simp [P]

lemma dyadic_small {T H : ℕ} (hT : 1 ≤ T) (hg : 1 + 2 * Real.log T ≤ (H : ℝ))
    (n : ℕ) (hn : n ≤ T) : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ H := by
  have hpow : (2:ℝ) ^ (Nat.log 2 T) ≤ (T:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show T ≠ 0 by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hu : ((Nat.log 2 n : ℕ) : ℝ) ≤ Nat.log 2 T := by
    exact_mod_cast Nat.log_mono_right (b := 2) hn
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith only [hl, hu, hg, mul_nonneg (Nat.cast_nonneg (Nat.log 2 T) (α := ℝ))
    (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])]

theorem mangoldt_rational_prefix (T H : ℕ) (a : ℚ) (hT : 2 ≤ T)
    (hg : 1 + 2 * Real.log T ≤ (H : ℝ))
    (hs : 2 * H ^ 60 ≤ T)
    (hlo : H ^ 20 ≤ a.den) (hhi : 2 * a.den * H ^ 20 ≤ T)
    (m : ℕ) (hm : m ≤ T) :
    ‖mangoldtSum m ((a : ℝ) : Torus)‖ ≤ 450 * (T : ℝ) / (H : ℝ) ^ 3 := by
  have hT₁ : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hlog := Real.log_nonneg hT₁
  have hH : 1 ≤ (H : ℝ) := by linarith
  have hHn : 1 ≤ H := by exact_mod_cast hH
  have hHp : 0 < (H:ℝ) := lt_of_lt_of_le zero_lt_one hH
  by_cases hm0 : m = 0
  · subst m
    simp [mangoldtSum, trigSum]
    positivity
  let Q := H ^ 20
  let X := (T : ℝ) / 2
  let W := X / (H : ℝ) ^ 20
  have hmp : 0 < m := by omega
  have hQ : 0 < Q := Nat.pow_pos (by omega)
  have hX : 0 < X := by unfold X; linarith
  have hW : 0 < W := by unfold W; positivity
  have hp : (Q:ℝ) = (H : ℝ)^20 := by simp [Q]
  have hTr : (T:ℝ) = 2 * X := by unfold X; ring
  have hmr : (m:ℝ) ≤ (T:ℝ) := Nat.cast_le.mpr hm
  have hQW : ((Q * Q : ℕ):ℝ) ≤ W := by
    rw [Nat.cast_mul, hp]
    apply (le_div_iff₀ (by positivity : 0 < (H : ℝ)^20)).mpr
    rw [show (H:ℝ)^20 * H^20 * H^20 = (H:ℝ)^60 by ring]
    have hh : 2 * (H : ℝ) ^ 60 ≤ T := by exact_mod_cast hs
    linarith
  have hQsmall : (Q:ℝ) ≤ W := (Nat.cast_le.mpr (show Q ≤ Q * Q from Nat.le_mul_of_pos_right Q hQ)).trans hQW
  have hqW : (a.den:ℝ) ≤ W := by
    apply (le_div_iff₀ (by positivity : 0 < (H:ℝ)^20)).mpr
    have hh : 2 * (a.den:ℝ) * (H:ℝ)^20 ≤ T := by exact_mod_cast hhi
    linarith
  have hdivQ : (m:ℝ) / (Q:ℝ) ≤ 2 * W := by
    calc
      _ ≤ (T:ℝ) / (Q:ℝ) := div_le_div_of_nonneg_right hmr (by positivity)
      _ = 2 * W := by rw [hTr,hp]; unfold W; ring
  have hdivq : (m:ℝ) / (a.den:ℝ) ≤ 2 * W :=
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hQ : 0 < (Q:ℝ))
      (by exact_mod_cast hlo : (Q:ℝ) ≤ a.den)).trans hdivQ
  have hqT : (a.den:ℝ) ≤ T := by
    have hh : W ≤ X := div_le_self hX.le (one_le_pow₀ hH)
    linarith
  have hqpos : (1:ℝ) ≤ a.den := by exact_mod_cast a.den_pos
  have hc := Real.log_le_log (by linarith : (0:ℝ) < a.den) hqT
  have hmlog := Real.log_le_log (by positivity : 0 < (m : ℝ)) hmr
  have hd : ∀ n : ℕ, (n:ℝ) ≤ 2 * X → ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * H := by
    intro n hn
    rw [← hTr] at hn
    have := dyadic_small (by omega : 1 ≤ T) hg n (Nat.cast_le.mp hn)
    linarith
  apply le_trans (norm_mangoldtSum_le_vaughanMinorArcBound (α := (a:ℝ)) a
    (by rw [sub_self,abs_zero]; positivity) m Q Q hmp hQ hQ)
  apply le_trans (vaughan_prefix m Q a.den X H W hX hH hW rfl (hmr.trans_eq hTr)
    hQW hQsmall hqW hdivQ hdivq (Real.log_nonneg hqpos) (by linarith)
    (Real.log_nonneg (by exact_mod_cast hmp)) (by linarith) hd)
  unfold X
  exact le_of_eq (by ring)

end CubicDigits.Vaughan


/-! Partial summation and removal of prime powers for the rational frequencies of A091366-c2. -/
namespace CubicDigits.Vaughan
open Finset AddCircle
open scoped ArithmeticFunction.vonMangoldt
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma weightedPrefix (f : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (_hb : 0 ≤ B) (hw : ∀ n, 0 ≤ w n) (hanti : Antitone w)
    (h : ∀ m ≤ N, ‖∑ n ∈ Icc 1 m, f n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, (w n : ℂ) * f n‖ ≤ w 1 * B := by
  let F (m : ℕ) := ∑ n ∈ Icc 1 m, f n
  let A (m : ℕ) := ∑ n ∈ Icc 1 m, (w n : ℂ) * f n
  have step (m : ℕ) (hm : m ≤ N) :
      ‖A m - (w (m + 1) : ℂ) * F m‖ ≤ (w 1 - w (m+1)) * B := by
    induction m with
    | zero => simp [A,F]
    | succ m ih =>
      have h₀ := sub_nonneg.mpr (hanti (Nat.le_succ (m+1)))
      have he : A (m+1) - (w (m+1+1) : ℂ) * F (m+1) =
          A m - (w (m+1) : ℂ) * F m + ((w (m+1) - w (m+1+1) : ℝ) : ℂ) * F (m+1) := by
        dsimp [A,F]
        rw [sum_Icc_succ_top (by omega : 1 ≤ m+1), sum_Icc_succ_top (by omega : 1 ≤ m+1)]
        push_cast
        ring
      rw [he]
      apply le_trans (norm_add_le _ _)
      rw [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h₀]
      apply le_trans (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (h _ hm) h₀))
      exact le_of_eq (by ring)
  change ‖A N‖ ≤ _
  calc
    _ = ‖(A N - (w (N+1) : ℂ) * F N) + (w (N+1) : ℂ) * F N‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ w 1 * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
      refine le_trans (add_le_add (step _ le_rfl) (mul_le_mul_of_nonneg_left (h _ le_rfl) (hw _))) ?_
      exact le_of_eq (by ring)

private noncomputable def w (n : ℕ) : ℝ := 1 / Real.log (max 2 n : ℕ)

private lemma w_lower (n : ℕ) : 1/2 ≤ Real.log (max 2 n : ℕ) := by
  have h2 := Real.log_two_gt_d9
  refine le_trans (by linarith : (1:ℝ)/2 ≤ Real.log 2) (Real.log_le_log (by norm_num) ?_)
  exact_mod_cast (le_max_left 2 n)

private lemma weightedPower (n : ℕ) : 0 ≤ w n * Λ n ∧ w n * Λ n ≤ 1 := by
  have hl := w_lower n
  have hp : 0 < Real.log (max 2 n : ℕ) := by linarith
  unfold w
  refine ⟨by positivity, ?_⟩
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hp, one_mul]
  by_cases h0 : n = 0
  · subst n
    simpa using hp.le
  exact (ArithmeticFunction.vonMangoldt_le_log).trans
    (Real.log_le_log (by positivity) (by exact_mod_cast le_max_right 2 n))

private lemma powers_error (T : ℕ) (t : Torus) :
    ‖(∑ n ∈ Icc 1 T, (w n : ℂ) * ((Λ n : ℂ) * fourier (n : ℤ) t)) -
        ∑ p ∈ (Icc 1 T).filter Nat.Prime, fourier (p : ℤ) t‖ ≤
      ((T.sqrt:ℝ) + 1) * ((Nat.log 2 T:ℝ) + 1) := by
  classical
  let f (n : ℕ) := (w n : ℂ) * ((Λ n : ℂ) * fourier (n : ℤ) t)
  let R := (Icc 1 T).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  have hcard : (R.card:ℝ) ≤ ((T.sqrt:ℝ) + 1) * ((Nat.log 2 T:ℝ) + 1) := by
    have h := card_nonprime_prime_powers_le T R (by
      intro n hn
      exact ⟨(mem_Icc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
    exact_mod_cast h
  have he : (∑ n ∈ Icc 1 T, f n) - (∑ p ∈ (Icc 1 T).filter Nat.Prime, fourier (p : ℤ) t) =
      ∑ n ∈ R, f n := by
    unfold R
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro n _
    by_cases hp : n.Prime
    · have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hx : (Real.log n : ℂ) ≠ 0 := by exact_mod_cast hlog
      simp only [hp, if_true, not_true_eq_false, and_false, if_false, f,
        ArithmeticFunction.vonMangoldt_apply_prime hp, w, max_eq_right hp.two_le]
      rw [Complex.ofReal_div, Complex.ofReal_one]
      field_simp
      <;> ring
    · by_cases hk : IsPrimePow n
      · simp [hp,hk]
      · simp [f,hp,hk,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hk]
  change ‖(∑ n ∈ Icc 1 T, f n) - _‖ ≤ _
  rw [he]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _n ∈ R, (1:ℝ) := by
      refine sum_le_sum ?_
      intro n _
      have hn : ‖fourier (n : ℤ) t‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
      unfold f
      rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, hn, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weightedPower n).1]
      exact (weightedPower n).2
    _ = (R.card:ℝ) := by simp
    _ ≤ _ := hcard

theorem prime_rational (T H : ℕ) (a : ℚ) (hT : 2 ≤ T)
    (hg : 1 + 2 * Real.log T ≤ (H : ℝ))
    (hs : 2 * H ^ 60 ≤ T)
    (hlo : H ^ 20 ≤ a.den) (hhi : 2 * a.den * H ^ 20 ≤ T) :
    ‖∑ p ∈ (Icc 1 T).filter Nat.Prime, Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) * p)‖
      ≤ 902 * (T : ℝ) / (H : ℝ) := by
  let t : Torus := ((a:ℝ) : Torus)
  let P (n : ℕ) := fourier (n:ℤ) t
  let f (n : ℕ) := (Λ n : ℂ) * P n
  have hT₁ : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hh : 1 ≤ (H:ℝ) := by linarith [Real.log_nonneg hT₁]
  have hp : 0 < (H:ℝ) := lt_of_lt_of_le zero_lt_one hh
  have hw (n : ℕ) : 0 ≤ w n := one_div_nonneg.mpr (by linarith [w_lower n])
  have ha : Antitone w := by
    intro m n hmn
    unfold w
    refine one_div_le_one_div_of_le (by linarith [w_lower m]) (Real.log_le_log ?_ ?_)
    · positivity
    · exact_mod_cast max_le_max le_rfl hmn
  have hw2 : w 1 ≤ 2 := by
    unfold w
    rw [div_le_iff₀ (show 0 < Real.log (max 2 1 : ℕ) by linarith [w_lower 1])]
    linarith [w_lower 1]
  have hsmall : ‖∑ n ∈ Icc 1 T, (w n:ℂ) * f n‖ ≤ 900 * (T:ℝ) / (H:ℝ) := by
    have hB := weightedPrefix f w T (450 * T / (H:ℝ)^3) (by positivity) hw ha (by
      intro m hm
      change ‖arithmeticExpSum m Λ t‖ ≤ _
      rw [arithmeticExpSum_vonMangoldt]
      exact mangoldt_rational_prefix T H a hT hg hs hlo hhi m hm)
    apply hB.trans
    calc
      _ ≤ 2 * (450 * (T:ℝ) / (H:ℝ) ^ 1) := mul_le_mul hw2
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hp 1) (pow_le_pow_right₀ hh (by decide : 1 ≤ 3)))
            (by positivity) (by norm_num)
      _ = _ := by rw [pow_one]; ring
  have he : ((T.sqrt:ℝ)+1) * ((Nat.log 2 T:ℝ)+1) ≤ 2 * (T:ℝ) / (H:ℝ) := by
    have hS : (T.sqrt:ℝ)^2 ≤ T := by exact_mod_cast Nat.sqrt_le' T
    have hs0 : (1:ℝ) ≤ T.sqrt := by
      exact_mod_cast (Nat.le_sqrt'.mpr (by omega : 1 ^ 2 ≤ T))
    have h1 : (H:ℝ)^4 ≤ T :=
      (pow_le_pow_right₀ hh (by decide : 4 ≤ 60)).trans
        (by exact_mod_cast (by omega : H^60 ≤ T))
    have h2 : (H:ℝ)^2 ≤ T.sqrt := by
      have hh' : H^2 ≤ T.sqrt := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact_mod_cast h1)
      exact_mod_cast hh'
    have hd := dyadic_small (by omega : 1 ≤ T) hg T le_rfl
    push_cast at hd
    rw [le_div_iff₀ hp]
    calc
      _ ≤ 2 * (T.sqrt:ℝ) * H * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hd (by positivity) (by positivity)) hp.le
      _ = 2 * (T.sqrt:ℝ) * (H:ℝ)^2 := by ring
      _ ≤ 2 * (T.sqrt:ℝ) * (T.sqrt:ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := by nlinarith only [hS]
  have hpowers := (powers_error T t).trans he
  have heq (p : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (a:ℝ) * p) = P p := by
    unfold P t
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  have hx := norm_sub_le (∑ n ∈ Icc 1 T, (w n:ℂ) * f n)
    ((∑ n ∈ Icc 1 T, (w n:ℂ) * f n) - ∑ p ∈ (Icc 1 T).filter Nat.Prime, P p)
  rw [sub_sub_cancel] at hx
  exact hx.trans ((add_le_add hsmall hpowers).trans (le_of_eq (by ring)))

end CubicDigits.Vaughan

/- Kernel -/
/- Basic Fourier and kernel lemmas adapted from MBMMurad (PR #143578). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean (via LTS Wiki)
open Filter Finset
noncomputable section
/- Fourier -/

open scoped BigOperators ComplexConjugate

namespace LocalKernel

lemma sum_zmod_val {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ℕ → R) : (∑ a : ZMod N, f a.val) = ∑ a ∈ Finset.range N, f a := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => exact Fin.sum_univ_eq_sum_range f (N + 1)

lemma sum_zmod_cast {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ZMod N → R) : (∑ a : ZMod N, f a) = ∑ a ∈ Finset.range N, f a := by
  simpa only [ZMod.natCast_zmod_val] using sum_zmod_val N (fun a => f (a : ZMod N))

noncomputable def normalizedDFT {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (a : ZMod N) : ℂ := (N : ℂ)⁻¹ * ZMod.dft f a

lemma normalizedDFT_inversion {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (n : ZMod N) :
    f n = ∑ a : ZMod N, normalizedDFT f a * ZMod.stdAddChar (a * n) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) n
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, normalizedDFT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma stdAddChar_nat_mul {N : ℕ} [NeZero N] (n : ℕ) (a : ZMod N) :
    ZMod.stdAddChar ((n : ZMod N) * a) = (ZMod.stdAddChar a) ^ n := by
  simpa only [nsmul_eq_mul] using (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow n a

end LocalKernel
/- Kernel -/

open Finset
open scoped BigOperators

namespace LocalKernel

/-- Integer distance to the zero residue. -/
def cyclicDist (Q t : ℕ) : ℕ := min (t % Q) (Q - t % Q)

@[simp] lemma cyclicDist_mod (Q t : ℕ) : cyclicDist Q (t % Q) = cyclicDist Q t := by
  simp [cyclicDist]

lemma two_mul_cyclicDist_le (Q t : ℕ) : 2 * cyclicDist Q t ≤ Q := by
  unfold cyclicDist
  have ha := min_le_left (t % Q) (Q - t % Q)
  have hb := min_le_right (t % Q) (Q - t % Q)
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hm := Nat.mod_lt t (Nat.pos_of_ne_zero hQ)
    omega

lemma cyclicDist_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (t : ℕ) :
    cyclicDist Q t = 0 ↔ t % Q = 0 := by
  have hm := Nat.mod_lt t hQ
  unfold cyclicDist
  omega

@[simp] lemma cyclicDist_zero (Q : ℕ) : cyclicDist Q 0 = 0 := by simp [cyclicDist]

lemma cyclicDist_small {Q t : ℕ} (ht : 2 * t ≤ Q) : cyclicDist Q t = t := by
  by_cases hQ : Q = 0
  · have : t = 0 := by omega
    simp [hQ, this]
  · have htQ : t < Q := by omega
    rw [cyclicDist, Nat.mod_eq_of_lt htQ, min_eq_left (by omega)]

lemma cyclicDist_mul (g Q t : ℕ) :
    cyclicDist (g * Q) (g * t) = g * cyclicDist Q t := by
  simp only [cyclicDist, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, ← mul_min]

lemma cyclicDist_nested {d Q : ℕ} (hdQ : d ≤ Q) (t : ℕ) :
    cyclicDist Q (cyclicDist d t) = cyclicDist d t :=
  cyclicDist_small ((two_mul_cyclicDist_le d t).trans hdQ)

/-- Capped reciprocal-distance majorant, retaining the singular frequency. -/
noncomputable def cyclicKernel (M : ℝ) (Q t : ℕ) : ℝ :=
  if cyclicDist Q t = 0 then M else min M ((Q : ℝ) / cyclicDist Q t)

lemma cyclicKernel_nonneg {M : ℝ} (hM : 0 ≤ M) (Q t : ℕ) :
    0 ≤ cyclicKernel M Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hM
  · exact le_min hM (by positivity)

lemma cyclicKernel_le_cap (M : ℝ) (Q t : ℕ) : cyclicKernel M Q t ≤ M := by
  unfold cyclicKernel
  split_ifs
  · rfl
  · exact min_le_left _ _

lemma cyclicKernel_le_div {M : ℝ} {Q t : ℕ} (ht : cyclicDist Q t ≠ 0) :
    cyclicKernel M Q t ≤ (Q : ℝ) / cyclicDist Q t := by
  rw [cyclicKernel, if_neg ht]
  exact min_le_right _ _

@[simp] lemma cyclicKernel_zero (M : ℝ) (Q : ℕ) : cyclicKernel M Q 0 = M := by
  simp [cyclicKernel]

@[simp] lemma cyclicKernel_mod (M : ℝ) (Q t : ℕ) :
    cyclicKernel M Q (t % Q) = cyclicKernel M Q t := by
  simp [cyclicKernel]

lemma cyclicKernel_antitone_dist {M : ℝ} (_hM : 0 ≤ M) {Q a b : ℕ}
    (h : cyclicDist Q a ≤ cyclicDist Q b) :
    cyclicKernel M Q b ≤ cyclicKernel M Q a := by
  by_cases ha : cyclicDist Q a = 0
  · simpa only [cyclicKernel, ha, if_pos] using cyclicKernel_le_cap M Q b
  · have hb : cyclicDist Q b ≠ 0 := by omega
    simp only [cyclicKernel, if_neg ha, if_neg hb]
    exact min_le_min_left M (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h))

lemma norm_geom_sum_le_length {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ ≤ L := by
  calc
    _ ≤ ∑ j ∈ range L, ‖z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    _ = _ := by simp

lemma norm_geom_sum_mul_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_pow, norm_one]
      have := pow_le_one₀ (norm_nonneg z) hz (n := L)
      linarith

lemma sin_pi_mul_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  by_cases hh : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rwa [he] at h
  · rw [min_eq_right (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx1))
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp
    rw [he, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at h
    exact h

lemma chord_lower_on_unit_interval {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤
      ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have he : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := sin_pi_mul_lower hx hx1
  have hs : Real.sin (Real.pi * x) ≤ |Real.sin (Real.pi * x)| := le_abs_self _
  linarith

lemma stdAddChar_norm {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma stdAddChar_separation {Q : ℕ} [NeZero Q] (t : ℕ) :
    4 * (cyclicDist Q t : ℝ) / Q ≤
      ‖ZMod.stdAddChar (t : ZMod Q) - 1‖ := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := t % Q
  have hr : r < Q := Nat.mod_lt t hQ
  have hrr : (r : ℝ) < Q := by exact_mod_cast hr
  have h := chord_lower_on_unit_interval
    (x := (r : ℝ) / Q) (by positivity) ((div_le_one hQr).2 hrr.le)
  have hcast : (1 : ℝ) - (r : ℝ) / Q = ((Q - r : ℕ) : ℝ) / Q := by
    rw [Nat.cast_sub hr.le]
    field_simp
  rw [hcast, min_div_div_right hQr.le, ← Nat.cast_min] at h
  have hc : ZMod.stdAddChar (t : ZMod Q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((r : ℝ) / Q) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    simp only [ZMod.val_natCast]
    push_cast
    congr 1
    ring
  rw [hc]
  convert h using 1; simp only [cyclicDist, r]; ring

lemma norm_stdAddChar_geom_sum_le {Q : ℕ} [NeZero Q] (t L : ℕ) :
    ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ ≤
      cyclicKernel L Q t := by
  have hz := stdAddChar_norm (t : ZMod Q)
  by_cases ht : cyclicDist Q t = 0
  · rw [cyclicKernel, if_pos ht]
    exact norm_geom_sum_le_length hz.le L
  · rw [cyclicKernel, if_neg ht]
    refine le_min (norm_geom_sum_le_length hz.le L) ?_
    have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
    have hd : 0 < (cyclicDist Q t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    have hsep := stdAddChar_separation (Q := Q) t
    have hsum := norm_geom_sum_mul_le_two hz.le L
    have hmul := mul_le_mul_of_nonneg_left hsep
      (norm_nonneg (∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j))
    apply (le_div_iff₀ hd).2
    have hprod :
        ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ) / Q) ≤ 2 := hmul.trans hsum
    have hprod' := (div_le_iff₀ hQ).1 (show
        (‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ))) / Q ≤ 2 by
      simpa only [mul_div_assoc] using hprod)
    nlinarith

lemma norm_stdAddChar_interval_le {Q : ℕ} [NeZero Q] (t a L : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)‖ ≤
      cyclicKernel L Q t := by
  have he : (∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)) =
      ZMod.stdAddChar ((a * t : ℕ) : ZMod Q) *
        ∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_mul, Nat.cast_add, AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, Nat.cast_mul] using
      (ZMod.stdAddChar (N := Q)).map_nsmul_eq_pow j (t : ZMod Q)
  rw [he, norm_mul, stdAddChar_norm, one_mul]
  exact norm_stdAddChar_geom_sum_le t L

lemma grid_residue_lt {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    r + g * j < g * T := by
  calc
    r + g * j < g * (j + 1) := by nlinarith
    _ ≤ g * T := Nat.mul_le_mul_left g (by omega)

lemma grid_distance_lower {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    cyclicDist g r ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hr, cyclicDist, Nat.mod_eq_of_lt hlt]
  have hmul : g * j + g ≤ g * T := by
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left g (by omega : j + 1 ≤ T)
  have ha := min_le_left r (g - r)
  have hb := min_le_right r (g - r)
  apply le_min <;> omega

lemma grid_distance_interior {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    g * min j (T - 1 - j) ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hlt, mul_min]
  apply le_min
  · exact (min_le_left _ _).trans (Nat.le_add_left _ _)
  · have hm : g * (T - 1 - j) + g * j + g = g * T := by
      calc
        _ = g * ((T - 1 - j) + j + 1) := by ring
        _ = g * T := by congr 1; omega
    have hmin := min_le_right (g * j) (g * (T - 1 - j))
    omega

noncomputable def endpointEnvelope (S A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then S else A / j

lemma endpointEnvelope_nonneg {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ endpointEnvelope S A j := by
  unfold endpointEnvelope
  split_ifs
  · exact hS
  · positivity

lemma kernel_grid_point_bound {M : ℝ} (hM : 0 ≤ M) {g T r j : ℕ}
    (hr : r < g) (hj : j < T) :
    cyclicKernel M (g * T) (r + g * j) ≤
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T j +
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T (T - 1 - j) := by
  have hg : 0 < g := by omega
  have hT : 0 < T := by omega
  have hgT : g ≤ g * T := by nlinarith
  have hd := grid_distance_lower hr hj
  rw [← cyclicDist_nested hgT r] at hd
  have hsing := cyclicKernel_antitone_dist hM hd
  have hS := cyclicKernel_nonneg hM (g * T) (cyclicDist g r)
  by_cases hj0 : j = 0
  · simpa only [endpointEnvelope, if_pos hj0] using
      hsing.trans (le_add_of_nonneg_right (endpointEnvelope_nonneg hS (by positivity) _))
  by_cases hjend : T - 1 - j = 0
  · simpa only [endpointEnvelope, if_pos hjend] using
      hsing.trans (le_add_of_nonneg_left (endpointEnvelope_nonneg hS (by positivity) _))
  have hdpos : 0 < g * min j (T - 1 - j) := by
    exact mul_pos hg (lt_min (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hjend))
  have hdi := grid_distance_interior hr hj
  have hdne : cyclicDist (g * T) (r + g * j) ≠ 0 := by omega
  have hdreal : (0 : ℝ) < g * min j (T - 1 - j) := by exact_mod_cast hdpos
  have hbound := (cyclicKernel_le_div (M := M) hdne).trans
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (g * T : ℕ))
      hdreal (by exact_mod_cast hdi))
  simp only [endpointEnvelope, if_neg hj0, if_neg hjend]
  have hge : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hquot : ((g * T : ℕ) : ℝ) / ((g : ℝ) * (min j (T - 1 - j) : ℕ)) =
      (T : ℝ) / (min j (T - 1 - j) : ℕ) := by
    push_cast
    rw [mul_div_mul_left _ _ hge]
  rw [hquot] at hbound
  rcases le_total j (T - 1 - j) with h | h
  · rw [min_eq_left h] at hbound
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h] at hbound
    exact hbound.trans (le_add_of_nonneg_left (by positivity))

lemma sum_endpointEnvelope {S A : ℝ} (hA : 0 ≤ A) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ range T, endpointEnvelope S A j) ≤ S + A * (harmonic T : ℝ) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [sum_range_succ']
  simp only [endpointEnvelope, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, if_true]
  have he : (∑ j ∈ range u, A / ((j + 1 : ℕ) : ℝ)) = A * (harmonic u : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv,
      Finset.mul_sum]
  rw [he]
  have hH : (harmonic u : ℝ) ≤ harmonic (u + 1) := by
    rw [harmonic_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hu : u.succ = u + 1 := rfl
  rw [hu]
  nlinarith

lemma cyclicKernel_grid_bound {M : ℝ} (hM : 0 ≤ M) {g T r : ℕ}
    (hr : r < g) (hT : 0 < T) :
    (∑ j ∈ range T, cyclicKernel M (g * T) (r + g * j)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g r) + 2 * T * (harmonic T : ℝ) := by
  have hp := Finset.sum_le_sum (s := range T)
    (fun j hj => kernel_grid_point_bound hM hr (mem_range.mp hj))
  rw [sum_add_distrib, sum_range_reflect] at hp
  have hs := sum_endpointEnvelope
    (S := cyclicKernel M (g * T) (cyclicDist g r)) (by positivity : (0 : ℝ) ≤ T) hT
  nlinarith
lemma harmonic_decimal_le (ell : ℕ) :
    (harmonic (10 ^ ell) : ℝ) ≤ 9 * (ell + 1 : ℝ) := by
  have h := harmonic_le_one_add_log (10 ^ ell)
  have hlog : Real.log 10 ≤ (9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ell)
  nlinarith

end LocalKernel

end

/-! Quantitative cutoffs for the central estimate. -/
namespace A091366.LocalApprox
open Filter Topology

lemma digit_scale :
    ∀ᶠ y : ℝ in atTop,
      let L := Real.log y
      let ℓ := L / Real.log 10
      let k := ⌈L ^ (3/16 : ℝ)⌉₊
      let j := ⌊ℓ⌋₊ - 2*k
      2*k ≤ ⌊ℓ⌋₊ ∧ (j:ℝ) ≤ L ∧ |ℓ - (j:ℝ)| ≤ 2*k+1 ∧
        (2*(k:ℝ)+1) ≤ 5 * L ^ (3/16 : ℝ) ∧
        ⌊y⌋₊ < 10^(k+1)*(10^j*10^k) ∧
        (10:ℝ)^(k+1)*(10^j*10^k) ≤ 10*y := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h10' : 1 ≤ Real.log 10 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ)<10)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hbig := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 13/16)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hbig.eventually (eventually_ge_atTop (4*Real.log 10))] with y hy hl hb
  intro L ℓ k j
  change 1 ≤ L at hl
  change 4 * Real.log 10 ≤ L ^ (13/16 : ℝ) at hb
  have hL := zero_lt_one.trans_le hl
  have hℓ : 0 ≤ ℓ := div_nonneg hL.le h10.le
  have hℓ' : ℓ ≤ L := div_le_self hL.le h10'
  have hk₀ := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 3/16)
  have hk : (k:ℝ) ≤ 2 * L ^ (3/16 : ℝ) := by
    have hk' : (k:ℝ) < L ^ (3/16 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hfit : 2*k ≤ ⌊ℓ⌋₊ := by
    apply Nat.le_floor
    push_cast
    unfold ℓ
    rw [le_div_iff₀ h10]
    calc
      _ ≤ 4 * Real.log 10 * L ^ (3/16 : ℝ) := by linarith only [mul_le_mul_of_nonneg_right hk h10.le]
      _ ≤ L ^ (13/16 : ℝ) * L ^ (3/16 : ℝ) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = L := by rw [← Real.rpow_add hL, show (13/16:ℝ)+3/16=1 by norm_num, Real.rpow_one]
  have hj : (j : ℝ) = (⌊ℓ⌋₊:ℝ) - 2*k := by
    unfold j
    rw [Nat.cast_sub hfit]
    push_cast
    rfl
  have hf := Nat.floor_le hℓ
  have hf' := Nat.lt_floor_add_one ℓ
  have hjℓ : (j:ℝ) ≤ ℓ := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨hfit, hjℓ.trans hℓ', ?_, by linarith, ?_, ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hjℓ)]
    linarith
  · have hy0 : 0 < y := by linarith
    have hcast : y < (10:ℝ)^(⌊ℓ⌋₊+1) := by
      rw [← Real.log_lt_log_iff hy0 (by positivity), Real.log_pow]
      push_cast
      exact (div_lt_iff₀ h10).mp hf'
    rw [← pow_add, ← pow_add, show k+1+(j+k)=⌊ℓ⌋₊+1 by unfold j; omega]
    exact Nat.floor_lt hy0.le |>.mpr (by push_cast; exact hcast)
  · have hy0 : 0 < y := by linarith
    rw [← pow_add, ← pow_add, show k+1+(j+k)=⌊ℓ⌋₊+1 by unfold j; omega, pow_succ']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← Real.log_le_log_iff (by positivity) hy0, Real.log_pow]
    exact (le_div_iff₀ h10).mp hf

end A091366.LocalApprox
namespace A091366.LocalApprox
open Filter Topology

def TaylorScales : Prop :=
  ∀ᶠ y : ℝ in atTop,
    let L := Real.log y
    let T := ⌊y⌋₊
    let k := ⌈L^(3/16:ℝ)⌉₊
    let j := ⌊L / Real.log 10⌋₊ - 2*k
    let D := ⌈L^(1/8:ℝ)⌉₊
    let H : ℕ := 10^(k/100)
    2 ≤ T ∧ 1 ≤ H ∧ 1 + 2 * Real.log T ≤ (H:ℝ) ∧ 2 * H ^ 60 ≤ T ∧
    6 * (10^j*10^k) * H^20 ≤ T ∧ 3 * H^21 * H ≤ 10^k ∧ 10^k ≤ T ∧
    (j:ℝ) + k ≤ L ∧
    (906 * (T:ℝ) / H) * ((D+1:ℝ)*(200000*(L+1)^2)^D) ≤ y * Real.log 2 / 2 / L^2


private lemma Taylor_factor_bound :
    ∀ᶠ L : ℝ in atTop,
      let k := ⌈L^(3/16:ℝ)⌉₊
      let D := ⌈L^(1/8:ℝ)⌉₊
      let H : ℕ := 10^(k/100)
      let W := (D+1:ℝ)*(200000*(L+1)^2)^D
      200 ≤ k ∧ 1 + 2*L ≤ (H:ℝ) ∧ (1812/Real.log 2) * L^2 * W ≤ (H:ℝ) := by
  let B : ℝ := 1812 / Real.log 2
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h2' : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hB : 3 ≤ B := (le_div_iff₀ h2).mpr (by linarith only [h2'])
  have hB0 : 0 < B := by linarith
  have h10 : 1 ≤ Real.log 10 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ)<10)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/32)).def
    (show (0:ℝ)<1 by norm_num)
  have hbig := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)
  have hlarge := tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/16)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlog,
    hbig.eventually (eventually_ge_atTop (200*(B+500000))),
    hlarge.eventually (eventually_ge_atTop 200)] with L hl h h' h''
  intro k D H W
  have hL := zero_lt_one.trans_le hl
  change ‖Real.log L‖ ≤ 1 * ‖L ^ (1/32:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hl), Real.norm_of_nonneg (by positivity), one_mul] at h
  change 200*(B+500000) ≤ L ^ (1/32:ℝ) at h'
  change 200 ≤ L ^ (3/16:ℝ) at h''
  have hk : L^(3/16:ℝ) ≤ k := Nat.le_ceil _
  have hk' : 200 ≤ k := by exact_mod_cast h''.trans hk
  have hU := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/32)
  have hV := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
  have hD : (D:ℝ) ≤ 2*L^(1/8:ℝ) := by
    have hD' : (D:ℝ) < L ^ (1/8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hD',hV]
  have hA : 1 ≤ 200000 * (L+1)^2 := by nlinarith only [hl,sq_nonneg L]
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (by linarith only [Nat.cast_nonneg (α:=ℝ) D]) (one_le_pow₀ hA)
  have hW0 := zero_lt_one.trans_le hW
  have htop : (B:ℝ)*L^2*W ≤ (H:ℝ) := by
    have hscale : L ^ (1/8:ℝ) * L ^ (1/32:ℝ) = L^(5/32:ℝ) := by
      rw [← Real.rpow_add hL]
      norm_num
    have hU' : L ^ (1/32:ℝ) ≤ L ^ (5/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hV' : L ^ (1/8:ℝ) ≤ L ^ (5/32:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hB' : Real.log B ≤ B * L ^ (5/32:ℝ) := by
      have H1 := Real.log_le_sub_one_of_pos hB0
      have H2 := mul_le_mul_of_nonneg_left (hU.trans hU') hB0.le
      linarith only [H1,H2]
    have hL' : Real.log (L+1) ≤ 1 + L ^ (1/32:ℝ) := by
      have hs := Real.log_le_log (by positivity : 0 < L+1) (by linarith : L+1 ≤ 2*L)
      rw [Real.log_mul (by norm_num) hL.ne'] at hs
      linarith only [hs,h2',h]
    have hA' : Real.log (200000*(L+1)^2) ≤ 200004*L^(1/32:ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      have hconst := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200000)
      linarith only [hconst,hL',hU]
    have hA'' := mul_le_mul hD hA' (Real.log_nonneg hA) (by positivity)
    have hD' : Real.log ((D:ℝ)+1) ≤ D := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (D:ℝ)+1)]
    have hcost : Real.log (B * L^2 * W) ≤ (B+500000)*L^(5/32:ℝ) := by
      unfold W
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul hB0.ne' (by positivity), Real.log_pow,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith only [hB',h,hU',hD,hD',hV',hA'',hscale,hU]
    have hcost' : (B+500000)*L^(5/32:ℝ) ≤ L^(3/16:ℝ)/200 := by
      have hs := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ L^(5/32:ℝ))
      rw [← Real.rpow_add hL, show (1/32:ℝ)+5/32=3/16 by norm_num] at hs
      linarith only [hs]
    have hkfloor : (k:ℝ) ≤ 200 * ((k/100:ℕ):ℝ) := by
      exact_mod_cast (by omega : k ≤ 200 * (k/100))
    have hh : L^(3/16:ℝ)/200 ≤ Real.log H := by
      unfold H
      push_cast
      rw [Real.log_pow]
      have hm := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg (α:=ℝ) (k/100))
      linarith only [hk,hkfloor,hm]
    exact (Real.log_le_log_iff (by positivity) (by unfold H; positivity)).mp
      (hcost.trans (hcost'.trans hh))
  refine ⟨hk',?_,htop⟩
  apply le_trans _ htop
  have h1 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ B * L^2)
  have h2 := mul_le_mul_of_nonneg_right hB (sq_nonneg L)
  nlinarith only [h1,h2,hl,sq_nonneg (L-1)]

theorem taylorScales : TaylorScales := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h10' : 1 ≤ Real.log 10 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0:ℝ)<10)]
    exact Real.exp_one_lt_three.le.trans (by norm_num)
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold TaylorScales
  filter_upwards [eventually_ge_atTop (2:ℝ), digit_scale,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually Taylor_factor_bound] with y hy hs hl ht
  intro L T k j D H
  let F := ⌊L / Real.log 10⌋₊
  let W := (D+1:ℝ)*(200000*(L+1)^2)^D
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hy0 : 0 < y := by linarith only [hy]
  have hT : 2 ≤ T := Nat.le_floor (by simpa using hy)
  have hT' : (T:ℝ) ≤ y := Nat.floor_le hy0.le
  have hT₀ : 0 < (T:ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hH : 1 ≤ H := by unfold H; exact Nat.one_le_pow _ _ (by decide : 0 < (10 : ℕ))
  have hH₀ : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hfit : 2*k ≤ F := hs.1
  have hk : 200 ≤ k := ht.1
  have hs' : 1 + 2*L ≤ (H:ℝ) := ht.2.1
  have hW : (1812/Real.log 2) * L^2 * W ≤ (H:ℝ) := ht.2.2
  have hJ : j = F - 2*k := rfl
  have hF : (F:ℝ) ≤ L / Real.log 10 := Nat.floor_le (div_nonneg hL.le h10.le)
  have hFT : 10 ^ F ≤ T := by
    apply Nat.le_floor
    push_cast
    rw [← Real.log_le_log_iff (by positivity) hy0, Real.log_pow]
    exact (le_div_iff₀ h10).mp hF
  have hlt : 10 ^ k ≤ T := (Nat.pow_le_pow_right (by decide) (by omega : k ≤ F)).trans hFT
  refine ⟨hT,hH,?_,?_,?_,?_,hlt,?_,?_⟩
  · have hlog : Real.log T ≤ L := Real.log_le_log hT₀ hT'
    linarith only [hs',hlog]
  · change 2 * (10^(k/100))^60 ≤ T
    rw [← pow_mul]
    apply le_trans _ hlt
    calc
      _ ≤ 10 * 10^(k/100*60) := Nat.mul_le_mul_right _ (by decide)
      _ = 10^(k/100*60+1) := (pow_succ' _ _).symm
      _ ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
  · change 6 * (10^j*10^k) * (10^(k/100))^20 ≤ T
    rw [← pow_mul, ← pow_add, Nat.mul_assoc, ← pow_add]
    apply le_trans _ hFT
    calc
      _ ≤ 10 * 10^(j+k+k/100*20) := Nat.mul_le_mul_right _ (by decide)
      _ = 10^(j+k+k/100*20+1) := (pow_succ' _ _).symm
      _ ≤ 10^F := Nat.pow_le_pow_right (by decide) (by omega)
  · change 3 * (10^(k/100))^21 * 10^(k/100) ≤ 10^k
    rw [Nat.mul_assoc, ← pow_succ, ← pow_mul]
    calc
      _ ≤ 10 * 10^(k/100*22) := Nat.mul_le_mul_right _ (by decide)
      _ = 10^(k/100*22+1) := (pow_succ' _ _).symm
      _ ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
  · exact le_trans (by exact_mod_cast (by omega : j+k ≤ F) : (j:ℝ) + k ≤ F)
      (hF.trans (div_le_self hL.le h10'))
  · change (906 * (T:ℝ) / H) * W ≤ y * Real.log 2 / 2 / L^2
    have hw : 0 ≤ W := by unfold W; positivity
    have hmul := mul_le_mul_of_nonneg_left hW (mul_nonneg hy0.le h2.le)
    field_simp at hmul ⊢
    linarith only [mul_le_mul_of_nonneg_left hmul hy0.le, mul_le_mul_of_nonneg_right hT' (mul_nonneg (sq_nonneg L) hw)]

end A091366.LocalApprox



/-!
A091366. Local approximation from truncated moments. The tilt argument
bounds the entire exponential series tail by means of the real exponential
moments with doubled argument. It avoids a high-moment estimate.
-/
namespace A091366.LocalApprox
open Finset Filter Topology

lemma taylor_tilt (z : ℂ) (D : ℕ) :
    ‖Complex.exp z - ∑ m ∈ range D, z ^ m / m.factorial‖ ≤
      Real.exp (2 * ‖z‖) / 2^D := by
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z D).trans ?_
  have h := (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h
  refine le_of_tendsto (h.sub_const (∑ m ∈ range D, ‖z‖ ^ m / m.factorial)) ?_
  filter_upwards [eventually_ge_atTop D] with n hn
  rw [← sum_Ico_eq_sub _ hn, le_div_iff₀ (by positivity), Finset.sum_mul]
  have hn0 : 0 ≤ 2 * ‖z‖ := by positivity
  calc
    _ ≤ ∑ m ∈ Ico D n, (2 * ‖z‖)^m / m.factorial := by
      refine Finset.sum_le_sum ?_
      intro m hm
      rw [mul_pow, div_mul_eq_mul_div, mul_comm (‖z‖^m)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_Ico.mp hm).1)
        (by positivity)) (by positivity)
    _ ≤ ∑ m ∈ range n, (2 * ‖z‖)^m / m.factorial :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
        (fun m _ _ => by positivity)
    _ ≤ Real.exp (2 * ‖z‖) := Real.sum_le_exp_of_nonneg hn0 _

lemma taylor_imaginary (x : ℝ) (D : ℕ) :
    ‖Complex.exp (x * Complex.I) -
        ∑ m ∈ range D, ((x : ℂ) * Complex.I) ^ m / m.factorial‖ ≤
      (Real.exp (2*x) + Real.exp (-(2*x))) / 2^D := by
  refine (taylor_tilt _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma prime_taylor (P : Finset ℕ) (X : ℕ → ℝ) (w : ℕ → ℂ)
    (hw : ∀ p ∈ P, ‖w p‖ ≤ 1) (D : ℕ) :
    ‖(∑ p ∈ P, w p * Complex.exp (X p * Complex.I)) -
      ∑ m ∈ range D, (∑ p ∈ P, w p * ((X p : ℂ) * Complex.I)^m) / m.factorial‖ ≤
    ((∑ p ∈ P, Real.exp (2*X p)) + (∑ p ∈ P, Real.exp (-(2*X p)))) / 2^D := by
  simp_rw [Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm (s := range D), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro p hp
  rw [← Finset.mul_sum, ← mul_sub, norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hw p hp)) ?_
  exact taylor_imaginary (X p) D

end A091366.LocalApprox

/-!
A091366. Quantitative local estimate for the independent decimal model.
All constants come from the uniform distribution on {0,...,9}.
-/

namespace A091366.LocalApprox
open Finset

noncomputable def weight (d : ℕ) : ℝ := (d:ℝ)^3 - 405/2
noncomputable def mgf (u : ℂ) : ℂ := (∑ d ∈ range 10, Complex.exp (u * weight d)) / 10

lemma weight_sum : ∑ d ∈ range 10, weight d = 0 := by
  norm_num [Finset.sum_range_succ, weight]

lemma variance_sum : ∑ d ∈ range 10, (weight d)^2 = 10 * (227337/4 : ℝ) := by
  norm_num [Finset.sum_range_succ, weight]

lemma weight_bound (d : ℕ) (hd : d ∈ range 10) : |weight d| ≤ 600 := by
  have h := mem_range.mp hd
  have hu : (d:ℝ) ≤ 9 := by exact_mod_cast (show d ≤ 9 by omega)
  have hlo : 0 ≤ (d:ℝ) := by positivity
  unfold weight
  have h3 := pow_le_pow_left₀ hlo hu 3
  exact abs_le.mpr ⟨by linarith [pow_nonneg hlo 3], by linarith⟩

lemma weighted_norm (u : ℂ) (hu : ‖u‖ ≤ 1/600) (d : ℕ) (hd : d ∈ range 10) :
    ‖u * weight d‖ ≤ 600 * ‖u‖ ∧ ‖u * weight d‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  have h := mul_le_mul_of_nonneg_right (weight_bound d hd) (norm_nonneg u)
  exact ⟨h, h.trans (by linarith)⟩

lemma third_order (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z^2/2)‖ ≤ ‖z‖^3 := by
  have h := Complex.exp_bound hz (by decide : 0 < 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h, pow_nonneg (norm_nonneg z) 3]

lemma mean_quadratic (u : ℂ) :
    (∑ d ∈ range 10, (1 + u * weight d + (u * weight d)^2 / 2)) / 10 =
    1 + (227337/8 : ℂ) * u^2 := by
  simp_rw [mul_pow, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, variance_sum, weight_sum]
  simp
  ring

lemma mgf_quadratic (u : ℂ) (hu : ‖u‖ ≤ 1/600) :
    ‖mgf u - (1 + (227337/8 : ℂ) * u^2)‖ ≤ (600*‖u‖)^3 := by
  rw [← mean_quadratic u, mgf, ← sub_div, ← Finset.sum_sub_distrib, norm_div]
  have hs : ‖∑ d ∈ range 10,
      (Complex.exp (u * weight d) - (1 + u * weight d + (u * weight d)^2 / 2))‖ ≤
      ∑ _d ∈ range 10, (600*‖u‖)^3 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro d hd
    obtain ⟨h1, h2⟩ := weighted_norm u hu d hd
    exact (third_order _ h2).trans (pow_le_pow_left₀ (norm_nonneg _) h1 3)
  refine le_trans (div_le_div_of_nonneg_right hs (norm_nonneg _)) ?_
  norm_num

lemma mgf_unit (u : ℝ) : ‖mgf (u * Complex.I)‖ ≤ 1 := by
  unfold mgf
  rw [norm_div]
  have hs : ‖∑ d ∈ range 10, Complex.exp (u * Complex.I * weight d)‖ ≤ ∑ _d ∈ range 10, (1:ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro d _
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine le_trans (div_le_div_of_nonneg_right hs (norm_nonneg _)) ?_
  norm_num

lemma mgf_gauss (u : ℝ) (hu : |u| ≤ 1/600) :
    ‖mgf (u * Complex.I) - Real.exp (-(227337/8)*u^2)‖ ≤ 2000000000 * |u|^3 := by
  have hi : ‖(u:ℂ) * Complex.I‖ = |u| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hm := mgf_quadratic _ (hi.le.trans hu)
  rw [hi, mul_pow, Complex.I_sq] at hm
  let x : ℝ := -(227337/8)*u^2
  have hx : ‖x‖ = (227337/8) * |u|^2 := by
    unfold x
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 227337/8),
      abs_of_nonneg (sq_nonneg _), sq_abs]
  have hx1 : ‖x‖ ≤ 1 := by
    rw [hx]
    linarith [pow_le_pow_left₀ (abs_nonneg u) hu 2]
  have he := Real.norm_exp_sub_one_sub_id_le hx1
  have hm' : ‖mgf (u * Complex.I) - (↑(1+x : ℝ) : ℂ)‖ ≤ (600*|u|)^3 := by
    unfold x
    push_cast
    convert hm using 3
    ring
  have he' : ‖(↑(1+x : ℝ) : ℂ) - Real.exp x‖ ≤ ‖x‖^2 := by
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, ← sub_sub]
    exact he
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (↑(1+x : ℝ) : ℂ) _) ?_
  rw [hx] at he'
  linarith only [hm', he', pow_nonneg (abs_nonneg u) 3,
    mul_le_mul_of_nonneg_right hu (pow_nonneg (abs_nonneg u) 3)]

lemma unit_pow_diff (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u^n - v^n‖ ≤ n * ‖u-v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
      show u^n*u - v^n*v = (u^n-v^n)*u + v^n*(u-v) by ring]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans ih
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)

lemma product_gauss (u : ℝ) (hu : |u| ≤ 1/600) (n : ℕ) :
    ‖(mgf (u * Complex.I))^n - Real.exp (n * (-(227337/8)*u^2))‖ ≤
      n * (2000000000 * |u|^3) := by
  have hv : ‖(↑(Real.exp (-(227337/8)*u^2)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  rw [Real.exp_nat_mul, Complex.ofReal_pow]
  exact (unit_pow_diff _ _ (mgf_unit u) hv n).trans
    (mul_le_mul_of_nonneg_left (mgf_gauss u hu) (by positivity))

end A091366.LocalApprox

/-! Exact factorization over the retained decimal positions. -/
namespace A091366.LocalApprox
open Finset

noncomputable def centered : ℕ → ℕ → ℝ
  | 0, _ => 0
  | j+1, n => centered j (n/10) + weight (n%10)

lemma block_sum {α : Type} [AddCommMonoid α] (m k : ℕ) (f : ℕ → α) :
    (∑ n ∈ range (m*k), f n) =
      ∑ a ∈ range m, ∑ d ∈ range k, f (a*k+d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma split_digit (j a d : ℕ) (hd : d ∈ range 10) :
    centered (j+1) (a*10+d) = centered j a + weight d := by
  have h := mem_range.mp hd
  rw [centered, show (a*10+d)/10 = a by omega, show (a*10+d)%10 = d by omega]

lemma independent_digits (j : ℕ) (v : ℂ) :
    (∑ n ∈ range (10^j), Complex.exp (v * centered j n)) = (10:ℂ)^j * (mgf v)^j := by
  induction j with
  | zero => simp [centered]
  | succ j ih =>
    rw [pow_succ, block_sum]
    calc
      _ = ∑ a ∈ range (10^j), ∑ d ∈ range 10,
          Complex.exp (v * centered j a) * Complex.exp (v * weight d) := by
        refine Finset.sum_congr rfl ?_
        intro a _
        refine Finset.sum_congr rfl ?_
        intro d hd
        rw [split_digit j a d hd, Complex.ofReal_add, mul_add, Complex.exp_add]
      _ = _ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [ih, pow_succ, pow_succ (mgf v)]
        unfold mgf
        ring

lemma independent_block (j k : ℕ) (v : ℂ) :
    (∑ n ∈ range (10^j*10^k), Complex.exp (v * centered j (n/10^k))) =
      (10:ℂ)^j * 10^k * (mgf v)^j := by
  rw [block_sum]
  calc
    _ = ∑ a ∈ range (10^j), ∑ _d ∈ range (10^k), Complex.exp (v * centered j a) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro d hd
      rw [Nat.mul_comm a, Nat.mul_add_div (by positivity : 0 < 10^k),
          Nat.div_eq_of_lt (mem_range.mp hd), add_zero]
    _ = _ := by
      simp only [Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum, independent_digits]
      push_cast
      ring

lemma real_mgf_bound (v : ℝ) (hv : |v| ≤ 1/600) :
    ‖mgf v‖ ≤ Real.exp (400000*v^2) := by
  have hn : ‖(v:ℂ)‖ = |v| := by simp
  have hq := mgf_quadratic (v:ℂ) (hn.le.trans hv)
  have hv' : ‖(1 : ℂ) + (227337/8 : ℂ) * (v : ℂ)^2‖ ≤ 1 + 227337/8 * |v|^2 := by
    refine (norm_add_le ..).trans ?_
    norm_num [norm_div, norm_mul, norm_pow]
  refine le_trans (norm_le_norm_sub_add _ (1 + (227337/8 : ℂ) * (v:ℂ)^2)) ?_
  refine le_trans (add_le_add hq hv') ?_
  rw [hn, sq_abs]
  linarith only [ Real.add_one_le_exp (400000*v^2), sq_nonneg v,
    mul_le_mul_of_nonneg_right hv (sq_nonneg v), sq_abs v,
    show |v|^3 = |v| * v^2 by rw [pow_succ', sq_abs]]

lemma real_block_bound (j k : ℕ) (v : ℝ) (hv : |v| ≤ 1/600) :
    (∑ n ∈ range (10^j*10^k), Real.exp (v * centered j (n/10^k))) ≤
      (10:ℝ)^j * 10^k * Real.exp (j * (400000*v^2)) := by
  let S := ∑ n ∈ range (10^j*10^k), Real.exp (v * centered j (n/10^k))
  have hs : S = ‖(S:ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    unfold S
    exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  change S ≤ _
  rw [hs]
  unfold S
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [independent_block, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    Real.exp_nat_mul]
  norm_num
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (real_mgf_bound v hv) j) (by positivity)

end A091366.LocalApprox

/-! Domination of both tilted errors by complete periods. -/
namespace A091366.LocalApprox
open Finset

lemma centered_period (j n b : ℕ) :
    centered j (n+b*10^j) = centered j n := by
  induction j generalizing n with
  | zero => simp [centered]
  | succ j ih =>
    rw [centered, centered, pow_succ, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by decide),
      Nat.add_mul_mod_self_right, ih]

lemma positive_cover (P : Finset ℕ) (j k b : ℕ)
    (hP : P ⊆ range (b*(10^j*10^k))) (v : ℝ) (hv : |v| ≤ 1/600) :
    (∑ n ∈ P, Real.exp (v * centered j (n/10^k))) ≤
      (b:ℝ) * ((10:ℝ)^j * 10^k * Real.exp (j * (400000*v^2))) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => (Real.exp_pos _).le)).trans ?_
  rw [block_sum]
  calc
    _ = ∑ _a ∈ range b, ∑ n ∈ range (10^j*10^k), Real.exp (v * centered j (n/10^k)) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), centered_period]
    _ ≤ _ := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (real_block_bound j k v hv) (by positivity)

lemma tilted_cover (P : Finset ℕ) (j k b D : ℕ)
    (hP : P ⊆ range (b*(10^j*10^k))) (u : ℝ) (hu : |2*u| ≤ 1/600)
    (w : ℕ → ℂ) (hw : ∀ p ∈ P, ‖w p‖ ≤ 1) :
    let X := fun p : ℕ => u * centered j (p/10^k)
    ‖(∑ p ∈ P, w p * Complex.exp (X p * Complex.I)) -
      ∑ m ∈ range D, (∑ p ∈ P, w p * ((X p : ℂ) * Complex.I)^m) / m.factorial‖ ≤
      2 * b * ((10:ℝ)^j * 10^k * Real.exp (j * (400000*(2*u)^2))) / 2^D := by
  intro X
  refine (prime_taylor P X w hw D).trans ?_
  have h₁ := positive_cover P j k b hP (2*u) hu
  have h₂ := positive_cover P j k b hP (-(2*u)) (by rwa [abs_neg])
  rw [neg_sq, ← neg_mul] at h₂
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold X
  simp_rw [← mul_assoc 2 u, ← neg_mul]
  refine le_trans (add_le_add h₁ h₂) ?_
  ring_nf
  exact le_rfl

end A091366.LocalApprox

/-! Removing the two outer groups of decimal digits costs O(K|t|) per prime. -/
namespace A091366.LocalApprox
open Finset OMA.S_oeis_a091366_c2

lemma drop_digit (n : ℕ) : s3 n = s3 (n/10) + (n%10)^3 := by
  by_cases hn : n = 0
  · subst n; simp [s3]
  unfold s3
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.map_cons,
    List.sum_cons, Nat.add_comm]

lemma mean_split (j n : ℕ) :
    centered j n = (s3 n : ℝ) - s3 (n/10^j) - j*(405/2:ℝ) := by
  induction j generalizing n with
  | zero => simp [centered]
  | succ j ih =>
    rw [centered, ih, Nat.div_div_eq_div_mul, pow_succ', drop_digit n]
    unfold weight
    push_cast
    ring

lemma digit_loss (k n : ℕ) :
    (0:ℝ) ≤ (s3 n : ℝ) - s3 (n/10^k) ∧ (s3 n : ℝ) - s3 (n/10^k) ≤ 729*k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih (n/10)
    have hb : ((n%10:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show n%10 ≤ 9 by omega)
    have hd := pow_le_pow_left₀ (by positivity) hb 3
    rw [Nat.div_div_eq_div_mul] at h₁ h₂
    rw [pow_succ', drop_digit n]
    push_cast
    constructor
    · linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (n%10)) 3]
    · linarith

lemma trim_loss (j k n : ℕ) (hn : n < 10^(k+1) * (10^j*10^k))
    (c : ℝ) (hc : |c - j*(405/2:ℝ)| ≤ 405/2*(2*k+1)) :
    |(s3 n : ℝ) - c - centered j (n/10^k)| ≤ 1000*(2*k+1) := by
  have h := digit_loss k n
  have htop := (digit_loss (k+1) ((n/10^k)/10^j)).2
  have hd : ((n/10^k)/10^j)/10^(k+1) = 0 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (by convert hn using 1; ring)
  have hs : s3 0 = 0 := by simp [s3]
  rw [hd, hs, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at htop
  rw [mean_split]
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  have h₀ : 0 ≤ (s3 ((n/10^k)/10^j) : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, Nat.cast_nonneg (α := ℝ) k]

lemma trim_cos (j k p : ℕ) (hp : p < 10^(k+1) * (10^j*10^k))
    (c : ℝ) (hc : |c - j*(405/2:ℝ)| ≤ 405/2*(2*k+1)) (t z : ℝ) :
    |Real.cos ((t+z)*(2*((s3 p:ℝ)-c)*Real.pi)) -
      Real.cos (z*(2*((s3 p:ℝ)-c)*Real.pi) + (2*Real.pi*t)*centered j (p/10^k))| ≤
      |2*Real.pi*t| * (1000*(2*k+1)) := by
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [show (t+z)*(2*((s3 p:ℝ)-c)*Real.pi) -
      (z*(2*((s3 p:ℝ)-c)*Real.pi) + (2*Real.pi*t)*centered j (p/10^k)) =
      (2*Real.pi*t)*((s3 p:ℝ)-c-centered j (p/10^k)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (trim_loss j k p hp c hc) (abs_nonneg _)

end A091366.LocalApprox

/-!
A091366. Finite quantitative reduction of the near-zero estimate to
comparison of Taylor polynomials on primes and on a complete period.
-/

namespace A091366.LocalApprox
open Finset OMA.S_oeis_a091366_c2

noncomputable def Taylor (P : Finset ℕ) (j k D : ℕ) (u : ℝ) (w : ℕ → ℂ) : ℂ :=
  ∑ m ∈ range D, (∑ p ∈ P, w p *
    ((↑(u * centered j (p/10^k) : ℝ) : ℂ) * Complex.I)^m) / m.factorial

noncomputable def averagedTaylor (j k D : ℕ) (u : ℝ) : ℂ :=
  Taylor (range (10^j*10^k)) j k D u (fun _ => 1) / ((10:ℂ)^j*10^k)

lemma average_error (j k D : ℕ) (u : ℝ) (hu : |2*u| ≤ 1/600) :
    ‖averagedTaylor j k D u - (mgf (u * Complex.I))^j‖ ≤
      2 * Real.exp (j * (400000*(2*u)^2)) / 2^D := by
  let P := range (10^j*10^k)
  have hc := tilted_cover P j k 1 D (by simp [P]) u hu (fun _ => 1) (by simp)
  have he : (∑ p ∈ P, (1:ℂ) * Complex.exp (↑(u * centered j (p/10^k) : ℝ) * Complex.I)) =
      (10:ℂ)^j * 10^k * (mgf (u * Complex.I))^j := by
    rw [← independent_block]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [one_mul, Complex.ofReal_mul, mul_right_comm]
  change ‖(∑ p ∈ P, (1:ℂ) * Complex.exp (↑(u * centered j (p/10^k) : ℝ) * Complex.I)) -
      Taylor P j k D u (fun _ => 1)‖ ≤ _ at hc
  rw [he, norm_sub_rev] at hc
  unfold averagedTaylor
  rw [div_sub' (by exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)) : (10:ℂ)^j*10^k ≠ 0), norm_div, norm_mul, norm_pow, norm_pow]
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
  norm_num
  field_simp
  linarith

lemma compare_weighted (P : Finset ℕ) (j k b D : ℕ)
    (hP : P ⊆ range (b*(10^j*10^k))) (u : ℝ) (hu : |2*u| ≤ 1/600)
    (w : ℕ → ℂ) (hw : ∀ p ∈ P, ‖w p‖ ≤ 1)
    (E : ℝ) (hE : ‖Taylor P j k D u w - (∑ p ∈ P, w p) * averagedTaylor j k D u‖ ≤ E) :
    ‖(∑ p ∈ P, w p * Complex.exp (↑(u * centered j (p/10^k) : ℝ) * Complex.I)) -
      (∑ p ∈ P, w p) * Real.exp (j * (-(227337/8)*u^2))‖ ≤
      2 * b * ((10:ℝ)^j * 10^k * Real.exp (j * (400000*(2*u)^2))) / 2^D +
      (E + P.card * (2 * Real.exp (j * (400000*(2*u)^2)) / 2^D +
        j * (2000000000 * |u|^3))) := by
  have hsmall : |u| ≤ 1/600 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
    linarith
  have hbound : ‖∑ p ∈ P, w p‖ ≤ (P.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum hw)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Taylor P j k D u w) _).trans ?_
  refine add_le_add (tilted_cover P j k b D hP u hu w hw) ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((∑ p ∈ P, w p)*averagedTaylor j k D u) _).trans ?_
  refine add_le_add hE ?_
  rw [← mul_sub, norm_mul]
  refine mul_le_mul hbound ?_ (norm_nonneg _) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((mgf (u * Complex.I))^j) _).trans ?_
  exact add_le_add (average_error j k D u hu) (product_gauss u hsmall j)

noncomputable def twist (z c : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (↑(z * (2 * ((s3 p:ℝ)-c) * Real.pi) : ℝ) * Complex.I)

lemma real_local (P : Finset ℕ) (j k D : ℕ)
    (hP : P ⊆ range (10^(k+1)*(10^j*10^k))) (t z c : ℝ)
    (hc : |c - j*(405/2:ℝ)| ≤ 405/2*(2*k+1))
    (hu : |2*(2*Real.pi*t)| ≤ 1/600)
    (E : ℝ) (hE : ‖Taylor P j k D (2*Real.pi*t) (twist z c) -
      (∑ p ∈ P, twist z c p) * averagedTaylor j k D (2*Real.pi*t)‖ ≤ E) :
    let u := 2*Real.pi*t
    let F (v : ℝ) := ∑ p ∈ P, Real.cos (v * (2 * ((s3 p:ℝ)-c) * Real.pi))
    F z * Real.exp (j * (-(227337/8)*u^2)) -
      (2 * (10:ℝ)^(k+1) * (10^j * 10^k * Real.exp (j * (400000*(2*u)^2))) / 2^D +
      (E + P.card * (2 * Real.exp (j * (400000*(2*u)^2)) / 2^D +
        j * (2000000000 * |u|^3))) + P.card*(|u| * (1000*(2*k+1)))) ≤ F (t+z) := by
  intro u F
  let W := ∑ p ∈ P, twist z c p
  let S := ∑ p ∈ P, twist z c p *
    Complex.exp (↑(u * centered j (p/10^k) : ℝ) * Complex.I)
  let G := Real.exp (j * (-(227337/8)*u^2))
  have hw : ∀ p ∈ P, ‖twist z c p‖ ≤ 1 := fun _ _ =>
    (Complex.norm_exp_ofReal_mul_I _).le
  have h := (abs_le.mp (Complex.abs_re_le_norm (S-W*G))).1
  have h1 := (neg_le_neg (compare_weighted P j k _ D hP u hu _ hw E hE)).trans h
  have hw' : W.re = F z := by
    unfold W F twist
    rw [Complex.re_sum]
    simp only [Complex.exp_ofReal_mul_I_re]
  rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, hw'] at h1
  have h2 : S.re - F (t+z) ≤ P.card*(|u| * (1000*(2*k+1))) := by
    unfold S F
    rw [Complex.re_sum, ← Finset.sum_sub_distrib]
    have hsum := Finset.sum_le_sum (s := P)
      (f := fun p => (twist z c p * Complex.exp (↑(u * centered j (p/10^k) : ℝ) * Complex.I)).re -
        Real.cos ((t+z)*(2*((s3 p:ℝ)-c)*Real.pi)))
      (g := fun _ => |u| * (1000*(2*k+1))) (by
        intro p hp
        rw [twist, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
        exact (sub_le_iff_le_add.mpr (by
          linarith only [(abs_le.mp (trim_cos j k p (mem_range.mp (hP hp)) c hc t z)).1])))
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1
  change F z * G - _ ≤ _
  linarith only [h1, h2]

end A091366.LocalApprox

/-! Replacing the retained length by the full logarithmic length. -/
namespace A091366.LocalApprox
open Finset OMA.S_oeis_a091366_c2

lemma exp_negative_lip {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x-y| := by
  have aux (a b : ℝ) (ha : a ≤ 0) : Real.exp a - Real.exp b ≤ |a-b| := by
    by_cases h : b ≤ a
    · have hab := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
      rw [← Real.exp_add, show a+(b-a)=b by ring] at hab
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hab, mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr ha)
        (sub_nonneg.mpr h)]
    · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr (le_of_not_ge h))).trans (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [aux y x hy, abs_sub_comm x y], aux x y hx⟩

lemma shift_length (j : ℕ) (ℓ u R : ℝ) (hℓ : 0 ≤ ℓ) :
    R * Real.exp (ℓ * (-(227337/8)*u^2)) -
    |R| * (|ℓ-j| * ((227337/8)*u^2)) ≤ R * Real.exp (j * (-(227337/8)*u^2)) := by
  have hp : -(227337/8)*u^2 ≤ 0 := by nlinarith
  have he := exp_negative_lip (mul_nonpos_of_nonneg_of_nonpos hℓ hp)
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hp)
  rw [← sub_mul, abs_mul, abs_of_nonpos hp, show -(-(227337/8)*u^2) = (227337/8)*u^2 by ring] at he
  rw [sub_le_comm, ← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _))

lemma abs_coeff (P : Finset ℕ) (c z : ℝ) :
    |∑ p ∈ P, Real.cos (z*(2*((s3 p:ℝ)-c)*Real.pi))| ≤ (P.card:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun p (_ : p ∈ P) =>
    Real.abs_cos_le_one (z*(2*((s3 p:ℝ)-c)*Real.pi)))) ?_
  simp

end A091366.LocalApprox

namespace A091366.LocalApprox
open Filter Finset OMA.S_oeis_a091366_c2

/-- Error budget at the chosen digit cutoffs, on the original Fourier scale. -/
noncomputable def budget (j k D : ℕ) (u ℓ N E : ℝ) : ℝ :=
  N * (|ℓ-j| * ((227337/8)*u^2)) +
    (2 * (10:ℝ)^(k+1) * (10^j * 10^k * Real.exp (j * (400000*(2*u)^2))) / 2^D +
      (E + N * (2 * Real.exp (j * (400000*(2*u)^2)) / 2^D +
        j * (2000000000 * |u|^3))) + N*(|u| * (1000*(2*k+1))))

/-- This statement singles out the finite Taylor comparison and the scalar
choices needed to use it. -/
def TaylorComparison : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ y : ℝ in atTop, ∀ c : ℕ,
    (c : ℝ) = Real.log y / (2 * Real.log 10 / 405) →
    ∀ t : ℝ, |t| ≤ Real.log y ^ (-(15/32) : ℝ) →
    ∀ z : ℝ, (z = -(1/3) ∨ z = 0 ∨ z = 1/3) →
    let P := (range (⌊y⌋₊+1)).filter Nat.Prime
    let u := 2 * Real.pi * t
    let ℓ := Real.log y / Real.log 10
    ∃ (j k D : ℕ) (E : ℝ), P ⊆ range (10^(k+1)*(10^j*10^k)) ∧
      |(c : ℝ) - j*(405/2:ℝ)| ≤ 405/2*(2*k+1) ∧ |2*u| ≤ 1/600 ∧
      ‖Taylor P j k D u (twist z c) - (∑ p ∈ P, twist z c p) * averagedTaylor j k D u‖ ≤ E ∧
      budget j k D u ℓ P.card E ≤ B * P.card * Real.log y ^ (-(9/32) : ℝ)

theorem from_taylor : TaylorComparison → OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨B,hB,h⟩
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨(227337/8)*(2*Real.pi)^2/Real.log 10, B, by positivity, hB, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with y hy h1
  intro c hc t ht z hz
  obtain ⟨j,k,D,E,hp,hc',hu,he,hbudget⟩ := hy c hc t ht z hz
  let P := (range (⌊y⌋₊+1)).filter Nat.Prime
  let F (v : ℝ) := ∑ p ∈ P, Real.cos (v * (2 * ((s3 p : ℝ)-c) * Real.pi))
  let ℓ := Real.log y / Real.log 10
  let u := 2 * Real.pi * t
  have hl : 0 ≤ ℓ := div_nonneg (Real.log_nonneg h1) h10.le
  have hscale : -((227337/8)*(2*Real.pi)^2/Real.log 10) * (t^2 * Real.log y) =
      ℓ * (-(227337/8)*u^2) := by unfold ℓ u; ring
  have hshift := shift_length j ℓ u (F z) hl
  have hbound : |F z| * (|ℓ-j| * ((227337/8)*u^2)) ≤
      (P.card:ℝ) * (|ℓ-j| * ((227337/8)*u^2)) :=
    mul_le_mul_of_nonneg_right (abs_coeff P c z) (by positivity)
  have hr := real_local P j k D hp t z c hc' hu E he
  change F z * Real.exp _ - _ ≤ F (t+z)
  rw [hscale]
  refine le_trans (sub_le_sub le_rfl hbudget) ?_
  unfold budget
  exact le_trans (by linarith only [hshift, hbound]) hr

end A091366.LocalApprox

namespace A091366.LocalApprox
open Filter Topology

lemma small_power (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C * L ^ (1/16:ℝ) + 2*Real.log L ≤
      L ^ (1/8:ℝ) * Real.log 2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).def
    (show 0 < Real.log 2 / 4 by positivity)
  have hs := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [eventually_ge_atTop (1:ℝ), hlog,
    hs.eventually (eventually_ge_atTop (2*C/Real.log 2))] with L hl h h'
  have hL := zero_lt_one.trans_le hl
  change ‖Real.log L‖ ≤ Real.log 2 / 4 * ‖L ^ (1/8:ℝ)‖ at h
  rw [Real.norm_of_nonneg (Real.log_nonneg hl), Real.norm_of_nonneg (by positivity)] at h
  change 2*C / Real.log 2 ≤ L ^ (1/16:ℝ) at h'
  have h'' := mul_le_mul_of_nonneg_left ((div_le_iff₀ h2).mp h') (by positivity : 0 ≤ L ^ (1/16:ℝ))
  rw [← mul_assoc (L ^ (1/16:ℝ)) (L ^ (1/16:ℝ)), ← Real.rpow_add hL, show (1/16:ℝ)+1/16=1/8 by norm_num] at h''
  linarith

lemma tilt_decay :
    ∀ᶠ L : ℝ in atTop, ∀ (j : ℕ) (u : ℝ), (j:ℝ) ≤ L →
      |u| ≤ (2*Real.pi) * L ^ (-(15/32):ℝ) →
      |2*u| ≤ 1/600 ∧
      Real.exp (j * (400000*(2*u)^2)) / 2^⌈L ^ (1/8:ℝ)⌉₊ ≤ (L^2)⁻¹ := by
  let C := 400000 * (2 * (2 * Real.pi))^2
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 15/32)).const_mul
    (2*(2*Real.pi))
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop (1:ℝ), small_power C,
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/600))] with L hl hs hlim'
  intro j u hj hu
  have hL := zero_lt_one.trans_le hl
  have hu' : |2*u| ≤ 2*(2*Real.pi) * L ^ (-(15/32):ℝ) := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), mul_assoc 2 (2*Real.pi)]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  refine ⟨hu'.trans (le_of_lt hlim'), ?_⟩
  have he : (j:ℝ) * (400000*(2*u)^2) ≤ C * L ^ (1/16:ℝ) := by
    have hu2 := pow_le_pow_left₀ (abs_nonneg _) hu' 2
    rw [sq_abs, mul_pow (2*(2*Real.pi))] at hu2
    refine (mul_le_mul hj (mul_le_mul_of_nonneg_left hu2 (by norm_num : (0:ℝ)≤400000))
      (by positivity) hL.le).trans ?_
    have hp : (L ^ (-(15/32):ℝ))^2 * L = L ^ (1/16:ℝ) := by
      rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add_one hL.ne']
      norm_num
    rw [← hp]
    unfold C
    exact le_of_eq (by ring)
  have hD := mul_le_mul_of_nonneg_right (Nat.le_ceil (L ^ (1/8:ℝ))) h2.le
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_inv, Real.log_pow]
  push_cast
  linarith only [he, hs, hD]

end A091366.LocalApprox


namespace A091366.LocalApprox
open Filter Topology Finset

lemma small_arguments (L A u : ℝ) (j k : ℕ) (hL : 1 ≤ L) (hA : 0 < A)
    (hj : (j:ℝ) ≤ L) (hk : 2*(k:ℝ)+1 ≤ 5 * L ^ (3/16:ℝ))
    (hu : |u| ≤ A * L ^ (-(15/32):ℝ)) :
    (2*(k:ℝ)+1) * |u| ≤ 5*A * L ^ (-(9/32):ℝ) ∧
    j * |u|^3 ≤ A^3 * L ^ (-(9/32):ℝ) := by
  have hl := zero_lt_one.trans_le hL
  constructor
  · refine (mul_le_mul hk hu (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.rpow_add hl,
      show (3/16:ℝ) + -(15/32) = -(9/32) by norm_num]
  · refine (mul_le_mul hj (pow_le_pow_left₀ (abs_nonneg _) hu 3) (by positivity) hl.le).trans ?_
    rw [mul_pow, mul_left_comm L, mul_comm L, ← Real.rpow_mul_natCast hl.le, ← Real.rpow_add_one hl.ne']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
      (by positivity)

lemma tilted_conversion (L y N U : ℝ) (hL : 1 ≤ L) (hN : 0 ≤ N)
    (hU : 0 ≤ U) (hb : U ≤ 10*y) (hp : y * Real.log 2 / 2 ≤ N * L)
    (F : ℝ) (_hf : 0 ≤ F) (hF : F ≤ (L^2)⁻¹) :
    2*U*F ≤ 40 / Real.log 2 * N * L ^ (-(9/32):ℝ) ∧
      2*F ≤ 2 * L ^ (-(9/32):ℝ) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl := zero_lt_one.trans_le hL
  have hr : L⁻¹ ≤ L ^ (-(9/32):ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  constructor
  · refine (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2 * U)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 40 / Real.log 2 * N))
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hl]
    have hu : 2*U ≤ 40 / Real.log 2 * N * L := by
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ h2]
      linarith only [hp, mul_le_mul_of_nonneg_right hb h2.le]
    exact le_trans (mul_le_mul_of_nonneg_right hu hl.le) (le_of_eq (by ring))
  · have hs : (L^2)⁻¹ ≤ L⁻¹ := by
      exact inv_anti₀ hl (by nlinarith)
    exact mul_le_mul_of_nonneg_left ((hF.trans hs).trans hr) (by norm_num)

noncomputable def localConstant (A : ℝ) : ℝ :=
  (227337/8+1000)*5*A + 2000000000*A^3 + 3 + 40/Real.log 2

set_option maxHeartbeats 800000 in
lemma budget_le (L y ℓ N A u : ℝ) (j k D : ℕ) (hL : 1 ≤ L) (hN : 0 ≤ N)
    (hA : 0 < A) (hp : y * Real.log 2 / 2 ≤ N*L)
    (hj : (j:ℝ) ≤ L) (hk : 2*(k:ℝ)+1 ≤ 5 * L ^ (3/16:ℝ))
    (hℓ : |ℓ-j| ≤ 2*k+1) (hU : (10:ℝ)^(k+1)*(10^j*10^k) ≤ 10*y)
    (hu : |u| ≤ A * L ^ (-(15/32):ℝ))
    (hu' : |2*u| ≤ 1/600)
    (hF : Real.exp (j * (400000*(2*u)^2)) / 2^D ≤ (L^2)⁻¹) :
    budget j k D u ℓ N (N * L ^ (-(9/32):ℝ)) ≤
      localConstant A * N * L ^ (-(9/32):ℝ) := by
  have hsq : u^2 ≤ |u| := by
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at hu'
    nlinarith [abs_nonneg u, sq_abs u]
  obtain ⟨hku,hju⟩ := small_arguments L A u j k hL hA hj hk hu
  obtain ⟨hh₁,hh₂⟩ := tilted_conversion L y N _ hL hN (by positivity) hU hp _ (by positivity) hF
  have hshift := (mul_le_mul hℓ hsq (sq_nonneg _) (by positivity)).trans hku
  unfold budget localConstant
  simp only [div_eq_mul_inv _ ((2:ℝ)^D)] at hh₁ hh₂ ⊢
  linarith only [hh₁, mul_le_mul_of_nonneg_left hh₂ hN,
    mul_le_mul_of_nonneg_left hshift hN, mul_le_mul_of_nonneg_left hku hN,
    mul_le_mul_of_nonneg_left hju hN]

end A091366.LocalApprox


namespace A091366.LocalApprox
open Filter Topology Finset OMA.S_oeis_a091366_c2

/-- The Taylor-polynomial estimate at the specific decimal scales. -/
def TaylorDensity : Prop :=
  ∀ᶠ y : ℝ in atTop, ∀ c : ℕ,
    (c : ℝ) = Real.log y / (2 * Real.log 10 / 405) →
    ∀ t : ℝ, |t| ≤ Real.log y ^ (-(15/32) : ℝ) →
    ∀ z : ℝ, (z = -(1/3) ∨ z = 0 ∨ z = 1/3) →
    let P := (range (⌊y⌋₊+1)).filter Nat.Prime
    let u := 2 * Real.pi * t
    let L := Real.log y
    let k := ⌈L^(3/16:ℝ)⌉₊
    let j := ⌊L / Real.log 10⌋₊ - 2*k
    let D := ⌈L^(1/8:ℝ)⌉₊
    ‖Taylor P j k D u (twist z c) -
      (∑ p ∈ P, twist z c p) * averagedTaylor j k D u‖ ≤
      (P.card:ℝ) * L ^ (-(9/32):ℝ)

set_option maxHeartbeats 800000 in
theorem from_density : TaylorDensity → TaylorComparison := by
  intro bound
  let A := 2 * Real.pi
  have ha : 0 < A := by unfold A; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨localConstant A, by unfold localConstant; positivity, ?_⟩
  filter_upwards [bound, digit_scale, OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.prime_lower,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually tilt_decay] with y he hs hπ hl hdec
  intro c hc t ht z hz P u ℓ
  let L := Real.log y
  let k := ⌈L^(3/16:ℝ)⌉₊
  let j := ⌊ℓ⌋₊ - 2*k
  let D := ⌈L^(1/8:ℝ)⌉₊
  obtain ⟨hfit, hj, hℓ, hk, hcover, hmass⟩ := hs
  have hu : |u| ≤ A * L ^ (-(15/32):ℝ) := by
    change |A*t| ≤ _
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left ht ha.le
  obtain ⟨hsmall,hF⟩ := hdec j u hj hu
  have hcount : P ⊆ range (10^(k+1)*(10^j*10^k)) := by
    intro p hp
    exact mem_range.mpr (lt_of_le_of_lt (Nat.le_of_lt_succ
      (mem_range.mp (mem_filter.mp hp).1)) hcover)
  have hmean : |(c:ℝ) - j*(405/2:ℝ)| ≤ 405/2*(2*k+1) := by
    have hceq : (c:ℝ) = ℓ * (405/2) := by
      rw [hc]
      unfold ℓ
      ring
    rw [hceq, ← sub_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 405/2), mul_comm]
    exact mul_le_mul_of_nonneg_left hℓ (by norm_num)
  exact ⟨j,k,D,(P.card:ℝ) * L ^ (-(9/32):ℝ),hcount,hmean,hsmall,he c hc t ht z hz,
    budget_le L y ℓ P.card A u j k D hl (by positivity) ha hπ hj hk hℓ hmass hu hsmall hF⟩

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset

/-- Frequency with rational argument, in cycles. -/
noncomputable def wave (a : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a:ℝ))

lemma wave_pow (a : ℚ) (n : ℕ) :
    wave a ^ n = Complex.exp (2 * Real.pi * Complex.I * (a:ℝ) * n) := by
  rw [wave, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma wave_add (a b : ℚ) : wave (a+b) = wave a * wave b := by
  rw [wave, wave, wave, ← Complex.exp_add]
  push_cast
  ring_nf

lemma wave_norm (a : ℚ) : ‖wave a‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp

lemma wave_period (a : ℚ) (Q : ℕ) (ha : a.den ∣ Q) : wave a ^ Q = 1 := by
  obtain ⟨k,rfl⟩ := ha
  rw [pow_mul, wave_pow]
  have he : (a:ℝ) * (a.den:ℝ) = a.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast a.den_ne_zero : (a.den:ℝ) ≠ 0)]
  have he' : ((a:ℝ):ℂ) * a.den = (a.num : ℂ) := by exact_mod_cast he
  rw [mul_assoc, he', mul_comm, Complex.exp_int_mul_two_pi_mul_I, one_pow]

lemma wave_fraction (Q n : ℕ) [NeZero Q] (hn : n < Q) :
    wave ((n:ℚ)/Q) = ZMod.stdAddChar (n:ZMod Q) := by
  rw [wave, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  push_cast
  congr 1
  ring

lemma wave_den (Q n : ℕ) : ((n:ℚ)/Q).den ∣ Q := by
  have h := Rat.den_dvd n Q
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

/-- A dual Fourier estimate avoids expanding or merging repeated frequencies. -/
def FourierCost (Q : ℕ) (f : ℕ → ℂ) (A : ℝ) : Prop :=
  ∀ (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (B : ℝ), 0 ≤ B →
    (∀ a : ℚ, a.den ∣ Q → ‖F (fun n => wave a ^ n)‖ ≤ B) →
      ‖F f‖ ≤ B*A

lemma FourierCost.mono {Q : ℕ} {f : ℕ → ℂ} {A A' : ℝ} (h : FourierCost Q f A)
    (ha : A ≤ A') : FourierCost Q f A' :=
  fun F B hb H => (h F B hb H).trans (mul_le_mul_of_nonneg_left ha hb)

lemma FourierCost.add {Q : ℕ} {f g : ℕ → ℂ} {A D : ℝ}
    (hf : FourierCost Q f A) (hg : FourierCost Q g D) :
    FourierCost Q (fun n => f n + g n) (A+D) := by
  intro F B hb H
  rw [show (fun n => f n + g n) = f+g from rfl, map_add, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (hf F B hb H) (hg F B hb H))

lemma FourierCost.mul {Q : ℕ} {f g : ℕ → ℂ} {A D : ℝ}
    (hf : FourierCost Q f A) (hg : FourierCost Q g D) (ha : 0 ≤ A) :
    FourierCost Q (fun n => f n * g n) (A*D) := by
  intro F B hb H
  let twistBy (r : ℕ → ℂ) : (ℕ → ℂ) →ₗ[ℂ] ℂ := F.comp (LinearMap.mul ℂ _ r)
  rw [← mul_assoc]
  change ‖twistBy f g‖ ≤ _
  refine hg (twistBy f) (B*A) (mul_nonneg hb ha) ?_
  intro a hqa
  change ‖F (f * fun n => wave a ^ n)‖ ≤ _
  rw [mul_comm]
  refine hf (twistBy (fun n => wave a ^ n)) B hb ?_
  intro b hqb
  change ‖F ((fun n => wave a ^ n) * (fun n => wave b ^ n))‖ ≤ _
  have h := H (a+b) ((Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hqa hqb))
  simpa only [wave_add, mul_pow, Pi.mul_def] using h

lemma FourierCost.one (Q : ℕ) : FourierCost Q (fun _ => 1) 1 := by
  intro F B _ H
  simpa [wave] using H 0 (by simp)

lemma FourierCost.zero (Q : ℕ) : FourierCost Q (fun _ => 0) 0 := by
  intro F B _ _
  change ‖F 0‖ ≤ _
  simp

lemma FourierCost.pow {Q : ℕ} {f : ℕ → ℂ} {A : ℝ}
    (hf : FourierCost Q f A) (ha : 0 ≤ A) (d : ℕ) :
    FourierCost Q (fun n => f n ^ d) (A^d) := by
  induction d with
  | zero => simpa using FourierCost.one Q
  | succ d ih =>
      simp only [pow_succ]
      exact ih.mul hf (pow_nonneg ha d)

lemma FourierCost.sup {Q : ℕ} {f : ℕ → ℂ} {A : ℝ}
    (hf : FourierCost Q f A) (n : ℕ) : ‖f n‖ ≤ A := by
  have h := hf (LinearMap.proj n) 1 zero_le_one (fun a _ => by simp [norm_pow, wave_norm])
  simpa using h

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset LocalKernel
open scoped ComplexConjugate

lemma FourierCost.of_dft (Q R : ℕ) [NeZero R] (hr : R ∣ Q)
    (f : ZMod R → ℂ) (A : ℝ)
    (hf : (∑ a : ZMod R, ‖normalizedDFT f a‖) ≤ A) :
    FourierCost Q (fun n => f n) A := by
  intro F B hb H
  have h (n : ℕ) (a : ZMod R) :
      ZMod.stdAddChar (a * (n:ZMod R)) = wave ((a.val:ℚ)/R) ^ n := by
    rw [wave_fraction R a.val (ZMod.val_lt a), ZMod.natCast_zmod_val, mul_comm,
      stdAddChar_nat_mul]
  have he : (fun n : ℕ => f n) = ∑ a : ZMod R, (normalizedDFT f a) •
      (fun n : ℕ => wave ((a.val:ℚ)/R) ^ n) := by
    funext n
    rw [normalizedDFT_inversion f (n : ZMod R)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h]
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hb)
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro a _
  rw [map_smul, smul_eq_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (H _ ((wave_den _ _).trans hr)) (norm_nonneg _)

noncomputable def digitBlock (b : ℕ) (x : ZMod (10^(b+1))) : ℂ :=
  weight (x.val / 10^b)

lemma block_weight (b n : ℕ) :
    digitBlock b n = (weight (n/10^b%10) : ℂ) := by
  unfold digitBlock
  rw [ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self]

lemma digitBlock_dft_bound (b t : ℕ) :
    ‖ZMod.dft (digitBlock b) t‖ ≤ 6000 * cyclicKernel (10^b : ℕ) (10^(b+1)) t := by
  let B : ℕ := 10^b
  let R : ℕ := 10^(b+1)
  have hR : R = 10*B := pow_succ' _ _
  have hs (d : ℕ) (hd : d ∈ range 10) :
      (∑ i ∈ range B, ZMod.stdAddChar (-(((d*B+i:ℕ):ZMod R) * (t:ZMod R))) *
        digitBlock b (d*B+i:ℕ)) =
        conj (∑ i ∈ range B, ZMod.stdAddChar (((d*B+i)*t:ℕ):ZMod R)) * weight d := by
    rw [map_sum, Finset.sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    have he : (d*B+i) / B = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by unfold B; positivity),
        Nat.div_eq_of_lt (mem_range.mp hi), zero_add]
    rw [AddChar.map_neg_eq_conj, block_weight,
      show (d*B+i)/10^b = d from he, Nat.mod_eq_of_lt (mem_range.mp hd), Nat.cast_mul]
  rw [ZMod.dft_apply, sum_zmod_cast]
  simp only [smul_eq_mul]
  conv_lhs => arg 1; arg 1; rw [show 10^(b+1) = 10 * B from hR]
  rw [block_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range 10, cyclicKernel B R t * 600 := by
      refine sum_le_sum ?_
      intro d hd
      rw [hs d hd, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (norm_stdAddChar_interval_le _ _ _) (weight_bound _ hd)
        (abs_nonneg _) (cyclicKernel_nonneg (by positivity) _ _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; unfold R B; push_cast; ring

lemma digitBlock_cost (b Q : ℕ) (hr : 10^(b+1) ∣ Q) :
    FourierCost Q (fun n => (weight (n/10^b%10):ℂ)) (120000 * (b+2:ℝ)) := by
  simp_rw [← block_weight]
  refine FourierCost.of_dft Q _ hr _ _ ?_
  let R := 10^(b+1)
  let B := 10^b
  have hB : B ≤ R := pow_le_pow_right₀ (by norm_num) (Nat.le_succ b)
  have hpos : 0 < (R:ℝ) := by unfold R; positivity
  have hk : (∑ t ∈ range R, cyclicKernel B R t) ≤ 2*B+2*(R:ℝ)*(harmonic R:ℝ) := by
    simpa [cyclicDist] using (cyclicKernel_grid_bound (show 0 ≤ (B:ℝ) by positivity)
      (show 0 < (1:ℕ) by norm_num) (show 0 < R by unfold R; positivity))
  rw [sum_zmod_cast]
  simp only [normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hpos]
  calc
    _ ≤ ∑ t ∈ range R, 6000 * cyclicKernel B R t := sum_le_sum (fun t _ => digitBlock_dft_bound b t)
    _ ≤ 6000*(2*B+2*(R:ℝ)*(harmonic R:ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ _ := by
      have hh : (harmonic R:ℝ) ≤ 9*(b+2:ℝ) := by
        convert harmonic_decimal_le (b+1) using 1
        push_cast
        ring
      have hb : (B:ℝ) ≤ R := by exact_mod_cast hB
      linarith only [mul_le_mul_of_nonneg_left hh hpos.le, hb, hpos,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) hpos.le]

lemma centered_cost (j k Q : ℕ) (hQ : 10^(j+k) ∣ Q) :
    FourierCost Q (fun n => (centered j (n/10^k) : ℂ))
      ((j:ℝ) * (120000 * (j+k+1:ℝ))) := by
  induction j generalizing k with
  | zero => simpa [centered] using FourierCost.zero Q
  | succ j ih =>
    have hq : 10^(j+(k+1)) ∣ Q := by rwa [show j+(k+1)=j.succ+k by omega]
    have hc := ih (k+1) hq
    have hd := digitBlock_cost k Q ((pow_dvd_pow 10 (by omega : k+1 ≤ j+(k+1))).trans hq)
    simp only [centered, Complex.ofReal_add, Nat.div_div_eq_div_mul]
    simp only [pow_succ] at hc
    refine (hc.add hd).mono ?_
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) j]

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset

noncomputable def poly (j k D : ℕ) (u : ℝ) (n : ℕ) : ℂ :=
  ∑ d ∈ range D, ((↑(u * centered j (n/10^k) : ℝ) : ℂ) * Complex.I)^d / d.factorial

lemma Taylor_as_poly (P : Finset ℕ) (j k D : ℕ) (u : ℝ) (w : ℕ → ℂ) :
    Taylor P j k D u w = ∑ n ∈ P, w n * poly j k D u n := by
  simp only [Taylor, poly, Finset.mul_sum, Finset.sum_div, ← mul_div_assoc]
  exact sum_comm

lemma FourierCost.smul_const {Q : ℕ} {f : ℕ → ℂ} {A : ℝ}
    (hf : FourierCost Q f A) (x : ℂ) : FourierCost Q (fun n => x*f n) (‖x‖*A) := by
  intro F B hb H
  change ‖F (x • f)‖ ≤ _
  rw [map_smul, smul_eq_mul, norm_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hf F B hb H) (norm_nonneg _)

lemma poly_cost (j k D : ℕ) (u L : ℝ) (hu : |u| ≤ 1) (h : (j:ℝ)+k ≤ L) :
    FourierCost (10^j * 10^k) (poly j k D u) ((D+1:ℝ) * (200000*(L+1)^2)^D) := by
  let A := 200000*(L+1)^2
  have hL : 0 ≤ L := le_trans (by positivity) h
  have ha : 1 ≤ A := by unfold A; nlinarith
  let g (n : ℕ) := ((↑(u * centered j (n/10^k) : ℝ) : ℂ) * Complex.I)
  have hg : FourierCost (10^j * 10^k) g A := by
    have hb := (centered_cost j k (10^j*10^k) (by rw [pow_add])).smul_const ((u:ℂ)*Complex.I)
    have heq : g = (fun n => ((u:ℂ)*Complex.I) * centered j (n/10^k)) := by
      funext n
      unfold g
      push_cast
      ring
    rw [heq]
    refine hb.mono ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans ?_
    rw [one_mul]
    have h1 : (j:ℝ) ≤ L+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have h2 : (j:ℝ)+k+1 ≤ L+1 := by linarith
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    unfold A
    linarith [sq_nonneg (L+1)]
  intro F B hB H
  have he : poly j k D u = ∑ d ∈ range D, ((d.factorial:ℂ)⁻¹) • (fun n => (g n)^d) := by
    funext n
    simp [poly,g,div_eq_mul_inv,mul_comm]
  rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range D, B*A^D := by
      refine sum_le_sum ?_
      intro d hd
      rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
      have hj : 1 ≤ (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
      refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hj)).trans ?_
      exact ((hg.pow (zero_le_one.trans ha) d) F B hB H).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (mem_range.mp hd).le) hB)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      unfold A
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hB

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset LocalKernel

lemma wave_short (a : ℚ) (A : ℕ) (hw : wave a ≠ 1) :
    ‖∑ l ∈ range A, wave a ^ l‖ ≤ a.den := by
  let : NeZero a.den := ⟨a.den_ne_zero⟩
  let t := (a.num : ZMod a.den).val
  have he : wave a = ZMod.stdAddChar (t : ZMod a.den) := by
    unfold t
    rw [ZMod.natCast_zmod_val, ZMod.stdAddChar_coe, wave, Rat.cast_def]
    push_cast
    congr 1
    ring
  have h0 : 0 < t := by
    by_contra! hz
    rw [he, show t = 0 by omega, Nat.cast_zero, AddChar.map_zero_eq_one] at hw
    exact hw rfl
  have hlt : t < a.den := ZMod.val_lt _
  have hdist : 1 ≤ cyclicDist a.den t := by
    rw [cyclicDist, Nat.mod_eq_of_lt hlt]
    omega
  rw [he]
  refine (norm_stdAddChar_geom_sum_le _ _).trans ?_
  refine (cyclicKernel_le_div (by omega)).trans ?_
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hdist)

noncomputable def smoothed (P : Finset ℕ) (w : ℕ → ℂ) (Q A : ℕ) :
    (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    (∑ p ∈ P, w p * ∑ l ∈ range A, f (p+l)) -
      (A:ℂ) * (∑ p ∈ P, w p) * ((∑ n ∈ range Q, f n)/Q)
  map_add' f g := by
    simp only [Pi.add_apply, sum_add_distrib, mul_add, add_div]
    ring
  map_smul' x f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    simp_rw [mul_left_comm (w _) x, ← mul_sum]
    ring

lemma smoothed_wave (P : Finset ℕ) (w : ℕ → ℂ) (Q A : ℕ) (hQ : 0 < Q)
    (a : ℚ) (ha : a.den ∣ Q) :
    smoothed P w Q A (fun n => wave a ^ n) =
      if wave a = 1 then 0 else
        (∑ p ∈ P, w p * wave a ^ p) * (∑ l ∈ range A, wave a ^ l) := by
  change (∑ p ∈ P, w p * ∑ l ∈ range A, wave a ^ (p+l)) -
    (A:ℂ) * (∑ p ∈ P, w p) * ((∑ n ∈ range Q, wave a ^ n)/Q) = _
  split_ifs with hw
  · simp only [hw, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      div_self (by exact_mod_cast hQ.ne' : (Q:ℂ) ≠ 0), ← sum_mul]
    ring
  · have h0 : (∑ n ∈ range Q, wave a ^ n) = 0 := by
      have h := geom_sum_mul (wave a) Q
      rw [wave_period a Q ha, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hw)
    simp only [h0, zero_div, mul_zero, sub_zero, pow_add, ← Finset.mul_sum,
      ← mul_assoc, ← Finset.sum_mul]

def PrimeFrequency (P : Finset ℕ) (w : ℕ → ℂ) (Q T H : ℕ) : Prop :=
  ∀ a : ℚ, a.den ∣ Q → 3*H^20 ≤ a.den →
    ‖∑ p ∈ P, w p * wave a ^ p‖ ≤ 902 * (T:ℝ) / H

lemma smooth_bound (P : Finset ℕ) (w : ℕ → ℂ) (Q A T H : ℕ)
    (hQ : 0 < Q) (hA : 3*H^21 ≤ A) (hH : 1 ≤ H) (hp : P.card ≤ T)
    (hw : ∀ p ∈ P, ‖w p‖ ≤ 1) (h : PrimeFrequency P w Q T H)
    (a : ℚ) (ha : a.den ∣ Q) :
    ‖smoothed P w Q A (fun n => wave a ^ n)‖ ≤ A * (902 * (T:ℝ) / H) := by
  rw [smoothed_wave P w _ _ hQ a ha]
  split_ifs with hw'
  · rw [norm_zero]; positivity
  rw [norm_mul, mul_comm (A:ℝ)]
  by_cases hd : 3*H^20 ≤ a.den
  · exact mul_le_mul (h a ha hd) (norm_geom_sum_le_length (wave_norm a).le A)
      (norm_nonneg _) (by positivity)
  · have hsum : ‖∑ p ∈ P, w p * wave a ^ p‖ ≤ (T:ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_pow, wave_norm, one_pow, mul_one]
      refine (sum_le_sum hw).trans ?_
      simpa using hp
    refine (mul_le_mul hsum (wave_short a A hw') (norm_nonneg _) (by positivity)).trans ?_
    have hca : (a.den:ℝ)*H ≤ A := by
      have h1 : a.den * H ≤ A := by
        refine (Nat.mul_le_mul_right _ (le_of_not_ge hd)).trans ?_
        rwa [mul_assoc, ← pow_succ]
      exact_mod_cast h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < (H:ℝ) by positivity), mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left hca (Nat.cast_nonneg (α:=ℝ) T),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (Nat.cast_nonneg (α:=ℝ) A)]

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset

lemma frontier_count (P : Finset ℕ) (T B A H : ℕ) (hP : ∀ p ∈ P, p ≤ T)
    (hb : 0 < B) (hB : B ≤ T) (hA : A * H ≤ B) :
    (P.filter fun p => B ≤ p % B + A).card * H ≤ 2*T := by
  let S := P.filter fun p => B ≤ p%B+A
  have hs : S.card ≤ ((range (T/B+1)) ×ˢ (range A)).card := by
    refine card_le_card_of_injOn (fun p => (p/B, p%B+A-B)) ?_ ?_
    · intro p hp
      obtain ⟨hp',hbd⟩ := mem_filter.mp hp
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hP p hp'))), ?_⟩
      have hm := Nat.mod_lt p hb
      apply mem_range.mpr
      dsimp
      omega
    · intro p hp q hq h
      obtain ⟨_,hp'⟩ := mem_filter.mp hp
      obtain ⟨_,hq'⟩ := mem_filter.mp hq
      simp only [Prod.mk.injEq] at h
      have he : p%B = q%B := by omega
      exact (Nat.mod_add_div p B).symm.trans (by rw [he,h.1,Nat.mod_add_div])
  rw [card_product, card_range, card_range] at hs
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ hA).trans ?_
  rw [add_mul, one_mul, mul_comm (T/B) B]
  have h := Nat.mul_div_le T B
  omega

lemma frontier_bound (P : Finset ℕ) (A B H T : ℕ) (f w : ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M) (hw : ∀ p ∈ P, ‖w p‖ ≤ 1)
    (hP : ∀ p ∈ P, p ≤ T) (hb : 0 < B) (hB : B ≤ T) (hA : A * H ≤ B) (hH : 1 ≤ H)
    (hperiod : ∀ n m, n/B = m/B → f n = f m) :
    ‖(A:ℂ)*(∑ p ∈ P, w p * f p) - ∑ p ∈ P, w p * ∑ l ∈ range A, f (p+l)‖ ≤
      (A:ℝ)*(4*(T:ℝ)/H)*M := by
  let S := P.filter fun p => B ≤ p%B+A
  let d (p : ℕ) := (A:ℂ)*(w p*f p) - w p * ∑ l ∈ range A, f (p+l)
  have hd : (∑ p ∈ P, d p) = ∑ p ∈ S, d p := by
    refine (sum_subset (filter_subset _ P) ?_).symm
    intro p hp hs
    have hlt : p%B+A < B := by
      by_contra! h
      exact hs (mem_filter.mpr ⟨hp,h⟩)
    have he (l : ℕ) (hl : l ∈ range A) : f (p+l) = f p := by
      apply hperiod
      rw [show p+l = p%B+l+B*(p/B) by rw [add_right_comm,Nat.mod_add_div],
        Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (by have hl' := mem_range.mp hl; omega : p%B+l < B), zero_add]
    unfold d
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
    ring
  have hcard : (S.card:ℝ) ≤ 2*(T:ℝ)/H := by
    rw [le_div_iff₀ (by positivity : 0 < (H:ℝ))]
    exact_mod_cast frontier_count P T B A H hP hb hB hA
  rw [Finset.mul_sum, ← sum_sub_distrib]
  change ‖∑ p ∈ P, d p‖ ≤ _
  rw [hd]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, 2*A*M := by
      refine sum_le_sum ?_
      intro p hp
      have hw' := hw p (mem_filter.mp hp).1
      unfold d
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast]
      have he : ‖∑ l ∈ range A, f (p+l)‖ ≤ A*M := by
        refine (norm_sum_le _ _).trans ?_
        simpa using (sum_le_sum (s:=range A) (fun l _ => hf (p+l)))
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul hw' (hf p) (norm_nonneg _) zero_le_one) (Nat.cast_nonneg (α:=ℝ) A)
      have h2 := mul_le_mul hw' he (norm_nonneg _) zero_le_one
      linarith only [h1,h2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*(A:ℝ)*M)).trans
        (le_of_eq (by ring))

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset

lemma taylor_freq (P : Finset ℕ) (w : ℕ → ℂ) (j k D T H : ℕ) (u L : ℝ)
    (h : PrimeFrequency P w (10^j*10^k) T H)
    (hH : 1 ≤ H) (hA : 3 * H^21 * H ≤ 10^k) (hB : 10^k ≤ T)
    (hw : ∀ p ∈ P, ‖w p‖ ≤ 1) (hp : P.card ≤ T) (hP : ∀ p ∈ P, p ≤ T)
    (hu : |u| ≤ 1) (hjk : (j:ℝ)+k ≤ L) :
    ‖Taylor P j k D u w - (∑ p ∈ P, w p) * averagedTaylor j k D u‖ ≤
      (906 * (T:ℝ) / H) * ((D+1:ℝ)*(200000*(L+1)^2)^D) := by
  let A := 3 * H ^ 21
  let Q := 10^j*10^k
  let f := poly j k D u
  let M := (D+1:ℝ)*(200000*(L+1)^2)^D
  have ha : 0 < (A:ℝ) := by unfold A; positivity
  have he : (∑ p ∈ P, w p * (∑ l ∈ range A, f (p+l))) -
      (A:ℂ)*((∑ p ∈ P, w p)*averagedTaylor j k D u) =
      smoothed P w Q A f := by
    unfold averagedTaylor
    rw [Taylor_as_poly]
    simp only [smoothed, Q, f, one_mul, LinearMap.coe_mk, AddHom.coe_mk,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  have hf : FourierCost Q f M := poly_cost j k D u L hu hjk
  have hfront := frontier_bound P A (10^k) H T f w M (by unfold M; positivity)
    hf.sup hw hP (by positivity) hB hA hH (by
      intro n m heq
      simp only [f,poly,heq])
  have hsm := hf (smoothed P w Q A) (A * (902 * (T:ℝ) / H)) (by positivity)
    (smooth_bound P w Q A T H (by unfold Q; positivity) le_rfl hH hp hw h)
  rw [Taylor_as_poly, ← mul_le_mul_iff_right₀ ha, ← Complex.norm_natCast,
    ← norm_mul, mul_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (∑ p ∈ P, w p * ∑ l ∈ range A, f (p+l)) _).trans ?_
  rw [he, Complex.norm_natCast]
  exact (add_le_add hfront hsm).trans (le_of_eq (by unfold M; ring))

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset OMA.S_oeis_a091366_c2
open OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1

def VaughanInput : Prop :=
  ∀ (T H : ℕ) (a : ℚ), 2 ≤ T → 1 + 2 * Real.log T ≤ (H : ℝ) →
    2 * H ^ 60 ≤ T → H ^ 20 ≤ a.den → 2 * a.den * H ^ 20 ≤ T →
    ‖∑ p ∈ (Icc 1 T).filter Nat.Prime, Complex.exp (2 * Real.pi * Complex.I * (a : ℝ) * p)‖
      ≤ 902 * (T : ℝ) / (H : ℝ)

lemma twist_cubic (a : ℚ) (ha : a.den ∣ 3) (c : ℝ) (p : ℕ) :
    twist (a:ℝ) c p = Complex.exp (-2*Real.pi*Complex.I*(a:ℝ)*(c:ℂ)) * wave a ^ p := by
  have he (n : ℕ) : wave a ^ n = wave a ^ (n%3) := by
    calc
      _ = wave a ^ (n%3 + 3*(n/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, wave_period a 3 ha, one_pow, mul_one]
  have hs : wave a ^ (s3 p) = wave a ^ p := by
    rw [he (s3 p), cubes_mod_three p, ← he p]
  rw [← hs, wave_pow, twist, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma tilt_rational (V : VaughanInput) (T H Q : ℕ) (hT : 2 ≤ T)
    (hg : 1 + 2 * Real.log T ≤ (H : ℝ)) (hs : 2 * H ^ 60 ≤ T)
    (hmax : 6*Q*H^20 ≤ T) (hQ : 0 < Q)
    (z : ℝ) (hz : z = -(1/3) ∨ z = 0 ∨ z = 1/3) (c : ℝ) :
    PrimeFrequency ((range (T+1)).filter Nat.Prime) (twist z c) Q T H := by
  obtain ⟨b,rfl,hb⟩ : ∃ b : ℚ, (b:ℝ) = z ∧ b.den ∣ 3 := by
    rcases hz with rfl | rfl | rfl
    · exact ⟨-(1/3),by norm_num,by simpa only [Rat.neg_den, Nat.cast_one, Nat.cast_ofNat] using wave_den 3 1⟩
    · exact ⟨0,by norm_num,by decide⟩
    · exact ⟨1/3,by norm_num,by simpa only [Nat.cast_one, Nat.cast_ofNat] using wave_den 3 1⟩
  intro a ha hlo
  have hb' : b.den ≤ 3 := Nat.le_of_dvd (by decide) hb
  have hlo' : H^20 ≤ (b+a).den := by
    have hd : a.den ∣ (b+a).den*b.den := by
      simpa only [add_sub_cancel_left] using Rat.sub_den_dvd (b+a) b
    have h1 := hlo.trans ((Nat.le_of_dvd (Nat.mul_pos (b+a).den_pos b.den_pos) hd).trans
      (Nat.mul_le_mul_left _ hb'))
    omega
  have hhi : (b+a).den ≤ 3*Q :=
    (Nat.le_of_dvd (Nat.mul_pos b.den_pos a.den_pos) (Rat.add_den_dvd b a)).trans
      (Nat.mul_le_mul hb' (Nat.le_of_dvd hQ ha))
  have hhi' : 2*(b+a).den*H^20 ≤ T := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hhi)).trans ?_
    rwa [← mul_assoc, show 2*3=6 by norm_num]
  have he : (range (T+1)).filter Nat.Prime = (Icc 1 T).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨h'.pos,by omega⟩,h'⟩
    · rintro ⟨⟨_,h⟩,h'⟩
      exact ⟨by omega,h'⟩
  rw [he]
  simp only [twist_cubic b hb c, mul_assoc, ← mul_pow, ← wave_add, ← Finset.mul_sum]
  rw [norm_mul]
  have hw : ‖Complex.exp (-2*Real.pi*Complex.I*(b:ℝ)*(c:ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  simp only [mul_assoc] at hw
  rw [hw, one_mul]
  simp_rw [wave_pow]
  exact V T H (b+a) hT hg hs hlo' hhi'

end A091366.LocalApprox

namespace A091366.LocalApprox
open Finset Filter Topology OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1

set_option maxHeartbeats 800000 in
theorem density_from_vaughan (V : VaughanInput) (hS : TaylorScales) : TaylorDensity := by
  filter_upwards [hS, prime_lower, Real.tendsto_log_atTop.eventually tilt_decay,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with y hs hπ hd hL
  intro c _ t ht z hz P u L k j D
  let T := ⌊y⌋₊
  let H : ℕ := 10^(k/100)
  obtain ⟨hT,hH,hg,hts,hQ,hA,hB,hjk,hcost⟩ := hs
  have hu : |u| ≤ 1 := by
    have hU : |u| ≤ 2*Real.pi * L^(-(15/32):ℝ) := by
      rw [show u = 2*Real.pi*t from rfl, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hx := (hd j u (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hjk) hU).1
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hx
    linarith
  have hP : ∀ p ∈ P, p ≤ T := fun p hp => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
  have hp : P.card ≤ T := by
    rw [show T = (Icc 1 T).card by simp]
    refine card_le_card ?_
    intro p hp
    exact mem_Icc.mpr ⟨(mem_filter.mp hp).2.pos, hP p hp⟩
  have hw : ∀ p ∈ P, ‖twist z c p‖ ≤ 1 := fun _ _ =>
    (Complex.norm_exp_ofReal_mul_I _).le
  refine ((taylor_freq P (twist z c) j k D T H u L
    (tilt_rational V T H _ hT hg hts hQ (by positivity) z hz c)
    hH hA hB hw hp hP hu hjk).trans hcost).trans ?_
  change 1 ≤ L at hL
  have hl : 0 < L := zero_lt_one.trans_le hL
  refine (div_le_div_of_nonneg_right hπ (sq_nonneg L)).trans ?_
  have he : (P.card:ℝ)*L/L^2 = P.card*L^(-(1:ℝ)) := by
    rw [Real.rpow_neg_one]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    (Nat.cast_nonneg _)

end A091366.LocalApprox


namespace A091366.LocalApprox

theorem mainCentral (V : VaughanInput) : OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.H1 :=
  from_taylor (from_density (density_from_vaughan V taylorScales))

end A091366.LocalApprox


theorem GreathouseC2.arcs : OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.H1 :=
  A091366.LocalApprox.mainCentral CubicDigits.Vaughan.prime_rational
end

section
namespace A091366.LocalDigital


/- oeis-a091366-c2.R1.H2.lean -/
/-!
A091366. Exponential cancellation for cubic and linear decimal sums on primes.
Adapted from the decimal parity argument in oeis-a397047.R1.H1 by MBMMurad.
https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.R1.H1.lean

The name parityChar from that source is retained for comparison. Here
it denotes the full complex phase with digit weights u^(d^3) v^d.
The original code is distributed under Apache-2.0, copyright 2026
Guillaume Baud and the Left to Solve contributors.
The Fourier gain for pairs of decimal positions comes from separation.
For the L1 saving over fibres, flat spectra on the relevant cosets would
force a unit root of a polynomial coprime to its reciprocal. Both that
calculation and the exceptional two-point cosets are handled explicitly.
The correlation estimates use conjugate phases throughout, including the
nonzero coefficient at frequency zero, bounded via the kernel cap.
-/

/- Pair -/
namespace P259
open Finset ZMod

noncomputable def cubicMask (u v z : ℂ) : ℂ :=
  ∑ d ∈ range 10, (u ^ (d ^ 3) * v ^ d) * z ^ d

-- The equality test and compactness argument follow the strategy used for parity in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L3549-L3650 (via LTS Wiki)
-- The cubic twist requires simultaneous alignment of d = 0, 1, 2 and the next position.
private lemma cubicMask_le_ten {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) : ‖cubicMask u v z‖ ≤ 10 := by
  unfold cubicMask
  refine (norm_sum_le _ _).trans ?_
  simp [norm_mul, norm_pow, hu, hv, hz]

private lemma cubicMask_aligned {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) (ht : ‖cubicMask u v z‖ = 10) (d : ℕ)
    (hd : 0 < d) (hd' : d < 10) : u ^ (d ^ 3) * v ^ d * z ^ d = 1 := by
  let F := fun n : ℕ => u ^ (n ^ 3) * v ^ n * z ^ n
  have hF (n : ℕ) : ‖F n‖ = 1 := by simp [F, norm_mul, norm_pow, hu, hv, hz]
  have h0 : 0 ∈ range 10 := by decide
  have hi : d ∈ (range 10).erase 0 := mem_erase.mpr ⟨hd.ne', mem_range.mpr hd'⟩
  let T := ((range 10).erase 0).erase d
  have hcard : T.card = 8 := by
    unfold T
    rw [card_erase_of_mem hi, card_erase_of_mem h0, card_range]
  have hrest : ‖∑ k ∈ T, F k‖ ≤ 8 := by
    refine (norm_sum_le T F).trans ?_
    simp [hF,hcard]
  have heq : cubicMask u v z = (1 + F d) + ∑ k ∈ T, F k := by
    change ∑ n ∈ range 10, F n = _
    rw [← add_sum_erase _ F h0, ← add_sum_erase _ F hi, ← add_assoc]
    simp [F, T]
  have hpair : ‖(1 : ℂ) + F d‖ = 2 := by
    rw [heq] at ht
    have hlo := norm_add_le ((1 : ℂ) + F d) (∑ k ∈ T, F k)
    have hhi := norm_add_le (1 : ℂ) (F d)
    rw [norm_one, hF] at hhi
    linarith
  have hn := Complex.sq_norm (F d)
  have hp := Complex.sq_norm ((1 : ℂ) + F d)
  rw [hF] at hn
  rw [hpair] at hp
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im] at hn hp
  have hre : (F d).re = 1 := by nlinarith only [hn, hp]
  have him : (F d).im = 0 := by nlinarith only [hn, hre, sq_nonneg (F d).im]
  exact Complex.ext hre him

private lemma cubicMask_resonance {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1)
    (h : 100 ≤ ‖cubicMask u v z * cubicMask u v (z ^ 10)‖) :
    (u * v) ^ 9 = 1 ∧ u ^ 6 = 1 := by
  have hz' : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  have ha := cubicMask_le_ten hu hv hz
  have hb := cubicMask_le_ten hu hv hz'
  rw [norm_mul] at h
  have he : ‖cubicMask u v z‖ = 10 :=
    le_antisymm ha (by linarith only [h, mul_le_mul_of_nonneg_left hb (norm_nonneg (cubicMask u v z))])
  have he' : ‖cubicMask u v (z ^ 10)‖ = 10 :=
    le_antisymm hb (by rw [he] at h; linarith)
  have h1 : u*v*z = 1 := by
    simpa using cubicMask_aligned hu hv hz he 1 (by decide) (by decide)
  have h2 : u^8*v^2*z^2 = 1 := by
    simpa only [show (2:ℕ)^3 = 8 by decide] using
      cubicMask_aligned hu hv hz he 2 (by decide) (by decide)
  have h3 : u*v*z^10 = 1 := by
    simpa using cubicMask_aligned hu hv hz' he' 1 (by decide) (by decide)
  constructor
  · calc
      (u*v)^9 = (u*v)^9 * (u*v*z^10) := by rw [h3, mul_one]
      _ = (u*v*z)^10 := by ring
      _ = 1 := by rw [h1, one_pow]
  · calc
      u^6 = u^6 * (u*v*z)^2 := by rw [h1, one_pow, mul_one]
      _ = u^8*v^2*z^2 := by ring
      _ = 1 := h2

private noncomputable def cubicPhase (θ : ℝ) : ℂ := Circle.exp (2 * Real.pi * θ)

private lemma cubicPhase_int {θ : ℝ} {n : ℕ} (h : cubicPhase θ ^ n = 1) :
    ∃ a : ℤ, (n : ℝ) * θ = a := by
  unfold cubicPhase at h
  rw [← Circle.coe_pow, Circle.coe_eq_one, ← Circle.exp_natCast_mul, Circle.exp_eq_one] at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) ?_⟩
  rw [← ha]
  ring

private lemma cubicPhase_mul (θ t : ℝ) :
    cubicPhase θ * cubicPhase t = cubicPhase (θ + t) := by
  unfold cubicPhase
  rw [mul_add, Circle.exp_add, Circle.coe_mul]

private lemma cubicPhase_arg {u : ℂ} (hu : ‖u‖ = 1) :
    cubicPhase (Complex.arg u / (2 * Real.pi)) = u := by
  unfold cubicPhase
  rw [mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity), Circle.coe_exp]
  simpa only [hu, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I u

set_option maxHeartbeats 1000000 in
lemma pair_bound (m : ℕ) [NeZero m] (j : ZMod m) :
    ∃ C : ℝ, 0 < C ∧ C < 100 ∧
      ∀ u : ℂ, ‖u‖ = 1 →
        (let θ := Complex.arg u / (2 * Real.pi)
         ∀ a b : ℤ, 1 ≤ 13 * (m : ℝ) ^ 2 *
           ((9 * (θ + j.val / (m : ℝ)) - a) ^ 2 + (6 * θ - b) ^ 2)) →
        ∀ z : ℂ, ‖z‖ = 1 →
          ‖cubicMask u (stdAddChar j) z * cubicMask u (stdAddChar j) (z ^ 10)‖ ≤ C := by
  let t : ℝ := j.val / (m : ℝ)
  let S : Set ℝ := {θ | ∀ a b : ℤ, 1 ≤ 13 * (m : ℝ) ^ 2 *
    ((9 * (θ + t) - a) ^ 2 + (6 * θ - b) ^ 2)}
  have hS : IsClosed S := by
    simp only [S, Set.setOf_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun b =>
      isClosed_le continuous_const (by fun_prop)))
  let K := (Set.Icc (-(1:ℝ)/2) (1/2) ∩ S) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right hS).prod (isCompact_sphere _ _)
  let f : ℝ × ℂ → ℝ := fun p =>
    ‖cubicMask (cubicPhase p.1) (stdAddChar j) p.2 *
      cubicMask (cubicPhase p.1) (stdAddChar j) (p.2 ^ 10)‖
  have hc : Continuous f := by
    simp only [f, cubicMask, cubicPhase, Circle.coe_exp]
    fun_prop
  have hlt : ∀ p ∈ K, f p < 100 := by
    rintro ⟨θ,z⟩ ⟨⟨_,hθ⟩,hz⟩
    have hz' : ‖z‖ = 1 := by simpa using hz
    have hj : stdAddChar j = cubicPhase t := by
      rw [stdAddChar_apply, toCircle_eq_circleExp] <;> rfl
    have hv : ‖stdAddChar j‖ = 1 := by rw [hj]; exact Circle.norm_coe _
    have hu : ‖cubicPhase θ‖ = 1 := Circle.norm_coe _
    by_contra! h
    obtain ⟨h₉,h₆⟩ := cubicMask_resonance hu hv hz' h
    rw [hj, cubicPhase_mul] at h₉
    obtain ⟨a,ha⟩ := cubicPhase_int h₉
    obtain ⟨b,hb⟩ := cubicPhase_int h₆
    norm_num at ha hb
    have hbad := hθ a b
    norm_num [ha,hb] at hbad
  have hbound : ∃ C : ℝ, 0 < C ∧ C < 100 ∧ ∀ p ∈ K, f p ≤ C := by
    by_cases hne : K.Nonempty
    · obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn hne hc.continuousOn
      have hmax := hlt p hp
      have hnn : 0 ≤ f p := norm_nonneg _
      refine ⟨(f p + 100) / 2, by linarith, by linarith, ?_⟩
      intro q hq
      linarith [isMaxOn_iff.mp hm q hq]
    · exact ⟨1, by norm_num, by norm_num, fun p hp => (hne ⟨p,hp⟩).elim⟩
  obtain ⟨C,hC,hC',hmax⟩ := hbound
  refine ⟨C,hC,hC',?_⟩
  intro u hu hθ z hz
  let θ := Complex.arg u / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have hθ' : θ ∈ Set.Icc (-(1:ℝ)/2) (1/2) := by
    exact ⟨(le_div_iff₀ hp).mpr (by linarith [Complex.neg_pi_lt_arg u]),
      (div_le_iff₀ hp).mpr (by linarith [Complex.arg_le_pi u])⟩
  have h := hmax (θ,z) ⟨⟨hθ',hθ⟩,by simpa using hz⟩
  simpa only [f, θ, cubicPhase_arg hu] using h

end P259

/- Kernel -/
/- Basic Fourier and kernel lemmas adapted from MBMMurad (PR #143578). -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean (via LTS Wiki)
open Filter Finset
noncomputable section
/- DFT -/

open scoped BigOperators ComplexConjugate

namespace P259

/-- The finite Fourier matrix is symmetric for the bilinear, unconjugated pairing. -/
lemma dft_bilinear_symmetry {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * g k) = ∑ j, f j * ZMod.dft g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [mul_comm k j]
  ring

/-- Conjugation reverses the sign of the Fourier variable. -/
lemma dft_conj {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun j => conj (f j)) k = conj (ZMod.dft f (-k)) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, mul_neg, neg_neg]
  apply Finset.sum_congr rfl
  intro j hj
  rw [AddChar.map_neg_eq_conj]

/-- Parseval's identity in a form which avoids real-valued norms until the final step. -/
lemma dft_parseval_complex {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ZMod.dft f k * conj (ZMod.dft f k)) =
      (N : ℂ) * ∑ j, f j * conj (f j) := by
  rw [dft_bilinear_symmetry]
  simp_rw [dft_conj]
  rw [ZMod.dft_dft]
  simp only [neg_neg, smul_eq_mul, map_mul, map_natCast]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The unnormalized discrete Fourier transform multiplies squared L2 mass by its size. -/
lemma dft_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (N : ℝ) * ∑ j, ‖f j‖ ^ 2 := by
  have h := dft_parseval_complex f
  simp only [Complex.mul_conj] at h
  have hreal := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, Complex.ofReal_re, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq] using hreal

/-- In particular, a unit-modulus sequence has total unnormalized Fourier mass N squared. -/
lemma dft_parseval_of_norm_one {N : ℕ} [NeZero N] (f : ZMod N → ℂ)
    (hf : ∀ j, ‖f j‖ = 1) :
    (∑ k, ‖ZMod.dft f k‖ ^ 2) = (N : ℝ) ^ 2 := by
  rw [dft_parseval]
  simp [hf, ZMod.card, pow_two]

end P259


/- Fourier -/

open scoped BigOperators ComplexConjugate

namespace P259

lemma sum_zmod_val {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ℕ → R) : (∑ a : ZMod N, f a.val) = ∑ a ∈ Finset.range N, f a := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N => exact Fin.sum_univ_eq_sum_range f (N + 1)

lemma sum_zmod_cast {R : Type*} [AddCommMonoid R] (N : ℕ) [NeZero N]
    (f : ZMod N → R) : (∑ a : ZMod N, f a) = ∑ a ∈ Finset.range N, f a := by
  simpa only [ZMod.natCast_zmod_val] using sum_zmod_val N (fun a => f (a : ZMod N))

noncomputable def normalizedDFT {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (a : ZMod N) : ℂ := (N : ℂ)⁻¹ * ZMod.dft f a

lemma normalizedDFT_inversion {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (n : ZMod N) :
    f n = ∑ a : ZMod N, normalizedDFT f a * ZMod.stdAddChar (a * n) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) n
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, normalizedDFT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

lemma normalizedDFT_parseval {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) =
      (N : ℝ)⁻¹ * ∑ n : ZMod N, ‖f n‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast, mul_pow,
    ← Finset.mul_sum, dft_parseval]
  field_simp

lemma normalizedDFT_parseval_of_norm_one {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    (∑ a : ZMod N, ‖normalizedDFT f a‖ ^ 2) = 1 := by
  rw [normalizedDFT_parseval]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [hf, ZMod.card, hN]

lemma norm_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma stdAddChar_nat_mul {N : ℕ} [NeZero N] (n : ℕ) (a : ZMod N) :
    ZMod.stdAddChar ((n : ZMod N) * a) = (ZMod.stdAddChar a) ^ n := by
  simpa only [nsmul_eq_mul] using (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow n a

noncomputable def decimalRoot (k : ℕ) (a : ℤ) : ℂ :=
  ZMod.stdAddChar (-a : ZMod (10 ^ k))

end P259
/- Kernel -/

open Finset
open scoped BigOperators

namespace P259

/-- Integer distance to the zero residue. -/
def cyclicDist (Q t : ℕ) : ℕ := min (t % Q) (Q - t % Q)

@[simp] lemma cyclicDist_mod (Q t : ℕ) : cyclicDist Q (t % Q) = cyclicDist Q t := by
  simp [cyclicDist]

lemma two_mul_cyclicDist_le (Q t : ℕ) : 2 * cyclicDist Q t ≤ Q := by
  unfold cyclicDist
  have ha := min_le_left (t % Q) (Q - t % Q)
  have hb := min_le_right (t % Q) (Q - t % Q)
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hm := Nat.mod_lt t (Nat.pos_of_ne_zero hQ)
    omega

lemma cyclicDist_eq_zero_iff {Q : ℕ} (hQ : 0 < Q) (t : ℕ) :
    cyclicDist Q t = 0 ↔ t % Q = 0 := by
  have hm := Nat.mod_lt t hQ
  unfold cyclicDist
  omega

@[simp] lemma cyclicDist_zero (Q : ℕ) : cyclicDist Q 0 = 0 := by simp [cyclicDist]

lemma cyclicDist_small {Q t : ℕ} (ht : 2 * t ≤ Q) : cyclicDist Q t = t := by
  by_cases hQ : Q = 0
  · have : t = 0 := by omega
    simp [hQ, this]
  · have htQ : t < Q := by omega
    rw [cyclicDist, Nat.mod_eq_of_lt htQ, min_eq_left (by omega)]

lemma cyclicDist_mul (g Q t : ℕ) :
    cyclicDist (g * Q) (g * t) = g * cyclicDist Q t := by
  simp only [cyclicDist, Nat.mul_mod_mul_left, ← Nat.mul_sub_left_distrib, ← mul_min]

lemma cyclicDist_nested {d Q : ℕ} (hdQ : d ≤ Q) (t : ℕ) :
    cyclicDist Q (cyclicDist d t) = cyclicDist d t :=
  cyclicDist_small ((two_mul_cyclicDist_le d t).trans hdQ)

/-- Capped reciprocal-distance majorant, retaining the singular frequency. -/
noncomputable def cyclicKernel (M : ℝ) (Q t : ℕ) : ℝ :=
  if cyclicDist Q t = 0 then M else min M ((Q : ℝ) / cyclicDist Q t)

lemma cyclicKernel_nonneg {M : ℝ} (hM : 0 ≤ M) (Q t : ℕ) :
    0 ≤ cyclicKernel M Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hM
  · exact le_min hM (by positivity)

lemma cyclicKernel_le_cap (M : ℝ) (Q t : ℕ) : cyclicKernel M Q t ≤ M := by
  unfold cyclicKernel
  split_ifs
  · rfl
  · exact min_le_left _ _

lemma cyclicKernel_le_div {M : ℝ} {Q t : ℕ} (ht : cyclicDist Q t ≠ 0) :
    cyclicKernel M Q t ≤ (Q : ℝ) / cyclicDist Q t := by
  rw [cyclicKernel, if_neg ht]
  exact min_le_right _ _

@[simp] lemma cyclicKernel_zero (M : ℝ) (Q : ℕ) : cyclicKernel M Q 0 = M := by
  simp [cyclicKernel]

@[simp] lemma cyclicKernel_mod (M : ℝ) (Q t : ℕ) :
    cyclicKernel M Q (t % Q) = cyclicKernel M Q t := by
  simp [cyclicKernel]

lemma cyclicKernel_antitone_dist {M : ℝ} (_hM : 0 ≤ M) {Q a b : ℕ}
    (h : cyclicDist Q a ≤ cyclicDist Q b) :
    cyclicKernel M Q b ≤ cyclicKernel M Q a := by
  by_cases ha : cyclicDist Q a = 0
  · simpa only [cyclicKernel, ha, if_pos] using cyclicKernel_le_cap M Q b
  · have hb : cyclicDist Q b ≠ 0 := by omega
    simp only [cyclicKernel, if_neg ha, if_neg hb]
    exact min_le_min_left M (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h))

lemma cyclicKernel_scale {g : ℕ} (hg : 0 < g) (M : ℝ) (Q t : ℕ) :
    cyclicKernel M (g * Q) (g * t) = cyclicKernel M Q t := by
  rw [cyclicKernel, cyclicDist_mul, cyclicKernel]
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  by_cases ht : cyclicDist Q t = 0
  · simp [ht]
  · have hgt : g * cyclicDist Q t ≠ 0 := mul_ne_zero hg.ne' ht
    rw [if_neg hgt, if_neg ht]
    push_cast
    rw [mul_div_mul_left _ _ hg0]

lemma cyclicKernel_rescale {d Q : ℕ} (hd : 0 < d) (hdQ : d ≤ Q)
    (M : ℝ) (t : ℕ) :
    cyclicKernel M Q (cyclicDist d t) =
      (Q : ℝ) / d * cyclicKernel (M * d / Q) d t := by
  have hQ : 0 < Q := hd.trans_le hdQ
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hq : 0 ≤ (Q : ℝ) / d := by positivity
  simp only [cyclicKernel, cyclicDist_nested hdQ]
  split_ifs with ht
  · field_simp
  · rw [mul_min_of_nonneg _ _ hq]
    congr 1 <;> field_simp

lemma norm_geom_sum_le_length {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ ≤ L := by
  calc
    _ ≤ ∑ j ∈ range L, ‖z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    _ = _ := by simp

lemma norm_geom_sum_mul_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    ‖∑ j ∈ range L, z ^ j‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_sum_mul]
  calc
    ‖z ^ L - 1‖ ≤ ‖z ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by
      rw [norm_pow, norm_one]
      have := pow_le_one₀ (norm_nonneg z) hz (n := L)
      linarith

lemma sin_pi_mul_lower {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  by_cases hh : x ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * x) (by positivity)
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * x) = 2 * x := by
      field_simp
    rwa [he] at h
  · rw [min_eq_right (by linarith)]
    have h := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx1))
      (by nlinarith [Real.pi_pos])
    have he : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by
      field_simp
    rw [he, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at h
    exact h

lemma chord_lower_on_unit_interval {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * min x (1 - x) ≤
      ‖Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) - 1‖ := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have he : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := sin_pi_mul_lower hx hx1
  have hs : Real.sin (Real.pi * x) ≤ |Real.sin (Real.pi * x)| := le_abs_self _
  linarith

lemma stdAddChar_norm {Q : ℕ} [NeZero Q] (a : ZMod Q) :
    ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma stdAddChar_separation {Q : ℕ} [NeZero Q] (t : ℕ) :
    4 * (cyclicDist Q t : ℝ) / Q ≤
      ‖ZMod.stdAddChar (t : ZMod Q) - 1‖ := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := t % Q
  have hr : r < Q := Nat.mod_lt t hQ
  have hrr : (r : ℝ) < Q := by exact_mod_cast hr
  have h := chord_lower_on_unit_interval
    (x := (r : ℝ) / Q) (by positivity) ((div_le_one hQr).2 hrr.le)
  have hcast : (1 : ℝ) - (r : ℝ) / Q = ((Q - r : ℕ) : ℝ) / Q := by
    rw [Nat.cast_sub hr.le]
    field_simp
  rw [hcast, min_div_div_right hQr.le, ← Nat.cast_min] at h
  have hc : ZMod.stdAddChar (t : ZMod Q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((r : ℝ) / Q) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    simp only [ZMod.val_natCast]
    push_cast
    congr 1
    ring
  rw [hc]
  convert h using 1; simp only [cyclicDist, r]; ring

lemma norm_stdAddChar_geom_sum_le {Q : ℕ} [NeZero Q] (t L : ℕ) :
    ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ ≤
      cyclicKernel L Q t := by
  have hz := stdAddChar_norm (t : ZMod Q)
  by_cases ht : cyclicDist Q t = 0
  · rw [cyclicKernel, if_pos ht]
    exact norm_geom_sum_le_length hz.le L
  · rw [cyclicKernel, if_neg ht]
    refine le_min (norm_geom_sum_le_length hz.le L) ?_
    have hQ : 0 < (Q : ℝ) := by exact_mod_cast NeZero.pos Q
    have hd : 0 < (cyclicDist Q t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    have hsep := stdAddChar_separation (Q := Q) t
    have hsum := norm_geom_sum_mul_le_two hz.le L
    have hmul := mul_le_mul_of_nonneg_left hsep
      (norm_nonneg (∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j))
    apply (le_div_iff₀ hd).2
    have hprod :
        ‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ) / Q) ≤ 2 := hmul.trans hsum
    have hprod' := (div_le_iff₀ hQ).1 (show
        (‖∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j‖ *
          (4 * (cyclicDist Q t : ℝ))) / Q ≤ 2 by
      simpa only [mul_div_assoc] using hprod)
    nlinarith

lemma norm_stdAddChar_interval_le {Q : ℕ} [NeZero Q] (t a L : ℕ) :
    ‖∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)‖ ≤
      cyclicKernel L Q t := by
  have he : (∑ j ∈ range L, ZMod.stdAddChar (((a + j) * t : ℕ) : ZMod Q)) =
      ZMod.stdAddChar ((a * t : ℕ) : ZMod Q) *
        ∑ j ∈ range L, (ZMod.stdAddChar (t : ZMod Q)) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_mul, Nat.cast_add, AddChar.map_add_eq_mul]
    congr 1
    simpa only [nsmul_eq_mul, Nat.cast_mul] using
      (ZMod.stdAddChar (N := Q)).map_nsmul_eq_pow j (t : ZMod Q)
  rw [he, norm_mul, stdAddChar_norm, one_mul]
  exact norm_stdAddChar_geom_sum_le t L

lemma grid_residue_lt {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    r + g * j < g * T := by
  calc
    r + g * j < g * (j + 1) := by nlinarith
    _ ≤ g * T := Nat.mul_le_mul_left g (by omega)

lemma grid_distance_lower {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    cyclicDist g r ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hr, cyclicDist, Nat.mod_eq_of_lt hlt]
  have hmul : g * j + g ≤ g * T := by
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left g (by omega : j + 1 ≤ T)
  have ha := min_le_left r (g - r)
  have hb := min_le_right r (g - r)
  apply le_min <;> omega

lemma grid_distance_interior {g T r j : ℕ} (hr : r < g) (hj : j < T) :
    g * min j (T - 1 - j) ≤ cyclicDist (g * T) (r + g * j) := by
  have hlt := grid_residue_lt hr hj
  rw [cyclicDist, Nat.mod_eq_of_lt hlt, mul_min]
  apply le_min
  · exact (min_le_left _ _).trans (Nat.le_add_left _ _)
  · have hm : g * (T - 1 - j) + g * j + g = g * T := by
      calc
        _ = g * ((T - 1 - j) + j + 1) := by ring
        _ = g * T := by congr 1; omega
    have hmin := min_le_right (g * j) (g * (T - 1 - j))
    omega

noncomputable def endpointEnvelope (S A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then S else A / j

lemma endpointEnvelope_nonneg {S A : ℝ} (hS : 0 ≤ S) (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ endpointEnvelope S A j := by
  unfold endpointEnvelope
  split_ifs
  · exact hS
  · positivity

lemma kernel_grid_point_bound {M : ℝ} (hM : 0 ≤ M) {g T r j : ℕ}
    (hr : r < g) (hj : j < T) :
    cyclicKernel M (g * T) (r + g * j) ≤
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T j +
      endpointEnvelope (cyclicKernel M (g * T) (cyclicDist g r)) T (T - 1 - j) := by
  have hg : 0 < g := by omega
  have hT : 0 < T := by omega
  have hgT : g ≤ g * T := by nlinarith
  have hd := grid_distance_lower hr hj
  rw [← cyclicDist_nested hgT r] at hd
  have hsing := cyclicKernel_antitone_dist hM hd
  have hS := cyclicKernel_nonneg hM (g * T) (cyclicDist g r)
  by_cases hj0 : j = 0
  · simpa only [endpointEnvelope, if_pos hj0] using
      hsing.trans (le_add_of_nonneg_right (endpointEnvelope_nonneg hS (by positivity) _))
  by_cases hjend : T - 1 - j = 0
  · simpa only [endpointEnvelope, if_pos hjend] using
      hsing.trans (le_add_of_nonneg_left (endpointEnvelope_nonneg hS (by positivity) _))
  have hdpos : 0 < g * min j (T - 1 - j) := by
    exact mul_pos hg (lt_min (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hjend))
  have hdi := grid_distance_interior hr hj
  have hdne : cyclicDist (g * T) (r + g * j) ≠ 0 := by omega
  have hdreal : (0 : ℝ) < g * min j (T - 1 - j) := by exact_mod_cast hdpos
  have hbound := (cyclicKernel_le_div (M := M) hdne).trans
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (g * T : ℕ))
      hdreal (by exact_mod_cast hdi))
  simp only [endpointEnvelope, if_neg hj0, if_neg hjend]
  have hge : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hquot : ((g * T : ℕ) : ℝ) / ((g : ℝ) * (min j (T - 1 - j) : ℕ)) =
      (T : ℝ) / (min j (T - 1 - j) : ℕ) := by
    push_cast
    rw [mul_div_mul_left _ _ hge]
  rw [hquot] at hbound
  rcases le_total j (T - 1 - j) with h | h
  · rw [min_eq_left h] at hbound
    exact hbound.trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h] at hbound
    exact hbound.trans (le_add_of_nonneg_left (by positivity))

lemma sum_endpointEnvelope {S A : ℝ} (hA : 0 ≤ A) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ range T, endpointEnvelope S A j) ≤ S + A * (harmonic T : ℝ) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [sum_range_succ']
  simp only [endpointEnvelope, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, if_true]
  have he : (∑ j ∈ range u, A / ((j + 1 : ℕ) : ℝ)) = A * (harmonic u : ℝ) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv,
      Finset.mul_sum]
  rw [he]
  have hH : (harmonic u : ℝ) ≤ harmonic (u + 1) := by
    rw [harmonic_succ]
    push_cast
    exact le_add_of_nonneg_right (by positivity)
  have hu : u.succ = u + 1 := rfl
  rw [hu]
  nlinarith

lemma cyclicKernel_grid_bound {M : ℝ} (hM : 0 ≤ M) {g T r : ℕ}
    (hr : r < g) (hT : 0 < T) :
    (∑ j ∈ range T, cyclicKernel M (g * T) (r + g * j)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g r) + 2 * T * (harmonic T : ℝ) := by
  have hp := Finset.sum_le_sum (s := range T)
    (fun j hj => kernel_grid_point_bound hM hr (mem_range.mp hj))
  rw [sum_add_distrib, sum_range_reflect] at hp
  have hs := sum_endpointEnvelope
    (S := cyclicKernel M (g * T) (cyclicDist g r)) (by positivity : (0 : ℝ) ≤ T) hT
  nlinarith

lemma cyclicKernel_eq_of_modEq {M : ℝ} {Q a b : ℕ} (h : a ≡ b [MOD Q]) :
    cyclicKernel M Q a = cyclicKernel M Q b := by
  unfold cyclicKernel cyclicDist
  rw [h]

lemma sum_range_affine_mod {R : Type*} [AddCommMonoid R] {T A : ℕ}
    (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) (f : ℕ → R) :
    (∑ i ∈ range T, f ((b + A * i) % T)) = ∑ i ∈ range T, f i := by
  let φ : ℕ → ℕ := fun i => (b + A * i) % T
  have hmap : Set.MapsTo φ (range T) (range T) := by
    intro i hi
    exact mem_range.mpr (Nat.mod_lt _ hT)
  have hinj : Set.InjOn φ (range T) := by
    intro i hi j hj hij
    have hm : b + A * i ≡ b + A * j [MOD T] := hij
    have hc := Nat.ModEq.add_left_cancel' b hm
    have he := Nat.ModEq.cancel_left_of_coprime hA.symm hc
    exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  exact Finset.sum_nbij φ (fun i hi => hmap hi) hinj
    (Finset.surjOn_of_injOn_of_card_le φ hmap hinj le_rfl) (by intro i hi; rfl)

lemma cyclicKernel_grid_reindex {M : ℝ} {g T A : ℕ}
    (_hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) =
      ∑ j ∈ range T, cyclicKernel M (g * T) (b % g + g * j) := by
  calc
    _ = ∑ i ∈ range T,
        cyclicKernel M (g * T) (b % g + g * ((b / g + A * i) % T)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he : b + (g * A) * i = b % g + g * (b / g + A * i) := by
        have hb := Nat.mod_add_div b g
        nlinarith
      rw [he]
      apply cyclicKernel_eq_of_modEq
      exact ((Nat.mod_modEq (b / g + A * i) T).mul_left' g).symm.add_left (b % g)
    _ = _ := sum_range_affine_mod hT hA (b / g)
      (fun j => cyclicKernel M (g * T) (b % g + g * j))

lemma cyclicKernel_coprime_progression_bound {M : ℝ} (hM : 0 ≤ M) {g T A : ℕ}
    (hg : 0 < g) (hT : 0 < T) (hA : A.Coprime T) (b : ℕ) :
    (∑ i ∈ range T, cyclicKernel M (g * T) (b + (g * A) * i)) ≤
      2 * cyclicKernel M (g * T) (cyclicDist g b) + 2 * T * (harmonic T : ℝ) := by
  rw [cyclicKernel_grid_reindex hg hT hA b]
  simpa only [cyclicDist_mod] using
    cyclicKernel_grid_bound hM (Nat.mod_lt b hg) hT

lemma cyclicKernel_progression_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A b : ℕ) :
    (∑ i ∈ range (Q / A.gcd Q), cyclicKernel M Q (b + A * i)) ≤
      2 * cyclicKernel M Q (cyclicDist (A.gcd Q) b) +
        2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hg : 0 < A.gcd Q := Nat.gcd_pos_of_pos_right A hQ
  have hAQ : A.gcd Q ∣ Q := Nat.gcd_dvd_right A Q
  have hAA : A.gcd Q ∣ A := Nat.gcd_dvd_left A Q
  have hT : 0 < Q / A.gcd Q := Nat.div_pos (Nat.le_of_dvd hQ hAQ) hg
  have hc : (A / A.gcd Q).Coprime (Q / A.gcd Q) := Nat.coprime_div_gcd_div_gcd hg
  have h := cyclicKernel_coprime_progression_bound hM hg hT hc b
  simpa only [Nat.mul_div_cancel' hAQ, Nat.mul_div_cancel' hAA] using h

lemma sum_periodic_range_mul (f : ℕ → ℝ) {T : ℕ} (hf : Function.Periodic f T)
    (k : ℕ) : (∑ i ∈ range (k * T), f i) = (k : ℝ) * ∑ i ∈ range T, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have he : (∑ i ∈ range T, f (k * T + i)) = ∑ i ∈ range T, f i := by
      apply sum_congr rfl
      intro i hi
      simpa [Nat.add_comm] using hf.nat_mul k i
    rw [he]
    push_cast
    ring

lemma periodic_nonneg_prefix_bound (f : ℕ → ℝ) {T : ℕ} (hT : 0 < T)
    (hf : Function.Periodic f T) (hpos : ∀ i, 0 ≤ f i) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ ((N / T : ℕ) + 1 : ℝ) * ∑ i ∈ range T, f i := by
  have hN : N ≤ (N / T + 1) * T := by
    have hm := Nat.mod_lt N hT
    have he := Nat.mod_add_div N T
    nlinarith
  calc
    _ ≤ ∑ i ∈ range ((N / T + 1) * T), f i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
      intro i hi hni
      exact hpos i
    _ = _ := by rw [sum_periodic_range_mul f hf]; push_cast; rfl

lemma cyclicKernel_periodic (M : ℝ) (Q : ℕ) : Function.Periodic (cyclicKernel M Q) Q := by
  intro t
  unfold cyclicKernel cyclicDist
  simp

lemma cyclicKernel_progression_periodic (M : ℝ) {Q : ℕ} (_hQ : 0 < Q) (A b : ℕ) :
    Function.Periodic (fun i => cyclicKernel M Q (b + A * i)) (Q / A.gcd Q) := by
  intro i
  have hd : A.gcd Q ∣ A := Nat.gcd_dvd_left A Q
  have hq : A.gcd Q ∣ Q := Nat.gcd_dvd_right A Q
  have hm : A * (Q / A.gcd Q) = (A / A.gcd Q) * Q := by
    calc
      _ = (A.gcd Q * (A / A.gcd Q)) * (Q / A.gcd Q) := by
        rw [Nat.mul_div_cancel' hd]
      _ = (A / A.gcd Q) * (A.gcd Q * (Q / A.gcd Q)) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hq]
  have he : b + A * (i + Q / A.gcd Q) =
      (b + A * i) + (A / A.gcd Q) * Q := by rw [Nat.mul_add, hm]; omega
  change cyclicKernel M Q (b + A * (i + Q / A.gcd Q)) = _
  rw [he]
  simpa using (cyclicKernel_periodic M Q).nat_mul (A / A.gcd Q) (b + A * i)

lemma card_near_cyclicDist_le (Q B : ℕ) :
    ((range Q).filter (fun t => cyclicDist Q t < B)).card ≤ 2 * B := by
  let s := (range Q).filter (fun t => t < B)
  let u := (range Q).filter (fun t => Q - t < B)
  have hsub : (range Q).filter (fun t => cyclicDist Q t < B) ⊆ s ∪ u := by
    intro t ht
    obtain ⟨htQ, htB⟩ := mem_filter.mp ht
    rw [cyclicDist, Nat.mod_eq_of_lt (mem_range.mp htQ)] at htB
    rcases min_lt_iff.mp htB with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨htQ, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨htQ, h⟩)
  have hs : s.card ≤ B := by
    calc
      s.card ≤ (range B).card := card_le_card (by
        intro t ht
        exact mem_range.mpr (mem_filter.mp ht).2)
      _ = B := card_range B
  have hu : u.card ≤ B := by
    have hm : Set.MapsTo (fun t => Q - t) u (range B) := by
      intro t ht
      exact mem_range.mpr (mem_filter.mp ht).2
    have hi : Set.InjOn (fun t => Q - t) u := by
      intro a ha b hb hab
      have haQ := mem_range.mp (mem_filter.mp ha).1
      have hbQ := mem_range.mp (mem_filter.mp hb).1
      dsimp only at hab
      omega
    simpa only [card_range] using card_le_card_of_injOn (fun t => Q - t) hm hi
  have hcard := (card_le_card hsub).trans (card_union_le s u)
  omega

lemma weighted_cyclicKernel_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B : ℕ} (hQ : 0 < Q) (hB : 0 < B) (w : ℕ → ℝ)
    (hw0 : M ≤ Q) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q t) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  have hpoint (t : ℕ) (ht : t ∈ range Q) :
      w t * cyclicKernel M Q t ≤
        (if cyclicDist Q t < B then E * Q else 0) + w t * ((Q : ℝ) / B) := by
    have htQ := mem_range.mp ht
    have hwt := hw t htQ
    by_cases hnear : cyclicDist Q t < B
    · rw [if_pos hnear]
      have hsmall : w t * cyclicKernel M Q t ≤ E * Q := by
        exact mul_le_mul (hwE t htQ) ((cyclicKernel_le_cap M Q t).trans hw0)
          (cyclicKernel_nonneg hM Q t) hE
      exact hsmall.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg hnear, zero_add]
      have hd : B ≤ cyclicDist Q t := by omega
      have hdn : cyclicDist Q t ≠ 0 := by omega
      have hbr : (0 : ℝ) < B := by exact_mod_cast hB
      have hk := (cyclicKernel_le_div (M := M) hdn).trans
        (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ Q)
          hbr (by exact_mod_cast hd))
      exact mul_le_mul_of_nonneg_left hk hwt
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← sum_mul] at hs
  have hc : (((range Q).filter (fun t => cyclicDist Q t < B)).card : ℝ) ≤ 2 * B := by
    exact_mod_cast card_near_cyclicDist_le Q B
  have hnear := mul_le_mul_of_nonneg_right hc (mul_nonneg hE (Nat.cast_nonneg Q))
  have hfar := mul_le_mul_of_nonneg_right hwsum (by positivity : 0 ≤ (Q : ℝ) / B)
  nlinarith

lemma weighted_cyclicKernel_unit_bound {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    {Q B A : ℕ} (hQ : 0 < Q) (hB : 0 < B) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : M ≤ Q) (hw : ∀ t < Q, 0 ≤ w t) (hwE : ∀ t < Q, w t ≤ E)
    (hwsum : ∑ t ∈ range Q, w t ≤ 1) :
    (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) ≤
      2 * E * Q * B + (Q : ℝ) / B := by
  let I : ℕ := ((A : ZMod Q)⁻¹).val
  have hIA : I * A ≡ 1 [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_one] using ZMod.val_inv_mul hA
  have hI : I.Coprime Q := Nat.coprime_of_mul_modEq_one A hIA
  let v : ℕ → ℝ := fun t => w ((I * t) % Q)
  have hvsum : (∑ t ∈ range Q, v t) = ∑ t ∈ range Q, w t := by
    simpa only [zero_add] using sum_range_affine_mod hQ hI 0 w
  have hbound := weighted_cyclicKernel_bound hM hE hQ hB v
    hw0
    (fun t ht => hw _ (Nat.mod_lt _ hQ))
    (fun t ht => hwE _ (Nat.mod_lt _ hQ))
    (by rwa [hvsum])
  have he : (∑ t ∈ range Q, w t * cyclicKernel M Q (A * t)) =
      ∑ t ∈ range Q, v t * cyclicKernel M Q t := by
    calc
      _ = ∑ t ∈ range Q, v ((A * t) % Q) * cyclicKernel M Q ((A * t) % Q) := by
        apply sum_congr rfl
        intro t ht
        have hm : I * ((A * t) % Q) ≡ t [MOD Q] := by
          exact ((Nat.mod_modEq (A * t) Q).mul_left I).trans
            (by simpa only [Nat.mul_assoc, one_mul] using hIA.mul_right t)
        have heq : (I * ((A * t) % Q)) % Q = t := by
          simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp ht)] using hm
        simp only [v, heq, cyclicKernel_mod]
      _ = _ := by
        simpa only [zero_add] using sum_range_affine_mod hQ hA 0
          (fun t => v t * cyclicKernel M Q t)
  rw [he]
  exact hbound

end P259
/- PositiveIntervals.lean -/

open scoped BigOperators

namespace P259

lemma sum_Icc_one_eq_range {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ i ∈ Finset.range N, f (1 + i) := by
  have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

lemma sum_range_succ_eq_zero_add_Icc {A : Type*} [AddCommMonoid A]
    (N : ℕ) (f : ℕ → A) :
    (∑ n ∈ Finset.range (N + 1), f n) = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [sum_Icc_one_eq_range, Finset.sum_range_succ']
  simp only [Nat.add_comm, add_comm]

lemma log_nat_le_decimal {L n : ℕ} (hn : n ≤ 10 ^ L) :
    Real.log n ≤ Real.log ((10 : ℝ) ^ L) := by
  by_cases hn0 : n = 0
  · subst n
    simpa only [Nat.cast_zero, Real.log_zero] using
      Real.log_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10))
  · apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0)
    exact_mod_cast hn

lemma norm_sum_supported_Icc_le (N U : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ B)
    (hs : ∀ n ∈ Finset.Icc 1 N, U < n → f n = 0) :
    ‖∑ n ∈ Finset.Icc 1 N, f n‖ ≤ (U : ℝ) * B := by
  have hsub : Finset.Icc 1 (min N U) ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, hnm.trans (min_le_left _ _)⟩
  have he : (∑ n ∈ Finset.Icc 1 (min N U), f n) =
      ∑ n ∈ Finset.Icc 1 N, f n := by
    apply Finset.sum_subset hsub
    intro n hn hnot
    apply hs n hn
    have hN := Finset.mem_Icc.mp hn
    simp only [Finset.mem_Icc, le_min_iff, not_and, not_le] at hnot
    omega
  rw [← he]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (min N U), B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => hf n (hsub hn)))
    _ = (min N U : ℕ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right N U) hB

end P259
/- Divisor -/

open scoped BigOperators

namespace P259

/-- A geometric sequence dominates the successor function with an elementary constant. -/
lemma exists_successor_le_geometric {b : ℝ} (hb : 1 < b) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ A * b ^ k := by
  let A : ℝ := max 1 (1 / (b - 1))
  have hA : 1 ≤ A := le_max_left _ _
  have hAδ : 1 ≤ A * (b - 1) := by
    apply (div_le_iff₀ (by linarith : 0 < b - 1)).mp
    exact le_max_right _ _
  refine ⟨A, hA, ?_⟩
  intro k
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hbern := one_add_mul_sub_le_pow (by linarith : -1 ≤ b) k
  calc
    (k + 1 : ℝ) ≤ A * (1 + (k : ℝ) * (b - 1)) := by nlinarith only [hA, hAδ, hk]
    _ ≤ A * b ^ k := mul_le_mul_of_nonneg_left hbern (by linarith)

lemma exists_polynomial_decimal_bound (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ,
      (L + 1 : ℝ) ^ p ≤ C * (10 : ℝ) ^ (ε * L) := by
  by_cases hp : p = 0
  · subst p
    refine ⟨1, by norm_num, ?_⟩
    intro L
    simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 10)
      (mul_nonneg hε.le (Nat.cast_nonneg L))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  obtain ⟨A, hA, hgeom⟩ := exists_successor_le_geometric
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 10) (div_pos hε hp0))
  refine ⟨A ^ p, pow_pos (by linarith) _, ?_⟩
  intro L
  have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ L + 1) (hgeom L) p
  rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num)] at h
  have he : (ε / (p : ℝ)) * ((L * p : ℕ) : ℝ) = ε * L := by
    push_cast
    field_simp
  rwa [he] at h

lemma harmonic_decimal_le (ell : ℕ) :
    (harmonic (10 ^ ell) : ℝ) ≤ 9 * (ell + 1 : ℝ) := by
  have h := harmonic_le_one_add_log (10 ^ ell)
  have hlog : Real.log 10 ≤ (9 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ell)
  nlinarith

end P259

end

/- Sup -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L4444-L4794 (via LTS Wiki)
/- Adapted from MBMMurad's proof oeis-a397047.R1.H1, open-math-agents, PR #143578. -/
open Filter Finset
open scoped BigOperators Topology
noncomputable section
namespace P259
class Phase where
  u : ℂ
  v : ℂ
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1

variable [Phase]

def digitWeight (d : ℕ) : ℂ := Phase.u ^ (d ^ 3) * Phase.v ^ d
@[simp] lemma norm_digitWeight (d : ℕ) : ‖digitWeight d‖ = 1 := by
  simp [digitWeight, norm_mul, norm_pow, Phase.hu, Phase.hv]
def parityChar (n : ℕ) : ℂ :=
  Phase.u ^ ((Nat.digits 10 n).map fun d => d ^ 3).sum * Phase.v ^ (Nat.digits 10 n).sum
def truncatedChar (k n : ℕ) : ℂ := parityChar (n % 10 ^ k)

def digitMask (z : ℂ) : ℂ := ∑ d ∈ range 10, digitWeight d * z ^ d
def Good (C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C

@[simp] theorem parityChar_zero : parityChar 0 = 1 := by
  simp [parityChar]

theorem parityChar_rec (n : ℕ) :
    parityChar n = digitWeight (n % 10) * parityChar (n / 10) := by
  by_cases h : n = 0
  · simp [h, digitWeight]
  · simp only [parityChar, digitWeight, Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) h,
      List.map_cons, List.sum_cons, pow_add]
    ring

theorem parityChar_append_digit (n d : ℕ) (hd : d < 10) :
    parityChar (d + 10 * n) = digitWeight d * parityChar n := by
  rw [parityChar_rec (d + 10 * n)]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left d n (by decide : 0 < (10 : ℕ)), Nat.div_eq_of_lt hd, zero_add]

theorem parityChar_split (k n : ℕ) :
    parityChar n = truncatedChar k n * parityChar (n / 10 ^ k) := by
  unfold truncatedChar
  induction k generalizing n with
  | zero => simp only [pow_zero, Nat.mod_one, Nat.div_one, parityChar_zero, one_mul]
  | succ k ih =>
    have hm : (n % (10 ^ (k + 1))) % 10 = n % 10 := by
      rw [pow_succ']
      exact Nat.mod_mul_right_mod n 10 (10 ^ k)
    have hd : n % (10 ^ (k + 1)) / 10 = (n / 10) % 10 ^ k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hq : n / 10 ^ (k + 1) = (n / 10) / 10 ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [parityChar_rec n, parityChar_rec (n % 10 ^ (k + 1)), hm, hd,
      hq, ih (n / 10), mul_assoc]

theorem parityChar_append (k n m : ℕ) (hm : m < 10 ^ k) :
    parityChar (m + 10 ^ k * n) = parityChar m * parityChar n := by
  rw [parityChar_split k (m + 10 ^ k * n)]
  simp only [truncatedChar, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm,
    Nat.add_mul_div_left m n (by positivity : 0 < 10 ^ k), Nat.div_eq_of_lt hm, zero_add]

@[simp] theorem norm_parityChar (n : ℕ) : ‖parityChar n‖ = 1 := by
  simp [parityChar, norm_mul, norm_pow, Phase.hu, Phase.hv]

@[simp] theorem truncatedChar_zero (n : ℕ) : truncatedChar 0 n = 1 := by
  simp only [truncatedChar, pow_zero, Nat.mod_one, parityChar_zero]

@[simp] theorem norm_truncatedChar (k n : ℕ) : ‖truncatedChar k n‖ = 1 := by
  exact norm_parityChar _
omit [Phase] in
theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (q m : ℕ) :
    (∑ n ∈ range (q * m), f n) =
      ∑ a ∈ range m, ∑ d ∈ range q, f (q * a + d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

def blockPolynomial (k : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range (10 ^ k), parityChar n * z ^ n

theorem blockPolynomial_zero (z : ℂ) : blockPolynomial 0 z = 1 := by
  simp [blockPolynomial]

theorem blockPolynomial_succ (k : ℕ) (z : ℂ) :
    blockPolynomial (k + 1) z =
      (∑ d ∈ range 10, digitWeight d * z ^ d) * blockPolynomial k (z ^ 10) := by
  unfold blockPolynomial
  rw [pow_succ', sum_blocks]
  have h (a d : ℕ) (hd : d ∈ range 10) :
      parityChar (10 * a + d) * z ^ (10 * a + d) =
        (digitWeight d * z ^ d) * (parityChar a * (z ^ 10) ^ a) := by
    rw [Nat.add_comm (10 * a) d, parityChar_append_digit a d (mem_range.mp hd),
      pow_add, pow_mul]
    ring
  simp_rw [Finset.sum_congr rfl (fun d hd => h _ d hd), ← Finset.sum_mul,
    ← Finset.mul_sum]

lemma continuous_digitMask : Continuous digitMask := by
  unfold digitMask
  fun_prop

lemma norm_digitMask_le_ten {z : ℂ} (hz : ‖z‖ = 1) :
    ‖digitMask z‖ ≤ 10 := by
  calc
    ‖digitMask z‖ ≤ ∑ d ∈ Finset.range 10, ‖digitWeight d * z ^ d‖ :=
      norm_sum_le _ _
    _ = 10 := by simp [norm_mul, norm_pow, hz]

lemma norm_blockPolynomial_even_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k) z‖ ≤ C ^ k := by
  induction k generalizing z with
  | zero => simp [blockPolynomial_zero]
  | succ k ih =>
    have hz' : ‖(z ^ 10) ^ 10‖ = 1 := by simp [norm_pow, hz]
    have hrec : blockPolynomial (2 * (k + 1)) z =
        (digitMask z * digitMask (z ^ 10)) *
          blockPolynomial (2 * k) ((z ^ 10) ^ 10) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        blockPolynomial_succ, blockPolynomial_succ]
      change digitMask z * (digitMask (z ^ 10) *
        blockPolynomial (2 * k) ((z ^ 10) ^ 10)) = _
      exact (mul_assoc _ _ _).symm
    calc
      ‖blockPolynomial (2 * (k + 1)) z‖ =
          ‖digitMask z * digitMask (z ^ 10)‖ *
            ‖blockPolynomial (2 * k) ((z ^ 10) ^ 10)‖ := by
        rw [hrec, norm_mul]
      _ ≤ C * C ^ k :=
        mul_le_mul (hC z hz) (ih _ hz') (norm_nonneg _) hC0
      _ = C ^ (k + 1) := (pow_succ' _ _).symm

/-- An odd-length block has just one unpaired decimal position. -/
lemma norm_blockPolynomial_odd_le (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ z : ℂ, ‖z‖ = 1 → ‖digitMask z * digitMask (z ^ 10)‖ ≤ C)
    (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖blockPolynomial (2 * k + 1) z‖ ≤ 10 * C ^ k := by
  have hz' : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  rw [blockPolynomial_succ]
  change ‖digitMask z * blockPolynomial (2 * k) (z ^ 10)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (norm_digitMask_le_ten hz)
    (norm_blockPolynomial_even_le C hC0 hC k (z ^ 10) hz')
    (norm_nonneg _) (by norm_num)



/-- A Fourier polynomial for an arbitrary initial segment of the decimal sequence. -/
def prefixPolynomial (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, parityChar j * z ^ j

@[simp] lemma prefixPolynomial_zero (z : ℂ) : prefixPolynomial 0 z = 0 := by
  simp [prefixPolynomial]

@[simp] lemma prefixPolynomial_one (z : ℂ) : prefixPolynomial 1 z = 1 := by
  simp [prefixPolynomial]

lemma prefixPolynomial_pow (L : ℕ) (z : ℂ) :
    prefixPolynomial (10 ^ L) z = blockPolynomial L z := rfl

lemma prefixPolynomial_translate (L a b : ℕ) (hb : b ≤ 10 ^ L) (z : ℂ) :
    (∑ j ∈ Finset.range b, parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (parityChar a * z ^ (10 ^ L * a)) * prefixPolynomial b z := by
  rw [prefixPolynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < 10 ^ L := (Finset.mem_range.mp hj).trans_le hb
  rw [Nat.add_comm (10 ^ L * a) j, parityChar_append L a j hj', pow_add]
  ring

lemma prefixPolynomial_decimal_split (L n : ℕ) (z : ℂ) :
    prefixPolynomial n z =
      (∑ a ∈ Finset.range (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z +
      (parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
        prefixPolynomial (n % 10 ^ L) z := by
  have hp : 0 < 10 ^ L := by positivity
  have hn : n = 10 ^ L * (n / 10 ^ L) + n % 10 ^ L := (Nat.div_add_mod n (10 ^ L)).symm
  conv_lhs => rw [prefixPolynomial, hn]
  rw [Finset.sum_range_add, sum_blocks]
  have hf : (∑ a ∈ Finset.range (n / 10 ^ L),
      ∑ j ∈ Finset.range (10 ^ L),
        parityChar (10 ^ L * a + j) * z ^ (10 ^ L * a + j)) =
      (∑ a ∈ Finset.range (n / 10 ^ L), parityChar a * z ^ (10 ^ L * a)) *
        blockPolynomial L z := by
    simp_rw [prefixPolynomial_translate L _ _ le_rfl z, prefixPolynomial_pow]
    rw [Finset.sum_mul]
  rw [hf, prefixPolynomial_translate L _ _ (Nat.mod_lt n hp).le z]

/-- Digit decomposition loses only one factor proportional to the number of positions. -/
lemma norm_prefixPolynomial_le_blocks (L n : ℕ) (hn : n ≤ 10 ^ L)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  induction L generalizing n with
  | zero =>
    have hn' : n = 0 ∨ n = 1 := by simp only [pow_zero] at hn; omega
    rcases hn' with rfl | rfl
    · simp only [prefixPolynomial_zero, norm_zero, Nat.cast_zero, zero_add, mul_one]
      positivity
    · simp only [prefixPolynomial_one, norm_one, Nat.cast_zero, zero_add, mul_one]
      linarith
  | succ L ih =>
    have hp : 0 < 10 ^ L := by positivity
    have ha : n / 10 ^ L ≤ 10 := by
      apply (Nat.div_le_iff_le_mul_add_pred hp).2
      rw [pow_succ] at hn
      omega
    have hh : ‖∑ a ∈ Finset.range (n / 10 ^ L),
        parityChar a * z ^ (10 ^ L * a)‖ ≤ 10 := by
      calc
        _ ≤ ∑ a ∈ Finset.range (n / 10 ^ L),
            ‖parityChar a * z ^ (10 ^ L * a)‖ := norm_sum_le _ _
        _ = (n / 10 ^ L : ℕ) := by simp [norm_pow, hz]
        _ ≤ (10 : ℝ) := by exact_mod_cast ha
    have ht := ih (n % 10 ^ L) (Nat.mod_lt n hp).le
      (fun j hj => hblocks j (hj.trans (Nat.le_succ _)))
    have hphase : ‖parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))‖ = 1 := by
      simp [norm_pow, hz]
    rw [prefixPolynomial_decimal_split]
    calc
      _ ≤ ‖(∑ a ∈ Finset.range (n / 10 ^ L),
          parityChar a * z ^ (10 ^ L * a)) * blockPolynomial L z‖ +
        ‖(parityChar (n / 10 ^ L) * z ^ (10 ^ L * (n / 10 ^ L))) *
          prefixPolynomial (n % 10 ^ L) z‖ := norm_add_le _ _
      _ ≤ 10 * B + 10 * (L + 1 : ℝ) * B := by
        rw [norm_mul, norm_mul, hphase, one_mul]
        exact add_le_add
          (mul_le_mul hh (hblocks L (Nat.le_succ _)) (norm_nonneg _) (by norm_num)) ht
      _ = 10 * ((L + 1 : ℕ) + 1 : ℝ) * B := by push_cast; ring

omit [Phase] in
/-- Replace the paired contraction by a single geometric base below ten. -/
lemma exists_blockPolynomial_base {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧ ∀ [Phase], Good C →
      ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 → ‖blockPolynomial L z‖ ≤ 10 * r ^ L := by

  let A : ℝ := (C + 100) / 2
  have hA1 : 1 < A := by dsimp [A]; linarith
  have hA100 : A < 100 := by dsimp [A]; linarith
  have hCA : C ≤ A := by dsimp [A]; linarith
  let r : ℝ := Real.sqrt A
  have hr1 : 1 < r := by
    dsimp [r]
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using hA1
  have hr10 : r < 10 := by
    dsimp [r]
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 10)]
    norm_num only [show (10 : ℝ) ^ 2 = 100 by norm_num]
    exact hA100
  have hr2 : r ^ 2 = A := Real.sq_sqrt (by linarith : 0 ≤ A)
  refine ⟨r, hr1, hr10, ?_⟩
  intro phase hC
  have hpair (z : ℂ) (hz : ‖z‖ = 1) :
      ‖digitMask z * digitMask (z ^ 10)‖ ≤ A := (hC z hz).trans hCA
  intro L z hz
  have hmod : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hmod with he | ho
  · have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    calc
      _ ≤ A ^ (L / 2) := norm_blockPolynomial_even_le A (by linarith) hpair _ z hz
      _ = r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2)) := by
        have hp : 0 ≤ r ^ (2 * (L / 2)) := pow_nonneg (by linarith) _
        linarith
  · have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL]
    calc
      _ ≤ 10 * A ^ (L / 2) := norm_blockPolynomial_odd_le A (by linarith) hpair _ z hz
      _ = 10 * r ^ (2 * (L / 2)) := by rw [pow_mul, hr2]
      _ ≤ 10 * r ^ (2 * (L / 2) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_right₀ hr1.le (Nat.le_succ _)

lemma prefixPolynomial_succ (n : ℕ) (z : ℂ) :
    prefixPolynomial (n + 1) z = prefixPolynomial n z + parityChar n * z ^ n := by
  exact Finset.sum_range_succ _ _

lemma norm_prefixPolynomial_le_blocks_succ (L n : ℕ) (hn : n ≤ 10 ^ L + 1)
    (z : ℂ) (hz : ‖z‖ = 1) (B : ℝ) (hB : 1 ≤ B)
    (hblocks : ∀ j ≤ L, ‖blockPolynomial j z‖ ≤ B) :
    ‖prefixPolynomial n z‖ ≤ 10 * (L + 1 : ℝ) * B := by
  by_cases h : n ≤ 10 ^ L
  · exact norm_prefixPolynomial_le_blocks L n h z hz B hB hblocks
  · have hn' : n = 10 ^ L + 1 := by omega
    rw [hn', prefixPolynomial_succ, prefixPolynomial_pow]
    calc
      _ ≤ ‖blockPolynomial L z‖ + ‖parityChar (10 ^ L) * z ^ (10 ^ L)‖ := norm_add_le _ _
      _ ≤ B + 1 := by
        simp only [norm_mul, norm_parityChar, one_mul, norm_pow, hz, one_pow]
        exact add_le_add (hblocks L le_rfl) le_rfl
      _ ≤ 10 * (L + 1 : ℝ) * B := by
        have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
        nlinarith only [hB, hL]

omit [Phase] in
/-- Uniformity in the unit complex phase is retained for every prefix in a decimal box. -/
lemma exists_prefixPolynomial_base {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧ ∀ [Phase], Good C →
      ∀ (L n : ℕ) (z : ℂ), n ≤ 10 ^ L + 1 → ‖z‖ = 1 →
        ‖prefixPolynomial n z‖ ≤ 100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base hC0 hC100
  refine ⟨r, hr1, hr10, ?_⟩
  intro phase hC
  specialize hr hC
  intro L n z hn hz
  have hpow : 1 ≤ r ^ L := one_le_pow₀ hr1.le
  have hblocks (j : ℕ) (hj : j ≤ L) : ‖blockPolynomial j z‖ ≤ 10 * r ^ L := by
    exact (hr j z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le hj)
      (by norm_num))
  have h := norm_prefixPolynomial_le_blocks_succ L n hn z hz (10 * r ^ L) (by linarith) hblocks
  nlinarith only [h]

omit [Phase] in
/-- Orthogonality of the finite character filter for an arbitrary positive modulus. -/
lemma stdAddChar_power_sum {m : ℕ} [NeZero m] (n : ℕ) :
    (∑ a : ZMod m, ZMod.stdAddChar a ^ n) = if m ∣ n then (m : ℂ) else 0 := by
  simpa only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (n : ZMod m),
    ZMod.natCast_eq_zero_iff, ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    (AddChar.sum_mulShift (R' := ℂ) (n : ZMod m) (ZMod.isPrimitive_stdAddChar m))

lemma prefixPolynomial_character_filter {m : ℕ} [NeZero m] (N : ℕ) :
    (∑ a : ZMod m, prefixPolynomial N (ZMod.stdAddChar a)) =
      (m : ℂ) * ∑ n ∈ Finset.range N, if m ∣ n then parityChar n else 0 := by
  simp only [prefixPolynomial]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Finset.mul_sum, stdAddChar_power_sum]
  split_ifs <;> ring

/-- Selecting the multiples of m from a Fourier-uniform prefix loses no factor of m. -/
lemma norm_multiples_filter_le (m N : ℕ) (hm : 0 < m) (B : ℝ)
    (hB : ∀ z : ℂ, ‖z‖ = 1 → ‖prefixPolynomial N z‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, if m ∣ n then parityChar n else 0‖ ≤ B := by
  let : NeZero m := ⟨hm.ne'⟩
  have hs : ‖∑ a : ZMod m, prefixPolynomial N (ZMod.stdAddChar a)‖ ≤ (m : ℝ) * B := by
    calc
      _ ≤ ∑ a : ZMod m, ‖prefixPolynomial N (ZMod.stdAddChar a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : ZMod m, B := by
        apply Finset.sum_le_sum
        intro a ha
        exact hB _ (by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _)
      _ = (m : ℝ) * B := by simp [ZMod.card]
  rw [prefixPolynomial_character_filter, norm_mul, Complex.norm_natCast] at hs
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp hs

omit [Phase] in
lemma multiples_filter_range (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ Finset.range (m * t), if m ∣ n then f n else 0) =
      ∑ n ∈ Finset.range t, f (m * n) := by
  rw [sum_blocks]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_eq_single 0]
  · simp
  · intro d hd hd0
    have hnot : ¬ m ∣ m * a + d := by
      intro h
      have hmd : m ∣ d := (Nat.dvd_add_iff_left (Nat.dvd_mul_right m a)).mpr (by simpa only [Nat.add_comm] using h)
      have : m ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hmd
      exact (not_le.mpr (Finset.mem_range.mp hd)) this
    simp only [if_neg hnot]
  · intro h
    exact (h (Finset.mem_range.mpr hm)).elim

omit [Phase] in
/-- The full Type I input, uniform in the progression modulus and its endpoint. -/
lemma exists_progression_prefix_base {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧ ∀ [Phase], Good C →
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base hC0 hC100
  refine ⟨r, hr1, hr10, ?_⟩
  intro phase hC
  specialize hr hC
  intro L m t hm hmt
  rw [← multiples_filter_range parityChar m t hm]
  exact norm_multiples_filter_le m (m * t) hm _ (fun z hz => hr L _ z (hmt.trans (Nat.le_succ _)) hz)

omit [Phase] in
/-- Discrete Abel summation with an increasing nonnegative weight. -/
lemma norm_sum_monotone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (hB : 0 ≤ B) (hw : Monotone w) (hw0 : 0 ≤ w 0)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, w n • a n‖ ≤ 2 * B * w N := by
  have hw_nonneg (t : ℕ) : 0 ≤ w t := hw0.trans (hw (Nat.zero_le t))
  have hdelta (t : ℕ) : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw (Nat.le_succ t))
  rw [Finset.sum_range_by_parts]
  have htail : ‖∑ i ∈ Finset.range (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ ≤
        (w (N - 1) - w 0) * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N - 1), (w (i + 1) - w i) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (hdelta i)
      _ = (w (N - 1) - w 0) * B := by
        rw [← Finset.sum_mul, Finset.sum_range_sub]
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ Finset.range N, a n‖ +
        ‖∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w (N - 1) - w 0) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw_nonneg (N - 1))) htail
    _ ≤ 2 * B * w N := by
      have hmono := hw (Nat.sub_le N 1)
      nlinarith only [hmono, hB, hw0]

omit [Phase] in
lemma monotone_log_nat : Monotone (fun n : ℕ => Real.log n) := by
  intro a b hab
  by_cases ha : a = 0
  · simpa only [ha, Nat.cast_zero, Real.log_zero] using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hab)

omit [Phase] in
/-- Increasing logarithmic weights cost at most twice the endpoint logarithm. -/
lemma norm_sum_log_mul_le (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, (Real.log n : ℂ) * a n‖ ≤ 2 * B * Real.log N := by
  simpa only [Complex.real_smul] using
    norm_sum_monotone_smul_le a (fun n => Real.log n) N B hB
      monotone_log_nat (by simp) hprefix

omit [Phase] in
/-- Both Type I estimates hold with one common geometric base. -/
lemma exists_typeI_base {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧ ∀ [Phase], Good C →
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L ∧
        ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * r ^ L * Real.log ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_progression_prefix_base hC0 hC100
  refine ⟨r, hr1, hr10, ?_⟩
  intro phase hC
  specialize hr hC
  intro L m t hm hmt
  refine ⟨hr L m t hm hmt, ?_⟩
  have hB : 0 ≤ 100 * (L + 1 : ℝ) * r ^ L := by positivity
  have hprefix (s : ℕ) (hs : s ≤ t) :
      ‖∑ n ∈ Finset.range s, parityChar (m * n)‖ ≤ 100 * (L + 1 : ℝ) * r ^ L :=
    hr L m s hm ((Nat.mul_le_mul_left m hs).trans hmt)
  have ht : t ≤ 10 ^ L := (Nat.le_mul_of_pos_left t hm).trans hmt
  have hlog : Real.log t ≤ Real.log ((10 : ℝ) ^ L) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using monotone_log_nat ht
  have h := norm_sum_log_mul_le (fun n => parityChar (m * n)) t _ hB hprefix
  calc
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * Real.log t := h
    _ ≤ 2 * (100 * (L + 1 : ℝ) * r ^ L) * Real.log ((10 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring

omit [Phase] in
/-- A base below ten supplies a positive saving, uniformly under any later weakening. -/
lemma exists_decimal_saving {r : ℝ} (hr1 : 1 < r) (hr10 : r < 10) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c ≤ c₀, ∀ L : ℕ, r ^ L ≤ (10 : ℝ) ^ ((1 - c) * L) := by
  let a : ℝ := Real.logb 10 r
  have ha0 : 0 < a := Real.logb_pos (by norm_num) hr1
  have ha1 : a < 1 := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).2
    simpa only [Real.rpow_one] using hr10
  let c₀ : ℝ := min ((1 - a) / 2) (1 / 200)
  have hcpos : 0 < c₀ := lt_min (by linarith) (by norm_num)
  have hchalf : c₀ ≤ (1 - a) / 2 := min_le_left _ _
  have hcsmall : c₀ ≤ 1 / 200 := min_le_right _ _
  refine ⟨c₀, hcpos, by linarith, ?_⟩
  intro c hc L
  have hle : r ≤ (10 : ℝ) ^ (1 - c) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 10)
      (by linarith : 0 < r)).1
    change a ≤ 1 - c
    linarith
  calc
    r ^ L ≤ ((10 : ℝ) ^ (1 - c)) ^ L :=
      pow_le_pow_left₀ (by linarith) hle L
    _ = (10 : ℝ) ^ ((1 - c) * L) :=
      (Real.rpow_mul_natCast (by norm_num) (1 - c) L).symm

omit [Phase] in
lemma exists_blockPolynomial_saving {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ [Phase], Good C → ∀ c ≤ c₀, ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
        ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_blockPolynomial_base hC0 hC100
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro phase hC
  specialize hr hC
  intro c hcc L z hz
  exact (hr L z hz).trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by norm_num))

omit [Phase] in
/-- The Type I bounds in the power-saving notation used by the Type II argument. -/
lemma exists_typeI_saving {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ [Phase], Good C → ∀ c ≤ c₀, ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range t, parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ∧
        ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
          200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
            Real.log ((10 : ℝ) ^ L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_typeI_base hC0 hC100
  obtain ⟨c₀, hcpos, hcsmall, hc⟩ := exists_decimal_saving hr1 hr10
  refine ⟨c₀, hcpos, hcsmall, ?_⟩
  intro phase hC
  specialize hr hC
  intro c hcc L m t hm hmt
  obtain ⟨hplain, hlog⟩ := hr L m t hm hmt
  constructor
  · exact hplain.trans (mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity))
  · apply hlog.trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (one_le_pow₀ (by norm_num)))
    exact mul_le_mul_of_nonneg_left (hc c hcc L) (by positivity)

omit [Phase] in
/-- Decreasing weights have total variation exactly equal to their initial value. -/
lemma norm_sum_antitone_smul_le (a : ℕ → ℂ) (w : ℕ → ℝ) (N : ℕ)
    (B : ℝ) (_hB : 0 ≤ B) (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n)
    (hprefix : ∀ t ≤ N, ‖∑ n ∈ Finset.range t, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, w n • a n‖ ≤ B * w 0 := by
  have hdelta (t : ℕ) : w (t + 1) - w t ≤ 0 := sub_nonpos.mpr (hw (Nat.le_succ t))
  rw [Finset.sum_range_by_parts]
  have htail : ‖∑ i ∈ Finset.range (N - 1),
      (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ ≤
        (w 0 - w (N - 1)) * B := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N - 1),
          ‖(w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (N - 1), -(w (i + 1) - w i) * B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (hdelta i)]
        apply mul_le_mul_of_nonneg_left (hprefix (i + 1) (by
          have := Finset.mem_range.mp hi
          omega)) (neg_nonneg.mpr (hdelta i))
      _ = (w 0 - w (N - 1)) * B := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_range_sub]
        ring
  calc
    _ ≤ ‖w (N - 1) • ∑ n ∈ Finset.range N, a n‖ +
        ‖∑ i ∈ Finset.range (N - 1),
          (w (i + 1) - w i) • ∑ n ∈ Finset.range (i + 1), a n‖ := norm_sub_le _ _
    _ ≤ w (N - 1) * B + (w 0 - w (N - 1)) * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 (N - 1))]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hprefix N le_rfl) (hw0 (N - 1))) htail
    _ = B * w 0 := by ring

omit [Phase] in
/-- Uniform bounds on all log-weighted prefixes remove the logarithm at constant cost. -/
lemma norm_sum_le_of_log_weighted (a : ℕ → ℂ) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ t ≤ N,
      ‖∑ n ∈ Finset.range t, (Real.log (n + 2 : ℕ) : ℂ) * a (n + 2)‖ ≤ B) :
    ‖∑ n ∈ Finset.range N, a (n + 2)‖ ≤ B / Real.log 2 := by
  have hlog (n : ℕ) : 0 < Real.log (n + 2 : ℕ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < n + 2)
  have hmono : Antitone (fun n : ℕ => 1 / Real.log (n + 2 : ℕ)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (hlog a) (monotone_log_nat (Nat.add_le_add_right hab 2))
  have heq (n : ℕ) :
      (1 / Real.log (n + 2 : ℕ)) •
        ((Real.log (n + 2 : ℕ) : ℂ) * a (n + 2)) = a (n + 2) := by
    rw [Complex.real_smul]
    push_cast
    rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast (hlog n).ne')]
    simp only [one_mul]
  have h := norm_sum_antitone_smul_le
    (fun n => (Real.log (n + 2 : ℕ) : ℂ) * a (n + 2))
    (fun n : ℕ => 1 / Real.log (n + 2 : ℕ)) N B hB hmono
    (fun n => le_of_lt (one_div_pos.mpr (hlog n))) hprefix
  simp only [heq, Nat.zero_add, Nat.cast_ofNat] at h
  simpa only [div_eq_mul_inv, one_mul] using h

omit [Phase] in
lemma multiples_filter_range_succ (f : ℕ → ℂ) (m t : ℕ) (hm : 0 < m) :
    (∑ n ∈ Finset.range (m * t + 1), if m ∣ n then f n else 0) =
      ∑ n ∈ Finset.range (t + 1), f (m * n) := by
  rw [Finset.sum_range_succ, multiples_filter_range f m t hm, Finset.sum_range_succ]
  simp only [dvd_mul_right, if_true]

omit [Phase] in
/-- Exact inclusive progression endpoints require no extra decimal scale. -/
lemma exists_progression_inclusive_base {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ r : ℝ, 1 < r ∧ r < 10 ∧ ∀ [Phase], Good C →
      ∀ (L m t : ℕ), 0 < m → m * t ≤ 10 ^ L →
        ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ ≤
          100 * (L + 1 : ℝ) * r ^ L := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_prefixPolynomial_base hC0 hC100
  refine ⟨r, hr1, hr10, ?_⟩
  intro phase hC
  specialize hr hC
  intro L m t hm hmt
  rw [← multiples_filter_range_succ parityChar m t hm]
  exact norm_multiples_filter_le m (m * t + 1) hm _
    (fun z hz => hr L _ z (Nat.add_le_add_right hmt 1) hz)

end P259

end

/- Abel -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L8584-L8833 (via LTS Wiki)
-- The complex phases here are not restricted to signs. The constants are uniform in Phase.
open Finset Filter
noncomputable section
namespace P259
variable [Phase]
def signedPrimeSum (N : ℕ) : ℂ := ∑ n ∈ (range (N + 1)).filter Nat.Prime, parityChar n
noncomputable def mangoldtSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n

lemma mangoldtSum_eq_Icc (N : ℕ) :
    mangoldtSum N = ∑ n ∈ Icc 1 N,
      (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n := by
  unfold mangoldtSum
  symm
  apply sum_subset
  · intro n hn
    simp only [mem_Icc, mem_range] at hn ⊢
    omega
  · intro n hn hn'
    simp only [mem_range, mem_Icc] at hn hn'
    have : n = 0 := by omega
    simp [this]

noncomputable def primeChar (n : ℕ) : ℂ := if n.Prime then parityChar n else 0

noncomputable def weightedPrimeSum (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), (Real.log n : ℂ) * primeChar n

lemma sum_range_primeChar (N : ℕ) :
    (∑ n ∈ range (N + 1), primeChar n) = (signedPrimeSum N : ℂ) := by
  simp only [primeChar, ← sum_filter, signedPrimeSum]

lemma sum_shift_primeChar (N : ℕ) :
    (∑ n ∈ range N, primeChar (n + 2)) = (signedPrimeSum (N + 1) : ℂ) := by
  rw [← sum_range_primeChar]
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, Nat.not_prime_zero,
    Nat.not_prime_one, if_false, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_comm]

lemma sum_shift_weightedPrime (N : ℕ) :
    (∑ n ∈ range N, (Real.log (n + 2 : ℕ) : ℂ) * primeChar (n + 2)) =
      weightedPrimeSum (N + 1) := by
  unfold weightedPrimeSum
  rw [show N + 1 + 1 = 2 + N by omega, sum_range_add]
  simp only [sum_range_succ, sum_range_zero, primeChar, Nat.not_prime_zero,
    Nat.not_prime_one, if_false, mul_zero, add_zero, zero_add]
  apply sum_congr rfl
  intro n hn
  rw [Nat.add_comm]

lemma norm_mangoldtSum_sub_weightedPrimeSum_le (N : ℕ) :
    ‖mangoldtSum N - weightedPrimeSum N‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  have he : mangoldtSum N - weightedPrimeSum N =
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n := by
    simp only [mangoldtSum, weightedPrimeSum, ← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp [primeChar, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [primeChar, hp]
  rw [he, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  calc
    _ ≤ ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ := norm_sum_le _ _
    _ = ∑ n ∈ (range (N + 1)).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      apply sum_congr rfl
      intro n hn
      simp only [norm_mul, norm_parityChar, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ = ∑ n ∈ (Ioc 0 N).filter (fun n => ¬n.Prime),
        ArithmeticFunction.vonMangoldt n := by
      symm
      apply sum_subset
      · intro n hn
        simp only [mem_filter, mem_Ioc, mem_range] at hn ⊢
        exact ⟨by omega, hn.2⟩
      · intro n hn hn'
        simp only [mem_filter, mem_Ioc, mem_range] at hn hn'
        have hn0 : ¬0 < n := by
          intro hpos
          exact hn' ⟨⟨hpos, Nat.le_of_lt_succ hn.1⟩, hn.2⟩
        have : n = 0 := by omega
        simp [this]

omit [Phase] in
lemma exists_weightedPrime_power_bound {C α : ℝ} (hC : 0 < C)
    (hα : 1 / 2 ≤ α) :
    ∃ D : ℝ, 0 < D ∧ ∀ [Phase],
      (∀ N : ℕ, ‖mangoldtSum N‖ ≤ C * (N : ℝ) ^ α) →
      ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + |K|, add_pos_of_pos_of_nonneg hC (abs_nonneg K), ?_⟩
  intro phase hM N
  by_cases hN : N = 0
  · subst N
    simp [weightedPrimeSum, primeChar] <;> positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hs : Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ α := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hα
  calc
    ‖weightedPrimeSum N‖ ≤ ‖mangoldtSum N‖ + ‖mangoldtSum N - weightedPrimeSum N‖ := by
      have he : weightedPrimeSum N = mangoldtSum N - (mangoldtSum N - weightedPrimeSum N) := by ring
      calc
        _ = ‖mangoldtSum N - (mangoldtSum N - weightedPrimeSum N)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    _ ≤ C * (N : ℝ) ^ α + (Chebyshev.psi N - Chebyshev.theta N) :=
      add_le_add (hM N) (norm_mangoldtSum_sub_weightedPrimeSum_le N)
    _ ≤ C * (N : ℝ) ^ α + K * Real.sqrt N := add_le_add le_rfl (hK N)
    _ ≤ C * (N : ℝ) ^ α + |K| * (N : ℝ) ^ α := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg K))
    _ = (C + |K|) * (N : ℝ) ^ α := by ring

lemma signedPrimeSum_power_bound {D α : ℝ} (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hW : ∀ N : ℕ, ‖weightedPrimeSum N‖ ≤ D * (N : ℝ) ^ α) (N : ℕ) :
    ‖signedPrimeSum N‖ ≤ (D / Real.log 2) * (N : ℝ) ^ α := by
  by_cases hN : N = 0
  · subst N
    have he : signedPrimeSum 0 = 0 := by
      simp [signedPrimeSum, Finset.sum_filter, Nat.not_prime_zero]
    rw [he, norm_zero]
    exact mul_nonneg (div_nonneg hD (Real.log_pos (by norm_num)).le)
      (Real.rpow_nonneg (by positivity) _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hb : 0 ≤ D * ((n + 1 : ℕ) : ℝ) ^ α := mul_nonneg hD (Real.rpow_nonneg (by positivity) _)
  have ht (t : ℕ) (ht : t ≤ n) :
      ‖∑ j ∈ range t, (Real.log (j + 2 : ℕ) : ℂ) * primeChar (j + 2)‖ ≤
        D * ((n + 1 : ℕ) : ℝ) ^ α := by
    rw [sum_shift_weightedPrime]
    exact (hW (t + 1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right ht 1) hα) hD)
  have h := norm_sum_le_of_log_weighted primeChar n _ hb ht
  rw [sum_shift_primeChar] at h
  convert h using 1 <;> ring

lemma mangoldt_power_bound_of_decimal {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hM : ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ N : ℕ, ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
  intro N
  by_cases hN : N = 0
  · subst N
    simp [mangoldtSum] <;> positivity
  let L := Nat.log 10 N + 1
  have hNL : N ≤ 10 ^ L :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) N).le
  have hLN : 10 ^ L ≤ 10 * N := by
    dsimp [L]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 hN)
  have hcast : ((10 ^ L : ℕ) : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hLN
  have he : (10 : ℝ) ^ (α * L) = ((10 ^ L : ℕ) : ℝ) ^ α := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ C * (10 : ℝ) ^ (α * L) := hM L N hNL
    _ = C * ((10 ^ L : ℕ) : ℝ) ^ α := by rw [he]
    _ ≤ C * (10 * (N : ℝ)) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hcast hα.le) hC
    _ = (C * (10 : ℝ) ^ α) * (N : ℝ) ^ α := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

/-- A lower cutoff on the decimal scale is absorbed into a fixed constant. -/
lemma decimal_mangoldt_uniform_of_large_scales {C α : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (L₀ : ℕ) (hM : ∀ L : ℕ, L₀ ≤ L → ∀ N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) :
    ∀ L N : ℕ, N ≤ 10 ^ L →
      ‖mangoldtSum N‖ ≤ (C * (10 : ℝ) ^ (α * L₀)) * (10 : ℝ) ^ (α * L) := by
  intro L N hN
  have hNL : N ≤ 10 ^ max L L₀ := hN.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hmax : ((max L L₀ : ℕ) : ℝ) ≤ (L : ℝ) + L₀ := by
    exact_mod_cast max_le (Nat.le_add_right L L₀) (Nat.le_add_left L₀ L)
  calc
    _ ≤ C * (10 : ℝ) ^ (α * ((max L L₀ : ℕ) : ℝ)) := hM (max L L₀) (le_max_right _ _) N hNL
    _ ≤ C * (10 : ℝ) ^ (α * ((L : ℝ) + L₀)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hmax hα)) hC
    _ = _ := by
      rw [mul_add, Real.rpow_add (by norm_num)]
      ring


omit [Phase] in
lemma unweight {C α : ℝ} (hC : 0 < C) (hα : 1/2 ≤ α) (_hα1 : α < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ [Phase],
      (∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L → ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ (α * L)) →
      ∀ N : ℕ, ‖signedPrimeSum N‖ ≤ D * (N : ℝ) ^ α := by
  let E := C * (10 : ℝ) ^ (α * (4 : ℕ))
  have hE : 0 < E := by unfold E; positivity
  have hα0 : 0 < α := by linarith
  have hE' : 0 < E * (10 : ℝ) ^ α := by positivity
  obtain ⟨D,hD,hW⟩ := exists_weightedPrime_power_bound hE' hα
  refine ⟨D / Real.log 2, div_pos hD (Real.log_pos (by norm_num)), ?_⟩
  intro phase hM N
  have hM' := decimal_mangoldt_uniform_of_large_scales hC.le hα0.le 4
    (fun L hL n hn => hM L n hL hn)
  have hM'' := mangoldt_power_bound_of_decimal hE.le hα0 hM'
  exact signedPrimeSum_power_bound hD.le hα0.le (hW hM'') N
end P259
end

/- Bridge -/

namespace P259
open Filter Finset ZMod

/-- The only remaining analytic input to this argument is a uniform bound on
the twisted von Mangoldt sum over decimal boxes. -/
def UniformMangoldt : Prop :=
  ∀ C : ℝ, 0 < C → C < 100 →
    ∃ A α : ℝ, 0 < A ∧ 1 / 2 ≤ α ∧ α < 1 ∧ ∀ [Phase], Good C →
      ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
        ‖mangoldtSum N‖ ≤ A * (10 : ℝ) ^ (α * L)

theorem prime_bound_of_mangoldt (hM : UniformMangoldt) :
    OMA.R_oeis_a091366_c2_R1.H2 := by
  intro m hm j
  obtain ⟨C, hC, hC', hpair⟩ := pair_bound m j
  obtain ⟨A, α, hA, hα, hα', hM'⟩ := hM C hC hC'
  obtain ⟨D, _, hD⟩ := unweight hA hα hα'
  let δ : ℝ := (1 - α) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  refine ⟨δ, hδ, ?_⟩
  have hlim := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_ge_atTop D, eventually_gt_atTop (0:ℕ)] with N hN hNp
  intro u hu hθ
  have hv : ‖stdAddChar j‖ = 1 := by rw [stdAddChar_apply]; exact Circle.norm_coe _
  letI : Phase := ⟨u, stdAddChar j, hu, hv⟩
  have hg : Good C := by
    intro z hz
    exact hpair u hu hθ z hz
  change D ≤ (N:ℝ)^δ at hN
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hNp
  change ‖signedPrimeSum N‖ ≤ (N : ℝ) ^ (1 - δ)
  calc
    _ ≤ D * (N : ℝ) ^ α := hD (hM' hg) N
    _ ≤ (N : ℝ) ^ δ * (N : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos, show δ + α = 1 - δ by unfold δ; ring]

end P259

/- Tail -/
-- Portions adapted from MBMMurad's proof of oeis-a397047.R1.H1 (PR 143578).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L6740-L7043 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L8440-L8574 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L8845-L9595 (via LTS Wiki)
open Filter Finset
noncomputable section
namespace P259
variable [Phase]
structure ShortBounds (c η : ℝ) : Prop where
  c_pos : 0 < c
  c_small : c < 1 / 100
  eta_pos : 0 < η
  eta_small : η < 1 / 2
  progression : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ ≤
      100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L)
  typeI : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
      200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) * Real.log ((10 : ℝ) ^ L)

omit [Phase] in
/-- The exponent is chosen before the phase, so both bounds are uniform
over the entire set on which the two-digit contraction holds. -/
lemma exists_shortBounds {C : ℝ} (hC0 : 0 < C) (hC100 : C < 100) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 / 100 ∧
      ∀ c η : ℝ, 0 < c → c ≤ c₀ → 0 < η → η < 1 / 2 →
      ∀ [Phase], Good C →
        ShortBounds c η ∧
        ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
          ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L) := by
  obtain ⟨r, hr1, hr10, hr⟩ := exists_progression_inclusive_base hC0 hC100
  obtain ⟨a, ha, ha', hap⟩ := exists_decimal_saving hr1 hr10
  obtain ⟨b, hb, _, hI⟩ := exists_typeI_saving hC0 hC100
  obtain ⟨d, hd, _, hblock⟩ := exists_blockPolynomial_saving hC0 hC100
  refine ⟨min a (min b d), lt_min ha (lt_min hb hd), (min_le_left _ _).trans_lt ha', ?_⟩
  intro c η hc hmax hη hη' phase hg
  obtain ⟨hca, hrest⟩ := le_min_iff.mp hmax
  obtain ⟨hcb, hcd⟩ := le_min_iff.mp hrest
  refine ⟨⟨hc, hca.trans_lt ha', hη, hη', ?_, ?_⟩, hblock hg c hcd⟩
  · intro L m t hm hmt
    exact (hr hg L m t hm hmt).trans
      (mul_le_mul_of_nonneg_left (hap c hca L) (by positivity))
  · intro L m t hm hmt
    exact (hI hg c hcb L m t hm hmt).2

noncomputable def positiveBilinearL1 (μ ν : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (10 ^ μ),
    ‖∑ n ∈ Finset.Icc 1 (10 ^ ν), b n * parityChar (m * n)‖

def VaughanInputs : Prop :=
  ∀ C : ℝ, 0 < C → C < 100 →
    ∃ c η K : ℝ, 0 < c ∧ c < 1 / 100 ∧ 0 < K ∧ ∀ [Phase], Good C →
      ShortBounds c η ∧
      ∀ μ ν : ℕ, μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
        ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
          positiveBilinearL1 μ ν b ≤ K * (10 : ℝ) ^ ((1 - c ^ 2 / 96) * (μ + ν : ℕ))

end P259
/- Vaughan -/

open scoped BigOperators
open Finset

namespace P259
variable [Phase]

noncomputable def arithCut (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

noncomputable def arithTail (U : ℕ) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then f n else 0, by simp⟩

theorem arithCut_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f n = if n ≤ U then f n else 0 := rfl

theorem arithTail_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    arithTail U f n = if U < n then f n else 0 := rfl

theorem arithCut_add_tail (U : ℕ) (f : ArithmeticFunction ℝ) :
    arithCut U f + arithTail U f = f := by
  apply ArithmeticFunction.ext
  intro n
  change (if n ≤ U then f n else 0) + (if U < n then f n else 0) = f n
  by_cases h : n ≤ U
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

noncomputable def muR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

noncomputable def zetaR : ArithmeticFunction ℝ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

theorem muR_mul_zetaR : muR * zetaR = 1 := by
  exact ArithmeticFunction.coe_moebius_mul_coe_zeta

theorem zetaR_mul_mangoldt :
    zetaR * ArithmeticFunction.vonMangoldt = ArithmeticFunction.log := by
  exact ArithmeticFunction.zeta_mul_vonMangoldt

theorem vaughan_identity (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        arithCut U muR * zetaR * arithCut V ArithmeticFunction.vonMangoldt +
        arithTail U muR * zetaR * arithTail V ArithmeticFunction.vonMangoldt := by
  let A := arithCut U muR
  let B := arithTail U muR
  let C := arithCut V ArithmeticFunction.vonMangoldt
  let D := arithTail V ArithmeticFunction.vonMangoldt
  have hμ : A + B = muR := arithCut_add_tail U muR
  have hΛ : C + D = ArithmeticFunction.vonMangoldt :=
    arithCut_add_tail V ArithmeticFunction.vonMangoldt
  change ArithmeticFunction.vonMangoldt =
    C + A * ArithmeticFunction.log - A * zetaR * C + B * zetaR * D
  calc
    ArithmeticFunction.vonMangoldt = C + D := hΛ.symm
    _ = C + (A + B) * zetaR * D := by rw [hμ, muR_mul_zetaR, one_mul]
    _ = C + A * (zetaR * (C + D)) - A * zetaR * C + B * zetaR * D := by ring
    _ = C + A * ArithmeticFunction.log - A * zetaR * C + B * zetaR * D := by
      rw [hΛ, zetaR_mul_mangoldt]

noncomputable def vaughanA (U V : ℕ) : ArithmeticFunction ℝ :=
  arithCut U muR * arithCut V ArithmeticFunction.vonMangoldt

noncomputable def vaughanB (V : ℕ) : ArithmeticFunction ℝ :=
  zetaR * arithTail V ArithmeticFunction.vonMangoldt

theorem vaughan_identity_grouped (U V : ℕ) :
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        vaughanA U V * zetaR + arithTail U muR * vaughanB V := by
  calc
    ArithmeticFunction.vonMangoldt =
      arithCut V ArithmeticFunction.vonMangoldt +
        arithCut U muR * ArithmeticFunction.log -
        arithCut U muR * zetaR * arithCut V ArithmeticFunction.vonMangoldt +
        arithTail U muR * zetaR * arithTail V ArithmeticFunction.vonMangoldt :=
      vaughan_identity U V
    _ = _ := by unfold vaughanA vaughanB; ring

theorem vaughan_point (U V n : ℕ) :
    ArithmeticFunction.vonMangoldt n =
      arithCut V ArithmeticFunction.vonMangoldt n +
        (arithCut U muR * ArithmeticFunction.log) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n := by
  exact congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan_identity_grouped U V)

theorem abs_muR_le_one (n : ℕ) : |muR n| ≤ 1 := by
  change |(ArithmeticFunction.moebius n : ℝ)| ≤ 1
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem abs_arithCut_muR_le_one (U n : ℕ) : |arithCut U muR n| ≤ 1 := by
  rw [arithCut_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem abs_arithTail_muR_le_one (U n : ℕ) : |arithTail U muR n| ≤ 1 := by
  rw [arithTail_apply]
  split_ifs
  · exact abs_muR_le_one n
  · simp

theorem arithCut_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithCut V ArithmeticFunction.vonMangoldt n := by
  rw [arithCut_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem arithTail_mangoldt_nonneg (V n : ℕ) :
    0 ≤ arithTail V ArithmeticFunction.vonMangoldt n := by
  rw [arithTail_apply]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem arithCut_mangoldt_le (V n : ℕ) :
    arithCut V ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [arithCut_apply]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem arithTail_mangoldt_le (V n : ℕ) :
    arithTail V ArithmeticFunction.vonMangoldt n ≤ ArithmeticFunction.vonMangoldt n := by
  rw [arithTail_apply]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem vaughanA_eq_zero (U V n : ℕ) (hn : U * V < n) : vaughanA U V n = 0 := by
  rw [vaughanA, ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  have he : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  by_cases ha : d.1 ≤ U
  · have hb : ¬d.2 ≤ V := by
      intro hb
      have h := Nat.mul_le_mul ha hb
      rw [he] at h
      exact hn.not_ge h
    simp [arithCut, ha, hb]
  · simp [arithCut, ha]

theorem abs_vaughanA_le_log (U V n : ℕ) : |vaughanA U V n| ≤ Real.log n := by
  rw [vaughanA, mul_comm, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun a b =>
    arithCut V ArithmeticFunction.vonMangoldt a * arithCut U muR b)]
  calc
    |∑ d ∈ n.divisors,
      arithCut V ArithmeticFunction.vonMangoldt d * arithCut U muR (n / d)| ≤
        ∑ d ∈ n.divisors,
          |arithCut V ArithmeticFunction.vonMangoldt d * arithCut U muR (n / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (arithCut_mangoldt_nonneg V d)]
      calc
        arithCut V ArithmeticFunction.vonMangoldt d * |arithCut U muR (n / d)| ≤
          arithCut V ArithmeticFunction.vonMangoldt d * 1 :=
          mul_le_mul_of_nonneg_left (abs_arithCut_muR_le_one U (n / d))
            (arithCut_mangoldt_nonneg V d)
        _ ≤ ArithmeticFunction.vonMangoldt d := by
          rw [mul_one]
          exact arithCut_mangoldt_le V d
    _ = Real.log n := ArithmeticFunction.vonMangoldt_sum

theorem vaughanB_apply (V n : ℕ) : vaughanB V n =
    ∑ d ∈ n.divisors, arithTail V ArithmeticFunction.vonMangoldt d := by
  exact ArithmeticFunction.coe_zeta_mul_apply

theorem vaughanB_nonneg (V n : ℕ) : 0 ≤ vaughanB V n := by
  rw [vaughanB_apply]
  exact Finset.sum_nonneg fun d _ => arithTail_mangoldt_nonneg V d

theorem vaughanB_le_log (V n : ℕ) : vaughanB V n ≤ Real.log n := by
  rw [vaughanB_apply, ← ArithmeticFunction.vonMangoldt_sum]
  exact Finset.sum_le_sum fun d _ => arithTail_mangoldt_le V d

theorem vaughanB_eq_zero (V n : ℕ) (hn : n ≤ V) : vaughanB V n = 0 := by
  rw [vaughanB_apply]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
  have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  rw [arithTail_apply, if_neg (Nat.not_lt_of_ge (hdle.trans hn))]

theorem vaughan_weighted_sum (U V N : ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * w n) =
      (∑ n ∈ Finset.Icc 1 N, (arithCut V ArithmeticFunction.vonMangoldt n : ℂ) * w n) +
      (∑ n ∈ Finset.Icc 1 N, ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * w n) -
      (∑ n ∈ Finset.Icc 1 N, ((vaughanA U V * zetaR) n : ℂ) * w n) +
      (∑ n ∈ Finset.Icc 1 N, ((arithTail U muR * vaughanB V) n : ℂ) * w n) := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 N,
      ((arithCut V ArithmeticFunction.vonMangoldt n +
        (arithCut U muR * ArithmeticFunction.log) n -
        (vaughanA U V * zetaR) n + (arithTail U muR * vaughanB V) n : ℝ) : ℂ) * w n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← vaughan_point U V n]
    _ = _ := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]

end P259


/- VaughanExtra -/

open scoped BigOperators
open Finset

namespace P259
variable [Phase]

/-- Reindex a finite collection of positive divisor pairs as a hyperbolic region.
The lower limits of one keep all natural-number divisions away from zero. -/
theorem sum_divisorsAntidiagonal_hyperbola {R : Type*} [AddCommMonoid R]
    (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal, F p.1 p.2) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), F d m := by
  classical
  calc
    _ = ∑ x ∈ (Finset.Icc 1 N).sigma (fun k => k.divisorsAntidiagonal),
        F x.2.1 x.2.2 := Finset.sum_sigma' (Finset.Icc 1 N)
          (fun k => k.divisorsAntidiagonal) (fun _ p => F p.1 p.2)
    _ = ∑ y ∈ (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d)),
        F y.1 y.2 := by
      refine Finset.sum_bij'
        (fun x _ => (⟨x.2.1, x.2.2⟩ : Σ _d : ℕ, ℕ))
        (fun y _ => (⟨y.1 * y.2, (y.1, y.2)⟩ : Σ _k : ℕ, ℕ × ℕ))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hk, hp⟩ := Finset.mem_sigma.mp hx
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have he : x.2.1 * x.2.2 = x.1 :=
          (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hd : 0 < x.2.1 := Nat.pos_of_ne_zero
          (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
        have hm : 0 < x.2.2 := Nat.pos_of_ne_zero
          (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
        apply Finset.mem_sigma.mpr
        constructor
        · apply Finset.mem_Icc.mpr
          refine ⟨hd, ?_⟩
          calc
            x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right _ hm
            _ = x.1 := he
            _ ≤ N := hkN
        · apply Finset.mem_Icc.mpr
          refine ⟨hm, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
          calc
            x.2.2 * x.2.1 = x.2.1 * x.2.2 := Nat.mul_comm _ _
            _ = x.1 := he
            _ ≤ N := hkN
      · intro y hy
        obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hy
        obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hd
        obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
        have hp : 0 < y.1 * y.2 := Nat.mul_pos hd1 hm1
        have hle : y.1 * y.2 ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hd1).mp hmN
        apply Finset.mem_sigma.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨hp, hle⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt hp⟩⟩
      · rintro ⟨k, a, b⟩ hx
        have he : a * b = k :=
          (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
        subst k
        rfl
      · rintro ⟨d, m⟩ hy
        rfl
      · intro x hx
        rfl
    _ = _ := Finset.sum_sigma (Finset.Icc 1 N)
      (fun d => Finset.Icc 1 (N / d)) (fun y => F y.1 y.2)

/-- The real-coefficient / complex-weight version used for the Möbius,
logarithm and von Mangoldt coefficients in exponential sums. -/
theorem weighted_real_convolution_hyperbola
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d),
        (f d : ℂ) * (g m : ℂ) * w (d * m) := by
  calc
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal,
        (f p.1 : ℂ) * (g p.2 : ℂ) * w (p.1 * p.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = _ := sum_divisorsAntidiagonal_hyperbola N
      (fun d m => (f d : ℂ) * (g m : ℂ) * w (d * m))

theorem weighted_real_convolution_hyperbola_factored
    (N : ℕ) (f g : ArithmeticFunction ℝ) (w : ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 N, ((f * g) k : ℂ) * w k) =
      ∑ d ∈ Finset.Icc 1 N, (f d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (N / d), (g m : ℂ) * w (d * m) := by
  rw [weighted_real_convolution_hyperbola]
  simp only [Finset.mul_sum, mul_assoc]

end P259

/- Cutoff.lean -/

open Finset
open scoped BigOperators

namespace P259
variable [Phase]

noncomputable def intervalIndicator {Q : ℕ} (a L : ℕ) (x : ZMod Q) : ℂ :=
  if a ≤ x.val ∧ x.val < a + L then 1 else 0

lemma intervalIndicator_fourier {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    normalizedDFT (intervalIndicator a L) h = (Q : ℂ)⁻¹ *
      ∑ j ∈ range L, ZMod.stdAddChar (((a + j) * (-h).val : ℕ) : ZMod Q) := by
  unfold normalizedDFT
  rw [ZMod.dft_apply, sum_zmod_cast Q]
  congr 1
  calc
    _ = ∑ n ∈ (range Q).filter (fun n => a ≤ n ∧ n < a + L),
        ZMod.stdAddChar (-((n : ZMod Q) * h)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      simp only [smul_eq_mul, intervalIndicator,
        ZMod.val_natCast_of_lt (mem_range.mp hn)]
      split_ifs <;> simp
    _ = ∑ n ∈ Ico a (a + L), ZMod.stdAddChar (-((n : ZMod Q) * h)) := by
      congr 1
      ext n
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    _ = ∑ j ∈ range L, ZMod.stdAddChar (-(((a + j : ℕ) : ZMod Q) * h)) := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      congr 1
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
      ring

lemma cyclicKernel_mono_cap {M N : ℝ} (hMN : M ≤ N) (Q t : ℕ) :
    cyclicKernel M Q t ≤ cyclicKernel N Q t := by
  unfold cyclicKernel
  split_ifs
  · exact hMN
  · exact min_le_min_right _ hMN

noncomputable def intervalFourierEnvelope {Q : ℕ} [NeZero Q] (h : ZMod Q) : ℝ :=
  (Q : ℝ)⁻¹ * cyclicKernel Q Q (-h).val

lemma intervalFourierEnvelope_nonneg {Q : ℕ} [NeZero Q] (h : ZMod Q) :
    0 ≤ intervalFourierEnvelope h := by
  exact mul_nonneg (by positivity) (cyclicKernel_nonneg (Nat.cast_nonneg Q) Q _)

lemma intervalIndicator_fourier_bound {Q : ℕ} [NeZero Q] (a L : ℕ) (hI : a + L ≤ Q)
    (h : ZMod Q) :
    ‖normalizedDFT (intervalIndicator a L) h‖ ≤ intervalFourierEnvelope h := by
  rw [intervalIndicator_fourier a L hI h, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_stdAddChar_interval_le (-h).val a L).trans
    (cyclicKernel_mono_cap (by exact_mod_cast (by omega : L ≤ Q)) Q (-h).val)

lemma intervalFourierEnvelope_sum {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 2 + 2 * (harmonic Q : ℝ) := by
  have hQ : 0 < Q := NeZero.pos Q
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hgrid := cyclicKernel_grid_bound (M := (Q : ℝ)) (g := 1) (T := Q) (r := 0)
    (by positivity) (by decide) hQ
  simp only [one_mul, zero_add, cyclicDist_zero, cyclicKernel_zero] at hgrid
  have hneg : (∑ h : ZMod Q, cyclicKernel Q Q (-h).val) =
      ∑ h : ZMod Q, cyclicKernel Q Q h.val := by
    exact Fintype.sum_equiv (Equiv.neg (ZMod Q)) _ _ (fun h => rfl)
  simp only [intervalFourierEnvelope, ← mul_sum, hneg, sum_zmod_val] at ⊢
  have hb := mul_le_mul_of_nonneg_left hgrid (by positivity : (0 : ℝ) ≤ (Q : ℝ)⁻¹)
  have he : (Q : ℝ)⁻¹ * (2 * Q + 2 * Q * (harmonic Q : ℝ)) =
      2 + 2 * (harmonic Q : ℝ) := by field_simp
  rwa [he] at hb

lemma intervalFourierEnvelope_sum_log {Q : ℕ} [NeZero Q] :
    (∑ h : ZMod Q, intervalFourierEnvelope h) ≤ 4 + 2 * Real.log Q := by
  have h := intervalFourierEnvelope_sum (Q := Q)
  have hh := harmonic_le_one_add_log Q
  linarith

lemma intervalIndicator_fourier_expansion {Q : ℕ} [NeZero Q] (a L : ℕ) (x : ZMod Q) :
    intervalIndicator a L x =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h * ZMod.stdAddChar (h * x) :=
  normalizedDFT_inversion _ _

/-- A cutoff interval has a frequency envelope independent of its endpoints. -/
lemma norm_interval_cutoff_le {Q : ℕ} [NeZero Q]
    (a L : ℕ) (hI : a + L ≤ Q) (t : Finset ℕ) (F : ℕ → ℂ) :
    ‖∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n‖ ≤
      ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F n * ZMod.stdAddChar (h * (n : ZMod Q))‖ := by
  have he : (∑ n ∈ t, intervalIndicator a L (n : ZMod Q) * F n) =
      ∑ h : ZMod Q, normalizedDFT (intervalIndicator a L) h *
        ∑ n ∈ t, F n * ZMod.stdAddChar (h * (n : ZMod Q)) := by
    simp_rw [intervalIndicator_fourier_expansion, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro h hh
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (intervalIndicator_fourier_bound a L hI h)
    (norm_nonneg _)

/-- Each row may have a different interval. A common Fourier envelope permits the
sum of row norms to remain inside the uniform rectangle estimate. -/
lemma interval_cutoff_rows_le {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (t : Finset ℕ) (a L : ι → ℕ) (F : ι → ℕ → ℂ)
    (hI : ∀ m ∈ s, a m + L m ≤ Q) (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ h : ZMod Q,
      (∑ m ∈ s, ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖) ≤ B) :
    (∑ m ∈ s, ‖∑ n ∈ t, intervalIndicator (a m) (L m) (n : ZMod Q) * F m n‖) ≤
      (4 + 2 * Real.log Q) * B := by
  calc
    _ ≤ ∑ m ∈ s, ∑ h : ZMod Q, intervalFourierEnvelope h *
        ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ :=
      sum_le_sum fun m hm => norm_interval_cutoff_le (a m) (L m) (hI m hm) t (F m)
    _ = ∑ h : ZMod Q, intervalFourierEnvelope h *
        ∑ m ∈ s, ‖∑ n ∈ t, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ h : ZMod Q, intervalFourierEnvelope h * B :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hrect h)
        (intervalFourierEnvelope_nonneg h)
    _ = (∑ h : ZMod Q, intervalFourierEnvelope h) * B := (sum_mul _ _ _).symm
    _ ≤ (4 + 2 * Real.log Q) * B :=
      mul_le_mul_of_nonneg_right intervalFourierEnvelope_sum_log hB

end P259

/- VaughanScalars.lean -/

namespace P259
variable [Phase]

lemma decimal_cutoff_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤ (10 : ℝ) ^ (c * L / 4) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Nat.floor_le (by positivity))

lemma decimal_cutoff_square_le {c : ℝ} (hc : 0 ≤ c) (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 ≤ (10 : ℝ) ^ (c * L / 2) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (decimal_cutoff_le hc L) 2
  rw [← Real.rpow_mul_natCast (by norm_num)] at h
  norm_num only [Nat.cast_ofNat] at h
  convert h using 1 <;> congr 1 <;> ring

lemma decimal_cutoff_typeI_exponents {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100)
    (L : ℕ) :
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) ∧
    ((10 ^ ⌊c * L / 4⌋₊ : ℕ) : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c) * L) ≤
        (10 : ℝ) ^ ((1 - c / 2) * L) := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hU := decimal_cutoff_le hc L
  have hU2 := decimal_cutoff_square_le hc L
  refine ⟨hU.trans ?_, ?_, ?_⟩
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := mul_le_mul_of_nonneg_right (show c / 4 ≤ 1 - c / 2 by linarith) hL
    nlinarith only [h]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 4) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [mul_nonneg hc hL]
  · calc
      _ ≤ (10 : ℝ) ^ (c * L / 2) * (10 : ℝ) ^ ((1 - c) * L) :=
        mul_le_mul_of_nonneg_right hU2 (by positivity)
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

lemma log_decimal_le (L : ℕ) : Real.log ((10 : ℝ) ^ L) ≤ 9 * (L + 1 : ℝ) := by
  have h10 : Real.log (10 : ℝ) ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Real.log_pow]
  have hm := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg L)
  linarith

lemma typeI_scalar_sum_le {c : ℝ} (hc : 0 ≤ c) (hsmall : c < 1 / 100) (L : ℕ) :
    let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
    U * Real.log ((10 : ℝ) ^ L) +
      U * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L)) +
      U ^ 2 * (Real.log ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) := by
  dsimp only
  let U : ℝ := (10 ^ ⌊c * L / 4⌋₊ : ℕ)
  let P : ℝ := (10 : ℝ) ^ ((1 - c) * L)
  let X : ℝ := (10 : ℝ) ^ ((1 - c / 2) * L)
  let T : ℝ := L + 1
  let G : ℝ := Real.log ((10 : ℝ) ^ L)
  have hU : 0 ≤ U := Nat.cast_nonneg _
  have hP : 0 ≤ P := Real.rpow_nonneg (by norm_num) _
  have hX : 0 ≤ X := Real.rpow_nonneg (by norm_num) _
  have hT : 1 ≤ T := by dsimp [T]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hG : 0 ≤ G := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hGT : G ≤ 9 * T := log_decimal_le L
  obtain ⟨h0, h1, h2⟩ := decimal_cutoff_typeI_exponents hc hsmall L
  change U ≤ X at h0
  change U * P ≤ X at h1
  change U ^ 2 * P ≤ X at h2
  change U * G + U * (201 * T * P * G) + U ^ 2 * (G * (101 * T * P)) ≤ 3000 * T ^ 2 * X
  have h0' : U * G ≤ 9 * T * X := by
    have h := mul_le_mul h0 hGT hG hX
    nlinarith only [h]
  have h1' : U * (201 * T * P * G) ≤ 1809 * T ^ 2 * X := by
    have h := mul_le_mul h1 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 201 * T by positivity)
    nlinarith only [hh]
  have h2' : U ^ 2 * (G * (101 * T * P)) ≤ 909 * T ^ 2 * X := by
    have h := mul_le_mul h2 hGT hG hX
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 101 * T by positivity)
    nlinarith only [hh]
  have hTX : T * X ≤ T ^ 2 * X := by
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  have hTX0 : 0 ≤ T ^ 2 * X := by positivity
  nlinarith only [h0', h1', h2', hTX, hTX0]

lemma decimal_window_of_shell {c : ℝ} (hc : 0 < c) {L μ ν : ℕ}
    (hL : 4 ≤ L) (hμ : ⌊c * L / 4⌋₊ < μ) (hν : μ + ν ≤ L + 2) :
    c * (μ + ν : ℕ) / 6 ≤ μ := by
  have hfloor : c * L / 4 < (⌊c * L / 4⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hμR : (⌊c * L / 4⌋₊ : ℝ) + 1 ≤ μ := by exact_mod_cast hμ
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hνR : ((μ + ν : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hν
  have hνc := mul_le_mul_of_nonneg_left hνR hc.le
  have hLc := mul_le_mul_of_nonneg_left hLR hc.le
  nlinarith

end P259


/- VaughanBounds.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma ShortBounds.progression_Icc {c η : ℝ} (hb : ShortBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 t, parityChar (m * n)‖ ≤
      101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by
  have h := hb.progression L m t hm hmt
  have hsum := sum_range_succ_eq_zero_add_Icc t (fun n => parityChar (m * n))
  simp only [Nat.mul_zero, parityChar_zero] at hsum
  have hnorm : ‖∑ n ∈ Finset.Icc 1 t, parityChar (m * n)‖ ≤
      ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ + 1 := by
    have he : (∑ n ∈ Finset.Icc 1 t, parityChar (m * n)) =
        (∑ n ∈ Finset.range (t + 1), parityChar (m * n)) - 1 := by rw [hsum]; ring
    rw [he]
    simpa using norm_sub_le (∑ n ∈ Finset.range (t + 1), parityChar (m * n)) 1
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (Nat.cast_nonneg L))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma ShortBounds.log_progression_Icc {c η : ℝ} (hb : ShortBounds c η)
    (L m t : ℕ) (hm : 0 < m) (hmt : m * t ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
      201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L) := by
  have h := hb.typeI L m t hm hmt
  have htQ : t ≤ 10 ^ L := (Nat.le_mul_of_pos_left t hm).trans hmt
  have hlog := log_nat_le_decimal htQ
  have hlog0 : 0 ≤ Real.log (t : ℝ) := Real.log_natCast_nonneg t
  have hlast : ‖(Real.log t : ℂ) * parityChar (m * t)‖ ≤
      Real.log ((10 : ℝ) ^ L) := by
    simpa only [norm_mul, norm_parityChar, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlog0] using hlog
  have he : (∑ n ∈ Finset.Icc 1 t, (Real.log n : ℂ) * parityChar (m * n)) =
      (∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)) +
        (Real.log t : ℂ) * parityChar (m * t) := by
    have hs := sum_range_succ_eq_zero_add_Icc t
      (fun n => (Real.log n : ℂ) * parityChar (m * n))
    simpa only [Finset.sum_range_succ, Nat.cast_zero, Real.log_zero,
      Complex.ofReal_zero, zero_mul, zero_add] using hs.symm
  rw [he]
  have hn := (norm_add_le _ _).trans (add_le_add h hlast)
  have hp : 1 ≤ (10 : ℝ) ^ ((1 - c) * L) :=
    Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith [hb.c_small]) (Nat.cast_nonneg L))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hQ : 0 ≤ Real.log ((10 : ℝ) ^ L) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hge : 1 ≤ (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) := by nlinarith
  have hprod := mul_le_mul_of_nonneg_right hge hQ
  nlinarith only [hn, hprod]

lemma vaughan_short_sum_le (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      (arithCut U ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * Real.log ((10 : ℝ) ^ L) := by
  apply norm_sum_supported_Icc_le N U _
    (Real.log_nonneg (one_le_pow₀ (by norm_num)))
  · intro n hn
    rw [norm_mul, norm_parityChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (arithCut_mangoldt_nonneg U n)]
    exact (arithCut_mangoldt_le U n).trans
      (ArithmeticFunction.vonMangoldt_le_log.trans
        (log_nat_le_decimal ((Finset.mem_Icc.mp hn).2.trans hN)))
  · intro n hn hun
    simp [arithCut_apply, Nat.not_le_of_gt hun]

lemma ShortBounds.vaughan_first_typeI_le {c η : ℝ} (hb : ShortBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ ≤
      (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
        Real.log ((10 : ℝ) ^ L)) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N U _ (by
    have hlog := Real.log_nonneg (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (Finset.mem_Icc.mp hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (Nat.mul_div_le N d).trans hN
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi := hb.log_progression_Icc L d (N / d) hd0 hdt
    have hn : ‖∑ m ∈ Finset.Icc 1 (N / d),
        (ArithmeticFunction.log m : ℂ) * parityChar (d * m)‖ ≤
        201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
          Real.log ((10 : ℝ) ^ L) := hi
    exact (mul_le_mul_of_nonneg_right (abs_arithCut_muR_le_one U d)
      (norm_nonneg _)).trans (by simpa only [one_mul] using hn)
  · intro d hd hdU
    simp [arithCut_apply, Nat.not_le_of_gt hdU]

lemma ShortBounds.vaughan_second_typeI_le {c η : ℝ} (hb : ShortBounds c η)
    (L U N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖∑ n ∈ Finset.Icc 1 N,
      ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ ≤
      ((U * U : ℕ) : ℝ) * (Real.log ((10 : ℝ) ^ L) *
        (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) := by
  rw [weighted_real_convolution_hyperbola_factored]
  apply norm_sum_supported_Icc_le N (U * U) _ (by
    have hlog := Real.log_nonneg (one_le_pow₀ (n := L) (by norm_num : (1 : ℝ) ≤ 10))
    positivity)
  · intro d hd
    have hd0 := (Finset.mem_Icc.mp hd).1
    have hdt : d * (N / d) ≤ 10 ^ L := (Nat.mul_div_le N d).trans hN
    have hz : (∑ m ∈ Finset.Icc 1 (N / d), (zetaR m : ℂ) * parityChar (d * m)) =
        ∑ m ∈ Finset.Icc 1 (N / d), parityChar (d * m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
      simp [zetaR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul
    · exact (abs_vaughanA_le_log U U d).trans
        (log_nat_le_decimal ((Finset.mem_Icc.mp hd).2.trans hN))
    · exact hb.progression_Icc L d (N / d) hd0 hdt
    · positivity
    · exact Real.log_nonneg (one_le_pow₀ (by norm_num))
  · intro d hd hdU
    rw [vaughanA_eq_zero U U d hdU, Complex.ofReal_zero, zero_mul]

end P259


/- ShellAssembly.lean -/

open Finset
open scoped BigOperators

namespace P259
variable [Phase]

def decimalShell (j : ℕ) : Finset ℕ := Ioc (10 ^ j) (10 ^ (j + 1))

lemma decimalShell_subset (j : ℕ) : decimalShell j ⊆ Icc 1 (10 ^ (j + 1)) := by
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hp : 0 < 10 ^ j := by positivity
  exact mem_Icc.mpr ⟨by omega, hhi⟩

lemma sum_decimalShells {R : Type*} [AddCommMonoid R] (L : ℕ) (f : ℕ → R) :
    (∑ n ∈ Ioc 1 (10 ^ L), f n) =
      ∑ j ∈ range L, ∑ n ∈ decimalShell j, f n := by
  classical
  induction L with
  | zero => simp
  | succ L ih =>
    have hp : 1 ≤ 10 ^ L := one_le_pow₀ (by decide)
    have hp' : 10 ^ L ≤ 10 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have he : Ioc 1 (10 ^ (L + 1)) = Ioc 1 (10 ^ L) ∪ decimalShell L := by
      ext n
      simp only [mem_union, mem_Ioc, decimalShell]
      omega
    have hd : Disjoint (Ioc 1 (10 ^ L)) (decimalShell L) := by
      apply disjoint_left.mpr
      intro n hn hn'
      obtain ⟨_, hhi⟩ := mem_Ioc.mp hn
      obtain ⟨hlo, _⟩ := mem_Ioc.mp hn'
      omega
    rw [he, sum_union hd, ih, sum_range_succ]

noncomputable def cutoffBilinearSum (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) : ℂ :=
  ∑ m ∈ s, a m * ∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0

lemma cutoffBilinearSum_swap (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ) :
    cutoffBilinearSum s t a b K = cutoffBilinearSum t s b a K := by
  unfold cutoffBilinearSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  rw [Nat.mul_comm n m]
  by_cases h : m * n ≤ K <;> simp [h] <;> ring

/-- A row-dependent product cutoff costs only a logarithm in the inner endpoint. -/
lemma norm_cutoffBilinearSum_le (s t : Finset ℕ) (M N Q K : ℕ)
    (hs : s ⊆ Icc 1 M) (ht : t ⊆ Icc 1 N) (hNQ : N < Q)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 N, ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖) ≤ B) :
    ‖cutoffBilinearSum s t a b K‖ ≤ (4 + 2 * Real.log Q) * B := by
  have hQ : Q ≠ 0 := by omega
  letI : NeZero Q := ⟨hQ⟩
  let b' : ℕ → ℂ := fun n => if n ∈ t then b n else 0
  let F : ℕ → ℕ → ℂ := fun m n => b' n * parityChar (m * n)
  let len : ℕ → ℕ := fun m => min N (K / m) + 1
  have hb' (n : ℕ) (_ : n ∈ Icc 1 N) : ‖b' n‖ ≤ 1 := by
    dsimp [b']
    split_ifs with hn
    · exact hb n hn
    · simp
  have hlen (m : ℕ) (_ : m ∈ s) : 0 + len m ≤ Q := by
    dsimp [len]
    have := min_le_left N (K / m)
    omega
  have hind (m : ℕ) (hm : m ∈ s) (n : ℕ) (hn : n ∈ Icc 1 N) :
      intervalIndicator 0 (len m) (n : ZMod Q) = if m * n ≤ K then 1 else 0 := by
    have hm0 : 0 < m := (mem_Icc.mp (hs hm)).1
    have hnN : n ≤ N := (mem_Icc.mp hn).2
    have hnQ : n < Q := hnN.trans_lt hNQ
    have he : n < min N (K / m) + 1 ↔ m * n ≤ K := by
      rw [Nat.lt_succ_iff, le_min_iff, and_iff_right hnN,
        Nat.le_div_iff_mul_le hm0, Nat.mul_comm n m]
    simp only [intervalIndicator, len, ZMod.val_natCast_of_lt hnQ,
      Nat.zero_le, true_and, zero_add, he]
  have hrows (h : ZMod Q) :
      (∑ m ∈ s, ‖∑ n ∈ Icc 1 N, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖) ≤ B := by
    let g : ℕ → ℂ := fun n => b' n * ZMod.stdAddChar (h * (n : ZMod Q))
    have hg (n : ℕ) (hn : n ∈ Icc 1 N) : ‖g n‖ ≤ 1 := by
      simpa only [g, norm_mul, norm_stdAddChar, mul_one] using hb' n hn
    calc
      _ ≤ ∑ m ∈ Icc 1 M,
          ‖∑ n ∈ Icc 1 N, F m n * ZMod.stdAddChar (h * (n : ZMod Q))‖ :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)
      _ = ∑ m ∈ Icc 1 M, ‖∑ n ∈ Icc 1 N, g n * parityChar (m * n)‖ := by
        apply sum_congr rfl
        intro m hm
        congr 1
        apply sum_congr rfl
        intro n hn
        dsimp [F, g]
        ring
      _ ≤ B := hrect g hg
  have hroweq (m : ℕ) (hm : m ∈ s) :
      (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) =
      ∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
    have he : (∑ n ∈ Icc 1 N, intervalIndicator 0 (len m) (n : ZMod Q) * F m n) =
        ∑ n ∈ t, intervalIndicator 0 (len m) (n : ZMod Q) * F m n := by
      symm
      apply sum_subset ht
      intro n hn hnt
      simp [F, b', hnt]
    rw [he]
    apply sum_congr rfl
    intro n hn
    rw [hind m hm n (ht hn)]
    simp only [F, b', if_pos hn]
    split_ifs <;> simp
  have hcut := interval_cutoff_rows_le s (Icc 1 N) (fun _ => 0) len F hlen B hB hrows
  calc
    _ ≤ ∑ m ∈ s, ‖a m * ∑ n ∈ t,
        if m * n ≤ K then b n * parityChar (m * n) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ s, ‖∑ n ∈ Icc 1 N,
        intervalIndicator 0 (len m) (n : ZMod Q) * F m n‖ := by
      apply sum_le_sum
      intro m hm
      rw [norm_mul, hroweq m hm]
      exact (mul_le_mul_of_nonneg_right (ha m hm) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ _ := hcut

lemma norm_cutoff_decimal_box_le (s t : Finset ℕ) (μ ν L K : ℕ)
    (hs : s ⊆ Icc 1 (10 ^ μ)) (ht : t ⊆ Icc 1 (10 ^ ν))
    (hνL : ν ≤ L) (hsize : μ + ν ≤ L + 2)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ s, ‖a m‖ ≤ 1) (hb : ∀ n ∈ t, ‖b n‖ ≤ 1)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum s t a b K‖ ≤
      22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  have hNQ : 10 ^ ν < 10 ^ (ν + 1) := by
    rw [pow_succ]
    have hp : 0 < 10 ^ ν := by positivity
    omega
  have hcut := norm_cutoffBilinearSum_le s t (10 ^ μ) (10 ^ ν) (10 ^ (ν + 1)) K
    hs ht hNQ a b ha hb _ (by positivity) hrect
  have hlog10 : Real.log 10 ≤ (9 : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have hlog : 4 + 2 * Real.log ((10 ^ (ν + 1) : ℕ) : ℝ) ≤ 22 * (L + 1 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left hlog10 (Nat.cast_nonneg (ν + 1))
    have hν : (ν : ℝ) ≤ L := by exact_mod_cast hνL
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    push_cast at hh ⊢
    nlinarith only [hh, hν, hL0]
  have hp : (10 : ℝ) ^ (α * (μ + ν : ℕ)) ≤ (10 : ℝ) ^ (α * (L + 2 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hsize) hα)
  calc
    _ ≤ (4 + 2 * Real.log ((10 ^ (ν + 1) : ℕ) : ℝ)) *
        (C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) := hcut
    _ ≤ (22 * (L + 1 : ℝ)) * (C * (10 : ℝ) ^ (α * (L + 2 : ℕ))) :=
      mul_le_mul hlog (mul_le_mul_of_nonneg_left hp hC) (by positivity) (by positivity)
    _ = _ := by ring

lemma cutoffBilinearSum_decimalShells (L K : ℕ) (a b : ℕ → ℂ) :
    cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K =
      ∑ j ∈ range L, ∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K := by
  unfold cutoffBilinearSum
  rw [sum_decimalShells]
  simp_rw [sum_decimalShells, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]

lemma cutoffBilinearSum_eq_zero_left (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (ha : ∀ m ∈ s, a m = 0) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  rw [ha m hm, zero_mul]

lemma cutoffBilinearSum_eq_zero_right (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hb : ∀ n ∈ t, b n = 0) : cutoffBilinearSum s t a b K = 0 := by
  rw [cutoffBilinearSum_swap]
  exact cutoffBilinearSum_eq_zero_left t s b a K hb

lemma cutoffBilinearSum_eq_zero_product (s t : Finset ℕ) (a b : ℕ → ℂ) (K : ℕ)
    (hprod : ∀ m ∈ s, ∀ n ∈ t, K < m * n) : cutoffBilinearSum s t a b K = 0 := by
  unfold cutoffBilinearSum
  apply sum_eq_zero
  intro m hm
  have he : (∑ n ∈ t, if m * n ≤ K then b n * parityChar (m * n) else 0) = 0 := by
    apply sum_eq_zero
    intro n hn
    exact if_neg (Nat.not_le_of_gt (hprod m hm n hn))
  rw [he, mul_zero]

/-- Decimal shells convert the smaller-variable rectangular estimate to an
arbitrary hyperbolic prefix. Both coefficients vanish below the same cutoff. -/
lemma norm_tail_square_of_rectangles (L k K : ℕ) (hK : K ≤ 10 ^ L)
    (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 (10 ^ L), ‖a m‖ ≤ 1)
    (hb : ∀ n ∈ Icc 1 (10 ^ L), ‖b n‖ ≤ 1)
    (ha0 : ∀ m ≤ 10 ^ k, a m = 0) (hb0 : ∀ n ≤ 10 ^ k, b n = 0)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → k < μ → μ + ν ≤ L + 2 →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖g n‖ ≤ 1) →
      (∑ m ∈ Icc 1 (10 ^ μ), ‖∑ n ∈ Icc 1 (10 ^ ν), g n * parityChar (m * n)‖) ≤
        C * (10 : ℝ) ^ (α * (μ + ν : ℕ))) :
    ‖cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b K‖ ≤
      22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ (α * (L + 2 : ℕ)) := by
  let T : ℝ := 22 * C * (L + 1 : ℝ) * (10 : ℝ) ^ (α * (L + 2 : ℕ))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsub (j : ℕ) (hj : j < L) : decimalShell j ⊆ Icc 1 (10 ^ L) := by
    intro n hn
    obtain ⟨hn1, hnhi⟩ := mem_Icc.mp (decimalShell_subset j hn)
    exact mem_Icc.mpr ⟨hn1, hnhi.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have hbox (j : ℕ) (hj : j ∈ range L) (i : ℕ) (hi : i ∈ range L) :
      ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ ≤ T := by
    have hjL := mem_range.mp hj
    have hiL := mem_range.mp hi
    by_cases hjk : j < k
    · rw [cutoffBilinearSum_eq_zero_left _ _ _ _ _ (by
        intro m hm
        apply ha0
        exact (mem_Ioc.mp hm).2.trans (Nat.pow_le_pow_right (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hik : i < k
    · rw [cutoffBilinearSum_eq_zero_right _ _ _ _ _ (by
        intro n hn
        apply hb0
        exact (mem_Ioc.mp hn).2.trans (Nat.pow_le_pow_right (by decide) (by omega))), norm_zero]
      exact hT
    by_cases hsize : (j + 1) + (i + 1) ≤ L + 2
    · rcases le_total (j + 1) (i + 1) with hji | hij
      · exact norm_cutoff_decimal_box_le _ _ (j + 1) (i + 1) L K
          (decimalShell_subset j) (decimalShell_subset i) (by omega) hsize a b
          (fun m hm => ha m (hsub j hjL hm)) (fun n hn => hb n (hsub i hiL hn))
          C α hC hα (hrect (j + 1) (i + 1) hji (by omega) hsize)
      · rw [cutoffBilinearSum_swap]
        have hsize' : (i + 1) + (j + 1) ≤ L + 2 := by omega
        exact norm_cutoff_decimal_box_le _ _ (i + 1) (j + 1) L K
          (decimalShell_subset i) (decimalShell_subset j) (by omega) hsize' b a
          (fun n hn => hb n (hsub i hiL hn)) (fun m hm => ha m (hsub j hjL hm))
          C α hC hα (hrect (i + 1) (j + 1) hij (by omega) hsize')
    · rw [cutoffBilinearSum_eq_zero_product _ _ _ _ _ (by
        intro m hm n hn
        have hmlo := (mem_Ioc.mp hm).1
        have hnlo := (mem_Ioc.mp hn).1
        have hp : 0 < 10 ^ i := by positivity
        have hpow : 10 ^ L ≤ 10 ^ (j + i) := Nat.pow_le_pow_right (by decide) (by omega)
        have hmn : 10 ^ (j + i) < m * n := by
          rw [pow_add]
          exact (Nat.mul_lt_mul_of_pos_right hmlo hp).trans_le (Nat.mul_le_mul_left m hnlo.le)
        exact (hK.trans hpow).trans_lt hmn), norm_zero]
      exact hT
  rw [cutoffBilinearSum_decimalShells]
  calc
    _ ≤ ∑ j ∈ range L, ‖∑ i ∈ range L,
        cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L,
        ‖cutoffBilinearSum (decimalShell j) (decimalShell i) a b K‖ :=
      sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ range L, ∑ i ∈ range L, T :=
      sum_le_sum (fun j hj => sum_le_sum (fun i hi => hbox j hj i hi))
    _ = (L : ℝ) ^ 2 * T := by simp; ring
    _ ≤ (L + 1 : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_right
      (by
        have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith only [hLr]) hT
    _ = _ := by dsimp [T]; ring

lemma sum_hyperbola_eq_square {R : Type*} [AddCommMonoid R]
    (N Q : ℕ) (hNQ : N ≤ Q) (F : ℕ → ℕ → R) :
    (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m), F m n) =
      ∑ m ∈ Icc 1 Q, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
  classical
  have hinner (m : ℕ) (hm : 0 < m) :
      (∑ n ∈ Icc 1 (N / m), F m n) =
        ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 := by
    have hdiv : N / m ≤ Q := (Nat.div_le_self N m).trans hNQ
    calc
      _ = ∑ n ∈ Icc 1 (N / m), if m * n ≤ N then F m n else 0 := by
        apply sum_congr rfl
        intro n hn
        have hp : m * n ≤ N := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hm).mp (mem_Icc.mp hn).2
        rw [if_pos hp]
      _ = _ := by
        apply sum_subset
        · intro n hn
          exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hdiv⟩
        · intro n hn hn'
          apply if_neg
          intro hp
          apply hn'
          apply mem_Icc.mpr
          exact ⟨(mem_Icc.mp hn).1, (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hp)⟩
  calc
    _ = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 Q, if m * n ≤ N then F m n else 0 :=
      sum_congr rfl (fun m hm => hinner m (mem_Icc.mp hm).1)
    _ = _ := by
      apply sum_subset
      · intro m hm
        exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hNQ⟩
      · intro m hm hm'
        have hmN : N < m := by
          have hm1 := (mem_Icc.mp hm).1
          simp only [mem_Icc] at hm'
          omega
        apply sum_eq_zero
        intro n hn
        have hp := Nat.le_mul_of_pos_right m (mem_Icc.mp hn).1
        exact if_neg (Nat.not_le_of_gt (hmN.trans_le hp))

lemma cutoffBilinearSum_Icc_eq_Ioc (Q K : ℕ) (a b : ℕ → ℂ)
    (ha1 : a 1 = 0) (hb1 : b 1 = 0) :
    cutoffBilinearSum (Icc 1 Q) (Icc 1 Q) a b K =
      cutoffBilinearSum (Ioc 1 Q) (Ioc 1 Q) a b K := by
  have hsub : Ioc 1 Q ⊆ Icc 1 Q := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, hhi⟩
  unfold cutoffBilinearSum
  calc
    _ = ∑ m ∈ Ioc 1 Q, a m * ∑ n ∈ Icc 1 Q,
        if m * n ≤ K then b n * parityChar (m * n) else 0 := by
      symm
      apply sum_subset hsub
      intro m hm hm'
      have hm1 : m = 1 := by
        simp only [mem_Icc, mem_Ioc] at hm hm'
        omega
      simp [hm1, ha1]
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      congr 1
      symm
      apply sum_subset hsub
      intro n hn hn'
      have hn1 : n = 1 := by
        simp only [mem_Icc, mem_Ioc] at hn hn'
        omega
      simp [hn1, hb1]

/-- The normalized unit-coefficient tail estimate, including the hyperbolic cutoff,
feeds Vaughan's identity with only polynomial losses in the decimal length. -/
lemma vaughan_tail_of_rectangle_bound {c C τ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hτ : τ ≤ 1)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤ C * (10 : ℝ) ^ ((1 - τ) * (μ + ν : ℕ)))
    (L N : ℕ) (hL : 4 ≤ L) (hN : N ≤ 10 ^ L) :
    let U : ℕ := 10 ^ ⌊c * L / 4⌋₊
    ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤
      200 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by
  dsimp only
  let k : ℕ := ⌊c * L / 4⌋₊
  let U : ℕ := 10 ^ k
  let G : ℝ := Real.log ((10 : ℝ) ^ L)
  let a : ℕ → ℂ := fun n => (arithTail U muR n : ℂ)
  let b : ℕ → ℂ := fun n => (vaughanB U n : ℂ) / (G : ℂ)
  have hG : 0 < G := by
    dsimp [G]
    rw [Real.log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < L)) (Real.log_pos (by norm_num))
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have ha (m : ℕ) (_ : m ∈ Icc 1 (10 ^ L)) : ‖a m‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using abs_arithTail_muR_le_one U m
  have hb (n : ℕ) (hn : n ∈ Icc 1 (10 ^ L)) : ‖b n‖ ≤ 1 := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (vaughanB_nonneg U n), abs_of_pos hG]
    apply (div_le_one hG).mpr
    exact (vaughanB_le_log U n).trans (log_nat_le_decimal (mem_Icc.mp hn).2)
  have ha0 (m : ℕ) (hm : m ≤ 10 ^ k) : a m = 0 := by
    simp [a, arithTail_apply, U, Nat.not_lt_of_ge hm]
  have hb0 (n : ℕ) (hn : n ≤ 10 ^ k) : b n = 0 := by
    simp only [b, vaughanB_eq_zero U n hn, Complex.ofReal_zero, zero_div]
  have hunit := norm_tail_square_of_rectangles L k N hN a b ha hb ha0 hb0
    C (1 - τ) hC (sub_nonneg.mpr hτ) (by
      intro μ ν hμν hμ hsize g hg
      exact hrect μ ν hμν (decimal_window_of_shell hc hL hμ hsize) g hg)
  have hU1 : 1 ≤ 10 ^ k := one_le_pow₀ (by decide)
  have hscale (n : ℕ) : (G : ℂ) * b n = (vaughanB U n : ℂ) := by
    dsimp [b]
    field_simp
  have he : (∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n) =
      (G : ℂ) * cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b N := by
    rw [weighted_real_convolution_hyperbola,
      sum_hyperbola_eq_square N (10 ^ L) hN]
    rw [← cutoffBilinearSum_Icc_eq_Ioc _ _ a b (ha0 1 hU1) (hb0 1 hU1)]
    unfold cutoffBilinearSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hp : m * n ≤ N
    · simp only [if_pos hp]
      change (a m * (vaughanB U n : ℂ)) * parityChar (m * n) = _
      rw [← hscale n]
      ring
    · simp [hp]
  change ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤ _
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  calc
    _ ≤ G * (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_left hunit hG.le
    _ ≤ (9 * (L + 1 : ℝ)) *
        (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_right (log_decimal_le L) (by positivity)
    _ = 198 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by ring
    _ ≤ _ := by gcongr; norm_num

end P259


/- VaughanAssembly.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma mangoldtSum_vaughan_norm_bound (U N : ℕ) :
    ‖mangoldtSum N‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N,
        (arithCut U ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ := by
  rw [mangoldtSum_eq_Icc, vaughan_weighted_sum U U]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

lemma ShortBounds.mangoldtSum_typeI_tail_bound {c η : ℝ} (hb : ShortBounds c η)
    (L N : ℕ) (hN : N ≤ 10 ^ L) :
    ‖mangoldtSum N‖ ≤
      3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) +
      ‖∑ n ∈ Finset.Icc 1 N,
        ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
          vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ := by
  let U := 10 ^ ⌊c * L / 4⌋₊
  have h0 := vaughan_short_sum_le L U N hN
  have h1 := hb.vaughan_first_typeI_le L U N hN
  have h2 := hb.vaughan_second_typeI_le L U N hN
  have hs := add_le_add (add_le_add h0 h1) h2
  have hscalar := typeI_scalar_sum_le hb.c_pos.le hb.c_small L
  change (U : ℝ) * Real.log ((10 : ℝ) ^ L) +
    (U : ℝ) * (201 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) *
      Real.log ((10 : ℝ) ^ L)) +
    (U : ℝ) ^ 2 * (Real.log ((10 : ℝ) ^ L) *
      (101 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L))) ≤ _ at hscalar
  have h2eq : ((U * U : ℕ) : ℝ) = (U : ℝ) ^ 2 := by push_cast; ring
  rw [h2eq] at hs
  exact (mangoldtSum_vaughan_norm_bound U N).trans
    (add_le_add (hs.trans hscalar) le_rfl)

omit [Phase] in
lemma decimal_mangoldt_saving_of_tail {c η τ K : ℝ}
    (hτ : 0 < τ) (hτc : τ ≤ c / 2) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Phase], ShortBounds c η →
      (∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
        ‖∑ n ∈ Finset.Icc 1 N,
          ((arithTail (10 ^ ⌊c * L / 4⌋₊) muR *
            vaughanB (10 ^ ⌊c * L / 4⌋₊)) n : ℂ) * parityChar n‖ ≤
        K * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2))) →
      ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
        ‖mangoldtSum N‖ ≤ C * (10 : ℝ) ^ ((1 - τ / 2) * L) := by
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 4 (show 0 < τ / 2 by positivity)
  refine ⟨(3000 + 100 * K) * A, by positivity, ?_⟩
  intro phase hb htail L N hL hN
  have hT : 1 ≤ (L + 1 : ℝ) := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have h24 : (L + 1 : ℝ) ^ 2 ≤ (L + 1 : ℝ) ^ 4 :=
    pow_le_pow_right₀ hT (by decide)
  have hpow : (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      (10 : ℝ) ^ ((1 - τ) * L) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)
  have hshift : (10 : ℝ) ^ ((1 - τ) * ((L : ℝ) + 2)) ≤
      100 * (10 : ℝ) ^ ((1 - τ) * L) := by
    calc
      _ ≤ (10 : ℝ) ^ ((1 - τ) * L + 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
        norm_num
        ring
  have hI : 3000 * (L + 1 : ℝ) ^ 2 * (10 : ℝ) ^ ((1 - c / 2) * L) ≤
      3000 * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h24 (by norm_num)) hpow
      (by positivity) (by positivity)
  have hII := (htail L N hL hN).trans
    (mul_le_mul_of_nonneg_left hshift (by positivity : 0 ≤ K * (L + 1 : ℝ) ^ 4))
  have htotal := (hb.mangoldtSum_typeI_tail_bound L N hN).trans (add_le_add hI hII)
  calc
    _ ≤ (3000 + 100 * K) * (L + 1 : ℝ) ^ 4 *
        (10 : ℝ) ^ ((1 - τ) * L) := by
      exact htotal.trans_eq (by ring)
    _ ≤ (3000 + 100 * K) * (A * (10 : ℝ) ^ ((τ / 2) * L)) *
        (10 : ℝ) ^ ((1 - τ) * L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpoly L) (by positivity)) (by positivity)
    _ = _ := by
      calc
        _ = ((3000 + 100 * K) * A) *
            ((10 : ℝ) ^ ((τ / 2) * L) * (10 : ℝ) ^ ((1 - τ) * L)) := by ring
        _ = _ := by
          rw [← Real.rpow_add (by norm_num)]
          congr 2
          ring

end P259

namespace P259
variable [Phase]
omit [Phase] in
lemma uniform_of_inputs (inputs : VaughanInputs) : UniformMangoldt := by
  intro C hC0 hC100
  obtain ⟨c,η,K,hc,hc',hK,hrect⟩ := inputs C hC0 hC100
  let τ := c ^ 2 / 96
  have hτ : 0 < τ := by unfold τ; positivity
  have hτc : τ ≤ c / 2 := by
    unfold τ
    nlinarith [mul_le_mul_of_nonneg_left hc'.le hc.le]
  have hτ1 : τ ≤ 1 := by linarith
  obtain ⟨A,hA,hs⟩ := decimal_mangoldt_saving_of_tail (η := η)
    hτ hτc (show 0 < 200 * K by positivity)
  refine ⟨A,1 - τ / 2,hA,by linarith,by linarith,?_⟩
  intro phase hg
  obtain ⟨hb,hR⟩ := hrect hg
  apply hs hb
  intro L N hL hN
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    vaughan_tail_of_rectangle_bound hc hK.le hτ1 hR L N hL hN

omit [Phase] in
theorem prime_bound_of_inputs (inputs : VaughanInputs) :
    OMA.R_oeis_a091366_c2_R1.H2 :=
  prime_bound_of_mangoldt (uniform_of_inputs inputs)

end P259
end

/- Bez -/
namespace P259

private def vadd : List ℤ → List ℤ → List ℤ
 | [], b => b
 | a, [] => a
 | a :: s, b :: t => (a + b) :: vadd s t

private def vmul (a : List ℤ) : List ℤ → List ℤ
 | [] => []
 | b :: t => vadd (a.map (fun x => b * x)) (0 :: vmul a t)

private noncomputable def veval (y : ℂ) : List ℤ → ℂ
 | [] => 0
 | a :: as => (a : ℂ) + y * veval y as

private lemma veval_add (y : ℂ) (a b : List ℤ) :
    veval y (vadd a b) = veval y a + veval y b := by
  induction a generalizing b with
  | nil => simp [vadd, veval]
  | cons a as ih =>
    cases b with
    | nil => simp [vadd, veval]
    | cons b bs =>
      simp only [vadd, veval, ih, Int.cast_add]
      ring

private lemma veval_map (y : ℂ) (a : List ℤ) (b : ℤ) :
    veval y (a.map fun x => b * x) = (b : ℂ) * veval y a := by
  induction a with
  | nil => simp [veval]
  | cons a as ih =>
    simp only [List.map_cons, veval, ih, Int.cast_mul]
    ring

private lemma veval_mul (y : ℂ) (a b : List ℤ) :
    veval y (vmul a b) = veval y a * veval y b := by
  induction b with
  | nil => simp [vmul, veval]
  | cons b bs ih =>
    simp only [vmul, veval_add, veval_map, veval, ih, Int.cast_zero]
    ring

private def p1 : List ℤ := [-1, 0, 0, -1, 1, 0, -1, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]
private def p2 : List ℤ := [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 0, 1, -1, 0, 0, -1]
private def u1 : List ℤ := [3916822410633070894, -6154946658002593651, 5224695786524839194, -5943891737344504021, 5850450526885005294, -5786950537023419501, 6025499099219459994, -6132217416243184631, 6074213104376124634, -5926086696097955211, 5778370144089237974, -6414064547750225401, 5726866426462320314, -5786924905180220841, 6585131863091359094, 966421618454502863, 171185013782635623, 350138711568522463, -1227078218735060067, 2202630007780116313, -2124053884310176627, 7383636119696721607, -10501005219549435988, 4407610850024612143, -5061995867193124467, 5131798893303017123, -1898298920335681013, -111288945790448298, -1189063651800403743, 1275522947926763032, 4721198113232529571, -4199805586500753189, 5324094136671852961, 863626181665380165, 129495953185084450, 5622451113487441129, -2090775769785545187, 1073368339968131498, -598965670591945137, 1775297344790600898, -1593637488145662397, 1754205201665084538, -1681309028242417507, 2314562548459209918, 2585303219520965667, -4434432102788351953, 3197270766550161837, -8697669902036237997, 10549963156432295208, -9430105563861826417, 11212144795042481988, -5442879773503969293, 5678168921395317357, -6678335651190908773, 4969656741911292607, -5336625251921912363, 578390605083718593, 5521243719143297442, -7360801761741863888, 8349473087545685102, -7796469316275827838, 8957178276167959862, -6027957713795066874, -571389910083286723, 621025991260422447, -982448931359530713, 5496712146102129381, -6482041210183408164, 1519698594204566957, 4578597537107795761, -4010648745128679734, 5707487759034487531]
private def u2 : List ℤ := [-6224289323606772294, 6154946658002593651, -5224695786524839194, 2027069326711433127, 4221318541750659251, -5592691907504013344, 1226266014016812327, 492821810016268967, 338492173007460967, 3974351207832650631, -9542873224147263188, 11374227008681768482, -10920653249077043678, 12009027745465721602, -12104311339536445148, 6938650652647487528, -2676657931058906173, -256647069473161383, -1739859566406573773, 68327536278996387, 397626603005905457, -5363158570921086647, 7051215353055458488, -6828220918464804257, 9260391498561523828, -3786250227076205923, 3586952552858435857, -4560932555090988793, -158568739184139327, 1544423289671287778, 177419132001057013, 1243165934823177218, 125878201478928443, 865932805057795798, -837888603631290477, 53525288362318218, -6469739886353583801, 889839470936833595, -251297901616917390, -4636989289887386269, 4457523758396477141, -6365739404014967689, 1216526156950835297, -492473193194673008, 240310426074272257, -1765528418556743458, -4144571611390739727, 5741277797125642063, -4504147520200871767, 10350328029336592297, -11747879516602888188, 6336588001926245353, -6304530338771117627, 6864937241358125473, -6726302453921115747, 6064481414135394343, -6976555792525862937, 1028880878655914969, -682021269890381226, 13056705404003619, 85540603248606454, -871606211989309081, 1301664937608702974, -1178641982923022731, 2792209722420577494, -2076450011543698091, 3092534136134346114, -3236095293979759101, 4187789164829920574, -4578597537107795761, 4010648745128679734, -5707487759034487531]
private def res : List ℤ := [2307466912973701400, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma certificate : vadd (vmul u1 p1) (vmul u2 p2) = res := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cubic_nonflat (y : ℂ) (hy : ‖y‖ = 1)
    (h : (y + y^4 + y^9 + y^16 + y^25 + y^36 + y^49 + y^64) =
      (1 + y + y^3 + y^6 + y^10 + y^15 + y^21 + y^28 + y^36) * (1 + y^36)) :
    False := by
  have hp : veval y p1 = 0 := by
    norm_num [p1, veval]
    linear_combination h
  have hp' : veval y p2 = 0 := by
    have hstar : starRingEnd ℂ y * y = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hy]
      simp
    have hm : veval y p2 = y^72 * starRingEnd ℂ (veval y p1) := by
      have hn : y ≠ 0 := by intro hzero; simp [hzero] at hy
      have hy' : starRingEnd ℂ y = y⁻¹ := eq_inv_of_mul_eq_one_left hstar
      norm_num [p1, p2, veval, hy']
      field_simp
      <;> ring
    simp [hm, hp]
  have e := congrArg (veval y) certificate
  rw [veval_add, veval_mul, veval_mul, hp, hp'] at e
  norm_num [res, veval] at e

end P259

/- Gap -/

/- Adapted DFT lemmas from #143578 (MBMMurad), oeis-a397047.R1.H1. -/
open Filter Finset
open scoped ComplexConjugate Topology
noncomputable section
namespace P259
def digitCoset (r : ℕ) (i : ZMod 10) : Finset (ZMod 10) :=
  univ.filter fun k => k.val % r = i.val % r

lemma digitCoset_card (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 5) (i : ZMod 10) :
    (digitCoset r i).card = 10 / r := by
  rcases hr with rfl | rfl | rfl <;> revert i <;> decide

lemma dft_add_phase (f : ZMod 10 → ℂ) (t k : ZMod 10) :
    ZMod.dft (fun j => f (j+t)) k = ZMod.stdAddChar (t * k) * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro j
  rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul,
    show t*k + -((j+t)*k) = -(j*k) by ring]

lemma dft_corr (f : ZMod 10 → ℂ) (t : ZMod 10) :
    (∑ k, ZMod.stdAddChar (t*k) * ((‖ZMod.dft f k‖ ^ 2 : ℝ) : ℂ)) =
    10 * ∑ j, f (j+t) * conj (f j) := by
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← mul_assoc,
    ← dft_add_phase]
  rw [dft_bilinear_symmetry]
  simp_rw [dft_conj]
  rw [ZMod.dft_dft]
  simp only [neg_neg, smul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma corr_vanish (f : ZMod 10 → ℂ) (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 5)
    (i : ZMod 10) (B : ℝ)
    (hf : ∀ k : ZMod 10, ‖ZMod.dft f k‖ = if k ∈ digitCoset r i then B else 0)
    (t : ZMod 10) (ht : t * (r : ZMod 10) ≠ 0) :
    ∑ j, f (j+t) * conj (f j) = 0 := by
  let g (k : ZMod 10) := ZMod.stdAddChar (t*k) * ((‖ZMod.dft f k‖ ^ 2 : ℝ) : ℂ)
  have hmem : ∀ (x y : ZMod 10), x + (r : ZMod 10) ∈ digitCoset r y ↔ x ∈ digitCoset r y := by
    rcases hr with rfl | rfl | rfl <;> decide
  have hs : (∑ k, g k) = ZMod.stdAddChar (t*(r : ZMod 10)) * (∑ k, g k) := by
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.addRight (r : ZMod 10))
    intro j
    simp only [g, Equiv.coe_addRight, hf, hmem, mul_add,
      AddChar.map_add_eq_mul]
    ring
  have hn : ZMod.stdAddChar (t*(r : ZMod 10)) ≠ 1 := by
    intro h
    exact ht (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have h0 : ∑ k, g k = 0 := (mul_eq_zero.mp
    (show (ZMod.stdAddChar (t*(r : ZMod 10)) - 1) * (∑ k, g k) = 0 by
      rw [sub_mul, ← hs, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  have hh := (dft_corr f t).symm.trans h0
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

def cubicVector (y w : ℂ) (j : ZMod 10) : ℂ :=
  y ^ ((j.val ^ 3 - j.val) / 6) * w ^ j.val


lemma corr_term (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (j : ZMod 10) (t : ℕ) (hsmall : t = 1 ∨ t = 2) :
    y^120 * w^(10-t) * (cubicVector y w (j + t) * conj (cubicVector y w j)) =
    y^(120 + (((j + t : ZMod 10).val ^ 3 - (j + t : ZMod 10).val)/6) -
        ((j.val ^ 3 - j.val)/6)) * w^(10-t+(j + t : ZMod 10).val-j.val) := by
  let T (k : ZMod 10) := (k.val ^ 3 - k.val) / 6
  have ht : T j ≤ 120 := by exact (show ∀ i : ZMod 10, T i ≤ 120 by decide) j
  have ht' : T j ≤ 120 + T (j+t) := ht.trans (Nat.le_add_right _ _)
  have hn : j.val ≤ 10-t+(j + t : ZMod 10).val := by
    clear ht ht'; rcases hsmall with rfl | rfl <;> revert j <;> decide
  have ho : cubicVector y w j * conj (cubicVector y w j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [cubicVector, norm_mul, norm_pow, hy, hw]
  calc
    _ = (y^(120 + T (j+t)) * w^(10-t+(j+t : ZMod 10).val)) *
         conj (cubicVector y w j) := by
      rw [pow_add, pow_add, ← mul_assoc]
      unfold cubicVector T
      ring
    _ = (y^(120 + T (j+t) - T j) * w^(10-t+(j+t : ZMod 10).val-j.val)) *
          (cubicVector y w j * conj (cubicVector y w j)) := by
      rw [← mul_assoc]
      congr 1
      conv_lhs =>
        rw [← Nat.sub_add_cancel ht', ← Nat.sub_add_cancel hn, pow_add, pow_add]
      unfold cubicVector T
      ring
    _ = _ := by rw [ho, mul_one]

lemma corr_1 (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (h : ∑ j : ZMod 10, cubicVector y w (j+1) * conj (cubicVector y w j) = 0) :
    y^120 * w^10 * (y^0 + y^1 + y^3 + y^6 + y^10 + y^15 + y^21 + y^28 + y^36) + (y^0) = 0 := by
  have hh := congrArg (fun b : ℂ => y^120 * w^(10-1) * b) h
  rw [Finset.mul_sum, mul_zero] at hh
  have hs (j : ZMod 10) := corr_term y w hy hw j 1 (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hs
  simp_rw [hs] at hh
  rw [show (univ : Finset (ZMod 10)) = {0,1,2,3,4,5,6,7,8,9} by decide] at hh
  repeat' rw [Finset.sum_insert (by decide)] at hh
  rw [Finset.sum_singleton] at hh
  change y^120 * w^10 + (y^121 * w^10 + (y^123 * w^10 + (y^126 * w^10 + (y^130 * w^10 + (y^135 * w^10 + (y^141 * w^10 + (y^148 * w^10 + (y^156 * w^10 + (y^0 * w^0))))))))) = 0 at hh
  linear_combination hh

lemma corr_2 (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (h : ∑ j : ZMod 10, cubicVector y w (j+2) * conj (cubicVector y w j) = 0) :
    y^120 * w^10 * (y^1 + y^4 + y^9 + y^16 + y^25 + y^36 + y^49 + y^64) + (y^36 + y^0) = 0 := by
  have hh := congrArg (fun b : ℂ => y^120 * w^(10-2) * b) h
  rw [Finset.mul_sum, mul_zero] at hh
  have hs (j : ZMod 10) := corr_term y w hy hw j 2 (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at hs
  simp_rw [hs] at hh
  rw [show (univ : Finset (ZMod 10)) = {0,1,2,3,4,5,6,7,8,9} by decide] at hh
  repeat' rw [Finset.sum_insert (by decide)] at hh
  rw [Finset.sum_singleton] at hh
  change y^121 * w^10 + (y^124 * w^10 + (y^129 * w^10 + (y^136 * w^10 + (y^145 * w^10 + (y^156 * w^10 + (y^169 * w^10 + (y^184 * w^10 + (y^36 * w^0 + (y^0 * w^0))))))))) = 0 at hh
  linear_combination hh

lemma no_period_two (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (i : ZMod 10) (B : ℝ) (hf : ∀ k : ZMod 10,
      ‖ZMod.dft (cubicVector y w) k‖ = if k ∈ digitCoset 5 i then B else 0) :
    False := by
  let f := cubicVector y w
  let c := ZMod.stdAddChar (2*i)
  have hfreq : (fun j => f (j+2)) = fun j => c * f j := by
    apply ZMod.dft.injective
    ext1 k
    rw [dft_add_phase, ZMod.dft_const_mul]
    by_cases hk : k ∈ digitCoset 5 i
    · have h2 : ∀ i k : ZMod 10, k ∈ digitCoset 5 i → 2 * k = 2 * i := by decide
      rw [h2 i k hk]
    · have he : ZMod.dft f k = 0 := norm_eq_zero.mp ((hf k).trans (if_neg hk))
      simp [he]
  have h0 : y * w^2 = c := by
    have h := congrFun hfreq 0
    change y ^ 1 * w^2 = c * (y^0 * w^0) at h
    simpa using h
  have hn : w ≠ 0 := by intro e; simp [e] at hw
  have hp : y ≠ 0 := by intro e; simp [e] at hy
  have h3 : y^3 = 1 := by
    have h := congrFun hfreq 1
    change y ^ 4 * w^3 = c * (y^0 * w^1) at h
    rw [← h0] at h
    apply mul_left_cancel₀ (show y * w^3 ≠ 0 by exact mul_ne_zero hp (pow_ne_zero _ hn))
    linear_combination h
  have h8 : y^8 = 1 := by
    have h := congrFun hfreq 2
    change y ^ 10 * w^4 = c * (y^1 * w^2) at h
    rw [← h0] at h
    apply mul_left_cancel₀ (show y^2 * w^4 ≠ 0 by exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn))
    linear_combination h
  have he : y = 1 := by
    calc
      y = y ^ 8 * y := by rw [h8, one_mul]
      _ = (y ^ 3) ^ 3 := by ring
      _ = 1 := by rw [h3, one_pow]
  subst y
  have hc := corr_vanish f 5 (Or.inr (Or.inr rfl)) i B hf 1 (by decide)
  have hh := corr_1 1 w (by simp) hw hc
  have h10 : w ^ 10 = 1 := by
    have h := congrFun hfreq 8
    change (1:ℂ)^0 * w^0 = c * (1^84 * w^8) at h
    rw [← h0] at h
    linear_combination -h
  norm_num [h10] at hh


lemma no_flat (hpoly : ∀ y : ℂ, ‖y‖ = 1 →
    (y + y^4 + y^9 + y^16 + y^25 + y^36 + y^49 + y^64) =
      (1 + y + y^3 + y^6 + y^10 + y^15 + y^21 + y^28 + y^36) * (1 + y^36) → False)
    (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1)
    (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 5)
    (i : ZMod 10) (B : ℝ)
    (hf : ∀ k : ZMod 10,
      ‖ZMod.dft (cubicVector y w) k‖ = if k ∈ digitCoset r i then B else 0) :
    False := by
  by_cases h5 : r = 5
  · subst r; exact no_period_two y w hy hw i B hf
  have h01 : (1 : ZMod 10) * (r : ZMod 10) ≠ 0 := by
    rcases hr with rfl | rfl | rfl <;> decide
  have h02 : (2 : ZMod 10) * (r : ZMod 10) ≠ 0 := by
    rcases hr with rfl | rfl | rfl <;> first | exact (h5 rfl).elim | decide
  have h1 := corr_1 y w hy hw (corr_vanish _ r hr i B hf 1 h01)
  have h2 := corr_2 y w hy hw (corr_vanish _ r hr i B hf 2 h02)
  apply hpoly y hy
  have hne : y^120 * w^10 ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by intro he; simp [he] at hy)
    · exact pow_ne_zero _ (by intro he; simp [he] at hw)
  apply mul_left_cancel₀ hne
  linear_combination h2 - (1+y^36)*h1

end P259

namespace P259

def PolynomialObstruction : Prop := ∀ y : ℂ, ‖y‖ = 1 →
    (y + y^4 + y^9 + y^16 + y^25 + y^36 + y^49 + y^64) =
      (1 + y + y^3 + y^6 + y^10 + y^15 + y^21 + y^28 + y^36) * (1 + y^36) → False

lemma strict_l1 (hp : PolynomialObstruction)
    (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 5) (i : ZMod 10)
    (y w : ℂ) (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) :
    ∑ k ∈ digitCoset r i, ‖ZMod.dft (cubicVector y w) k‖ <
      10 * Real.sqrt (digitCoset r i).card := by
  let s := digitCoset r i
  let v := fun k => ‖ZMod.dft (cubicVector y w) k‖
  let a := ∑ k ∈ s, v k
  let n := (s.card : ℝ)
  let b := a/n
  have en : 0 < n := by
    apply Nat.cast_pos.mpr
    unfold s
    rw [digitCoset_card r hr i]
    rcases hr with rfl | rfl | rfl <;> decide
  have htot : ∑ k, v k ^ 2 = 100 := by
    have h := dft_parseval_of_norm_one (cubicVector y w)
      (fun k => by simp [cubicVector, norm_mul, norm_pow, hy, hw])
    norm_num at h
    exact h
  by_contra! hh
  have hsq : 100 * n ≤ a^2 := by
    have t : 10 * Real.sqrt n ≤ a := hh
    have q := pow_le_pow_left₀ (by positivity : 0 ≤ 10 * Real.sqrt n) t 2
    rw [mul_pow, Real.sq_sqrt en.le] at q
    norm_num at q
    exact q
  have hx : 100 - 2*b*a + n*b^2 ≤ 0 := by
    unfold b
    field_simp
    nlinarith
  let g := fun k => if k ∈ s then b else 0
  have hsum : ∑ k, (v k - g k) ^ 2 ≤ 0 := by
    have hm : ∑ k, v k * g k = a*b := by
      simp [g, mul_ite, ← Finset.sum_filter, a, Finset.sum_mul]
    have hn : ∑ k, g k ^ 2 = n*b^2 := by
      simp [g, ite_pow, ← Finset.sum_filter, n]
    simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, htot, hm, hn]
    linarith
  apply no_flat hp y w hy hw r hr i b
  intro k
  have hsingle : (v k - g k) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => (v j - g j)^2)
      (fun j _ => sq_nonneg _) (mem_univ k)).trans hsum
  change v k = g k
  nlinarith

lemma uniform_l1 (hp : PolynomialObstruction)
    (r : ℕ) (hr : r = 1 ∨ r = 2 ∨ r = 5) :
    ∀ᶠ η : ℝ in 𝓝 (1/2 : ℝ), ∀ (i : ZMod 10) (y w : ℂ), ‖y‖ = 1 → ‖w‖ = 1 →
    ∑ k ∈ digitCoset r i, ‖ZMod.dft (cubicVector y w) k‖ ≤
      10 * ((10 / r : ℕ) : ℝ) ^ η := by
  apply Filter.eventually_all.mpr
  intro i
  let f (z : ℂ × ℂ) := ∑ k ∈ digitCoset r i, ‖ZMod.dft (cubicVector z.1 z.2) k‖
  have hf : Continuous f := by
    unfold f
    apply continuous_finsetSum
    intro k _
    simp only [ZMod.dft_apply, smul_eq_mul, cubicVector]
    apply Continuous.norm
    apply continuous_finsetSum
    intro a _
    fun_prop
  let K := Metric.sphere (0 : ℂ) 1
  have hK : IsCompact K := isCompact_sphere _ _
  have hne : (K ×ˢ K).Nonempty := ⟨(1,1), by simp [K]⟩
  obtain ⟨z,hz,hmax⟩ := (hK.prod hK).exists_isMaxOn hne hf.continuousOn
  have hz' : ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 := by simpa [K] using hz
  have hh := strict_l1 hp r hr i z.1 z.2 hz'.1 hz'.2
  rw [digitCoset_card r hr i, Real.sqrt_eq_rpow] at hh
  have hcard : ((10 / r : ℕ) : ℝ) ≠ 0 := by
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hcont : Continuous (fun x : ℝ => 10 * ((10 / r : ℕ) : ℝ) ^ x) :=
    continuous_const.mul (Real.continuous_const_rpow hcard)
  have ht : ∀ᶠ x : ℝ in 𝓝 (1 / 2 : ℝ), f z < 10 * ((10 / r : ℕ) : ℝ) ^ x :=
    (hcont.tendsto (1 / 2 : ℝ)).eventually_const_lt hh
  filter_upwards [ht] with η hη
  intro y w hy hw
  exact ((isMaxOn_iff.mp hmax) (y,w) (by simp [K,hy,hw])).trans hη.le

lemma l1_exponent (hp : PolynomialObstruction) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
    ∀ r : ℕ, r = 1 ∨ r = 2 ∨ r = 5 →
    ∀ (i : ZMod 10) (y w : ℂ), ‖y‖ = 1 → ‖w‖ = 1 →
    ∑ k ∈ digitCoset r i, ‖ZMod.dft (cubicVector y w) k‖ ≤
      10 * ((10 / r : ℕ) : ℝ) ^ η := by
  have ha := uniform_l1 hp 1 (by decide)
  have hb := uniform_l1 hp 2 (by decide)
  have hc := uniform_l1 hp 5 (by decide)
  obtain ⟨l, u, ⟨hl, hu⟩, hI⟩ := ((ha.and hb).and hc).exists_Ioo_subset
  let m : ℝ := max 0 l
  have hm : m < 1/2 := max_lt (by norm_num) hl
  have hm0 : 0 ≤ m := le_max_left _ _
  have hml : l ≤ m := le_max_right _ _
  let η : ℝ := (m + 1/2)/2
  have hη : η ∈ Set.Ioo l u := by constructor <;> dsimp [η] <;> linarith
  obtain ⟨⟨a,b⟩,c⟩ := hI hη
  refine ⟨η, by dsimp [η]; linarith, by dsimp [η]; linarith, ?_⟩
  intro r hr
  rcases hr with rfl | rfl | rfl
  · exact a
  · exact b
  · exact c

end P259

end

/- Fourier -/
open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace P259
variable [Phase]
noncomputable def decimalFourier (k : ℕ) (a : ℤ) : ℂ :=
  normalizedDFT (fun n : ZMod (10 ^ k) => parityChar n.val) (a : ZMod (10 ^ k))

@[simp] lemma norm_decimalRoot (k : ℕ) (a : ℤ) : ‖decimalRoot k a‖ = 1 :=
  norm_stdAddChar _

lemma decimalRoot_eq_exp (k : ℕ) (a : ℤ) :
    decimalRoot k a = Complex.exp (2 * Real.pi * Complex.I * (-a) / (10 : ℂ) ^ k) := by
  unfold decimalRoot
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  rfl

lemma decimalRoot_succ_pow (k : ℕ) (a : ℤ) :
    decimalRoot (k + 1) a ^ 10 = decimalRoot k a := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  rw [pow_succ]
  field_simp
  push_cast
  ring

lemma decimalFourier_eq_blockPolynomial (k : ℕ) (a : ℤ) :
    decimalFourier k a = ((10 : ℂ) ^ k)⁻¹ * blockPolynomial k (decimalRoot k a) := by
  unfold decimalFourier normalizedDFT
  rw [ZMod.dft_apply, sum_zmod_cast (10 ^ k)]
  push_cast
  congr 1
  unfold blockPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  have hval : (n : ZMod (10 ^ k)).val = n :=
    ZMod.val_natCast_of_lt (Finset.mem_range.mp                hn)
  simp only [smul_eq_mul, hval]
  rw [show -((n : ZMod (10 ^ k)) * a) = (n : ZMod (10 ^ k)) * (-a) by ring,
    stdAddChar_nat_mul]
  exact mul_comm _ _

lemma decimalFourier_succ (k : ℕ) (a : ℤ) :
    decimalFourier (k + 1) a =
      (digitMask (decimalRoot (k + 1) a) / 10) * decimalFourier k a := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_succ, decimalRoot_succ_pow,
    decimalFourier_eq_blockPolynomial]
  change ((10 : ℂ) ^ (k + 1))⁻¹ *
    (digitMask (decimalRoot (k + 1) a) * blockPolynomial k (decimalRoot k a)) = _
  rw [pow_succ]
  field_simp

@[simp] lemma decimalFourier_zero (a : ℤ) : decimalFourier 0 a = 1 := by
  rw [decimalFourier_eq_blockPolynomial, blockPolynomial_zero]
  norm_num

lemma decimalRoot_periodic (k : ℕ) (a t : ℤ) :
    decimalRoot k (a + t * (10 : ℤ) ^ k) = decimalRoot k a := by
  unfold decimalRoot
  congr 1
  have h : ((10 : ℤ) ^ k : ZMod (10 ^ k)) = 0 := by
    exact_mod_cast ZMod.natCast_self (10 ^ k)
  push_cast
  push_cast at h
  rw [h]
  ring

lemma decimalFourier_periodic (k : ℕ) (a t : ℤ) :
    decimalFourier k (a + t * (10 : ℤ) ^ k) = decimalFourier k a := by
  simp only [decimalFourier_eq_blockPolynomial, decimalRoot_periodic]

lemma decimalFourier_mod (k : ℕ) (a : ℤ) :
    decimalFourier k (a % (10 : ℤ) ^ k) = decimalFourier k a := by
  have h := decimalFourier_periodic k (a % (10 : ℤ) ^ k) (a / (10 : ℤ) ^ k)
  rw [Int.emod_add_ediv_mul] at h
  exact h.symm

lemma decimalFourier_parseval (k : ℕ) :
    (∑ a ∈ Finset.range (10 ^ k), ‖decimalFourier k a‖ ^ 2) = 1 := by
  have h := normalizedDFT_parseval_of_norm_one
    (fun n : ZMod (10 ^ k) => parityChar n.val) (fun n => norm_parityChar n.val)
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, Int.cast_natCast] using h

lemma decimalFourier_inversion (k n : ℕ) :
    truncatedChar k n = ∑ a ∈ Finset.range (10 ^ k),
      decimalFourier k a * ZMod.stdAddChar ((a : ZMod (10 ^ k)) * (n : ZMod (10 ^ k))) := by
  have h := normalizedDFT_inversion (fun n : ZMod (10 ^ k) => parityChar n.val)
    (n : ZMod (10 ^ k))
  rw [sum_zmod_cast] at h
  simpa only [decimalFourier, Int.cast_natCast, truncatedChar, ZMod.val_natCast] using h

end P259


/- Sampling -/

open scoped BigOperators ComplexConjugate

namespace P259
variable [Phase]

/-- Sampling the decimal digit polynomial on a translated root grid. -/
noncomputable def digitSample (R : ℕ) [NeZero R] (z : ℂ) (k : ZMod R) : ℂ :=
  digitMask (z * ZMod.stdAddChar (-k))

lemma stdAddChar_neg_nat_mul {R : ℕ} [NeZero R] (d : ℕ) (k : ZMod R) :
    ZMod.stdAddChar (-((d : ZMod R) * k)) = (ZMod.stdAddChar (-k)) ^ d := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul, mul_neg]

/-- The ten-point discrete transform is exactly the translated mask sample. -/
lemma dft_digitSample (z : ℂ) (k : ZMod 10) :
    ZMod.dft (fun j : ZMod 10 => digitWeight j.val * z ^ j.val) k =
      digitSample 10 z k := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  calc
    (∑ j : ZMod 10, ZMod.stdAddChar (-(j * k)) *
        (digitWeight j.val * z ^ j.val)) =
      ∑ j : ZMod 10, digitWeight j.val *
        (z * ZMod.stdAddChar (-k)) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hc := stdAddChar_neg_nat_mul j.val k
      rw [ZMod.natCast_zmod_val] at hc
      rw [hc, mul_pow]
      ring
    _ = digitSample 10 z k := by
      exact sum_zmod_val 10
        (fun d => digitWeight d * (z * ZMod.stdAddChar (-k)) ^ d)


lemma dft_cubicVector (z : ℂ) (k : ZMod 10) :
    ZMod.dft (cubicVector (Phase.u ^ 6) (Phase.u * Phase.v * z)) k =
      digitSample 10 z k := by
  rw [← dft_digitSample]
  have hv : ∀ j : ZMod 10,
      6 * ((j.val ^ 3 - j.val) / 6) + j.val = j.val ^ 3 := by decide
  apply congrArg (fun f : ZMod 10 → ℂ => ZMod.dft f k)
  funext j
  unfold cubicVector digitWeight
  rw [← pow_mul, mul_pow, mul_pow]
  calc
    _ = Phase.u ^ (6 * ((j.val ^ 3 - j.val) / 6) + j.val) *
         Phase.v ^ j.val * z ^ j.val := by rw [pow_add]; ring
    _ = _ := by rw [hv]

lemma exists_digitSample_contraction :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ ∀ [Phase],
      ∀ r : ℕ, r = 1 ∨ r = 2 ∨ r = 5 →
      ∀ i : ZMod 10, ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ digitCoset r i, ‖digitSample 10 z j‖) / 10 ≤
          ((10 / r : ℕ) : ℝ) ^ η := by
  obtain ⟨η,h0,h1,h⟩ := l1_exponent cubic_nonflat
  refine ⟨η,h0,h1,?_⟩
  intro inst r hr i z hz
  have ht := h r hr i (Phase.u ^ 6) (Phase.u * Phase.v * z)
    (by simp [norm_pow,Phase.hu]) (by simp [norm_mul,Phase.hu,Phase.hv,hz])
  simp_rw [dft_cubicVector] at ht
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 10)).mpr (by rw [mul_comm]; exact ht)
end P259
/- FourierLift -/

open scoped BigOperators ComplexConjugate

namespace P259
variable [Phase]

lemma decimalRoot_lift (k : ℕ) (a j : ℤ) :
    decimalRoot (k + 1) (a + j * (10 : ℤ) ^ k) =
      decimalRoot (k + 1) a * ZMod.stdAddChar (-(j : ZMod 10)) := by
  rw [decimalRoot_eq_exp, decimalRoot_eq_exp,
    show -(j : ZMod 10) = ((-j : ℤ) : ZMod 10) by simp,
    ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma decimalFourier_lift (k : ℕ) (a j : ℤ) :
    decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k) =
      (digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10) / 10) *
        decimalFourier k a := by
  rw [decimalFourier_succ, decimalRoot_lift, decimalFourier_periodic]
  rfl

lemma norm_decimalFourier_lift (k : ℕ) (a j : ℤ) :
    ‖decimalFourier (k + 1) (a + j * (10 : ℤ) ^ k)‖ =
      (‖digitSample 10 (decimalRoot (k + 1) a) (j : ZMod 10)‖ / 10) *
        ‖decimalFourier k a‖ := by
  rw [decimalFourier_lift, norm_mul, norm_div]
  norm_num

end P259


/- FibreArithmetic -/

open scoped BigOperators

namespace P259
variable [Phase]

/-- The lifts that remain in a specified residue class. -/
def decimalLifts (Q M a u : ℕ) : Finset (ZMod 10) :=
  Finset.univ.filter           (fun j => (u + j.val * Q) % M = a % M)

lemma decimalLifts_congr {Q M a u : ℕ} (hM : 0 < M)
    {i j : ZMod 10} (hi : i ∈ decimalLifts Q M a u)
    (hj : j ∈ decimalLifts Q M a u) :
    i.val ≡ j.val [MOD M / M.gcd Q] := by
  have hi' : u + i.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp                 hi).2
  have hj' : u + j.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp                 hj).2
  exact (Nat.ModEq.add_left_cancel' u (hi'.trans hj'.symm)).cancel_right_div_gcd hM

lemma decimalLifts_card_le {Q M a u r : ℕ} (hM : 0 < M)
    (hr : r = M / M.gcd Q) (hr0 : 0 < r) (hr10 : r ∣ 10) :
    (decimalLifts Q M a u).card ≤ 10 / r := by
  have hmap : Set.MapsTo (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) (Finset.range (10 / r)) := by
    intro j hj
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hr0).mpr
    rw [Nat.div_mul_cancel hr10]
    exact j.val_lt
  have hinj : Set.InjOn (fun j : ZMod 10 => j.val / r)
      (decimalLifts Q M a u) := by
    intro i hi j hj hij
    change i.val / r = j.val / r at hij
    have he : i.val % r = j.val % r := by
      rw [hr]
      exact decimalLifts_congr hM hi hj
    have hv : i.val = j.val := by
      calc
        i.val = i.val % r + r * (i.val / r) := (Nat.mod_add_div _ _).symm
        _ = j.val % r + r * (j.val / r) := by rw [he, hij]
        _ = j.val := Nat.mod_add_div _ _
    exact ZMod.val_injective 10 hv
  simpa only [Finset.card_range] using
    Finset.card_le_card_of_injOn (fun j : ZMod 10 => j.val / r) hmap hinj

lemma decimalLifts_empty_of_not_congr {Q M d a u : ℕ} (hdQ : d ∣ Q) (hdM : d ∣ M)
    (hu : u % d ≠ a % d) : decimalLifts Q M a u = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have h' : u + j.val * Q ≡ a [MOD M] := (Finset.mem_filter.mp                 hj).2
  have h : u + j.val * Q ≡ a [MOD d] := h'.of_dvd hdM
  apply hu
  change (u + j.val * Q) % d = a % d at h
  have hm : (j.val * Q) % d = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdQ j.val)
  rwa [Nat.add_mod, hm, add_zero, Nat.mod_mod] at h

lemma gcd_decimal_growth (Q k : ℕ) :
    Q.gcd k ∣ (10 * Q).gcd k ∧ (10 * Q).gcd k ∣ 10 * Q.gcd k := by
  constructor
  · exact Nat.gcd_dvd_gcd_of_dvd_left k (dvd_mul_left Q 10)
  · have h := Nat.gcd_dvd_gcd_of_dvd_right (10 * Q) (dvd_mul_left k 10)
    simpa only [Nat.gcd_mul_left] using h

lemma gcd_decimal_nested (Q k : ℕ) : ((10 * Q).gcd k).gcd Q = Q.gcd k := by
  calc
    ((10 * Q).gcd k).gcd Q = ((10 * Q).gcd Q).gcd k := Nat.gcd_right_comm _ _ _
    _ = Q.gcd k := by rw [Nat.gcd_mul_left_left]

lemma decimal_gcd_ratio {Q k : ℕ} (hQ : 0 < Q) (hk : ¬10 ∣ k) :
    let r := (10 * Q).gcd k / Q.gcd k
    0 < r ∧ r ∣ 10 ∧ (r = 1 ∨ r = 2 ∨ r = 5) ∧
      (10 * Q).gcd k = r * Q.gcd k := by
  dsimp
  have hd : 0 < Q.gcd k := Nat.gcd_pos_of_pos_left k hQ
  have hD : 0 < (10 * Q).gcd k := Nat.gcd_pos_of_pos_left k (by positivity)
  obtain ⟨hg, hg10⟩ := gcd_decimal_growth Q k
  have he := Nat.div_mul_cancel hg
  have hr0 : 0 < (10 * Q).gcd k / Q.gcd k :=
    Nat.div_pos (Nat.le_of_dvd hD hg) hd
  have hr10 : (10 * Q).gcd k / Q.gcd k ∣ 10 := by
    rw [← he] at hg10
    exact Nat.dvd_of_mul_dvd_mul_right hd hg10
  have hrk : (10 * Q).gcd k / Q.gcd k ∣ k :=
    (Nat.div_dvd_of_dvd hg).trans (Nat.gcd_dvd_right _ _)
  have hrne : (10 * Q).gcd k / Q.gcd k ≠ 10 := by
    intro h
    apply hk
    rwa [h] at hrk
  have hrle : (10 * Q).gcd k / Q.gcd k ≤ 10 := Nat.le_of_dvd (by decide) hr10
  have hvalues : (10 * Q).gcd k / Q.gcd k = 1 ∨
      (10 * Q).gcd k / Q.gcd k = 2 ∨ (10 * Q).gcd k / Q.gcd k = 5 := by
    interval_cases h : (10 * Q).gcd k / Q.gcd k <;> norm_num [h] at *
  exact ⟨hr0, hr10, hvalues, he.symm⟩

lemma decimal_gcd_lift_modulus (δ L k : ℕ) :
    (10 ^ δ * ((10 * 10 ^ L).gcd k)).gcd (10 ^ (δ + L)) =
      10 ^ δ * ((10 ^ L).gcd k) := by
  rw [pow_add, Nat.gcd_mul_left, gcd_decimal_nested]

end P259


/- Fibre -/

open scoped BigOperators

namespace P259
variable [Phase]

noncomputable def fourierFibre (k M a : ℕ) : ℝ :=
  ∑ h ∈ Finset.range (10 ^ k), if h % M = a % M then ‖decimalFourier k h‖ else 0

lemma fourierFibre_nonneg (k M a : ℕ) : 0 ≤ fourierFibre k M a := by
  apply Finset.sum_nonneg
  intro h hh
  split_ifs <;> positivity

lemma decimalFourier_nat_mod (k a : ℕ) :
    decimalFourier k ((a % 10 ^ k : ℕ) : ℤ) = decimalFourier k a := by
  have h := decimalFourier_mod k (a : ℤ)
  norm_cast at h ⊢

lemma fourierFibre_base (k a : ℕ) :
    fourierFibre k (10 ^ k) a = ‖decimalFourier k a‖ := by
  unfold fourierFibre
  have hq : 0 < 10 ^ k := by positivity
  rw [Finset.sum_eq_single (a % 10 ^ k)]
  · simp only [Nat.mod_mod, ite_true, decimalFourier_nat_mod]
  · intro h hh hne
    have hh' : h < 10 ^ k := Finset.mem_range.mp                hh
    simp only [Nat.mod_eq_of_lt hh', if_neg hne]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr                (Nat.mod_lt a hq))).elim

lemma fourierFibre_succ (k M a : ℕ) :
    fourierFibre (k + 1) M a =
      ∑ u ∈ Finset.range (10 ^ k), ‖decimalFourier k u‖ *
        ((∑ j ∈ decimalLifts (10 ^ k) M a u,
          ‖digitSample 10 (decimalRoot (k + 1) u) j‖) / 10) := by
  unfold fourierFibre
  rw [pow_succ, sum_blocks, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← sum_zmod_val 10]
  unfold decimalLifts
  rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : (10 ^ k * j.val + u : ℕ) = u + j.val * 10 ^ k := by ring
  rw [hc]
  split_ifs with h
  · have hl := norm_decimalFourier_lift k (u : ℤ) (j.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hl
    push_cast at hl
    push_cast
    rw [hl]
    ring
  · simp

lemma fourierFibre_step {η : ℝ}
    (hη : ∀ r : ℕ, r = 1 ∨ r = 2 ∨ r = 5 →
      ∀ i : ZMod 10, ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ digitCoset r i, ‖digitSample 10 z j‖) / 10 ≤ ((10 / r : ℕ) : ℝ) ^ η)
    (k M d r a : ℕ) (hM : 0 < M) (hdQ : d ∣ 10 ^ k) (hdM : d ∣ M)
    (hr : r = M / M.gcd (10 ^ k)) (hr0 : 0 < r) (hr10 : r ∣ 10)
    (hR2 : 2 ≤ 10 / r) (hR10 : 10 / r ≤ 10) :
    fourierFibre (k + 1) M a ≤ ((10 / r : ℕ) : ℝ) ^ η * fourierFibre k d a := by
  rw [fourierFibre_succ]
  unfold fourierFibre
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  by_cases hcong : u % d = a % d
  · rw [if_pos hcong]
    have hrvals : r = 1 ∨ r = 2 ∨ r = 5 := by
      have hle := Nat.le_of_dvd (by decide : 0 < (10 : ℕ)) hr10
      have hp : ∀ t : Fin 11, 0 < t.val → t.val ∣ 10 → 2 ≤ 10 / t.val →
          t.val = 1 ∨ t.val = 2 ∨ t.val = 5 := by decide
      exact hp ⟨r, by omega⟩ hr0 hr10 hR2
    have hb : (∑ j ∈ decimalLifts (10 ^ k) M a u,
        ‖digitSample 10 (decimalRoot (k + 1) u) j‖) / 10 ≤ ((10 / r : ℕ) : ℝ) ^ η := by
      by_cases hne : (decimalLifts (10 ^ k) M a u).Nonempty
      · obtain ⟨i, hi⟩ := hne
        have hsub : decimalLifts (10 ^ k) M a u ⊆ digitCoset r i := by
          intro j hj
          apply mem_filter.mpr
          refine ⟨mem_univ _, ?_⟩
          rw [hr]
          exact decimalLifts_congr hM hj hi
        refine le_trans ?_ (hη r hrvals i (decimalRoot (k+1) u) (norm_decimalRoot (k+1) u))
        exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => norm_nonneg _)) (by norm_num)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, zero_div]
        positivity
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)
  · rw [if_neg hcong, mul_zero,
      decimalLifts_empty_of_not_congr hdQ hdM hcong]
    simp

/-- Composite-base fiber induction, keeping the gcd visible until the endpoint. -/
lemma fourierFibre_gcd_bound {η : ℝ}
    (hη : ∀ r : ℕ, r = 1 ∨ r = 2 ∨ r = 5 →
      ∀ i : ZMod 10, ∀ z : ℂ, ‖z‖ = 1 →
        (∑ j ∈ digitCoset r i, ‖digitSample 10 z j‖) / 10 ≤ ((10 / r : ℕ) : ℝ) ^ η)
    (δ L k a : ℕ) (hk : ¬10 ∣ k) :
    fourierFibre (δ + L) (10 ^ δ * (10 ^ L).gcd k) a ≤
      ((10 : ℝ) ^ L / ((10 ^ L).gcd k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  induction L with
  | zero => simp [fourierFibre_base]
  | succ L ih =>
    let d := (10 ^ L).gcd k
    let D := (10 * 10 ^ L).gcd k
    let r := D / d
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left k (by positivity)
    have hD0 : 0 < D := Nat.gcd_pos_of_pos_left k (by positivity)
    obtain ⟨hr0, hr10, hrvals, hDr⟩ := decimal_gcd_ratio (Q := 10 ^ L) (k := k)
      (by positivity) hk
    change 0 < r at hr0
    change r ∣ 10 at hr10
    change r = 1 ∨ r = 2 ∨ r = 5 at hrvals
    change D = r * d at hDr
    have hR2 : 2 ≤ 10 / r := by rcases hrvals with h | h | h <;> rw [h] <;> decide
    have hR10 : 10 / r ≤ 10 := Nat.div_le_self _ _
    have hM : 0 < 10 ^ δ * D := Nat.mul_pos (by positivity) hD0
    have hdQ : 10 ^ δ * d ∣ 10 ^ (δ + L) := by
      rw [pow_add]
      exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)
    have hdM : 10 ^ δ * d ∣ 10 ^ δ * D :=
      Nat.mul_dvd_mul_left _ (gcd_decimal_growth (10 ^ L) k).1
    have hratio : r = (10 ^ δ * D) / (10 ^ δ * D).gcd (10 ^ (δ + L)) := by
      rw [decimal_gcd_lift_modulus]
      exact (Nat.mul_div_mul_left _ _ (by positivity : 0 < 10 ^ δ)).symm
    have hs := fourierFibre_step hη (δ + L) (10 ^ δ * D) (10 ^ δ * d) r a
      hM hdQ hdM hratio hr0 hr10 hR2 hR10
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hRcast : ((10 / r : ℕ) : ℝ) = 10 / (r : ℝ) := by
      exact Nat.cast_div hr10 hrR
    have hprod : ((10 / r : ℕ) : ℝ) * ((10 : ℝ) ^ L / (d : ℝ)) =
        (10 : ℝ) ^ (L + 1) / (D : ℝ) := by
      rw [hRcast, hDr, Nat.cast_mul, pow_succ]
      field_simp
    have he : ((10 / r : ℕ) : ℝ) ^ η *
        (((10 : ℝ) ^ L / (d : ℝ)) ^ η * ‖decimalFourier δ a‖) =
        ((10 : ℝ) ^ (L + 1) / (D : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), hprod]
    have hb := hs.trans (mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (by positivity) _))
    rw [he] at hb
    simpa only [Nat.add_assoc, pow_succ', d, D] using hb


lemma exists_fourierFibre_bound :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ [Phase],
      ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
        fourierFibre (δ + L) (k * 10 ^ δ) a ≤
          ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖ := by
  obtain ⟨η, hη0, hηhalf, hη⟩ := exists_digitSample_contraction
  refine ⟨η, hη0, hηhalf, ?_⟩
  intro inst δ L k a hk hk10
  have h := fourierFibre_gcd_bound hη δ L k a hk10
  rwa [Nat.gcd_eq_right hk, Nat.mul_comm (10 ^ δ) k] at h
end P259
/- FourierEstimates -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma decimal_normalization (c : ℝ) (L : ℕ) :
    ((10 : ℝ) ^ L)⁻¹ * (10 * (10 : ℝ) ^ ((1 - c) * L)) =
      10 * (10 : ℝ) ^ (-c * L) := by
  have hp : ((10 : ℝ) ^ ((1 - c) * L)) / (10 : ℝ) ^ L =
      (10 : ℝ) ^ (-c * L) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  calc
    _ = 10 * ((10 : ℝ) ^ ((1 - c) * L) / (10 : ℝ) ^ L) := by ring
    _ = _ := by rw [hp]

lemma norm_decimalFourier_of_block_bound {c : ℝ}
    (h : ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
      ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1 - c) * L))
    (L : ℕ) (a : ℤ) :
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L) := by
  rw [decimalFourier_eq_blockPolynomial, norm_mul, norm_inv, norm_pow]
  norm_num only [Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (h L _ (norm_decimalRoot _ _)) (by positivity)).trans_eq
    (decimal_normalization c L)

/-- An optimized integer split of the weighted kernel uses only a ceiling. -/
lemma weighted_cyclicKernel_saving {M X : ℝ} (hM : 0 ≤ M) (hX : 1 ≤ X)
    {Q A : ℕ} (hQ : 0 < Q) (hA : A.Coprime Q) (w : ℕ → ℝ)
    (hw0 : M ≤ Q) (hw : ∀ t < Q, 0 ≤ w t)
    (hwX : ∀ t < Q, w t ≤ 100 / X ^ 2)
    (hwsum : ∑ t ∈ Finset.range Q, w t ≤ 1) :
    (∑ t ∈ Finset.range Q, w t * cyclicKernel M Q (A * t)) ≤
      401 * Q / X := by
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  let B : ℕ := ⌈X⌉₊
  have hB : 0 < B := Nat.ceil_pos.mpr hXpos
  have hXB : X ≤ (B : ℝ) := Nat.le_ceil X
  have hBX : (B : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one hXpos.le
    change (B : ℝ) < X + 1 at h
    linarith
  have h := weighted_cyclicKernel_unit_bound hM (by positivity : 0 ≤ 100 / X ^ 2)
    hQ hB hA w hw0 hw hwX hwsum
  have hnear : 2 * (100 / X ^ 2) * (Q : ℝ) * (B : ℝ) ≤ 400 * Q / X := by
    calc
      _ ≤ 2 * (100 / X ^ 2) * (Q : ℝ) * (2 * X) :=
        mul_le_mul_of_nonneg_left hBX (by positivity)
      _ = _ := by field_simp; ring
  have hfar : (Q : ℝ) / B ≤ (Q : ℝ) / X :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg Q) hXpos hXB
  exact (h.trans (add_le_add hnear hfar)).trans_eq (by ring)

lemma decimalFourier_weighted_kernel_bound {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hF : ∀ (L : ℕ) (a : ℤ),
      ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L))
    {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) (hw0 : M ≤ (10 ^ L : ℕ)) :
    (∑ a ∈ Finset.range (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) := by
  let X : ℝ := (10 : ℝ) ^ (c * L)
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (mul_nonneg hc (Nat.cast_nonneg L))
  have hscale : (10 : ℝ) ^ (-c * L) = 1 / X := by
    dsimp [X]
    rw [show -c * (L : ℝ) = -(c * L) by ring, Real.rpow_neg (by norm_num), one_div]
  have hwX (t : ℕ) (ht : t < 10 ^ L) :
      ‖decimalFourier L t‖ ^ 2 ≤ 100 / X ^ 2 := by
    have h := hF L t
    rw [hscale] at h
    have hs := sq_le_sq₀ (norm_nonneg (decimalFourier L t))
      (by positivity : 0 ≤ 10 * (1 / X))
    have hsq := hs.mpr h
    calc
      _ ≤ (10 * (1 / X)) ^ 2 := hsq
      _ = _ := by ring
  have h := weighted_cyclicKernel_saving hM hX (by positivity) hA
    (fun t => ‖decimalFourier L t‖ ^ 2) hw0 (fun t ht => sq_nonneg _) hwX
    (decimalFourier_parseval L).le
  have he : ((10 : ℝ) ^ L) / X = (10 : ℝ) ^ ((1 - c) * L) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  push_cast at h
  calc
    _ ≤ 401 * (10 : ℝ) ^ L / X := h
    _ = 401 * ((10 : ℝ) ^ L / X) := by ring
    _ = _ := by rw [he]

end P259

namespace P259
variable [Phase]

def revFourier (l : ℕ) (a : ℤ) : ℂ := conj (decimalFourier l (-a))

lemma revFourier_inversion (k n : ℕ) :
    conj (truncatedChar k n) = ∑ a ∈ Finset.range (10 ^ k),
      revFourier k a * ZMod.stdAddChar ((a : ZMod (10 ^ k)) * (n : ZMod (10 ^ k))) := by
  have h := normalizedDFT_inversion (fun n : ZMod (10 ^ k) => conj (parityChar n.val))
    (n : ZMod (10 ^ k))
  rw [sum_zmod_cast] at h
  simpa only [revFourier, decimalFourier, Int.cast_natCast, Int.cast_neg, truncatedChar,
    ZMod.val_natCast, normalizedDFT, dft_conj, map_mul, map_inv₀, map_natCast] using h
end P259

end

/- TypeII -/
open Finset Filter
open scoped ComplexConjugate
noncomputable section
namespace P259
variable [Phase]

theorem carry_cancellation (k a b : ℕ) (h : a / 10 ^ k = b / 10 ^ k) :
    parityChar a * conj (parityChar b) = truncatedChar k a * conj (truncatedChar k b) := by
  rw [parityChar_split k a, parityChar_split k b, h, map_mul]
  have hu : parityChar (b / 10 ^ k) * conj (parityChar (b / 10 ^ k)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_parityChar]
    simp
  calc
    _ = truncatedChar k a * conj (truncatedChar k b) *
       (parityChar (b / 10 ^ k) * conj (parityChar (b / 10 ^ k))) := by ring
    _ = _ := by rw [hu, mul_one]

theorem quotient_add_of_no_carry (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    (a + h) / 10 ^ k = a / 10 ^ k := by
  have hlt : h < 10 ^ k := by omega
  have hm : a % 10 ^ k + h % 10 ^ k < 10 ^ k := by
    simpa only [Nat.mod_eq_of_lt hlt] using hh
  rw [Nat.add_div_eq_of_add_mod_lt hm, Nat.div_eq_of_lt hlt, add_zero]

theorem carry_cancellation_add (k a h : ℕ) (hh : a % 10 ^ k + h < 10 ^ k) :
    parityChar (a + h) * conj (parityChar a) =
      truncatedChar k (a + h) * conj (truncatedChar k a) := by
  exact carry_cancellation k (a + h) a (quotient_add_of_no_carry k a h hh)

theorem carry_cancellation_mul (k m n h : ℕ)
    (hh : (m * n) % 10 ^ k + m * h < 10 ^ k) :
    parityChar (m * (n + h)) * conj (parityChar (m * n)) =
      truncatedChar k (m * (n + h)) * conj (truncatedChar k (m * n)) := by
  simpa only [Nat.mul_add] using carry_cancellation_add k (m * n) (m * h) hh
/-- A finite prime threshold absorbs every exponent factor at large primes. -/
lemma exists_rpow_prime_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  refine ⟨M, ?_⟩
  intro p hp
  have hMp : (M : ℝ) ≤ p := by exact_mod_cast hp
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    (hM.trans hMp) hε.le
  simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.ne'] using hle

lemma prime_power_exponent_bound {ε A : ℝ} (hε : 0 < ε)
    (hA : 1 ≤ A) (hsmall : ∀ k : ℕ, (k + 1 : ℝ) ≤ A * ((2 : ℝ) ^ ε) ^ k)
    (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ k := by
  by_cases hpm : p < M
  · rw [if_pos hpm]
    apply (hsmall k).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) _ k
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
  · rw [if_neg hpm, one_mul]
    calc
      (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).succ_le
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) (hM p (by omega)) k

lemma prod_small_prime_constants_le (n M : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    (∏ p ∈ n.primeFactors, if p < M then A else 1) ≤ A ^ M := by
  have hcard : (n.primeFactors.filter (fun p => p < M)).card ≤ M := by
    calc
      _ ≤ (Finset.range M).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr                (Finset.mem_filter.mp                 hp).2)
      _ = M := Finset.card_range M
  calc
    (∏ p ∈ n.primeFactors, if p < M then A else 1) =
        A ^ (n.primeFactors.filter (fun p => p < M)).card := by
      rw [Finset.prod_ite]
      simp
    _ ≤ A ^ M := pow_le_pow_right₀ hA hcard

lemma prod_prime_factor_rpow (n : ℕ) (hn : n ≠ 0) (ε : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
  have hterm (p : ℕ) : ((p : ℝ) ^ ε) ^ n.factorization p =
      ((p : ℝ) ^ n.factorization p) ^ ε := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      mul_comm ε (n.factorization p : ℝ), Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  simp_rw [hterm]
  rw [Real.finsetProd_rpow _ _ (by intro p hp; positivity)]
  congr 1
  exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The elementary subpower divisor bound, valid with an arbitrary positive exponent. -/
lemma exists_card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨A, hA, hsmall⟩ := exists_successor_le_geometric
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  obtain ⟨M, hM⟩ := exists_rpow_prime_threshold hε
  refine ⟨A ^ M, pow_pos (by linarith) _, ?_⟩
  intro n hn
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1 : ℝ) ≤
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
    prime_power_exponent_bound hε hA hsmall M hM (Nat.prime_of_mem_primeFactors hp) _
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
      rw [Nat.card_divisors hn.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < M then A else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
      exact Finset.prod_le_prod (fun p hp => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, if p < M then A else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, prod_prime_factor_rpow n hn.ne']
    _ ≤ A ^ M * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right (prod_small_prime_constants_le n M A hA)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)

end P259


/- DivisorExtra -/

open scoped BigOperators

namespace P259
variable [Phase]

end P259


/- DecimalDivisors -/

open scoped BigOperators

namespace P259
variable [Phase]

/-- After removing complete decimal factors, a divisor of a decimal power has one prime base. -/
lemma decimal_divisor_is_prime_power_divisor (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ∣ 2 ^ L ∨ k ∣ 5 ^ L := by
  have hprod : k ∣ 2 ^ L * 5 ^ L := by
    simpa only [← mul_pow, show (2 : ℕ) * 5 = 10 by decide] using hk
  by_cases h2 : 2 ∣ k
  · have h5 : ¬ 5 ∣ k := by
      intro h
      exact h10 ((by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h)
    exact Or.inl (((by decide : Nat.Prime 5).coprime_pow_of_not_dvd h5).dvd_of_dvd_mul_right hprod)
  · exact Or.inr ((Nat.prime_two.coprime_pow_of_not_dvd             h2).dvd_of_dvd_mul_left hprod)

lemma decimal_divisor_le_five_pow (L k : ℕ)
    (hk : k ∣ 10 ^ L) (h10 : ¬ 10 ∣ k) : k ≤ 5 ^ L := by
  rcases decimal_divisor_is_prime_power_divisor L k hk h10 with h2 | h5
  · exact (Nat.le_of_dvd (by positivity) h2).trans (Nat.pow_le_pow_left (by decide) L)
  · exact Nat.le_of_dvd (by positivity) h5

/-- The unbalanced divisors of 10^L: powers of two or powers of five. -/
def unbalancedDecimalDivisors (L : ℕ) : Finset ℕ :=
  (10 ^ L).divisors.filter (fun k => ¬ 10 ∣ k)

lemma mem_unbalancedDecimalDivisors {L k : ℕ} :
    k ∈ unbalancedDecimalDivisors L ↔ k ∣ 10 ^ L ∧ ¬ 10 ∣ k := by
  constructor
  · intro h
    obtain ⟨hdiv, h10⟩ := Finset.mem_filter.mp                 h
    exact ⟨(Nat.mem_divisors.mp                hdiv).1, h10⟩
  · rintro ⟨hdiv, h10⟩
    exact Finset.mem_filter.mpr                 ⟨Nat.mem_divisors.mpr                ⟨hdiv, by positivity⟩, h10⟩

lemma unbalancedDecimalDivisors_subset (L : ℕ) :
    unbalancedDecimalDivisors L ⊆ (2 ^ L).divisors ∪ (5 ^ L).divisors := by
  intro k hk
  obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
  rcases decimal_divisor_is_prime_power_divisor L k hd h10 with h2 | h5
  · exact Finset.mem_union.mpr                (Or.inl (Nat.mem_divisors.mpr                ⟨h2, by positivity⟩))
  · exact Finset.mem_union.mpr                (Or.inr (Nat.mem_divisors.mpr                ⟨h5, by positivity⟩))

lemma card_unbalancedDecimalDivisors_le (L : ℕ) :
    (unbalancedDecimalDivisors L).card ≤ 2 * (L + 1) := by
  have h := (Finset.card_le_card (unbalancedDecimalDivisors_subset L)).trans
    (Finset.card_union_le (2 ^ L).divisors (5 ^ L).divisors)
  rw [Nat.divisors_prime_pow Nat.prime_two L,
    Nat.divisors_prime_pow (by decide : Nat.Prime 5) L] at h
  simp only [Finset.card_map, Finset.card_range] at h
  omega

lemma sum_unbalancedDecimalDivisors_rpow_le (L : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ α) ≤
      2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α := by
  have hpoint (k : ℕ) (hk : k ∈ unbalancedDecimalDivisors L) :
      (k : ℝ) ^ α ≤ ((5 : ℝ) ^ L) ^ α := by
    obtain ⟨hd, h10⟩ := mem_unbalancedDecimalDivisors.mp hk
    apply Real.rpow_le_rpow (Nat.cast_nonneg k) _ hα
    exact_mod_cast decimal_divisor_le_five_pow L k hd h10
  calc
    _ ≤ ∑ _k ∈ unbalancedDecimalDivisors L, ((5 : ℝ) ^ L) ^ α :=
      Finset.sum_le_sum hpoint
    _ = ((unbalancedDecimalDivisors L).card : ℝ) * ((5 : ℝ) ^ L) ^ α := by simp
    _ ≤ 2 * (L + 1 : ℝ) * ((5 : ℝ) ^ L) ^ α :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_unbalancedDecimalDivisors_le L)
        (Real.rpow_nonneg (by positivity) _)

lemma sum_unbalancedDecimalDivisors_fourier_weight (L : ℕ) (η : ℝ) (hη : η ≤ 1 / 2) :
    (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L) := by
  have h := sum_unbalancedDecimalDivisors_rpow_le L (1 - 2 * η) (by linarith)
  simpa only [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5), mul_comm (L : ℝ)] using h

end P259


/- DecimalDivisorsExtra -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma five_rpow_le_ten_rpow_saving (L : ℕ) (α c : ℝ)
    (hα : 0 ≤ α) (hc : c ≤ α / 8) :
    (5 : ℝ) ^ (α * L) ≤ (10 : ℝ) ^ ((α - 2 * c) * L) := by
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hbase : (5 : ℝ) ^ (4 : ℕ) ≤ (10 : ℝ) ^ (3 : ℕ) := by norm_num
  have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ (4 : ℕ))
    hbase (by positivity : 0 ≤ α * L / 4)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 5),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10)] at h
  norm_num only [Nat.cast_ofNat] at h
  have he : (4 : ℝ) * (α * L / 4) = α * L := by ring
  rw [he] at h
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
  have hdiff : 0 ≤ (α - 8 * c) * L := mul_nonneg (by linarith) hL
  nlinarith only [hdiff]

/-- The one-prime divisor weights produce the exponential saving used in Type II. -/
lemma weighted_unbalancedDecimalDivisors_saving (δ L : ℕ) (η c : ℝ)
    (hη : η ≤ 1 / 2) (hc : c ≤ (1 - 2 * η) / 8) :
    (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (∑ k ∈ unbalancedDecimalDivisors L, (k : ℝ) ^ (1 - 2 * η)) ≤
      2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
  have hsum := sum_unbalancedDecimalDivisors_fourier_weight L η hη
  have hfive := five_rpow_le_ten_rpow_saving L (1 - 2 * η) c (by linarith) hc
  calc
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (5 : ℝ) ^ ((1 - 2 * η) * L)) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) *
        (2 * (L + 1 : ℝ) * (10 : ℝ) ^ (((1 - 2 * η) - 2 * c) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact mul_le_mul_of_nonneg_left hfive (by positivity)
    _ = 2 * (L + 1 : ℝ) * (10 : ℝ) ^ ((δ : ℝ) + L - 2 * c * L) := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
      congr 2
      ring

end P259


/- Carry -/

open scoped BigOperators

namespace P259
variable [Phase]

/-- Final residue positions of a block, including the harmless closed endpoint. -/
def carryTail (Q B : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun a => Q ≤ a + B)

lemma carryTail_eq_Ico {Q B : ℕ} (hB : B ≤ Q) :
    carryTail Q B = Finset.Ico (Q - B) Q := by
  ext a
  simp only [carryTail, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

lemma card_carryTail {Q B : ℕ} (hB : B ≤ Q) :
    (carryTail Q B).card = B := by
  rw [carryTail_eq_Ico hB, Nat.card_Ico]
  omega

/-- A completely explicit count of all possible carry products in a prefix. -/
lemma card_mod_carry_prefix (X Q B : ℕ) (hQ : 0 < Q) (hB : B ≤ Q) :
    ((Finset.range (X + 1)).filter (fun a => Q ≤ a % Q + B)).card ≤
      (X / Q + 1) * B := by
  let s := (Finset.range (X + 1)).filter (fun a => Q ≤ a % Q + B)
  let t := (Finset.range (X / Q + 1)).product (carryTail Q B)
  have hc : s.card ≤ t.card := by
    apply Finset.card_le_card_of_injOn (fun a => (a / Q, a % Q))
    · intro a ha
      obtain ⟨haX, hcarry⟩ := Finset.mem_filter.mp                 ha
      have haX' : a ≤ X := Nat.lt_succ_iff.mp               (Finset.mem_range.mp                haX)
      have hdiv : a / Q ≤ X / Q := Nat.div_le_div_right haX'
      change (a / Q, a % Q) ∈ (Finset.range (X / Q + 1)).product (carryTail Q B)
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr                (by omega), ?_⟩
      exact Finset.mem_filter.mpr                 ⟨Finset.mem_range.mpr                (Nat.mod_lt a hQ), hcarry⟩
    · intro a ha b hb hab
      have hd := congrArg Prod.fst hab
      have hm := congrArg Prod.snd hab
      have hda := Nat.mod_add_div a Q
      have hdb := Nat.mod_add_div b Q
      dsimp at hd hm
      rw [hd, hm] at hda
      omega
  change s.card ≤ ((Finset.range (X / Q + 1)).product (carryTail Q B)).card at hc
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, card_carryTail hB] at hc
  exact hc

lemma card_divisorsAntidiagonal (a : ℕ) :
    a.divisorsAntidiagonal.card = a.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- Counting product representations costs precisely the divisor function. -/
lemma card_pairs_le_sum_divisors (P : Finset (ℕ × ℕ)) (A : Finset ℕ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0) :
    P.card ≤ ∑ a ∈ A, a.divisors.card := by
  let f : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun x => ⟨x.1 * x.2, x⟩
  have hc : P.card ≤ (A.sigma Nat.divisorsAntidiagonal).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_sigma.mpr                ⟨(hP x hx).1,
        Nat.mem_divisorsAntidiagonal.mpr                            ⟨rfl, (hP x hx).2⟩⟩
    · intro x hx y hy hxy
      exact congrArg Sigma.snd hxy
  simpa only [Finset.card_sigma, card_divisorsAntidiagonal] using hc

lemma card_pairs_le_real_card_mul (P : Finset (ℕ × ℕ)) (A : Finset ℕ) (D : ℝ)
    (hP : ∀ x ∈ P, x.1 * x.2 ∈ A ∧ x.1 * x.2 ≠ 0)
    (hD : ∀ a ∈ A, (a.divisors.card : ℝ) ≤ D) :
    (P.card : ℝ) ≤ (A.card : ℝ) * D := by
  have hc : (P.card : ℝ) ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := by
    exact_mod_cast card_pairs_le_sum_divisors P A hP
  calc
    _ ≤ ∑ a ∈ A, (a.divisors.card : ℝ) := hc
    _ ≤ ∑ a ∈ A, D := Finset.sum_le_sum hD
    _ = (A.card : ℝ) * D := by simp

def badCarryProducts (μ ν ρ : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ (μ + ν) + 1)).filter
    (fun a => 0 < a ∧ 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ))

def badCarryPairs (μ ν ρ r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν))).filter
    (fun x => 10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)

lemma carry_shift_lt_width {μ ρ m r : ℕ} (hm : m ≤ 10 ^ μ) (hr : r < 10 ^ ρ) :
    m * r < 10 ^ (μ + ρ) := by
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right r hm)
    (Nat.mul_lt_mul_of_pos_left hr (by positivity))

lemma badCarryPairs_product_mem {μ ν ρ r : ℕ} (hr : r < 10 ^ ρ)
    {x : ℕ × ℕ} (hx : x ∈ badCarryPairs μ ν ρ r) :
    x.1 * x.2 ∈ badCarryProducts μ ν ρ ∧ x.1 * x.2 ≠ 0 := by
  obtain ⟨hxbox, hcarry⟩ := Finset.mem_filter.mp                 hx
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp                  hxbox
  obtain ⟨hm0, hmle⟩ := Finset.mem_Icc.mp              hm
  obtain ⟨hn0, hnle⟩ := Finset.mem_Icc.mp              hn
  have hpos : 0 < x.1 * x.2 := Nat.mul_pos (by omega) (by omega)
  have hbound : x.1 * x.2 ≤ 10 ^ (μ + ν) := by
    rw [pow_add]
    exact Nat.mul_le_mul hmle hnle
  have hshift := carry_shift_lt_width hmle hr
  refine ⟨?_, hpos.ne'⟩
  simp only [badCarryProducts, Finset.mem_filter, Finset.mem_range]
  omega

lemma card_badCarryProducts {μ ν ρ : ℕ} (hρ : 2 * ρ ≤ ν) :
    (badCarryProducts μ ν ρ).card ≤ 2 * 10 ^ (μ + ν - ρ) := by
  have hB : 10 ^ (μ + ρ) ≤ 10 ^ (μ + 2 * ρ) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsub : badCarryProducts μ ν ρ ⊆
      (Finset.range (10 ^ (μ + ν) + 1)).filter
        (fun a => 10 ^ (μ + 2 * ρ) ≤ a % 10 ^ (μ + 2 * ρ) + 10 ^ (μ + ρ)) := by
    intro a ha
    obtain ⟨ha, _, hc⟩ := Finset.mem_filter.mp                 ha
    exact Finset.mem_filter.mpr                 ⟨ha, hc⟩
  have hc := (Finset.card_le_card hsub).trans
    (card_mod_carry_prefix (10 ^ (μ + ν)) (10 ^ (μ + 2 * ρ))
      (10 ^ (μ + ρ)) (by positivity) hB)
  have hdiv : 10 ^ (μ + ν) / 10 ^ (μ + 2 * ρ) = 10 ^ (ν - 2 * ρ) := by
    rw [show μ + ν = (ν - 2 * ρ) + (μ + 2 * ρ) by omega, pow_add]
    exact Nat.mul_div_left _ (by positivity)
  rw [hdiv] at hc
  have hp : 1 ≤ 10 ^ (ν - 2 * ρ) := Nat.one_le_pow _ _ (by decide)
  have he : 10 ^ (ν - 2 * ρ) * 10 ^ (μ + ρ) = 10 ^ (μ + ν - ρ) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ (10 ^ (ν - 2 * ρ) + 1) * 10 ^ (μ + ρ) := hc
    _ ≤ (2 * 10 ^ (ν - 2 * ρ)) * 10 ^ (μ + ρ) := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 * 10 ^ (μ + ν - ρ) := by rw [Nat.mul_assoc, he]

lemma card_badCarryPairs_le {μ ν ρ r : ℕ} (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    ((badCarryPairs μ ν ρ r).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have hc := card_pairs_le_real_card_mul (badCarryPairs μ ν ρ r)
    (badCarryProducts μ ν ρ) D (fun x hx => badCarryPairs_product_mem hr hx)
    (by
      intro a ha
      obtain ⟨ha, ha0, _⟩ := Finset.mem_filter.mp                 ha
      apply hD a ha0
      exact Nat.lt_succ_iff.mp               (Finset.mem_range.mp                ha))
  have hcard : ((badCarryProducts μ ν ρ).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) := by
    exact_mod_cast card_badCarryProducts hρ
  exact hc.trans (mul_le_mul_of_nonneg_right hcard hD0)


/-- The discrepancy created by truncating a positive-shift product correlation. -/
def carryError (k r : ℕ) (x : ℕ × ℕ) : ℂ :=
  parityChar (x.1 * (x.2 + r)) * conj (parityChar (x.1 * x.2)) -
    truncatedChar k (x.1 * (x.2 + r)) * conj (truncatedChar k (x.1 * x.2))

lemma carryError_eq_zero {k r : ℕ} {x : ℕ × ℕ}
    (h : (x.1 * x.2) % 10 ^ k + x.1 * r < 10 ^ k) : carryError k r x = 0 := by
  unfold carryError
  rw [carry_cancellation_mul k x.1 x.2 r h, sub_self]

lemma norm_carryError_le_two (k r : ℕ) (x : ℕ × ℕ) : ‖carryError k r x‖ ≤ 2 := by
  unfold carryError
  calc
    _ ≤ ‖parityChar (x.1 * (x.2 + r)) * conj (parityChar (x.1 * x.2))‖ +
        ‖truncatedChar k (x.1 * (x.2 + r)) * conj (truncatedChar k (x.1 * x.2))‖ :=
      norm_sub_le _ _
    _ = 2 := by norm_num [norm_mul]

lemma sum_norm_carryError_le (μ ν ρ r : ℕ) (P : Finset (ℕ × ℕ))
    (hP : P ⊆ (Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν))) :
    (∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  let B := P.filter (fun x =>
    10 ^ (μ + 2 * ρ) ≤ (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r)
  have heq : (∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖) =
      ∑ x ∈ P, ‖carryError (μ + 2 * ρ) r x‖ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxb
    have hlt : (x.1 * x.2) % 10 ^ (μ + 2 * ρ) + x.1 * r < 10 ^ (μ + 2 * ρ) := by
      by_contra h
      exact hxb (Finset.mem_filter.mpr                 ⟨hx, by omega⟩)
    rw [carryError_eq_zero hlt, norm_zero]
  have hsub : B ⊆ badCarryPairs μ ν ρ r := by
    intro x hx
    obtain ⟨hxP, hc⟩ := Finset.mem_filter.mp                 hx
    exact Finset.mem_filter.mpr                 ⟨hP hxP, hc⟩
  have hcard : (B.card : ℝ) ≤ (badCarryPairs μ ν ρ r).card := by
    exact_mod_cast Finset.card_le_card hsub
  calc
    _ = ∑ x ∈ B, ‖carryError (μ + 2 * ρ) r x‖ := heq.symm
    _ ≤ ∑ x ∈ B, (2 : ℝ) := Finset.sum_le_sum (fun x hx => norm_carryError_le_two _ _ _)
    _ = (B.card : ℝ) * 2 := by simp
    _ ≤ 2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by linarith

lemma sum_correlation_carry_error_le (μ ν ρ r : ℕ) (s t : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (10 ^ μ)) (ht : t ⊆ Finset.Icc 1 (10 ^ ν)) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      2 * ((badCarryPairs μ ν ρ r).card : ℝ) := by
  have hP : s.product t ⊆ (Finset.Icc 1 (10 ^ μ)).product (Finset.Icc 1 (10 ^ ν)) := by
    intro x hx
    obtain ⟨hxs, hxt⟩ := Finset.mem_product.mp                  hx
    exact Finset.mem_product.mpr                  ⟨hs hxs, ht hxt⟩
  calc
    _ ≤ ∑ n ∈ t, ∑ m ∈ s, ‖carryError (μ + 2 * ρ) r (m, n)‖ := by
      exact Finset.sum_le_sum (fun n hn => norm_sum_le _ _)
    _ = ∑ x ∈ s.product t, ‖carryError (μ + 2 * ρ) r x‖ := by
      rw [Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
    _ ≤ _ := sum_norm_carryError_le μ ν ρ r (s.product t) hP

lemma sum_correlation_carry_error_le_divisor_bound {μ ν ρ r : ℕ}
    (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ) (s t : Finset ℕ)
    (hs : s ⊆ Finset.Icc 1 (10 ^ μ)) (ht : t ⊆ Finset.Icc 1 (10 ^ ν))
    {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      4 * (10 : ℝ) ^ (μ + ν - ρ) * D := by
  have h1 := sum_correlation_carry_error_le μ ν ρ r s t hs ht
  have h2 := card_badCarryPairs_le hρ hr hD0 hD
  linarith

end P259


/- CarryEstimates -/

open scoped BigOperators

namespace P259
variable [Phase]

/-- The elementary divisor estimate gives a uniform power-saving carry error. -/
lemma exists_carry_error_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Phase], ∀ μ ν ρ r : ℕ, 2 * ρ ≤ ν → r < 10 ^ ρ →
      ∀ s t : Finset ℕ, s ⊆ Finset.Icc 1 (10 ^ μ) → t ⊆ Finset.Icc 1 (10 ^ ν) →
        (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
          C * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨C, hC, hdiv⟩ := exists_card_divisors_le_rpow hε
  refine ⟨4 * C, by positivity, ?_⟩
  intro inst μ ν ρ r hρ hr s t hs ht
  let D : ℝ := C * ((10 : ℝ) ^ (μ + ν)) ^ ε
  have hD : ∀ a : ℕ, 0 < a → a ≤ 10 ^ (μ + ν) → (a.divisors.card : ℝ) ≤ D := by
    intro a ha hax
    refine (hdiv a ha).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (Nat.cast_nonneg a) _ hε.le
    exact_mod_cast hax
  have h := sum_correlation_carry_error_le_divisor_bound hρ hr s t hs ht
    (by dsimp [D]; positivity) hD
  have hρS : ρ ≤ μ + ν := by omega
  have he : 4 * (10 : ℝ) ^ (μ + ν - ρ) * D =
      (4 * C) * (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    dsimp [D]
    rw [← Real.rpow_natCast_mul (by norm_num)]
    rw [← Real.rpow_natCast (10 : ℝ) (μ + ν - ρ)]
    rw [Nat.cast_sub hρS]
    calc
      _ = (4 * C) * ((10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) - ρ) *
          (10 : ℝ) ^ (((μ + ν : ℕ) : ℝ) * ε)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 2
        ring
  exact h.trans_eq he

end P259


/- VanDerCorput -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259
variable [Phase]

noncomputable def vdcCorrelation {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (h : ZMod Q) : ℂ := ∑ x, a (x + h) * conj (a x)

noncomputable def vdcAverage {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ)
    (R : ℕ) (x : ZMod Q) : ℂ := ∑ r ∈ range R, a (x + r)

lemma vdc_sum_translation {Q : ℕ} [NeZero Q] {V : Type*} [AddCommMonoid V]
    (f : ZMod Q → V) (h : ZMod Q) : (∑ x, f (x + h)) = ∑ x, f x := by
  exact Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => rfl)

lemma vdc_shift_pair {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (r s : ZMod Q) :
    (∑ x, a (x + r) * conj (a (x + s))) = vdcCorrelation a (r - s) := by
  unfold vdcCorrelation
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro x
  congr 2
  simp

lemma vdcCorrelation_neg {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (h : ZMod Q) :
    vdcCorrelation a (-h) = conj (vdcCorrelation a h) := by
  unfold vdcCorrelation
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  apply Fintype.sum_equiv (Equiv.addRight (-h))
  intro x
  simp only [Equiv.coe_addRight]
  have he : x + -h + h = x := by abel
  rw [he]
  ring

lemma vdcAverage_sum {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) :
    (∑ x, vdcAverage a R x) = (R : ℂ) * ∑ x, a x := by
  unfold vdcAverage
  rw [sum_comm]
  simp only [vdc_sum_translation, sum_const, card_range, nsmul_eq_mul]

lemma vdcAverage_succ {Q : ℕ} [NeZero Q] (a : ZMod Q → ℂ) (R : ℕ) (x : ZMod Q) :
    vdcAverage a (R + 1) x = vdcAverage a R x + a (x + R) := by
  exact sum_range_succ _ _

lemma vdc_norm_add_sq (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * conj w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma vdc_norm_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, f x‖ ^ 2 ≤ s.card * ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hn := norm_sum_le s f
  have hp : 0 ≤ ∑ x ∈ s, ‖f x‖ := sum_nonneg (fun x hx => norm_nonneg _)
  have hs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun x => ‖f x‖)
  nlinarith [norm_nonneg (∑ x ∈ s, f x)]

lemma vdc_sum_cast {V : Type*} [AddCommMonoid V] (Q : ℕ) [NeZero Q]
    (f : ZMod Q → V) : (∑ x, f x) = ∑ n ∈ range Q, f n := by
  have hv (g : ℕ → V) : (∑ x : ZMod Q, g x.val) = ∑ n ∈ range Q, g n := by
    cases Q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ Q => exact Fin.sum_univ_eq_sum_range g (Q + 1)
  simpa only [ZMod.natCast_zmod_val] using hv (fun n => f (n : ZMod Q))

lemma vdc_sum_cutoff {V : Type*} [AddCommMonoid V] (f : ℕ → V) {N Q : ℕ}
    (hN : N ≤ Q) :
    (∑ n ∈ range Q, if n < N then f n else 0) = ∑ n ∈ range N, f n := by
  calc
    _ = ∑ n ∈ range N, if n < N then f n else 0 := by
      symm
      apply sum_subset (range_mono hN)
      intro n hn hnN
      simp only [mem_range] at hnN
      simp [hnN]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      simp [mem_range.mp hn]

noncomputable def vdcPad (N Q : ℕ) (a : ℕ → ℂ) (x : ZMod Q) : ℂ :=
  if x.val < N then a x.val else 0

lemma vdcPad_sum {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, vdcPad N Q a x) = ∑ n ∈ range N, a n := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then a n else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, ZMod.val_natCast_of_lt (mem_range.mp hn)]
    _ = _ := vdc_sum_cutoff a hN

lemma vdcPad_energy {N Q : ℕ} [NeZero Q] (a : ℕ → ℂ) (hN : N ≤ Q) :
    (∑ x : ZMod Q, ‖vdcPad N Q a x‖ ^ 2) = ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N then ‖a n‖ ^ 2 else 0 := by
      apply sum_congr rfl
      intro n hn
      simp only [vdcPad, ZMod.val_natCast_of_lt (mem_range.mp hn)]
      split_ifs <;> simp
    _ = _ := vdc_sum_cutoff (fun n => ‖a n‖ ^ 2) hN

lemma vdcPad_correlation {N Q h : ℕ} [NeZero Q] (a : ℕ → ℂ) (hQ : N + h ≤ Q) :
    vdcCorrelation (vdcPad N Q a) (h : ZMod Q) =
      ∑ n ∈ range (N - h), a (n + h) * conj (a n) := by
  unfold vdcCorrelation
  rw [vdc_sum_cast]
  calc
    _ = ∑ n ∈ range Q, if n < N - h then a (n + h) * conj (a n) else 0 := by
      apply sum_congr rfl
      intro n hn
      have hnQ := mem_range.mp hn
      by_cases hnN : n < N
      · have hnhQ : n + h < Q := by omega
        have hval : ((n : ZMod Q) + h).val = n + h := by
          rw [← Nat.cast_add, ZMod.val_natCast_of_lt hnhQ]
        simp only [vdcPad, hval, ZMod.val_natCast_of_lt hnQ, if_pos hnN]
        by_cases hnhN : n + h < N
        · have hnh : n < N - h := by omega
          simp [hnhN, hnh]
        · have hnh : ¬n < N - h := by omega
          simp [hnhN, hnh]
      · have hnh : ¬n < N - h := by omega
        simp [vdcPad, ZMod.val_natCast_of_lt hnQ, hnN, hnh]
    _ = _ := vdc_sum_cutoff _ (by omega)

end P259


/- VanDerCorputFamily -/

open Finset
open scoped BigOperators ComplexConjugate

namespace P259
variable [Phase]

lemma vdc_family_norm_correlation_sub {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (r t : ℕ) (hrt : r ≤ t) :
    ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)‖ =
      ‖∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)‖ := by
  have he : (∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - t)) =
      conj (∑ m ∈ s, vdcCorrelation (a m) (t - r : ℕ)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro m hm
    rw [Nat.cast_sub hrt, ← vdcCorrelation_neg]
    congr 1
    abel
  rw [he, RCLike.norm_conj]

lemma vdc_family_cross_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))).re ≤
      ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  have he : (∑ m ∈ s, ∑ x, vdcAverage (a m) R x * conj (a m (x + R))) =
      ∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
    calc
      _ = ∑ m ∈ s, ∑ r ∈ range R, vdcCorrelation (a m) ((r : ZMod Q) - R) := by
        apply sum_congr rfl
        intro m hm
        simp only [vdcAverage, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro r hr
        exact vdc_shift_pair (a m) r R
      _ = _ := sum_comm
  rw [he]
  calc
    _ ≤ ‖∑ r ∈ range R, ∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ :=
      Complex.re_le_norm _
    _ ≤ ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) ((r : ZMod Q) - R)‖ := norm_sum_le _ _
    _ = ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (R - 1 - r + 1 : ℕ)‖ := by
      apply sum_congr rfl
      intro r hr
      have hrR := mem_range.mp hr
      rw [vdc_family_norm_correlation_sub s a r R hrR.le]
      rw [show R - r = R - 1 - r + 1 by omega]
    _ = _ := sum_range_reflect
      (fun r => ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) R

lemma vdc_family_energy_step {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) R x‖ ^ 2) +
        (∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖ := by
  simp only [vdcAverage_succ, vdc_norm_add_sq, sum_add_distrib, ← mul_sum]
  have htrans (m : ι) : (∑ x : ZMod Q, ‖a m (x + R)‖ ^ 2) = ∑ x, ‖a m x‖ ^ 2 :=
    vdc_sum_translation (fun x => ‖a m x‖ ^ 2) R
  simp_rw [htrans]
  have h := vdc_family_cross_bound s a R
  simp only [Complex.re_sum] at h
  linarith

lemma vdc_family_average_energy_bound {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) ≤
      ((R : ℝ) + 1) * ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  induction R with
  | zero => simp [vdcAverage]
  | succ R ih =>
    have hs := vdc_family_energy_step s a (R + 1)
    have hnonneg : 0 ≤ ‖∑ m ∈ s, vdcCorrelation (a m) (R + 1 : ℕ)‖ := norm_nonneg _
    rw [sum_range_succ] at hs ⊢
    push_cast at ih hs hnonneg ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg R) hnonneg]

lemma cyclic_van_der_corput_family_l2 {ι : Type*} {Q : ℕ} [NeZero Q]
    (s : Finset ι) (a : ι → ZMod Q → ℂ) (R : ℕ) :
    (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤ (Q : ℝ) / (R + 1) *
      ((∑ m ∈ s, ∑ x, ‖a m x‖ ^ 2) +
        2 * ∑ r ∈ range R, ‖∑ m ∈ s, vdcCorrelation (a m) (r + 1 : ℕ)‖) := by
  have hc : ((R : ℝ) + 1) ^ 2 * (∑ m ∈ s, ‖∑ x, a m x‖ ^ 2) ≤
      Q * (∑ m ∈ s, ∑ x, ‖vdcAverage (a m) (R + 1) x‖ ^ 2) := by
    have hpoint (m : ι) (hm : m ∈ s) :=
      vdc_norm_sum_sq_le (univ : Finset (ZMod Q)) (vdcAverage (a m) (R + 1))
    have hh := sum_le_sum hpoint
    simp only [vdcAverage_sum, norm_mul, Complex.norm_natCast, mul_pow,
      card_univ, ZMod.card, ← mul_sum] at hh
    push_cast at hh
    exact hh
  have he := vdc_family_average_energy_bound s a R
  have hh := hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Q))
  have hR : (0 : ℝ) < R + 1 := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hR).2
  apply (mul_le_mul_iff_right₀ hR).mp
  nlinarith only [hh]

lemma nat_van_der_corput_family_l2 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖ ^ 2) ≤ (2 * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  let Q := N + R
  have hQ : 0 < Q := by dsimp [Q]; omega
  haveI : NeZero Q := ⟨hQ.ne'⟩
  have hNQ : N ≤ Q := by dsimp [Q]; omega
  have h := cyclic_van_der_corput_family_l2 s (fun m => vdcPad N Q (a m)) (R - 1)
  have hsum (m : ι) := vdcPad_sum (a m) hNQ
  have henergy (m : ι) := vdcPad_energy (a m) hNQ
  simp_rw [hsum, henergy] at h
  have hRone : ((R - 1 : ℕ) : ℝ) + 1 = R := by exact_mod_cast Nat.sub_add_cancel hR
  rw [hRone] at h
  have hcorr : (∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, vdcCorrelation (vdcPad N Q (a m)) (r + 1 : ℕ)‖) =
      ∑ r ∈ range (R - 1),
        ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖ := by
    apply sum_congr rfl
    intro r hr
    congr 1
    apply sum_congr rfl
    intro m hm
    rw [vdcPad_correlation (a m) (by dsimp [Q]; have := mem_range.mp hr; omega)]
  rw [hcorr] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
    have hQle : Q ≤ 2 * N := by dsimp [Q]; omega
    exact_mod_cast hQle
  · positivity

lemma nat_van_der_corput_family_l1 {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℂ)
    {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N) :
    (∑ m ∈ s, ‖∑ n ∈ range N, a m n‖) ^ 2 ≤ (2 * s.card * (N : ℝ) / R) *
      ((∑ m ∈ s, ∑ n ∈ range N, ‖a m n‖ ^ 2) +
        2 * ∑ r ∈ range (R - 1),
          ‖∑ m ∈ s, ∑ n ∈ range (N - (r + 1)), a m (n + (r + 1)) * conj (a m n)‖) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun m => ‖∑ n ∈ range N, a m n‖)
  have h := nat_van_der_corput_family_l2 s a hR hRN
  have hh := hcs.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg s.card))
  rw [show (2 * s.card * (N : ℝ) / R) = (s.card : ℝ) * (2 * N / R) by ring, mul_assoc]
  exact hh

lemma vdc_bilinear_correlation_bound {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N h : ℕ}
    (hb : ∀ n < N, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)‖ ≤
      ∑ n ∈ range (N - h), ‖∑ m ∈ s, f m (n + h) * conj (f m n)‖ := by
  have he : (∑ m ∈ s, ∑ n ∈ range (N - h),
        (b (n + h) * f m (n + h)) * conj (b n * f m n)) =
      ∑ n ∈ range (N - h), (b (n + h) * conj (b n)) *
        ∑ m ∈ s, f m (n + h) * conj (f m n) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [map_mul]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  have hnlt := mem_range.mp hn
  have hnN : n < N := by omega
  have hnhN : n + h < N := by omega
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hprod : ‖b (n + h)‖ * ‖b n‖ ≤ 1 :=
    mul_le_one₀ (hb _ hnhN) (norm_nonneg _) (hb _ hnN)
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq (one_mul _)

lemma bilinear_van_der_corput {ι : Type*} (s : Finset ι)
    (b : ℕ → ℂ) (f : ι → ℕ → ℂ) {N R : ℕ} (hR : 0 < R) (hRN : R ≤ N)
    (hb : ∀ n < N, ‖b n‖ ≤ 1) (hf : ∀ m ∈ s, ∀ n < N, ‖f m n‖ ≤ 1) :
    (∑ m ∈ s, ‖∑ n ∈ range N, b n * f m n‖) ^ 2 ≤
      (2 * s.card * (N : ℝ) / R) *
        (s.card * (N : ℝ) + 2 * ∑ r ∈ range (R - 1),
          ∑ n ∈ range (N - (r + 1)),
            ‖∑ m ∈ s, f m (n + (r + 1)) * conj (f m n)‖) := by
  have h := nat_van_der_corput_family_l1 s (fun m n => b n * f m n) hR hRN
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply add_le_add
  · calc
      _ ≤ ∑ m ∈ s, ∑ n ∈ range N, (1 : ℝ) := by
        apply sum_le_sum
        intro m hm
        apply sum_le_sum
        intro n hn
        rw [norm_mul]
        have hh : ‖b n‖ * ‖f m n‖ ≤ 1 :=
          mul_le_one₀ (hb n (mem_range.mp hn)) (norm_nonneg _) (hf m hm n (mem_range.mp hn))
        have hp : 0 ≤ ‖b n‖ * ‖f m n‖ := by positivity
        nlinarith
      _ = _ := by simp
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply sum_le_sum
    intro r hr
    exact vdc_bilinear_correlation_bound s b f hb

end P259


/- CorrelationFourier -/

open Finset
open scoped BigOperators

namespace P259
variable [Phase]

/-- Exact two-frequency expansion of a truncated Hermitian correlation. -/
lemma truncated_correlation_fourier (l m n r : ℕ) :
    truncatedChar l (m * (n + r)) * conj (truncatedChar l (m * n)) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * revFourier l h₂) *
          ZMod.stdAddChar ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  rw [decimalFourier_inversion, revFourier_inversion, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h₁ hh₁
  apply Finset.sum_congr rfl
  intro h₂ hh₂
  have hc :
      ZMod.stdAddChar ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
        ZMod.stdAddChar ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l))) =
      ZMod.stdAddChar ((m * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  calc
    _ = (decimalFourier l h₁ * revFourier l h₂) *
        (ZMod.stdAddChar ((h₁ : ZMod (10 ^ l)) * ((m * (n + r) : ℕ) : ZMod (10 ^ l))) *
          ZMod.stdAddChar ((h₂ : ZMod (10 ^ l)) * ((m * n : ℕ) : ZMod (10 ^ l)))) := by ring
    _ = _ := by rw [hc]

lemma truncated_correlation_interval_fourier (l b M n r : ℕ) :
    (∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        conj (truncatedChar l ((b + j) * n))) =
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (decimalFourier l h₁ * revFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l)) := by
  simp_rw [truncated_correlation_fourier]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₁ hh₁
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h₂ hh₂
  rw [Finset.mul_sum]

/-- The complete finite Fourier reduction to a capped geometric kernel. -/
lemma norm_truncated_correlation_interval_le (l b M n r : ℕ) :
    ‖∑ j ∈ range M, truncatedChar l ((b + j) * (n + r)) *
        conj (truncatedChar l ((b + j) * n))‖ ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖revFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  rw [truncated_correlation_interval_fourier]
  calc
    _ ≤ ∑ h₁ ∈ range (10 ^ l),
        ‖∑ h₂ ∈ range (10 ^ l), (decimalFourier l h₁ * revFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖(decimalFourier l h₁ * revFourier l h₂) *
          ∑ j ∈ range M,
            ZMod.stdAddChar (((b + j) * ((h₁ + h₂) * n + h₁ * r) : ℕ) : ZMod (10 ^ l))‖ :=
      Finset.sum_le_sum (fun h₁ hh₁ => norm_sum_le _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro h₁ hh₁
      apply Finset.sum_le_sum
      intro h₂ hh₂
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_stdAddChar_interval_le ((h₁ + h₂) * n + h₁ * r) b M)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma sum_norm_truncated_correlation_interval_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * conj (truncatedChar l ((b + j) * (n₀ + i)))‖) ≤
      ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        (‖decimalFourier l h₁‖ * ‖revFourier l h₂‖) *
          ∑ i ∈ range N, cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) := by
  calc
    _ ≤ ∑ i ∈ range N, ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
        ‖decimalFourier l h₁‖ * ‖revFourier l h₂‖ *
          cyclicKernel M (10 ^ l) ((h₁ + h₂) * (n₀ + i) + h₁ * r) :=
      Finset.sum_le_sum (fun i hi => norm_truncated_correlation_interval_le l b M (n₀ + i) r)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h₁ hh₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h₂ hh₂
      rw [Finset.mul_sum]

/-- An arbitrary n-window costs only the number of complete residue blocks. -/
lemma cyclicKernel_affine_window_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B n₀ N : ℕ) :
    (∑ i ∈ range N, cyclicKernel M Q (A * (n₀ + i) + B)) ≤
      ((N / Q : ℕ) + 1 : ℝ) * ∑ n ∈ range Q, cyclicKernel M Q (A * n + B) := by
  let f : ℕ → ℝ := fun n => cyclicKernel M Q (A * (n₀ + n) + B)
  have hf : Function.Periodic f Q := by
    intro n
    dsimp [f]
    apply cyclicKernel_eq_of_modEq
    change (A * (n₀ + (n + Q)) + B) % Q = (A * (n₀ + n) + B) % Q
    simp [Nat.mul_add, Nat.add_mod, Nat.mul_mod, Nat.add_assoc]
  have h := periodic_nonneg_prefix_bound f hQ hf
    (fun i => cyclicKernel_nonneg hM Q _) N
  have he : (∑ i ∈ range Q, f i) = ∑ i ∈ range Q, cyclicKernel M Q (A * i + B) := by
    let g : ℕ → ℝ := fun i => cyclicKernel M Q (A * i + B)
    have hi (i : ℕ) : f i = g ((n₀ + 1 * i) % Q) := by
      dsimp [f, g]
      apply cyclicKernel_eq_of_modEq
      simpa only [one_mul] using ((Nat.mod_modEq (n₀ + i) Q).mul_left A).symm.add_right B
    simp_rw [hi]
    exact sum_range_affine_mod hQ (Nat.coprime_one_left Q) n₀ g
  simpa only [he] using h

lemma sum_norm_truncated_correlation_period_le (l b M n₀ N r : ℕ) :
    (∑ i ∈ range N, ‖∑ j ∈ range M,
      truncatedChar l ((b + j) * (n₀ + i + r)) * conj (truncatedChar l ((b + j) * (n₀ + i)))‖) ≤
      ((N / 10 ^ l : ℕ) + 1 : ℝ) *
        ∑ h₁ ∈ range (10 ^ l), ∑ h₂ ∈ range (10 ^ l),
          (‖decimalFourier l h₁‖ * ‖revFourier l h₂‖) *
            ∑ n ∈ range (10 ^ l), cyclicKernel M (10 ^ l) ((h₁ + h₂) * n + h₁ * r) := by
  refine (sum_norm_truncated_correlation_interval_le l b M n₀ N r).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₁ hh₁
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h₂ hh₂
  have h := mul_le_mul_of_nonneg_left
    (cyclicKernel_affine_window_bound (by positivity : (0 : ℝ) ≤ M)
      (by positivity : 0 < 10 ^ l) (h₁ + h₂) (h₁ * r) n₀ N)
    (mul_nonneg (norm_nonneg (decimalFourier l h₁)) (norm_nonneg (revFourier l h₂)))
  convert h using 1 <;> ring


/-- Completing the n-sum to the full modulus retains a single gcd singularity. -/
lemma cyclicKernel_affine_full_period_bound {M : ℝ} (hM : 0 ≤ M) {Q : ℕ}
    (hQ : 0 < Q) (A B : ℕ) :
    (∑ n ∈ range Q, cyclicKernel M Q (B + A * n)) ≤
      2 * (A.gcd Q : ℝ) * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
        2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
  have hs := sum_periodic_range_mul (fun n => cyclicKernel M Q (B + A * n))
    (cyclicKernel_progression_periodic M hQ A B) (A.gcd Q)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A Q)] at hs
  rw [hs]
  have hb := mul_le_mul_of_nonneg_left (cyclicKernel_progression_bound hM hQ A B)
    (Nat.cast_nonneg (A.gcd Q) : (0 : ℝ) ≤ A.gcd Q)
  have he : (A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ) = Q := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right A Q)
  calc
    _ ≤ (A.gcd Q : ℝ) *
        (2 * cyclicKernel M Q (cyclicDist (A.gcd Q) B) +
          2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) := hb
    _ = _ := by
      rw [mul_add]
      have hsecond : (A.gcd Q : ℝ) *
          (2 * ((Q / A.gcd Q : ℕ) : ℝ) * (harmonic (Q / A.gcd Q) : ℝ)) =
            2 * Q * (harmonic (Q / A.gcd Q) : ℝ) := by
        calc
          _ = 2 * ((A.gcd Q : ℝ) * ((Q / A.gcd Q : ℕ) : ℝ)) *
              (harmonic (Q / A.gcd Q) : ℝ) := by ring
          _ = _ := by rw [he]
      rw [hsecond]
      ring

end P259


/- Parameters -/

open scoped BigOperators

namespace P259
variable [Phase]

/-- Compatible positive savings, chosen once for all three analytic inputs. -/
structure DecimalBounds (c η : ℝ) : Prop where
  c_pos : 0 < c
  c_small : c < 1 / 100
  eta_pos : 0 < η
  eta_small : η < 1 / 2
  c_eta : c ≤ (1 - 2 * η) / 8
  fourier : ∀ (L : ℕ) (a : ℤ),
    ‖decimalFourier L a‖ ≤ 10 * (10 : ℝ) ^ (-c * L)
  fibre : ∀ δ L k a : ℕ, k ∣ 10 ^ L → ¬10 ∣ k →
    fourierFibre (δ + L) (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ L / (k : ℝ)) ^ η * ‖decimalFourier δ a‖
  progression : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range (t + 1), parityChar (m * n)‖ ≤
      100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L)
  typeI : ∀ L m t : ℕ, 0 < m → m * t ≤ 10 ^ L →
    ‖∑ n ∈ Finset.range t, (Real.log n : ℂ) * parityChar (m * n)‖ ≤
      200 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1 - c) * L) * Real.log ((10 : ℝ) ^ L)
lemma DecimalBounds.weighted_kernel {c η : ℝ} (h : DecimalBounds c η)
    {M : ℝ} (hM : 0 ≤ M) {L A : ℕ} (hL : 0 < L) (hA : A.Coprime (10 ^ L)) (hMQ : M ≤ (10 ^ L : ℕ)) :
    (∑ a ∈ Finset.range (10 ^ L), ‖decimalFourier L a‖ ^ 2 *
      cyclicKernel M (10 ^ L) (A * a)) ≤
        401 * (10 : ℝ) ^ ((1 - c) * L) :=
  decimalFourier_weighted_kernel_bound h.c_pos.le hM h.fourier hL hA hMQ

end P259
/- TypeIIDefs.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

noncomputable def fourierS3 (ell δ k r : ℕ) (M : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k * 10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
    cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))

noncomputable def fourierKernelSum (ell M r : ℕ) : ℝ :=
  ∑ h₁ ∈ Finset.range (10 ^ ell), ∑ h₂ ∈ Finset.range (10 ^ ell),
    ‖decimalFourier ell h₁‖ * ‖revFourier ell h₂‖ *
      ∑ n ∈ Finset.range (10 ^ ell),
        cyclicKernel M (10 ^ ell) ((h₁ + h₂) * n + h₁ * r)

noncomputable def truncatedCorrelationL1 (ell b M a N r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖∑ m ∈ Finset.range M,
    truncatedChar ell ((b + m) * (a + n + r)) *
      conj (truncatedChar ell ((b + m) * (a + n)))‖

lemma fourierKernelSum_nonneg (ell M r : ℕ) : 0 ≤ fourierKernelSum ell M r := by
  unfold fourierKernelSum
  exact Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg (fun n hn => cyclicKernel_nonneg (Nat.cast_nonneg M) _ _))))

lemma truncatedCorrelationL1_period_bound (ell b M a N r : ℕ) :
    truncatedCorrelationL1 ell b M a N r ≤
      ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r := by
  exact sum_norm_truncated_correlation_period_le ell b M a N r

end P259


/- Grouping.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

noncomputable def groupResidueMass (N d a : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ h ∈ Finset.range N, if h % d = a % d then w h else 0

lemma group_sum_residue_classes (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ h ∈ Finset.range N, f h) =
      ∑ a ∈ Finset.range d, ∑ h ∈ Finset.range N, if h % d = a then f h else 0 := by
  calc
    _ = ∑ h ∈ Finset.range N, ∑ a ∈ Finset.range d,
        if h % d = a then f h else 0 := by
      apply Finset.sum_congr rfl
      intro h hh
      simp [Nat.mod_lt h hd]
    _ = _ := Finset.sum_comm

lemma group_dvd_add_iff_mod (d a h₁ h₂ : ℕ) (ha : a < d) (hh : h₁ % d = a) :
    d ∣ h₁ + h₂ ↔ h₂ % d = (d - a) % d := by
  have hc : (h₁ : ZMod d) = (a : ZMod d) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa [Nat.mod_eq_of_lt ha] using hh)
  have hn : ((d - a : ℕ) : ZMod d) = -(a : ZMod d) := by
    rw [Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hc,
    ← ZMod.natCast_eq_natCast_iff', hn]
  exact add_eq_zero_iff_eq_neg'

lemma group_pair_residues (N d : ℕ) (hd : 0 < d) (w v W : ℕ → ℝ) :
    (∑ h₁ ∈ Finset.range N, ∑ h₂ ∈ Finset.range N,
      if d ∣ h₁ + h₂ then w h₁ * v h₂ * W (h₁ % d) else 0) =
      ∑ a ∈ Finset.range d,
        groupResidueMass N d a w * groupResidueMass N d (d - a) v * W a := by
  rw [group_sum_residue_classes N d hd]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_range.mp                ha
  calc
    _ = ∑ h₁ ∈ Finset.range N,
        (if h₁ % d = a then w h₁ else 0) *
          groupResidueMass N d (d - a) v * W a := by
      apply Finset.sum_congr rfl
      intro h₁ hh₁
      by_cases hh : h₁ % d = a
      · simp only [if_pos hh]
        unfold groupResidueMass
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro h₂ hh₂
        simp only [group_dvd_add_iff_mod d a h₁ h₂ ha' hh, hh]
        split_ifs <;> ring
      · simp [hh]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      simp only [groupResidueMass, Nat.mod_eq_of_lt ha']

lemma group_cyclicDist_mod_mul (d h r : ℕ) :
    cyclicDist d ((h % d) * r) = cyclicDist d (h * r) := by
  unfold cyclicDist
  simp [Nat.mul_mod]

lemma group_gcd_sum_le_divisors (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ a b d, 0 ≤ f a b d) :
    (∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q, f a b ((a + b).gcd Q)) ≤
      ∑ d ∈ Q.divisors, ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q,
        if d ∣ a + b then f a b d else 0 := by
  calc
    _ ≤ ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q,
        ∑ d ∈ Q.divisors, if d ∣ a + b then f a b d else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      have hm : (a + b).gcd Q ∈ Q.divisors :=
        Nat.mem_divisors.mpr                ⟨Nat.gcd_dvd_right _ _, hQ.ne'⟩
      have hs := Finset.single_le_sum
        (f := fun d => if d ∣ a + b then f a b d else 0)
        (fun d hd => by split_ifs; exact hf a b d; exact le_rfl) hm
      simpa only [if_pos (Nat.gcd_dvd_left (a + b) Q)] using hs
    _ = _ := by
      calc
        _ = ∑ a ∈ Finset.range Q, ∑ d ∈ Q.divisors,
            ∑ b ∈ Finset.range Q, if d ∣ a + b then f a b d else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm

lemma group_decimal_divisor_decomposition (ell d : ℕ) (hd : d ∣ 10 ^ ell) :
    ∃ δ ≤ ell, ∃ k ∈ unbalancedDecimalDivisors (ell - δ), d = k * 10 ^ δ := by
  induction ell generalizing d with
  | zero =>
      have he : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      refine ⟨0, le_rfl, 1, ?_, by simp⟩
      apply mem_unbalancedDecimalDivisors.mpr
      norm_num
  | succ ell ih =>
      by_cases hten : 10 ∣ d
      · obtain ⟨e, he⟩ := hten
        have hediv : e ∣ 10 ^ ell := by
          apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 10)
          simpa [he, pow_succ, Nat.mul_comm] using hd
        obtain ⟨δ, hδ, k, hk, hek⟩ := ih e hediv
        refine ⟨δ + 1, Nat.succ_le_succ hδ, k, ?_, ?_⟩
        · simpa only [Nat.add_sub_add_right] using hk
        · rw [he, hek, pow_succ]
          ring
      · refine ⟨0, Nat.zero_le _, d, ?_, by simp⟩
        exact mem_unbalancedDecimalDivisors.mpr ⟨by simpa using hd, hten⟩

lemma group_decimal_divisor_sum_le (ell : ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    (∑ d ∈ (10 ^ ell).divisors, f d) ≤
      ∑ δ ∈ Finset.range (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ), f (k * 10 ^ δ) := by
  classical
  let s := (Finset.range (ell + 1)).sigma (fun δ => unbalancedDecimalDivisors (ell - δ))
  let p : (δ : ℕ) × ℕ → ℕ := fun t => t.2 * 10 ^ t.1
  have hs : (10 ^ ell).divisors ⊆ s.image p := by
    intro d hd
    obtain ⟨δ, hδ, k, hk, he⟩ :=
      group_decimal_divisor_decomposition ell d (Nat.mem_divisors.mp                hd).1
    exact Finset.mem_image.mpr                ⟨⟨δ, k⟩,
      Finset.mem_sigma.mpr                ⟨Finset.mem_range.mpr                (by change δ < ell + 1; omega), hk⟩, he.symm⟩
  calc
    _ ≤ ∑ d ∈ s.image p, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun d hd hnd => hf d)
    _ ≤ ∑ t ∈ s, f (p t) := Finset.sum_image_le_of_nonneg (fun d hd => hf d)
    _ = _ := by simp only [s, p, Finset.sum_sigma]



lemma revFourier_at (ell : ℕ) (k : ZMod (10 ^ ell)) :
    ‖revFourier ell k.val‖ = ‖decimalFourier ell (-k).val‖ := by
  simp only [revFourier, Complex.norm_conj, decimalFourier, Int.cast_natCast,
    Int.cast_neg, ZMod.natCast_zmod_val]

lemma revFourier_mass (ell : ℕ) :
    ∑ k ∈ range (10 ^ ell), ‖revFourier ell k‖ =
      ∑ k ∈ range (10 ^ ell), ‖decimalFourier ell k‖ := by
  rw [← sum_zmod_val (10 ^ ell) (fun k => ‖revFourier ell k‖),
      ← sum_zmod_val (10 ^ ell) (fun k => ‖decimalFourier ell k‖)]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => revFourier_at ell k)

lemma revFourier_residue (ell d a : ℕ) (hd : d ∣ 10 ^ ell) (ha : a < d) :
    groupResidueMass (10 ^ ell) d (d - a) (fun k => ‖revFourier ell k‖) =
      fourierFibre ell d a := by
  unfold groupResidueMass fourierFibre
  rw [← sum_zmod_val (10 ^ ell) (fun k => if k % d = (d-a) % d then ‖revFourier ell k‖ else 0),
      ← sum_zmod_val (10 ^ ell) (fun k => if k % d = a % d then ‖decimalFourier ell k‖ else 0)]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro k
  have heq : ((-k).val : ZMod d) = -(k.val : ZMod d) := by
    have he : ((-k).val : ZMod (10^ell)) = -(k.val : ZMod (10^ell)) := by
      simp only [ZMod.natCast_zmod_val]
    simpa only [map_natCast, map_neg] using congrArg (ZMod.castHom hd (ZMod d)) he
  have hiff : k.val % d = (d-a) % d ↔ (-k).val % d = a % d := by
    rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', heq,
        Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
    constructor <;> intro h <;> simpa only [neg_neg] using congrArg Neg.neg h
  simp only [Equiv.neg_apply, hiff, revFourier_at]

lemma group_harmonic_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Finset.sum_nonneg (fun i hi => by positivity)

lemma group_harmonic_mono {m n : ℕ} (h : m ≤ n) :
    (harmonic m : ℝ) ≤ (harmonic n : ℝ) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun i hi hni => by positivity)

noncomputable def groupFourierGcdSum (ell M r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
    ‖decimalFourier ell a‖ * ‖revFourier ell b‖ * ((a + b).gcd (10 ^ ell) : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r))

noncomputable def groupFourierDivisorTerm (ell M r d : ℕ) : ℝ :=
  (d : ℝ) * ∑ a ∈ Finset.range d,
    fourierFibre ell d a * fourierFibre ell d a *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r))

lemma groupFourierDivisorTerm_nonneg (ell M r d : ℕ) :
    0 ≤ groupFourierDivisorTerm ell M r d := by
  unfold groupFourierDivisorTerm
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun a ha =>
    mul_nonneg (mul_nonneg (fourierFibre_nonneg _ _ _) (fourierFibre_nonneg _ _ _))
      (cyclicKernel_nonneg (Nat.cast_nonneg _) _ _)))

lemma fourierKernelSum_le_gcd (ell M r : ℕ) :
    fourierKernelSum ell M r ≤ 2 * groupFourierGcdSum ell M r +
      2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 := by
  have hQ : 0 < (10 : ℕ) ^ ell := by positivity
  calc
    _ ≤ ∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
        ‖decimalFourier ell a‖ * ‖revFourier ell b‖ *
          (2 * ((a + b).gcd (10 ^ ell) : ℝ) *
              cyclicKernel M (10 ^ ell) (cyclicDist ((a + b).gcd (10 ^ ell)) (a * r)) +
            2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hbnd := cyclicKernel_affine_full_period_bound (Nat.cast_nonneg M) hQ (a + b) (a * r)
      simp only [add_comm (a * r), Nat.cast_pow, Nat.cast_ofNat] at hbnd
      apply hbnd.trans
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left
        (group_harmonic_mono (Nat.div_le_self _ _)) (by positivity)
    _ = _ := by
      rw [pow_two, ← revFourier_mass ell]
      conv_rhs => rhs; rhs; rhs; rw [revFourier_mass]
      simp only [mul_add, Finset.sum_add_distrib, groupFourierGcdSum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      congr 1
      all_goals
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring

lemma groupFourierGcdSum_le_divisors (ell M r : ℕ) :
    groupFourierGcdSum ell M r ≤
      ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d := by
  have hg := group_gcd_sum_le_divisors (10 ^ ell) (by positivity)
    (fun a b d => ‖decimalFourier ell a‖ * ‖revFourier ell b‖ * (d : ℝ) *
      cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))
    (fun a b d => mul_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _))
      (cyclicKernel_nonneg (Nat.cast_nonneg _) _ _))
  refine hg.trans_eq ?_
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp                hd).1 (by positivity)
  calc
    _ = (d : ℝ) * (∑ a ∈ Finset.range (10 ^ ell), ∑ b ∈ Finset.range (10 ^ ell),
        if d ∣ a + b then ‖decimalFourier ell a‖ * ‖revFourier ell b‖ *
          cyclicKernel M (10 ^ ell) (cyclicDist d ((a % d) * r)) else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [group_cyclicDist_mod_mul]
      split_ifs <;> ring
    _ = _ := by
      rw [group_pair_residues (10 ^ ell) d hdpos
        (fun a => ‖decimalFourier ell a‖)
        (fun a => ‖revFourier ell a‖)
        (fun a => cyclicKernel M (10 ^ ell) (cyclicDist d (a * r)))]
      unfold groupFourierDivisorTerm
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [revFourier_residue ell d a (Nat.mem_divisors.mp hd).1 (mem_range.mp ha)]
      rfl

lemma group_fibre_weight_identity (δ L k : ℕ) (η : ℝ) (hk : 0 < k) :
    ((k * 10 ^ δ : ℕ) : ℝ) * (((10 : ℝ) ^ L / k) ^ η) ^ 2 =
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * L) * (k : ℝ) ^ (1 - 2 * η) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (((10 : ℝ) ^ L / k) ^ η) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L / k)]
  norm_num only [Nat.cast_ofNat]
  rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ L) hk'.le,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_sub hk', Real.rpow_one, Real.rpow_add (by norm_num : (0 : ℝ) < 10),
    Real.rpow_natCast]
  rw [show (L : ℝ) * (η * 2) = 2 * η * L by ring,
    show η * 2 = 2 * η by ring]
  ring

lemma groupFourierDivisorTerm_le_S3 {c η : ℝ} (h : DecimalBounds c η)
    (ell δ k M r : ℕ) (hδ : δ ≤ ell)
    (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
    groupFourierDivisorTerm ell M r (k * 10 ^ δ) ≤
      (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
        (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M := by
  obtain ⟨hkd, hk10⟩ := mem_unbalancedDecimalDivisors.mp hk
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hell : δ + (ell - δ) = ell := Nat.add_sub_of_le hδ
  have hf (a : ℕ) : fourierFibre ell (k * 10 ^ δ) a ≤
      ((10 : ℝ) ^ (ell - δ) / k) ^ η * ‖decimalFourier δ a‖ := by
    simpa only [hell] using h.fibre δ (ell - δ) k a hkd hk10
  have hcoef : 0 ≤ ((10 : ℝ) ^ (ell - δ) / k) ^ η :=
    Real.rpow_nonneg (by positivity) _
  unfold groupFourierDivisorTerm
  calc
    _ ≤ (k * 10 ^ δ : ℕ) *
        ∑ a ∈ Finset.range (k * 10 ^ δ),
          (((10 : ℝ) ^ (ell - δ) / k) ^ η) ^ 2 *
            (‖decimalFourier δ a‖ ^ 2 *
              cyclicKernel M (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r))) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      have hp := mul_le_mul (hf a) (hf a) (fourierFibre_nonneg _ _ _)
        (mul_nonneg hcoef (norm_nonneg _))
      have ht := mul_le_mul_of_nonneg_right hp
        (cyclicKernel_nonneg (Nat.cast_nonneg M) (10 ^ ell) (cyclicDist (k * 10 ^ δ) (a * r)))
      convert ht using 1 <;> ring
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, group_fibre_weight_identity δ (ell - δ) k η hkpos]
      rfl


lemma groupFourierGcdSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    groupFourierGcdSum ell M r ≤
      2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        ∑ δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ := by
  calc
    _ ≤ ∑ d ∈ (10 ^ ell).divisors, groupFourierDivisorTerm ell M r d :=
      groupFourierGcdSum_le_divisors ell M r
    _ ≤ ∑ δ ∈ Finset.range (ell + 1),
        ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
          groupFourierDivisorTerm ell M r (k * 10 ^ δ) :=
      group_decimal_divisor_sum_le ell _ (groupFourierDivisorTerm_nonneg ell M r)
    _ ≤ ∑ δ ∈ Finset.range (ell + 1),
        2 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
          ((10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) := by
      apply Finset.sum_le_sum
      intro δ hδmem
      have hδ : δ ≤ ell := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hδmem
      have hBδ := hB δ hδ
      have hL : ((ell - δ : ℕ) : ℝ) ≤ ell := by exact_mod_cast Nat.sub_le ell δ
      have hexp : (δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ) =
          (ell : ℝ) + (-2 * c * (ell - δ : ℕ)) := by
        rw [Nat.cast_sub hδ]
        ring
      calc
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * fourierS3 ell δ k r M :=
          Finset.sum_le_sum (fun k hk => groupFourierDivisorTerm_le_S3 h ell δ k M r hδ hk)
        _ ≤ ∑ k ∈ unbalancedDecimalDivisors (ell - δ),
            (10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              (k : ℝ) ^ (1 - 2 * η) * B δ := by
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (hS δ hδ k hk)
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        _ = ((10 : ℝ) ^ ((δ : ℝ) + 2 * η * ((ell - δ : ℕ) : ℝ)) *
              ∑ k ∈ unbalancedDecimalDivisors (ell - δ), (k : ℝ) ^ (1 - 2 * η)) * B δ := by
          rw [Finset.mul_sum, Finset.sum_mul]
        _ ≤ (2 * ((ell - δ : ℕ) + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ :=
          mul_le_mul_of_nonneg_right
            (weighted_unbalancedDecimalDivisors_saving δ (ell - δ) η c h.eta_small.le h.c_eta) hBδ
        _ ≤ (2 * (ell + 1 : ℝ) *
              (10 : ℝ) ^ ((δ : ℝ) + (ell - δ : ℕ) - 2 * c * (ell - δ : ℕ))) * B δ := by
          apply mul_le_mul_of_nonneg_right _ hBδ
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by norm_num) _)
          nlinarith
        _ = _ := by
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_natCast]
          ring
    _ = _ := by rw [Finset.mul_sum]

lemma group_fourierL1_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ≤
      (10 : ℝ) ^ (η * ell) := by
  have hf := h.fibre 0 ell 1 0 (one_dvd _) (by norm_num)
  simpa [fourierFibre, Nat.mod_one, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    mul_comm (ell : ℝ) η] using hf

lemma group_fourierL1_error_le {c η : ℝ} (h : DecimalBounds c η) (ell : ℕ) :
    2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hs := group_fourierL1_le h ell
  have hs0 : 0 ≤ ∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖ :=
    Finset.sum_nonneg (fun a ha => norm_nonneg _)
  have hs2 : (∑ a ∈ Finset.range (10 ^ ell), ‖decimalFourier ell a‖) ^ 2 ≤
      ((10 : ℝ) ^ (η * ell)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) *
        ((10 : ℝ) ^ (η * ell)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs2
        (mul_nonneg (by positivity) (group_harmonic_nonneg _))
    _ = 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((1 + 2 * η) * ell) := by
      rw [← Real.rpow_natCast ((10 : ℝ) ^ (η * ell)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num only [Nat.cast_ofNat]
      calc
        _ = 2 * (harmonic (10 ^ ell) : ℝ) *
            ((10 : ℝ) ^ ell * (10 : ℝ) ^ (η * ell * 2)) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast (10 : ℝ) ell,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 10)]
          congr 2
          ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (group_harmonic_nonneg _))
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg ell)
      have hc := h.c_eta
      have hp := h.c_pos
      linarith

lemma fourierKernelSum_le_uniformS3 {c η : ℝ} (h : DecimalBounds c η)
    (ell M r : ℕ) (B : ℕ → ℝ)
    (hB : ∀ δ ≤ ell, 0 ≤ B δ)
    (hS : ∀ δ ≤ ell, ∀ k ∈ unbalancedDecimalDivisors (ell - δ),
      fourierS3 ell δ k r M ≤ B δ) :
    fourierKernelSum ell M r ≤
      4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
        (∑ δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-2 * c * ((ell - δ : ℕ) : ℝ)) * B δ) +
      2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) := by
  have hg := groupFourierGcdSum_le_uniformS3 h ell M r B hB hS
  have he := group_fourierL1_error_le h ell
  have hraw := fourierKernelSum_le_gcd ell M r
  nlinarith

end P259


/- S3.lean -/

open Finset
open scoped BigOperators

namespace P259
variable [Phase]

lemma norm_decimalFourier_succ_le (j : ℕ) (a : ℤ) :
    ‖decimalFourier (j + 1) a‖ ≤ ‖decimalFourier j a‖ := by
  rw [decimalFourier_succ, norm_mul, norm_div]
  norm_num only [Complex.norm_ofNat]
  have hd : ‖digitMask (decimalRoot (j + 1) a)‖ / 10 ≤ 1 := by
    have h := norm_digitMask_le_ten (norm_decimalRoot (j + 1) a)
    linarith
  exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans_eq (one_mul _)

lemma norm_decimalFourier_antitone (a : ℤ) :
    Antitone (fun j : ℕ => ‖decimalFourier j a‖) :=
  antitone_nat_of_succ_le (fun j => norm_decimalFourier_succ_le j a)

lemma cyclicKernel_block_progression {B H : ℕ} (hB : 0 < B) (hH : 0 < H)
    {T : ℝ} (hT : 0 ≤ T) (r b : ℕ) :
    (∑ i ∈ range H, cyclicKernel T (B * H) (b + (B * r) * i)) ≤
      2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * H * (harmonic (H / r.gcd H) : ℝ) := by
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hdiv : r.gcd H ∣ H := Nat.gcd_dvd_right r H
  have hq : 0 < B * H := Nat.mul_pos hB hH
  have hperiod : (B * H) / (B * r).gcd (B * H) = H / r.gcd H := by
    rw [Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ hB]
  have hp := cyclicKernel_progression_periodic T hq (B * r) b
  rw [hperiod] at hp
  have he := sum_periodic_range_mul
    (fun i => cyclicKernel T (B * H) (b + (B * r) * i)) hp (r.gcd H)
  rw [Nat.mul_div_cancel' hdiv] at he
  have hb := cyclicKernel_progression_bound hT hq (B * r) b
  rw [hperiod, Nat.gcd_mul_left] at hb
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
  have hmul : (r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ) = H := by
    exact_mod_cast Nat.mul_div_cancel' hdiv
  calc
    _ = 2 * (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) b) +
        2 * ((r.gcd H : ℝ) * ((H / r.gcd H : ℕ) : ℝ)) *
          (harmonic (H / r.gcd H) : ℝ) := by ring
    _ = _ := by rw [hmul]

lemma cyclicKernel_gcd_rescale {B H r : ℕ} (hB : 0 < B) (hH : 0 < H)
    (T : ℝ) (a : ℕ) :
    (r.gcd H : ℝ) * cyclicKernel T (B * H) (cyclicDist (B * r.gcd H) (a * r)) =
      (H : ℝ) * cyclicKernel (T * r.gcd H / H) B (a * (r / r.gcd H)) := by
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hgd : r.gcd H ∣ H := Nat.gcd_dvd_right r H
  have hgr : r.gcd H ∣ r := Nat.gcd_dvd_left r H
  have hgle : r.gcd H ≤ H := Nat.le_of_dvd hH hgd
  have hBr : 0 < B * r.gcd H := Nat.mul_pos hB hg
  have hBrle : B * r.gcd H ≤ B * H := Nat.mul_le_mul_left B hgle
  rw [cyclicKernel_rescale hBr hBrle]
  have he : a * r = r.gcd H * (a * (r / r.gcd H)) := by
    calc
      a * r = a * (r.gcd H * (r / r.gcd H)) := by rw [Nat.mul_div_cancel' hgr]
      _ = _ := by ring
  have hcap : T * (B * r.gcd H : ℕ) / (B * H : ℕ) = T * r.gcd H / H := by
    have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    push_cast
    field_simp
  rw [hcap, he, Nat.mul_comm B (r.gcd H), cyclicKernel_scale hg]
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hg0 : (r.gcd H : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  push_cast
  field_simp

lemma fourierS3_split {ell j H r : ℕ} {M : ℝ} (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M =
      ((10 : ℝ) ^ ell / (H * 10 ^ j : ℕ)) *
        ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          ∑ i ∈ range H, cyclicKernel (M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell)
            (10 ^ j * H) (a * r + (10 ^ j * r) * i) := by
  have hd : 0 < H * 10 ^ j := Nat.mul_pos hH (by positivity)
  unfold fourierS3
  simp_rw [cyclicKernel_rescale hd hdQ]
  rw [mul_comm H (10 ^ j), sum_blocks, sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hf : decimalFourier j ((10 : ℤ) ^ j * (i : ℤ) + (a : ℤ)) = decimalFourier j a := by
    rw [add_comm, mul_comm ((10 : ℤ) ^ j) (i : ℤ), decimalFourier_periodic]
  rw [hf]
  have he : (10 ^ j * i + a) * r = a * r + (10 ^ j * r) * i := by ring
  rw [he]
  ring

/-- The exact progression reduction common to the small- and large-delta estimates. -/
lemma fourierS3_progression {ell j H r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hH : 0 < H)
    (hdQ : H * 10 ^ j ≤ 10 ^ ell) :
    fourierS3 ell j H r M ≤
      (2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j) *
        ((∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
          cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
            (10 ^ j) (a * (r / r.gcd H))) + (harmonic (H / r.gcd H) : ℝ)) := by
  have hB : 0 < (10 : ℕ) ^ j := by positivity
  have hQ : (0 : ℝ) < (10 : ℝ) ^ ell := by positivity
  let T : ℝ := M * (H * 10 ^ j : ℕ) / (10 : ℝ) ^ ell
  have hT : 0 ≤ T := by dsimp [T]; positivity
  rw [fourierS3_split hH hdQ]
  have hbound (a : ℕ) :
      (∑ i ∈ range H, cyclicKernel T (10 ^ j * H) (a * r + (10 ^ j * r) * i)) ≤
        2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) + 2 * H * (harmonic (H / r.gcd H) : ℝ) := by
    have h := cyclicKernel_block_progression hB hH hT r (a * r)
    rw [mul_assoc 2 (r.gcd H : ℝ), cyclicKernel_gcd_rescale hB hH] at h
    have he : T * r.gcd H / H = M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell := by
      have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      dsimp [T]
      push_cast
      field_simp
    simpa only [he, mul_assoc] using h
  have hs := sum_le_sum (fun a (ha : a ∈ range (10 ^ j)) =>
    mul_le_mul_of_nonneg_left (hbound a) (sq_nonneg (‖decimalFourier j a‖)))
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (10 : ℝ) ^ ell / (H * 10 ^ j : ℕ))).trans_eq ?_
  simp_rw [mul_add, sum_add_distrib]
  have hfirst :
      (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        (2 * H * cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)))) =
      2 * H * ∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
        cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
          (10 ^ j) (a * (r / r.gcd H)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hfirst, ← sum_mul, decimalFourier_parseval, one_mul]
  have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  push_cast
  field_simp

lemma fourierS3_small_raw {ell δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    (hdQ : k * 10 ^ δ ≤ 10 ^ ell) :
    fourierS3 ell δ k r M ≤ 2 * r.gcd k * M +
      2 * ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) := by
  have h := fourierS3_progression (r := r) hM hk hdQ
  have hs : (∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
      cyclicKernel (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell)
        (10 ^ δ) (a * (r / r.gcd k))) ≤
      M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell := by
    calc
      _ ≤ ∑ a ∈ range (10 ^ δ), ‖decimalFourier δ a‖ ^ 2 *
          (M * r.gcd k * (10 : ℝ) ^ δ / (10 : ℝ) ^ ell) := by
        exact sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
          (cyclicKernel_le_cap _ _ _) (sq_nonneg _))
      _ = _ := by rw [← sum_mul, decimalFourier_parseval, one_mul]
  refine (h.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) (by positivity))).trans_eq ?_
  field_simp

lemma s3_harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact sum_nonneg (fun i hi => by positivity)

lemma s3_harmonic_mono : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonic_succ, Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

lemma s3_decimal_divisor_le {ell δ k : ℕ} (hδ : δ ≤ ell) (hk : k ∣ 10 ^ (ell - δ)) :
    k * 10 ^ δ ≤ 10 ^ ell := by
  have hdiv : k * 10 ^ δ ∣ 10 ^ ell := by
    have h := Nat.mul_dvd_mul hk (dvd_refl (10 ^ δ))
    rwa [← pow_add, Nat.sub_add_cancel hδ] at h
  exact Nat.le_of_dvd (by positivity) hdiv

lemma fourierS3_small {ell μ ρ δ k r : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell) (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := by
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hg : (r.gcd k : ℝ) ≤ (10 : ℝ) ^ ρ := by
    exact_mod_cast (Nat.le_of_dvd hr (Nat.gcd_dvd_left r k)).trans hrρ.le
  have hpow : (10 : ℝ) ^ ρ * (10 : ℝ) ^ μ ≤ (10 : ℝ) ^ ell := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hgm : (r.gcd k : ℝ) * M ≤ (10 : ℝ) ^ ell :=
    (mul_le_mul hg hMμ hM (by positivity)).trans hpow
  have hkQ : k ≤ 10 ^ ell := by
    calc
      k = k * 1 := by simp
      _ ≤ k * 10 ^ δ := Nat.mul_le_mul_left _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ
  have hh : (harmonic (k / r.gcd k) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((Nat.div_le_self k _).trans hkQ)
  have hQdiv : (10 : ℝ) ^ ell / (10 : ℝ) ^ δ ≤ (10 : ℝ) ^ ell :=
    div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  have hprod : ((10 : ℝ) ^ ell / (10 : ℝ) ^ δ) * (harmonic (k / r.gcd k) : ℝ) ≤
      (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ) :=
    mul_le_mul hQdiv hh (s3_harmonic_nonneg _) (by positivity)
  have h := fourierS3_small_raw (r := r) hM hk hdQ
  nlinarith only [h, hgm, hprod]

lemma quotient_gcd_not_dvd_of_pow {p r H Δ : ℕ} (hH : 0 < H) (hr : 0 < r)
    (hpH : p ^ Δ ∣ H) (hrp : r < p ^ Δ) : ¬p ∣ r / r.gcd H := by
  intro hpr
  have hg : 0 < r.gcd H := Nat.gcd_pos_of_pos_right r hH
  have hc : (r / r.gcd H).Coprime (H / r.gcd H) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hpc : p.Coprime (H / r.gcd H) := hc.of_dvd_left hpr
  have hpowc : (p ^ Δ).Coprime (H / r.gcd H) := hpc.pow_left Δ
  have hpdiv : p ^ Δ ∣ r.gcd H * (H / r.gcd H) := by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right r H)]
  have hpg : p ^ Δ ∣ r.gcd H := hpowc.dvd_of_dvd_mul_right hpdiv
  have hpr : p ^ Δ ∣ r := hpg.trans (Nat.gcd_dvd_left r H)
  exact (not_le_of_gt hrp) (Nat.le_of_dvd hr hpr)

lemma decimal_quotient_gcd_coprime {k ρ r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hrρ : r < 10 ^ ρ) :
    (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 10 := by
  have hH : 0 < k * 10 ^ (4 * ρ) := Nat.mul_pos hk (by positivity)
  have hp (p : ℕ) (hp10 : p ∣ 10) (h2p : 2 ≤ p) :
      ¬p ∣ r / r.gcd (k * 10 ^ (4 * ρ)) := by
    have hpow : p ^ (4 * ρ) ∣ k * 10 ^ (4 * ρ) :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp10 (4 * ρ)) k
    have hten : 10 ^ ρ ≤ p ^ (4 * ρ) := by
      calc
        10 ^ ρ ≤ (2 ^ 4) ^ ρ := Nat.pow_le_pow_left (by norm_num) ρ
        _ = 2 ^ (4 * ρ) := (pow_mul _ _ _).symm
        _ ≤ p ^ (4 * ρ) := Nat.pow_le_pow_left h2p _
    exact quotient_gcd_not_dvd_of_pow hH hr hpow (hrρ.trans_le hten)
  have h2 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr             (hp 2 (by norm_num) (by norm_num))).symm
  have h5 : (r / r.gcd (k * 10 ^ (4 * ρ))).Coprime 5 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
      (hp 5 (by norm_num) (by norm_num))).symm
  exact h2.mul_right h5

lemma fourierS3_reduce_length {ell δ j k H r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hj : j ≤ δ) (hsize : k * 10 ^ δ = H * 10 ^ j) :
    fourierS3 ell δ k r M ≤ fourierS3 ell j H r M := by
  unfold fourierS3
  rw [hsize]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_right _ (cyclicKernel_nonneg hM _ _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_decimalFourier_antitone a hj)

lemma fourierS3_large {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (_hMμ : M ≤ (10 : ℝ) ^ μ) (_hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) (hlarge : 4 * ρ < δ) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * (δ - 4 * ρ : ℕ)) := by
  let j := δ - 4 * ρ
  let H := k * 10 ^ (4 * ρ)
  have hj : 0 < j := Nat.sub_pos_of_lt hlarge
  have hk : 0 < k := Nat.pos_of_dvd_of_pos hkd (by positivity)
  have hH : 0 < H := Nat.mul_pos hk (by positivity)
  have hdQ := s3_decimal_divisor_le hδ hkd
  have hsize : k * 10 ^ δ = H * 10 ^ j := by
    dsimp [H, j]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hlarge.le]
  have hdQ' : H * 10 ^ j ≤ 10 ^ ell := by rwa [← hsize]
  have hreduce := fourierS3_reduce_length (ell := ell) (r := r) hM (Nat.sub_le δ (4 * ρ)) hsize
  have hprog := fourierS3_progression (ell := ell) (j := j) (r := r) hM hH hdQ'
  have hcop : (r / r.gcd H).Coprime (10 ^ j) :=
    (decimal_quotient_gcd_coprime hk hr hrρ).pow_right j
  have hmcap : M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell ≤ (10 ^ j : ℕ) := by
    have hrg : (r.gcd H : ℝ) ≤ (10:ℝ) ^ (2 * ρ) := by
      exact_mod_cast ((Nat.gcd_le_left H hr).trans hrρ.le).trans
        (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by omega : ρ ≤ 2 * ρ))
    push_cast
    rw [div_le_iff₀ (by positivity), mul_comm ((10:ℝ)^j), _hell, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul _hMμ hrg (by positivity) (by positivity)) (by positivity)
  have hw := hb.weighted_kernel
    (show 0 ≤ M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell by positivity) hj hcop hmcap
  have hw' : (∑ a ∈ range (10 ^ j), ‖decimalFourier j a‖ ^ 2 *
      cyclicKernel (M * r.gcd H * (10 : ℝ) ^ j / (10 : ℝ) ^ ell)
        (10 ^ j) (a * (r / r.gcd H))) ≤ 401 * (10 : ℝ) ^ ((1 - c) * j) := by
    simpa only [Nat.mul_comm] using hw
  have hHQ : H ≤ 10 ^ ell := by
    calc
      H = H * 1 := by simp
      _ ≤ H * 10 ^ j := Nat.mul_le_mul_left _ (one_le_pow₀ (by norm_num))
      _ ≤ _ := hdQ'
  have hh : (harmonic (H / r.gcd H) : ℝ) ≤ harmonic (10 ^ ell) :=
    s3_harmonic_mono ((Nat.div_le_self H _).trans hHQ)
  have hbound := (hreduce.trans hprog).trans
    (mul_le_mul_of_nonneg_left (add_le_add hw' hh) (by positivity))
  have he : (10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j =
      (10 : ℝ) ^ (-c * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
    congr 1
    ring
  have hdec : 1 / (10 : ℝ) ^ j ≤ (10 : ℝ) ^ (-c * j) := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hc : c ≤ 1 := by linarith [hb.c_small]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have herr : 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) ≤
      2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hdec
      (mul_nonneg (by positivity : 0 ≤ 2 * (10 : ℝ) ^ ell) (s3_harmonic_nonneg (10 ^ ell)))
    calc
      _ = (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (1 / (10 : ℝ) ^ j) := by ring
      _ ≤ (2 * (10 : ℝ) ^ ell * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ (-c * j) := h
      _ = _ := by ring
  calc
    _ ≤ 2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j *
        (401 * (10 : ℝ) ^ ((1 - c) * j) + (harmonic (10 ^ ell) : ℝ)) := hbound
    _ = 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell / (10 : ℝ) ^ j * (harmonic (10 ^ ell) : ℝ) := by
      rw [mul_add]
      congr 1
      calc
        _ = 802 * (10 : ℝ) ^ ell * ((10 : ℝ) ^ ((1 - c) * j) / (10 : ℝ) ^ j) := by ring
        _ = _ := by rw [he]
    _ ≤ 802 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) +
        2 * (10 : ℝ) ^ ell * (10 : ℝ) ^ (-c * j) * (harmonic (10 ^ ell) : ℝ) :=
      add_le_add le_rfl herr
    _ = _ := by ring

end P259


/- TypeIIParameters.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma typeII_polynomial_coefficient (ell : ℕ) :
    4 * (ell + 1 : ℝ) ^ 2 * (802 + 2 * (harmonic (10 ^ ell) : ℝ)) +
      2 * (harmonic (10 ^ ell) : ℝ) ≤ 4000 * (ell + 1 : ℝ) ^ 3 := by
  have h := harmonic_decimal_le ell
  have hL : 1 ≤ (ell + 1 : ℝ) := by have : (0 : ℝ) ≤ ell := Nat.cast_nonneg ell; linarith
  have hsq : (ell + 1 : ℝ) ≤ (ell + 1 : ℝ) ^ 3 := by nlinarith [sq_nonneg (ell : ℝ)]
  have h2 : (ell + 1 : ℝ) ^ 2 ≤ (ell + 1 : ℝ) ^ 3 := by
    nlinarith [sq_nonneg (ell : ℝ), mul_nonneg (Nat.cast_nonneg ell) (sq_nonneg (ell : ℝ))]
  calc
    _ ≤ 4 * (ell + 1 : ℝ) ^ 2 * (802 + 18 * (ell + 1 : ℝ)) +
        18 * (ell + 1 : ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (by linarith)
    _ ≤ _ := by nlinarith

lemma typeII_floor_parameters {c : ℝ} (hc : 0 < c) (hcsmall : c < 1 / 100)
    (μ ν : ℕ) (hμν : μ ≤ ν) (hwindow : c * (μ + ν : ℕ) / 6 ≤ μ) :
    ∃ ρ : ℕ, 2 * ρ ≤ ν ∧
      4 * (ρ : ℝ) ≤ c * μ ∧
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) ∧
      c ^ 2 / 24 * (μ + ν : ℕ) - 1 ≤ ρ := by
  let ξ := c ^ 2 / 24
  let ρ : ℕ := ⌊ξ * (μ + ν : ℕ)⌋₊
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξsmall : ξ ≤ 1 / 4 := by
    dsimp [ξ]
    nlinarith
  have hfloor : (ρ : ℝ) ≤ ξ * (μ + ν : ℕ) := Nat.floor_le (by positivity)
  have hfloor' : ξ * (μ + ν : ℕ) < (ρ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ((μ + ν : ℕ) : ℝ) = (μ : ℝ) + ν := by push_cast; rfl
  have hμνR : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have hS : (0 : ℝ) ≤ (μ + ν : ℕ) := Nat.cast_nonneg _
  have hρν : 2 * ρ ≤ ν := by
    have hmul := mul_le_mul_of_nonneg_right hξsmall hS
    have hh : 2 * (ρ : ℝ) ≤ ν := by nlinarith
    exact_mod_cast hh
  have hfour : 4 * (ρ : ℝ) ≤ c * μ := by
    have hmul := mul_le_mul_of_nonneg_left hwindow hc.le
    dsimp [ξ] at hfloor
    nlinarith
  have hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) := by
    have hgap : 0 ≤ c * (2 - c) * (μ + ν : ℕ) :=
      mul_nonneg (mul_nonneg hc.le (by linarith)) (Nat.cast_nonneg _)
    have hhalf := mul_le_mul_of_nonneg_left hμνR (by linarith : 0 ≤ 2 - c)
    dsimp [ξ] at hfloor
    nlinarith
  refine ⟨ρ, hρν, hfour, hsecond, ?_⟩
  dsimp [ξ] at hfloor'
  linarith

lemma typeII_profile_delta_sum {c : ℝ} (hc : 0 ≤ c) (ell Δ : ℕ) :
    (∑ δ ∈ Finset.range (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - Δ))) ≤
      (ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * Δ) := by
  calc
    _ ≤ ∑ _δ ∈ Finset.range (ell + 1), (10 : ℝ) ^ (-c * ell + c * Δ) := by
      apply Finset.sum_le_sum
      intro δ hδ
      have hδell : δ ≤ ell := by have := Finset.mem_range.mp                hδ; omega
      rw [← Real.rpow_add (by norm_num), Nat.cast_sub hδell]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hδR : (δ : ℝ) ≤ ell := by exact_mod_cast hδell
      have hmul := mul_le_mul_of_nonneg_left hδR hc
      nlinarith
    _ = _ := by simp [mul_comm]

end P259


/- TypeIIClosing.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma fourierS3_profile {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ δ k r : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hMμ : M ≤ (10 : ℝ) ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) (hδ : δ ≤ ell)
    (hkd : k ∣ 10 ^ (ell - δ)) :
    fourierS3 ell δ k r M ≤
      (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell *
        (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) := by
  by_cases hd : 4 * ρ < δ
  · have h := fourierS3_large hb hM hMμ hell hr hrρ hδ hkd hd
    simpa only [Nat.cast_sub hd.le, Nat.cast_mul, Nat.cast_ofNat] using h
  · have hd' : (δ : ℝ) ≤ 4 * ρ := by exact_mod_cast (by omega : δ ≤ 4 * ρ)
    have hp : 1 ≤ (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ)) :=
      Real.one_le_rpow (by norm_num) (by nlinarith [hb.c_pos])
    have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
    have hsmall := fourierS3_small hM hMμ hell hr hrρ hδ hkd
    calc
      _ ≤ 2 * (10 : ℝ) ^ ell * (1 + (harmonic (10 ^ ell) : ℝ)) := hsmall
      _ ≤ (802 + 2 * (harmonic (10 ^ ell) : ℝ)) * (10 : ℝ) ^ ell := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) ell]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp

lemma fourierKernelSum_explicit_bound {c η : ℝ} (hb : DecimalBounds c η)
    {ell μ ρ M r : ℕ} (hMμ : M ≤ 10 ^ μ) (hell : ell = μ + 2 * ρ)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
    fourierKernelSum ell M r ≤ 4000 * (ell + 1 : ℝ) ^ 3 *
      (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
  let A : ℝ := 802 + 2 * (harmonic (10 ^ ell) : ℝ)
  let B (δ : ℕ) : ℝ := A * (10 : ℝ) ^ ell *
    (10 : ℝ) ^ (-c * ((δ : ℝ) - 4 * ρ))
  have hh : 0 ≤ (harmonic (10 ^ ell) : ℝ) := group_harmonic_nonneg _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB (δ : ℕ) (_ : δ ≤ ell) : 0 ≤ B δ := by dsimp [B]; positivity
  have hS (δ : ℕ) (hδ : δ ≤ ell) (k : ℕ)
      (hk : k ∈ unbalancedDecimalDivisors (ell - δ)) :
      fourierS3 ell δ k r M ≤ B δ := by
    obtain ⟨hkd, _⟩ := Finset.mem_filter.mp                 hk
    exact fourierS3_profile hb (Nat.cast_nonneg M)
      (by exact_mod_cast hMμ) hell hr hrρ hδ (Nat.mem_divisors.mp                hkd).1
  have hbase := fourierKernelSum_le_uniformS3 hb ell M r B hB hS
  have hsum : (∑ δ ∈ Finset.range (ell + 1),
      (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) * B δ) ≤
      (A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ))) := by
    calc
      _ = (A * (10 : ℝ) ^ ell) * ∑ δ ∈ Finset.range (ell + 1),
          (10 : ℝ) ^ (-2 * c * (ell - δ : ℕ)) *
            (10 : ℝ) ^ (-c * ((δ : ℝ) - (4 * ρ : ℕ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro δ hδ
        dsimp [B]
        push_cast
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (typeII_profile_delta_sum hb.c_pos.le ell (4 * ρ)) (by positivity)
  have hmain : 4 * (ell + 1 : ℝ) * (10 : ℝ) ^ ell *
      ((A * (10 : ℝ) ^ ell) *
        ((ell + 1 : ℝ) * (10 : ℝ) ^ (-c * ell + c * (4 * ρ : ℕ)))) =
      (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    rw [← Real.rpow_natCast (10 : ℝ) ell]
    push_cast
    calc
      _ = (4 * (ell + 1 : ℝ) ^ 2 * A) *
          ((10 : ℝ) ^ (ell : ℝ) * (10 : ℝ) ^ (ell : ℝ) *
            (10 : ℝ) ^ (-c * ell + c * (4 * ρ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 2
        ring
  have herr : 2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell) ≤
      2 * (harmonic (10 ^ ell) : ℝ) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hb.c_pos.le (Nat.cast_nonneg ρ)
    linarith
  calc
    _ ≤ (4 * (ell + 1 : ℝ) ^ 2 * A) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) +
        2 * (harmonic (10 ^ ell) : ℝ) * (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by
      apply hbase.trans
      rw [← hmain]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) herr
    _ = (4 * (ell + 1 : ℝ) ^ 2 * A + 2 * (harmonic (10 ^ ell) : ℝ)) *
        (10 : ℝ) ^ ((2 - c) * ell + 4 * c * ρ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (typeII_polynomial_coefficient ell)
      (Real.rpow_nonneg (by norm_num) _)

lemma truncatedCorrelationL1_decimal_bound {c η : ℝ} (hb : DecimalBounds c η)
    (μ ν ρ b M a N r : ℕ) (hMμ : M ≤ 10 ^ μ) (hNν : N ≤ 10 ^ ν)
    (hr : 0 < r) (hrρ : r < 10 ^ ρ)
    (hρν : 2 * ρ ≤ ν) (hfour : 4 * (ρ : ℝ) ≤ c * μ)
    (hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ)) :
    truncatedCorrelationL1 (μ + 2 * ρ) b M a N r ≤
      8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
  let ell := μ + 2 * ρ
  let E : ℝ := (2 - c) * ell + 4 * c * ρ
  have hellS : ell ≤ μ + ν := by dsimp [ell]; omega
  have hpoly : (ell + 1 : ℝ) ^ 3 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hellS 1) 3
  have hpref : ((N / 10 ^ ell : ℕ) + 1 : ℝ) ≤
      1 + (10 : ℝ) ^ ((ν : ℝ) - ell) := by
    have hdiv : ((N / 10 ^ ell : ℕ) : ℝ) ≤ (10 : ℝ) ^ ν / (10 : ℝ) ^ ell := by
      calc
        _ ≤ (N : ℝ) / (10 ^ ell : ℕ) := Nat.cast_div_le
        _ ≤ _ := by
          norm_num only [Nat.cast_pow, Nat.cast_ofNat]
          apply div_le_div_of_nonneg_right (by exact_mod_cast hNν) (by positivity)
    rw [← Real.rpow_natCast (10 : ℝ) ν, ← Real.rpow_natCast (10 : ℝ) ell,
      ← Real.rpow_sub (by norm_num)] at hdiv
    linarith
  have hE : E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (Nat.cast_nonneg ρ)
      simpa only [one_mul] using h
    push_cast at hsecond
    nlinarith
  have hE' : ((ν : ℝ) - ell) + E ≤ (μ + ν : ℕ) - (ρ : ℝ) := by
    dsimp [E, ell]
    push_cast
    have hp : 2 * c * ρ ≤ ρ := by
      have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ 1 by linarith [hb.c_small])
        (Nat.cast_nonneg ρ)
      simpa only [one_mul] using h
    nlinarith
  have hpow : (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E ≤
      2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) := by
    rw [add_mul, one_mul, ← Real.rpow_add (by norm_num)]
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hE
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hE'
    linarith
  calc
    _ ≤ ((N / 10 ^ ell : ℕ) + 1 : ℝ) * fourierKernelSum ell M r :=
      truncatedCorrelationL1_period_bound ell b M a N r
    _ ≤ (1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) *
        (4000 * (ell + 1 : ℝ) ^ 3 * (10 : ℝ) ^ E) :=
      mul_le_mul hpref (fourierKernelSum_explicit_bound hb hMμ rfl hr hrρ)
        (fourierKernelSum_nonneg _ _ _) (by positivity)
    _ = (4000 * (ell + 1 : ℝ) ^ 3) *
        ((1 + (10 : ℝ) ^ ((ν : ℝ) - ell)) * (10 : ℝ) ^ E) := by ring
    _ ≤ (4000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3) *
        (2 * (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpoly (by norm_num)) hpow
        (by positivity) (by positivity)
    _ = _ := by ring

end P259


/- TypeIIBilinear.lean -/

open scoped BigOperators ComplexConjugate

namespace P259
variable [Phase]

noncomputable def parityCorrelationL1 (M N r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖∑ m ∈ Finset.range M,
    parityChar ((1 + m) * (1 + n + r)) * conj (parityChar ((1 + m) * (1 + n)))‖

lemma positiveBilinearL1_nonneg (μ ν : ℕ) (b : ℕ → ℂ) :
    0 ≤ positiveBilinearL1 μ ν b :=
  Finset.sum_nonneg (fun m hm => norm_nonneg _)

lemma parityCorrelationL1_le_truncated (ell M N r : ℕ) :
    parityCorrelationL1 M N r ≤ truncatedCorrelationL1 ell 1 M 1 N r +
      ∑ n ∈ Finset.Icc 1 N, ‖∑ m ∈ Finset.Icc 1 M, carryError ell r (m, n)‖ := by
  rw [sum_Icc_one_eq_range]
  simp_rw [sum_Icc_one_eq_range]
  unfold parityCorrelationL1 truncatedCorrelationL1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have he : (∑ m ∈ Finset.range M,
      parityChar ((1 + m) * (1 + n + r)) * conj (parityChar ((1 + m) * (1 + n)))) =
      (∑ m ∈ Finset.range M,
        truncatedChar ell ((1 + m) * (1 + n + r)) *
          conj (truncatedChar ell ((1 + m) * (1 + n)))) +
      ∑ m ∈ Finset.range M, carryError ell r (1 + m, 1 + n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [carryError]
    ring
  rw [he]
  exact norm_add_le _ _

lemma positiveBilinearL1_vdc (μ ν ρ : ℕ) (hρν : ρ ≤ ν) (b : ℕ → ℂ)
    (hb : ∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
          2 * ∑ r ∈ Finset.range (10 ^ ρ - 1),
            parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) := by
  have hR : 0 < 10 ^ ρ := by positivity
  have hRN : 10 ^ ρ ≤ 10 ^ ν := Nat.pow_le_pow_right (by norm_num) hρν
  have hb' : ∀ n < 10 ^ ν, ‖b (1 + n)‖ ≤ 1 := by
    intro n hn
    exact hb _ (Finset.mem_Icc.mpr              ⟨by omega, by omega⟩)
  have h := bilinear_van_der_corput (Finset.Icc 1 (10 ^ μ))
    (fun n => b (1 + n)) (fun m n => parityChar (m * (1 + n)))
    hR hRN hb' (by intro m hm n hn; simp)
  have hleft : (∑ m ∈ Finset.Icc 1 (10 ^ μ),
      ‖∑ n ∈ Finset.range (10 ^ ν), b (1 + n) * parityChar (m * (1 + n))‖) =
      positiveBilinearL1 μ ν b := by
    unfold positiveBilinearL1
    simp_rw [sum_Icc_one_eq_range]
  have hcorr (r : ℕ) : (∑ n ∈ Finset.range (10 ^ ν - (r + 1)),
      ‖∑ m ∈ Finset.Icc 1 (10 ^ μ),
        parityChar (m * (1 + (n + (r + 1)))) *
          conj (parityChar (m * (1 + n)))‖) =
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1) := by
    simp only [sum_Icc_one_eq_range, parityCorrelationL1, Nat.add_assoc]
  simp_rw [hleft, hcorr] at h
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] using h

lemma exists_parityCorrelation_bound {c η : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Phase], DecimalBounds c η → ∀ μ ν ρ N r : ℕ,
      N ≤ 10 ^ ν → 0 < r → r < 10 ^ ρ →
      2 * ρ ≤ ν → 4 * (ρ : ℝ) ≤ c * μ →
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) →
      parityCorrelationL1 (10 ^ μ) N r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
  obtain ⟨D, hD, hcarry⟩ := exists_carry_error_bound hε
  refine ⟨8000 + D, by positivity, ?_⟩
  intro inst hb μ ν ρ N r hN hr hrρ hρν hfour hsecond
  have ht := truncatedCorrelationL1_decimal_bound hb μ ν ρ 1 (10 ^ μ) 1 N r
    le_rfl hN hr hrρ hρν hfour hsecond
  have he := hcarry μ ν ρ r hρν hrρ
    (Finset.Icc 1 (10 ^ μ)) (Finset.Icc 1 N) (Finset.Subset.refl _)
    (by
      intro n hn
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp              hn).1, (Finset.mem_Icc.mp              hn).2.trans hN⟩)
  have hp : 1 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hx : (10 : ℝ) ^ ((μ + ν : ℕ) - (ρ : ℝ)) ≤
      (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hε.le (Nat.cast_nonneg (μ + ν))
    nlinarith
  have htp := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 8000 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3)
  have hep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hD.le)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10)
      ((1 + ε) * (μ + ν : ℕ) - ρ))
  have hsum := (parityCorrelationL1_le_truncated (μ + 2 * ρ) (10 ^ μ) N r).trans
    (add_le_add (ht.trans htp) (he.trans (by simpa only [mul_one] using hep)))
  exact hsum.trans_eq (by ring)

lemma positiveBilinearL1_square_bound {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (μ ν ρ : ℕ) (hρν : ρ ≤ ν)
    (b : ℕ → ℂ) (hb : ∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1)
    (hcorr : ∀ r : ℕ, 0 < r → r < 10 ^ ρ →
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        C * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)) :
    (positiveBilinearL1 μ ν b) ^ 2 ≤
      (2 + 4 * C) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
        (10 : ℝ) ^ ((2 + ε) * (μ + ν : ℕ) - ρ) := by
  let P : ℝ := ((μ + ν : ℕ) + 1 : ℝ) ^ 3
  let X : ℝ := (10 : ℝ) ^ ((1 + ε) * (μ + ν : ℕ) - ρ)
  have hP : 1 ≤ P := one_le_pow₀ (by
      have hS : (0 : ℝ) ≤ ((μ + ν : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  have hX : 0 ≤ X := Real.rpow_nonneg (by norm_num) _
  have hcorrsum : (∑ r ∈ Finset.range (10 ^ ρ - 1),
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - (r + 1)) (r + 1)) ≤
      (10 : ℝ) ^ ρ * (C * P * X) := by
    calc
      _ ≤ ∑ _r ∈ Finset.range (10 ^ ρ - 1), C * P * X := by
        apply Finset.sum_le_sum
        intro r hr
        exact hcorr (r + 1) (by omega) (by have := Finset.mem_range.mp                hr; omega)
      _ = ((10 ^ ρ - 1 : ℕ) : ℝ) * (C * P * X) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le (10 ^ ρ) 1) (by positivity)
  have hdiag : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν ≤ (10 : ℝ) ^ ρ * X := by
    dsimp [X]
    rw [← pow_add, ← Real.rpow_natCast (10 : ℝ) (μ + ν),
      ← Real.rpow_natCast (10 : ℝ) ρ, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_nonneg hε (Nat.cast_nonneg (μ + ν))
    nlinarith
  have hin : (10 : ℝ) ^ μ * (10 : ℝ) ^ ν +
      2 * (10 : ℝ) ^ ρ * (C * P * X) ≤
      (1 + 2 * C) * P * (10 : ℝ) ^ ρ * X := by
    have hp := mul_le_mul_of_nonneg_right hP
      (by positivity : 0 ≤ (10 : ℝ) ^ ρ * X)
    nlinarith only [hdiag, hp]
  have hpref : 0 ≤ 2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ := by positivity
  calc
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((10 : ℝ) ^ μ * (10 : ℝ) ^ ν + 2 *
          ((10 : ℝ) ^ ρ * (C * P * X))) :=
      (positiveBilinearL1_vdc μ ν ρ hρν b hb).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hcorrsum (by norm_num : (0 : ℝ) ≤ 2))) hpref)
    _ ≤ (2 * (10 : ℝ) ^ μ * (10 : ℝ) ^ ν / (10 : ℝ) ^ ρ) *
        ((1 + 2 * C) * P * (10 : ℝ) ^ ρ * X) := by
      apply mul_le_mul_of_nonneg_left _ hpref
      simpa only [mul_assoc] using hin
    _ = (2 + 4 * C) * P * ((10 : ℝ) ^ (μ + ν) * X) := by
      rw [pow_add]
      field_simp
      ring
    _ = _ := by
      dsimp [X, P]
      rw [← Real.rpow_natCast (10 : ℝ) (μ + ν), ← Real.rpow_add (by norm_num)]
      congr 2
      ring

end P259


/- TypeIIRectangle.lean -/

open scoped BigOperators

namespace P259
variable [Phase]

lemma exists_typeII_rectangle_bound {c η : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ [Phase], DecimalBounds c η → ∀ μ ν : ℕ,
      μ ≤ ν → c * (μ + ν : ℕ) / 6 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
      positiveBilinearL1 μ ν b ≤
        C * (10 : ℝ) ^ ((1 - c ^ 2 / 96) * (μ + ν : ℕ)) := by
  let ξ : ℝ := c ^ 2 / 24
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hε : 0 < ξ / 4 := by positivity
  obtain ⟨K, hK, hcorr⟩ := exists_parityCorrelation_bound (c := c) (η := η) hε
  obtain ⟨A, hA, hpoly⟩ := exists_polynomial_decimal_bound 3 hε
  let D : ℝ := 10 * (2 + 4 * K) * A
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, ?_⟩
  intro inst hb μ ν hμν hwindow b hbcoef
  obtain ⟨ρ, hρν, hfour, hsecond, hfloor⟩ :=
    typeII_floor_parameters hb.c_pos hb.c_small μ ν hμν hwindow
  have hcorr' (r : ℕ) (hr : 0 < r) (hrρ : r < 10 ^ ρ) :
      parityCorrelationL1 (10 ^ μ) (10 ^ ν - r) r ≤
        K * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + ξ / 4) * (μ + ν : ℕ) - ρ) :=
    hcorr hb μ ν ρ (10 ^ ν - r) r (Nat.sub_le _ _) hr hrρ hρν hfour hsecond
  have hsquare := positiveBilinearL1_square_bound hε.le hK.le μ ν ρ
    (by omega) b hbcoef hcorr'
  have hfloor' : ξ * (μ + ν : ℕ) - 1 ≤ ρ := hfloor
  have hexp : (2 + ξ / 4) * (μ + ν : ℕ) - (ρ : ℝ) ≤
      (2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1 := by linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hexp
  have hpoly' := hpoly (μ + ν)
  have hbound : (positiveBilinearL1 μ ν b) ^ 2 ≤
      D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    calc
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 + ξ / 4) * (μ + ν : ℕ) - ρ) := hsquare
      _ ≤ (2 + 4 * K) * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 + 4 * K) * (A * (10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ))) *
          (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly' (by positivity)) (by positivity)
      _ = D * (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
        dsimp [D]
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 10), Real.rpow_one]
        calc
          _ = (10 * (2 + 4 * K) * A) *
              ((10 : ℝ) ^ ((ξ / 4) * (μ + ν : ℕ)) *
                (10 : ℝ) ^ ((2 - 3 * ξ / 4) * (μ + ν : ℕ))) := by ring
          _ = _ := by
            rw [← Real.rpow_add (by norm_num)]
            congr 2
            ring
  have hsqr : ((10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ))) ^ 2 =
      (10 : ℝ) ^ ((2 - ξ / 2) * (μ + ν : ℕ)) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    congr 1
    ring
  have hDsq : D ≤ (D + 1) ^ 2 := by nlinarith [sq_nonneg D]
  have hout : positiveBilinearL1 μ ν b ≤
      (D + 1) * (10 : ℝ) ^ ((1 - ξ / 4) * (μ + ν : ℕ)) := by
    apply (sq_le_sq₀ (positiveBilinearL1_nonneg μ ν b) (by positivity)).mp
    rw [mul_pow, hsqr]
    exact hbound.trans (mul_le_mul_of_nonneg_right hDsq (by positivity))
  have hτ : ξ / 4 = c ^ 2 / 96 := by dsimp [ξ]; ring
  rwa [hτ] at hout

end P259



namespace P259
lemma vaughan_inputs : VaughanInputs := by
  intro C hC0 hC100
  letI : Phase := ⟨1,1,by simp,by simp⟩
  obtain ⟨c₀, hc₀, hc₀small, hshort⟩ := exists_shortBounds hC0 hC100
  obtain ⟨η, hη, hηsmall, hf⟩ := exists_fourierFibre_bound
  let c := min c₀ ((1 - 2 * η) / 8)
  have hc : 0 < c := lt_min hc₀ (by linarith)
  have hc₁ : c ≤ c₀ := min_le_left _ _
  have hc₂ : c < 1/100 := hc₁.trans_lt hc₀small
  obtain ⟨K,hK,hrect⟩ := exists_typeII_rectangle_bound (η := η) hc
  refine ⟨c,η,K,hc,hc₂,hK,?_⟩
  intro inst hgood
  obtain ⟨hs,hb⟩ := hshort c η hc hc₁ hη hηsmall hgood
  exact ⟨hs, hrect ⟨hc,hc₂,hη,hηsmall,min_le_right _ _,
    norm_decimalFourier_of_block_bound hb,hf,hs.progression,hs.typeI⟩⟩

theorem cubic_prime_bound : OMA.R_oeis_a091366_c2_R1.H2 := by
  letI : Phase := ⟨1,1,by simp,by simp⟩
  exact prime_bound_of_mangoldt (uniform_of_inputs vaughan_inputs)

end P259

end

/- QPhase.lean -/
namespace P259
open Finset
private lemma quant_cubicMask_le_ten {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) : ‖cubicMask u v z‖ ≤ 10 := by
  unfold cubicMask
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hu, hv, hz]

private lemma gap_square {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) (d : ℕ) (hd : 0 < d) (hd' : d < 10) :
    ‖u ^ (d ^ 3) * v ^ d * z ^ d - 1‖ ^ 2 ≤ 100 - 10 * ‖cubicMask u v z‖ := by
  let F := fun n : ℕ => u ^ (n ^ 3) * v ^ n * z ^ n
  have hF (n : ℕ) : ‖F n‖ = 1 := by simp [F, norm_pow, hu, hv, hz]
  have h0 : 0 ∈ range 10 := by decide
  have hi : d ∈ (range 10).erase 0 := mem_erase.mpr ⟨hd.ne', mem_range.mpr hd'⟩
  let T := ((range 10).erase 0).erase d
  have hcard : T.card = 8 := by
    unfold T
    rw [card_erase_of_mem hi, card_erase_of_mem h0, card_range]
  have hrest : ‖∑ k ∈ T, F k‖ ≤ 8 := by
    refine (norm_sum_le T F).trans ?_
    simp [hF,hcard]
  have heq : cubicMask u v z = (1 + F d) + ∑ k ∈ T, F k := by
    change ∑ n ∈ range 10, F n = _
    rw [← add_sum_erase _ F h0, ← add_sum_erase _ F hi, ← add_assoc]
    simp [F, T]
  have hsmall : ‖cubicMask u v z‖ ≤ ‖(1 : ℂ) + F d‖ + 8 := by
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hrest)
  have hp := parallelogram_law_with_norm ℝ (F d) (1 : ℂ)
  rw [hF, norm_one, add_comm (F d) 1] at hp
  have h2 := norm_add_le (1 : ℂ) (F d)
  rw [norm_one, hF] at h2
  change ‖F d - 1‖ ^ 2 ≤ _
  nlinarith only [hp,hsmall,h2,sq_nonneg (‖(1 : ℂ) + F d‖-2)]

private lemma unit_pow_sub {a : ℂ} (ha : ‖a‖ = 1) (n : ℕ) :
    ‖a ^ n - 1‖ ≤ (n : ℝ) * ‖a - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n+1) - 1 = (a ^ n - 1) * a + (a - 1) by ring,
      Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul, ha, mul_one]
    exact add_le_add ih le_rfl

private lemma triangle_one {a b : ℂ} : ‖a - b‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  simpa only [sub_sub_sub_cancel_right] using norm_sub_le (a - 1) (b - 1)

private lemma triple_gap {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hz : ‖z‖ = 1) (hv3 : v ^ 3 = 1) :
    ‖u ^ 9 - 1‖ ^ 2 + ‖u ^ 6 - 1‖ ^ 2 ≤
      130 * (100 - ‖cubicMask u v z * cubicMask u v (z ^ 10)‖) := by
  let D := 100 - ‖cubicMask u v z * cubicMask u v (z ^ 10)‖
  have hz' : ‖z ^ 10‖ = 1 := by simp [norm_pow, hz]
  have h1 : 100 - 10 * ‖cubicMask u v z‖ ≤ D := by
    unfold D
    rw [norm_mul, mul_comm 10]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (quant_cubicMask_le_ten hu hv hz') (norm_nonneg _)) _
  have h2 : 100 - 10 * ‖cubicMask u v (z ^ 10)‖ ≤ D := by
    unfold D
    rw [norm_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (quant_cubicMask_le_ten hu hv hz) (norm_nonneg _)) _
  have hd : 0 ≤ D := le_trans (by linarith only [quant_cubicMask_le_ten hu hv hz]) h1
  let a := u * v * z
  let b := u ^ 8 * v ^ 2 * z ^ 2
  let w := u * v * z ^ 10
  have na : ‖a‖ = 1 := by simp [a,hu,hv,hz]
  have nw : ‖w‖ = 1 := by simp [w,hu,hv,hz']
  have ha : ‖a - 1‖ ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    simpa [a] using (gap_square hu hv hz 1 (by decide) (by decide)).trans h1
  have hb : ‖b - 1‖ ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    exact (gap_square hu hv hz 2 (by decide) (by decide)).trans h1
  have hw : ‖w - 1‖ ≤ Real.sqrt D := by
    apply Real.le_sqrt_of_sq_le
    simpa [w] using (gap_square hu hv hz' 1 (by decide) (by decide)).trans h2
  have h9 : ‖u ^ 9 - 1‖ ≤ 11 * Real.sqrt D := calc
    _ = ‖(u ^ 9 - 1) * w‖ := by rw [norm_mul, nw, mul_one]
    _ = ‖a ^ 10 - w‖ := by
      have eq : a ^ 10 = u ^ 9 * w := by
        have hv9 : v ^ 9 = 1 := by rw [show 9 = 3*3 by decide, pow_mul, hv3, one_pow]
        unfold a w
        rw [mul_pow, mul_pow, show v ^ 10 = v ^ 9 * v by ring, hv9]
        ring
      rw [eq, sub_mul, one_mul]
    _ ≤ ‖a ^ 10 - 1‖ + ‖w - 1‖ := triangle_one
    _ ≤ _ := by
      have h := unit_pow_sub na 10
      norm_num at h
      linarith only [h,ha,hw]
  have h6 : ‖u ^ 6 - 1‖ ≤ 3 * Real.sqrt D := calc
    _ = ‖(u ^ 6 - 1) * a ^ 2‖ := by rw [norm_mul, norm_pow, na, one_pow, mul_one]
    _ = ‖b - a ^ 2‖ := by unfold a b; congr 1; ring
    _ ≤ ‖b - 1‖ + ‖a ^ 2 - 1‖ := triangle_one
    _ ≤ _ := by
      have h := unit_pow_sub na 2
      norm_num at h
      linarith only [h,ha,hb]
  have h9' := pow_le_pow_left₀ (norm_nonneg _) h9 2
  have h6' := pow_le_pow_left₀ (norm_nonneg _) h6 2
  change _ ≤ 130 * D
  nlinarith only [h9',h6',Real.sq_sqrt hd]

noncomputable def centeredDistance (x : ℝ) := (x - round x) ^ 2
noncomputable def expPhase (x : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x)

private lemma phase_distance (x : ℝ) :
    16 * centeredDistance x ≤ ‖expPhase x - 1‖ ^ 2 := by
  let t := x - round x
  have ht : |t| ≤ 1/2 := abs_sub_round x
  have heq : expPhase x = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold expPhase t
    push_cast
    rw [show Complex.I * (2 * Real.pi * ((x:ℂ) - (round x : ℂ))) =
          2 * Real.pi * Complex.I * x - (round x : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hs : |Real.pi * t| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hb := Real.mul_abs_le_abs_sin hs
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hb
  rw [heq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hc : 4 * |t| ≤ 2 * |Real.sin (Real.pi * t)| := by linarith only [hb]
  have hb' := pow_le_pow_left₀ (by positivity) hc 2
  rw [mul_pow, sq_abs] at hb'
  change 16 * t ^ 2 ≤ _
  norm_num at hb'
  exact hb'

theorem cubicMask_distance (x : ℝ) {v z : ℂ} (hv : ‖v‖ = 1) (hv3 : v ^ 3 = 1)
    (hz : ‖z‖ = 1) :
    ‖cubicMask (expPhase x) v z * cubicMask (expPhase x) v (z ^ 10)‖ ≤
      100 - (centeredDistance (9*x) + centeredDistance (6*x)) / 10 := by
  have hu : ‖expPhase x‖ = 1 := by
    simp [expPhase, Complex.norm_exp]
  have hp (n : ℕ) : expPhase x ^ n = expPhase (n*x) := by
    unfold expPhase
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have h := triple_gap hu hv hz hv3
  rw [hp,hp] at h
  norm_num at h
  rw [norm_mul]
  have hnn : 0 ≤ centeredDistance (9*x) + centeredDistance (6*x) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [h, hnn, phase_distance (9*x), phase_distance (6*x)]

end P259

/- QTypeII.lean -/
namespace P259
open Finset
/-- If the product crosses a boundary on translating a by r, any larger
    argument whose product has the same quotient must be less than a+r. -/
private lemma carry_close {m a b Q r : ℕ} (hQ : 0 < Q)
    (hc : Q ≤ (m * a) % Q + m * r) (he : (m * a) / Q = (m * b) / Q) :
    b < a + r := by
  by_contra! h
  have he' := Nat.mod_add_div (m * b) Q
  rw [← he] at he'
  have ha := Nat.mod_add_div (m * a) Q
  have hb := Nat.mod_lt (m * b) hQ
  have hm := Nat.mul_le_mul_left m h
  rw [Nat.mul_add] at hm
  omega

private lemma close_mod_eq {a b B : ℕ} (h : a % B = b % B)
    (ha : a < b+B) (hb : b < a+B) : a = b := by
  have h1 := Nat.mod_add_div a B
  have h2 := Nat.mod_add_div b B
  rcases lt_trichotomy (a / B) (b / B) with hlt | heq | hgt
  · have h3 := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at h3
    omega
  · rw [heq] at h1
    omega
  · have h3 := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at h3
    omega

/-- The triple (m, ⌊mn/Q⌋, n mod 10^ρ) uniquely identifies every carrying pair.
    Counting these triples avoids the maximum order estimate for d(n). -/
lemma quant_card_badCarryPairs {μ ν ρ r : ℕ} (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ) :
    (badCarryPairs μ ν ρ r).card ≤ 2 * 10 ^ (μ + ν - ρ) := by
  let Q := 10 ^ (μ + 2 * ρ)
  let T := (Finset.Icc 1 (10 ^ μ)).product
    ((Finset.range (10 ^ (ν - 2*ρ) + 1)).product (Finset.range (10 ^ ρ)))
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : (badCarryPairs μ ν ρ r).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x.1, x.1 * x.2 / Q, x.2 % 10 ^ ρ))
    · intro x hx
      obtain ⟨hbox,_⟩ := Finset.mem_filter.mp hx
      obtain ⟨hm,hn⟩ := Finset.mem_product.mp hbox
      have hbound := Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hn).2
      rw [← pow_add] at hbound
      have hdiv : 10 ^ (μ + ν) / Q = 10 ^ (ν - 2 * ρ) := by
        unfold Q
        rw [show μ + ν = (ν - 2 * ρ) + (μ + 2 * ρ) by omega, pow_add]
        exact Nat.mul_div_left _ hQ
      have hl : x.1 * x.2 / Q ≤ 10 ^ (μ + ν) / Q := Nat.div_le_div_right hbound
      rw [hdiv] at hl
      exact Finset.mem_product.mpr ⟨hm, Finset.mem_product.mpr ⟨
        Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
        Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))⟩⟩
    · rintro ⟨m,a⟩ hma ⟨n,b⟩ hnb he
      have hac := (Finset.mem_filter.mp hma).2
      have hbc := (Finset.mem_filter.mp hnb).2
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, heq, hmod⟩ := he
      have hba := carry_close hQ hac heq
      have hab := carry_close hQ hbc heq.symm
      have h := close_mod_eq hmod (by omega) (by omega)
      rw [h]
  unfold T at hc
  simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range,
    Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hp : 1 ≤ 10 ^ (ν - 2 * ρ) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 10 ^ μ * ((10 ^ (ν - 2*ρ) + 1) * 10 ^ ρ) := hc
    _ ≤ 10 ^ μ * ((2 * 10 ^ (ν - 2*ρ)) * 10 ^ ρ) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2 * 10 ^ (μ + ν - ρ) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm _ 2, ← pow_add, ← pow_add]
      congr 2
      omega
lemma quant_floor_parameters {c : ℝ} (hc : 0 < c) (hcsmall : c < 1 / 100)
    (μ ν : ℕ) (hμν : μ ≤ ν) (hwindow : ((μ + ν : ℕ) : ℝ) / 18 ≤ μ) :
    ∃ ρ : ℕ, 2 * ρ ≤ ν ∧
      4 * (ρ : ℝ) ≤ c * μ ∧
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) ∧
      c / 256 * (μ + ν : ℕ) - 1 ≤ ρ := by
  let ξ := c / 256
  let ρ : ℕ := ⌊ξ * (μ + ν : ℕ)⌋₊
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hξsmall : ξ ≤ 1 / 4 := by
    dsimp [ξ]
    nlinarith
  have hfloor : (ρ : ℝ) ≤ ξ * (μ + ν : ℕ) := Nat.floor_le (by positivity)
  have hfloor' : ξ * (μ + ν : ℕ) < (ρ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum : ((μ + ν : ℕ) : ℝ) = (μ : ℝ) + ν := by push_cast; rfl
  have hμνR : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have hS : (0 : ℝ) ≤ (μ + ν : ℕ) := Nat.cast_nonneg _
  have hρν : 2 * ρ ≤ ν := by
    have hmul := mul_le_mul_of_nonneg_right hξsmall hS
    have hh : 2 * (ρ : ℝ) ≤ ν := by nlinarith
    exact_mod_cast hh
  have hfour : 4 * (ρ : ℝ) ≤ c * μ := by
    have hmul := mul_le_mul_of_nonneg_left hwindow hc.le
    dsimp [ξ] at hfloor
    nlinarith
  have hsecond : (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) := by
    have hgap : 0 ≤ c * (2 - c) * (μ + ν : ℕ) :=
      mul_nonneg (mul_nonneg hc.le (by linarith)) (Nat.cast_nonneg _)
    have hhalf := mul_le_mul_of_nonneg_left hμνR (by linarith : 0 ≤ 2 - c)
    dsimp [ξ] at hfloor
    nlinarith
  refine ⟨ρ, hρν, hfour, hsecond, ?_⟩
  dsimp [ξ] at hfloor'
  linarith

lemma quant_carry_error_bound [Phase] (μ ν ρ r : ℕ) (hρ : 2 * ρ ≤ ν) (hr : r < 10 ^ ρ)
    (s t : Finset ℕ) (hs : s ⊆ Finset.Icc 1 (10 ^ μ)) (ht : t ⊆ Finset.Icc 1 (10 ^ ν)) :
    (∑ n ∈ t, ‖∑ m ∈ s, carryError (μ + 2 * ρ) r (m, n)‖) ≤
      4 * (10 : ℝ) ^ ((1 + (0:ℝ)) * (μ + ν : ℕ) - ρ) := by
  have hh := sum_correlation_carry_error_le μ ν ρ r s t hs ht
  have hcard : ((badCarryPairs μ ν ρ r).card : ℝ) ≤ 2 * (10 : ℝ) ^ (μ + ν - ρ) := by
    exact_mod_cast quant_card_badCarryPairs hρ hr
  rw [add_zero, one_mul, ← Nat.cast_sub (by omega : ρ ≤ μ + ν), Real.rpow_natCast]
  linarith only [hh,hcard]

lemma quant_parityCorrelation_bound {c η : ℝ} [Phase] :
    DecimalBounds c η → ∀ μ ν ρ N r : ℕ,
      N ≤ 10 ^ ν → 0 < r → r < 10 ^ ρ →
      2 * ρ ≤ ν → 4 * (ρ : ℝ) ≤ c * μ →
      (2 - c) * μ + 6 * (ρ : ℝ) ≤ (μ + ν : ℕ) →
      parityCorrelationL1 (10 ^ μ) N r ≤
        8004 * ((μ + ν : ℕ) + 1 : ℝ) ^ 3 *
          (10 : ℝ) ^ ((1 + (0:ℝ)) * (μ + ν : ℕ) - ρ) := by
  intro hb μ ν ρ N r hN hr hrρ hρν hfour hsecond
  have ht := truncatedCorrelationL1_decimal_bound hb μ ν ρ 1 (10 ^ μ) 1 N r
    le_rfl hN hr hrρ hρν hfour hsecond
  have he := quant_carry_error_bound μ ν ρ r hρν hrρ
    (Finset.Icc 1 (10 ^ μ)) (Finset.Icc 1 N) (Finset.Subset.refl _)
    (by
      intro n hn
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hN⟩)
  have hp : 1 ≤ ((μ + ν : ℕ) + 1 : ℝ) ^ 3 :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) (μ+ν)])
  rw [add_zero, one_mul] at he ⊢
  have hep := mul_le_mul_of_nonneg_right hp
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10) (((μ + ν : ℕ) : ℝ) - ρ))
  have hsum := (parityCorrelationL1_le_truncated (μ + 2 * ρ) (10 ^ μ) N r).trans
    (add_le_add ht he)
  linarith only [hsum,hep]

/-- The Type II exponent is linear in c when the Vaughan cutoffs are independent
of c. All constants are absolute, in particular independent of the phase. -/
lemma quant_typeII {η : ℝ} :
    ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ, ∀ [Phase], DecimalBounds c η → ∀ μ ν : ℕ,
      μ ≤ ν → ((μ + ν : ℕ) : ℝ) / 18 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
      positiveBilinearL1 μ ν b ≤
        K * (((μ + ν : ℕ) : ℝ) + 1)^3 * (10 : ℝ)^((1 - c/512) * (μ+ν : ℕ)) := by
  refine ⟨1000,by norm_num,?_⟩
  intro c inst hb μ ν hμν hwindow b hbcoef
  obtain ⟨ρ, hρν, hfour, hsecond, hfloor⟩ :=
    quant_floor_parameters hb.c_pos hb.c_small μ ν hμν hwindow
  have hsquare := positiveBilinearL1_square_bound (ε := 0) (C := 8004)
    le_rfl (by norm_num) μ ν ρ (by omega) b hbcoef (fun r hr hrρ =>
      quant_parityCorrelation_bound hb μ ν ρ (10 ^ ν - r) r (Nat.sub_le _ _)
        hr hrρ hρν hfour hsecond)
  let P := ((μ + ν : ℕ) + 1 : ℝ) ^ 3
  have hp : 1 ≤ P := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) (μ+ν)])
  have hexp : (2 + (0:ℝ)) * (μ + ν : ℕ) - (ρ : ℝ) ≤
      (1 - c / 512) * (μ + ν : ℕ) * 2 + 1 := by linarith only [hfloor]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hexp
  have hpow' : (10 : ℝ) ^ ((1 - c/512) * (μ + ν : ℕ) * 2 + 1) =
      ((10 : ℝ) ^ ((1 - c/512) * (μ + ν : ℕ))) ^ 2 * 10 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [hpow'] at hpow
  have hpoly : (2 + 4 * 8004) * P * 10 ≤ (1000 * P) ^ 2 := by
    nlinarith only [hp, mul_nonneg (by linarith : 0 ≤ P) (sub_nonneg.mpr hp)]
  apply (sq_le_sq₀ (positiveBilinearL1_nonneg μ ν b) (by positivity)).mp
  rw [mul_pow]
  exact (hsquare.trans (mul_le_mul_of_nonneg_left hpow (by positivity))).trans (by
    rw [← mul_assoc, mul_right_comm _ _ (10:ℝ)]
    exact mul_le_mul_of_nonneg_right hpoly (by positivity))

end P259

/- TypeIPrefix.lean -/
/- Cauchy estimate for the first two decimal blocks of a Type I prefix. -/
namespace P259
open Finset
open scoped ComplexConjugate
variable [Phase]

omit [Phase] in
lemma root_orthogonal {m : ℕ} [NeZero m] (x y : ℕ) :
    (∑ a : ZMod m, ZMod.stdAddChar a ^ x * conj (ZMod.stdAddChar a ^ y)) =
      if x ≡ y [MOD m] then (m : ℂ) else 0 := by
  have he (a : ZMod m) :
      ZMod.stdAddChar a ^ x * conj (ZMod.stdAddChar a ^ y) =
      ZMod.stdAddChar (a * ((x : ZMod m) - (y : ZMod m))) := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
      ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    simp only [nsmul_eq_mul]
    congr 1
    ring
  simp_rw [he]
  simpa only [sub_eq_zero, ZMod.natCast_eq_natCast_iff, ZMod.card, Nat.cast_ite,
    Nat.cast_zero] using
    (AddChar.sum_mulShift (R' := ℂ) ((x : ZMod m) - (y : ZMod m)) (ZMod.isPrimitive_stdAddChar m))

omit [Phase] in
lemma count_residue (B m d i : ℕ) (hm : 0 < m) (hB : m ≤ B) :
    m * ((range B).filter fun j => d*i ≡ d*j [MOD m]).card ≤ 2*B*Nat.gcd m d := by
  let g := Nat.gcd m d
  let q := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hm
  have he : q*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  have hq : 0 < q := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, zero_mul] at he; omega
  have hqB : q ≤ B := (Nat.div_le_self m g).trans hB
  let S := (range B).filter fun j => d*i ≡ d*j [MOD m]
  have hn : S.card ≤ B/q+1 := by
    rw [← card_range (B/q+1)]
    refine card_le_card_of_injOn (fun j => j/q) ?_ ?_
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
    · intro j hj k hk heq
      have h := ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2).cancel_left_div_gcd hm
      change j % q = k % q at h
      change j/q = k/q at heq
      exact (Nat.mod_add_div j q).symm.trans (by rw [heq,h,Nat.mod_add_div])
  have hn' : q*S.card ≤ 2*B := by
    refine (Nat.mul_le_mul_left _ hn).trans ?_
    rw [Nat.mul_add, mul_one]
    have h := Nat.mul_div_le B q
    omega
  change m*S.card ≤ 2*B*g
  calc
    _ = q*S.card*g := by rw [mul_right_comm, he]
    _ ≤ _ := Nat.mul_le_mul_right _ hn'

lemma sample_energy {m : ℕ} [NeZero m] (b d : ℕ) (hm : m ≤ 10^b) :
    (∑ a : ZMod m, ‖blockPolynomial b (ZMod.stdAddChar a ^ d)‖^2) ≤
      2*((10:ℝ)^b)^2 * (Nat.gcd m d : ℝ) := by
  let B := 10^b
  let P (a : ZMod m) := blockPolynomial b (ZMod.stdAddChar a ^ d)
  have e : (∑ a : ZMod m, P a * conj (P a)) =
      ∑ i ∈ range B, ∑ j ∈ range B,
      (parityChar i * conj (parityChar j)) * (if d*i ≡ d*j [MOD m] then (m:ℂ) else 0) := by
    simp only [P,blockPolynomial, ← pow_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := range B) (t := range B)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← root_orthogonal, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have ere : (∑ a : ZMod m, ‖P a‖^2) =
      ‖∑ a : ZMod m, P a * conj (P a)‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [show (∑ a : ZMod m, ‖blockPolynomial b (ZMod.stdAddChar a ^ d)‖^2) =
      ∑ a : ZMod m, ‖P a‖^2 by rfl, ere, e]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range B, 2*(B:ℝ)*(Nat.gcd m d:ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, norm_parityChar, one_mul, apply_ite norm, norm_zero,
        Complex.norm_natCast]
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact_mod_cast count_residue B m d i (Nat.pos_of_ne_zero (NeZero.ne m)) hm
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; unfold B; push_cast; ring

end P259

namespace P259
open Finset
variable [Phase]

lemma sampled_pair {m : ℕ} [NeZero m] (b : ℕ) (hm : m ≤ 10^b) :
    (∑ a : ZMod m, ‖blockPolynomial b (ZMod.stdAddChar a)‖ *
      ‖blockPolynomial b (ZMod.stdAddChar a ^ (10^b:ℕ))‖) ≤
      4*((10:ℝ)^b)^2 * (Nat.gcd m (10^b) : ℝ) := by
  have hg : (1:ℝ) ≤ (Nat.gcd m (10^b) : ℝ) := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left (10^b) (NeZero.pos m))
  have E := sample_energy b 1 hm
  simp only [pow_one, Nat.gcd_one_right, Nat.cast_one, mul_one] at E
  calc
    _ ≤ ∑ a : ZMod m, (‖blockPolynomial b (ZMod.stdAddChar a)‖^2 +
        ‖blockPolynomial b (ZMod.stdAddChar a ^ (10^b:ℕ))‖^2) := by
      refine sum_le_sum ?_
      intro a _
      have h (x y : ℝ) : x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
      exact h _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      linarith only [E, sample_energy b (10^b) hm,
        mul_le_mul_of_nonneg_left hg (sq_nonneg ((10:ℝ)^b))]

lemma first_block_split (b j : ℕ) (z : ℂ) :
    blockPolynomial (b+j) z =
      blockPolynomial b z * blockPolynomial j (z ^ (10 ^ b : ℕ)) := by
  unfold blockPolynomial
  rw [pow_add, sum_blocks]
  have h (a d : ℕ) (hd : d ∈ range (10^b)) :
      parityChar (10^b * a + d) * z ^ (10^b * a + d) =
        (parityChar d * z ^ d) * (parityChar a * (z ^ (10^b:ℕ)) ^ a) := by
    rw [Nat.add_comm (10^b * a) d, parityChar_append b a d (mem_range.mp hd),
      pow_add, pow_mul]
    ring
  simp_rw [Finset.sum_congr rfl (fun d hd => h _ d hd), ← Finset.sum_mul,
    ← Finset.mul_sum]

lemma typeI_block_bound (L b : ℕ) (c : ℝ) (hcs : c < 1/100)
    (h : ∀ (j:ℕ) (z:ℂ), ‖z‖ = 1 → ‖blockPolynomial j z‖ ≤ 10*(10:ℝ)^((1-c)*j))
    (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) (hj : j ≤ L) :
    ‖blockPolynomial j z‖ ≤ ((10:ℝ)^b)^2 +
      (‖blockPolynomial b z‖ * ‖blockPolynomial b (z ^ (10^b : ℕ))‖) *
      (10 * (10:ℝ)^((1-c)*((L:ℝ)-2*b))) := by
  by_cases hjb : j < b+b
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold blockPolynomial
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_parityChar, norm_pow, hz, one_pow, one_mul,
      sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    rw [sq, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hjb.le
  · refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    let k := j-(b+b)
    have hk : j = b+(b+k) := by unfold k; omega
    rw [hk, first_block_split, first_block_split b k, ← mul_assoc,
      norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (h k _ (by simp only [norm_pow, hz, one_pow])).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hi : ((b:ℝ)+(b+k)) ≤ L := by exact_mod_cast (hk ▸ hj : b + (b + k) ≤ L)
    linarith

omit [Phase] in
lemma typeI_scales (L b m : ℕ) (hL : 6*b ≤ L) (hm : m ≤ 10^b)
    (c : ℝ) (hc : 0 < c) (hcs : c < 1/100) :
    (m:ℝ) ≤ 10 * (10:ℝ)^((1-c)*((L:ℝ)-2*b)) ∧
    ((10:ℝ)^b)^2 * (10 * (10:ℝ)^((1-c)*((L:ℝ)-2*b))) ≤
      10 * (10:ℝ)^((1-c/2)*L) := by
  have h6 : (6:ℝ)*b ≤ L := by exact_mod_cast hL
  have hb : (0:ℝ) ≤ b := by positivity
  constructor
  · refine le_trans (show (m:ℝ) ≤ (10:ℝ)^b by exact_mod_cast hm) ?_
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 10 by norm_num))
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1-c by linarith),
      mul_le_mul_of_nonneg_right hcs.le hb]
  · rw [mul_left_comm, sq, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<10)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h6 hc.le]

end P259

namespace P259
open Finset
variable [Phase]

omit [Phase] in
lemma typeI_combine (m S W Q g : ℝ) (hS : 0 ≤ S) (hW : 0 ≤ W) (hg : 1 ≤ g)
    (hm : m ≤ W) (hq : S*W ≤ 10*Q) :
    m*S + (4*S*g) * W ≤ 100*Q*g := by
  have hg' := zero_le_one.trans hg
  have hm' : m*S ≤ S*W*g := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hm hS).trans
      (le_mul_of_one_le_right (mul_nonneg hS hW) hg)
  linarith only [hm',mul_le_mul_of_nonneg_right hq hg',
    mul_nonneg (mul_nonneg hS hW) hg']

set_option maxHeartbeats 800000 in
/-- Type I bound for a decimal multiplicative phase, retaining the gcd weight. -/
lemma typeI_prefix (L m t : ℕ) (hm : 0 < m) (hmB : m ≤ 10^(L/6)) (hmt : m*t ≤ 10^L)
    (c : ℝ) (hc : 0 < c) (hcs : c < 1/100)
    (h : ∀ (j:ℕ) (z:ℂ), ‖z‖ = 1 → ‖blockPolynomial j z‖ ≤ 10*(10:ℝ)^((1-c)*j)) :
    ‖∑ n ∈ range (t+1), parityChar (m*n)‖ ≤
      1000 * (L+1:ℝ) * (10:ℝ)^((1-c/2)*L) * ((Nat.gcd m (10^(L/6)) : ℝ) / m) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let b := L / 6
  let g := (Nat.gcd m (10^b) : ℝ)
  let S := ((10:ℝ)^b)^2
  let W := 10 * (10:ℝ)^((1-c)*((L:ℝ)-2*b))
  let Q := (10:ℝ)^((1-c/2)*L)
  let pair (z : ℂ) := ‖blockPolynomial b z‖ * ‖blockPolynomial b (z ^ (10^b : ℕ))‖
  have hpair : (∑ a : ZMod m, pair (ZMod.stdAddChar a)) ≤ 4*S*g := sampled_pair b hmB
  have hg : 1 ≤ g := by
    unfold g
    exact_mod_cast (Nat.gcd_pos_of_pos_left (10^b) hm)
  obtain ⟨hmW,hq⟩ := typeI_scales L b m (Nat.mul_div_le L 6) hmB c hc hcs
  have hfinal : (m:ℝ)*S + (4*S*g)*W ≤ 100*Q*g :=
    typeI_combine _ _ _ _ _ (by unfold S; positivity) (by unfold W; positivity) hg hmW hq
  have hpre (z : ℂ) (hz : ‖z‖=1) :
      ‖prefixPolynomial (m*t+1) z‖ ≤ 10*(L+1:ℝ)*(S + pair z * W) := by
    apply norm_prefixPolynomial_le_blocks_succ L _ (Nat.add_le_add_right hmt 1) z hz
    · refine le_add_of_le_of_nonneg ?_ (by unfold pair W; positivity)
      exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10))
    · exact typeI_block_bound L b c hcs h z hz
  rw [← multiples_filter_range_succ parityChar m t hm, ← mul_div_assoc,
    le_div_iff₀ (show 0 < (m : ℝ) by exact_mod_cast hm), mul_comm]
  calc
    _ = ‖∑ a : ZMod m, prefixPolynomial (m*t+1) (ZMod.stdAddChar a)‖ := by
      rw [prefixPolynomial_character_filter, norm_mul, Complex.norm_natCast]
    _ ≤ ∑ a : ZMod m, ‖prefixPolynomial (m*t+1) (ZMod.stdAddChar a)‖ := norm_sum_le _ _
    _ ≤ ∑ a : ZMod m, 10*(L+1:ℝ)*(S + pair (ZMod.stdAddChar a) * W) :=
      Finset.sum_le_sum (fun a _ => hpre _ (by rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _))
    _ ≤ 10*(L+1:ℝ)*(100*Q*g) := by
      rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, ZMod.card,
        nsmul_eq_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add_right (mul_le_mul_of_nonneg_right hpair (by unfold W; positivity : 0 ≤ W))
          _).trans hfinal) (by positivity)
    _ = _ := by unfold Q g b; ring

end P259

/- QTypeI.lean -/
noncomputable section
namespace P259
open Finset

private lemma ten_card_divisors (b : ℕ) :
    (10^b : ℕ).divisors.card = (b+1)^2 := by
  have h : (2^b : ℕ).Coprime (5^b) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 5))
  rw [show 10^b = (2:ℕ)^b * 5^b by rw [← mul_pow]; rfl, h.card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_five,
    card_map, card_map, card_range, sq]

private lemma sum_multiple_ratio (M B d : ℕ) (h : M ≤ B) (hd : 0 < d) :
    (∑ m ∈ Icc 1 M, if d ∣ m then (d:ℝ) / m else 0) ≤ (harmonic B : ℝ) := by
  rw [← sum_filter, harmonic_eq_sum_Icc, Rat.cast_sum]
  let T := (Icc 1 M).filter fun m => d ∣ m
  have he (m : ℕ) (hm : m ∈ T) : d * (m / d) = m :=
    Nat.mul_div_cancel' (mem_filter.mp hm).2
  have hset : T.image (fun m => m / d) ⊆ Icc 1 B := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp (mem_filter.mp hm).1
    refine mem_Icc.mpr ⟨?_,(Nat.div_le_self m d).trans (hm2.trans h)⟩
    by_contra! hlt
    have hzero : m / d = 0 := Nat.lt_one_iff.mp hlt
    have h0 := he m hm
    rw [hzero, mul_zero] at h0
    omega
  have hinj : Set.InjOn (fun m => m / d) (T : Set ℕ) := by
    intro m hm n hn heq
    exact (he m hm).symm.trans ((congrArg (d * ·) heq).trans (he n hn))
  simp only [Rat.cast_inv, Rat.cast_natCast]
  calc
    _ = ∑ m ∈ T, ((m/d : ℕ) : ℝ)⁻¹ := by
      apply sum_congr rfl
      intro m hm
      have hcast : (m:ℝ) = (d:ℝ) * ((m/d:ℕ):ℝ) := by exact_mod_cast (he m hm).symm
      rw [hcast, div_mul_eq_div_div, div_self (by positivity : (d : ℝ) ≠ 0), one_div]
    _ = ∑ i ∈ T.image (fun m => m / d), (i:ℝ)⁻¹ := (sum_image (f := fun i : ℕ => (i:ℝ)⁻¹) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hset (fun _ _ _ => by positivity)

lemma typeI_coeff_sum (L M :ℕ) (hM : M ≤ 10^(L/6)) :
    ∑ m ∈ Icc 1 M, (Nat.gcd m (10^(L/6)):ℝ) / m ≤ 10 * (L + 1:ℝ)^3 := by
  let b := L/6
  let B : ℕ := 10 ^ b
  have hp : 0 < B := by unfold B; positivity
  calc
    _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ B.divisors,
        if d ∣ m then (d:ℝ) / m else 0 := by
      apply sum_le_sum
      intro m hm
      have hd : Nat.gcd m B ∈ B.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hp.ne'⟩
      have h := single_le_sum (f := fun d => if d ∣ m then (d:ℝ) / m else 0)
        (fun d _ => by split <;> positivity) hd
      simpa only [if_pos (Nat.gcd_dvd_left m B)] using h
    _ = ∑ d ∈ B.divisors, ∑ m ∈ Icc 1 M,
        if d ∣ m then (d:ℝ) / m else 0 := sum_comm
    _ ≤ ∑ _d ∈ B.divisors, 9 * (b + 1:ℝ) := by
      apply sum_le_sum
      intro d hd
      exact (sum_multiple_ratio M B d hM (Nat.pos_of_mem_divisors hd)).trans
        (harmonic_decimal_le b)
    _ = 9 * (b + 1:ℝ)^3 := by
      rw [sum_const, nsmul_eq_mul]
      unfold B
      rw [ten_card_divisors]
      push_cast
      ring
    _ ≤ _ := by
      have hb : (b:ℝ) ≤ L := by exact_mod_cast Nat.div_le_self L 6
      gcongr
      norm_num




variable [Phase]
private lemma progression_initial {m t : ℕ} {B : ℝ}
    (h : ∀ k ≤ t, ‖∑ n ∈ range (k+1), parityChar (m*n)‖ ≤ B) :
    ‖∑ n ∈ Icc 1 t, parityChar (m*n)‖ ≤ B + 1 := by
  have he := sum_range_succ_eq_zero_add_Icc t (fun n => parityChar (m*n))
  simp only [Nat.mul_zero, parityChar_zero] at he
  have hh : ∑ n ∈ Icc 1 t, parityChar (m*n) =
      (∑ n ∈ range (t+1), parityChar (m*n)) - 1 := by rw [he];ring
  rw [hh]
  exact (norm_sub_le _ _).trans (add_le_add (h t le_rfl) (by simp))

private lemma progression_log_initial {L m t : ℕ} (ht : t ≤ 10^L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ≤ t, ‖∑ n ∈ range (k+1), parityChar (m*n)‖ ≤ B) :
    ‖∑ n ∈ Icc 1 t, (Real.log n : ℂ) * parityChar (m*n)‖ ≤
      2 * B * (9 * ((L:ℝ) + 2)) := by
  have he := sum_range_succ_eq_zero_add_Icc t (fun n => (Real.log n : ℂ) * parityChar (m*n))
  simp only [Nat.cast_zero, Real.log_zero, Complex.ofReal_zero, zero_mul, zero_add] at he
  have ht' : t + 1 ≤ 10^(L+1) := by
    rw [pow_succ]
    have : 0 < 10^L := by positivity
    omega
  have hlog := (log_nat_le_decimal ht').trans (log_decimal_le (L+1))
  rw [← he]
  apply (norm_sum_log_mul_le (fun n => parityChar (m*n)) (t+1) B hB ?_).trans
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast at hlog ⊢
    linarith
  · intro k hk
    cases k with
    | zero => simpa using hB
    | succ j => exact h j (by omega)

omit [Phase] in
private lemma qnorm_sum_le (N M : ℕ) (f : ℕ → ℂ) (g : ℕ → ℝ)
    (hnn : ∀ d ∈ Icc 1 M, 0 ≤ g d)
    (h : ∀ d ∈ Icc 1 N, d ≤ M → ‖f d‖ ≤ g d)
    (hz : ∀ d ∈ Icc 1 N, M < d → f d = 0) :
    ‖∑ d ∈ Icc 1 N, f d‖ ≤ ∑ d ∈ Icc 1 M, g d := by
  let T := (Icc 1 N).filter (fun d => d ≤ M)
  have hsub : T ⊆ Icc 1 M := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have he : ∑ d ∈ T, f d = ∑ d ∈ Icc 1 N, f d := by
    apply sum_subset (filter_subset _ _)
    intro d hd hd'
    exact hz d hd (lt_of_not_ge (fun he => hd' (mem_filter.mpr ⟨hd,he⟩)))
  rw [← he]
  exact (norm_sum_le _ _).trans ((sum_le_sum (s := T) (g := g)
    (fun d hd => h d (mem_filter.mp hd).1 (mem_filter.mp hd).2)).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hnn d hd)))

def progresses (L : ℕ) (c : ℝ) : Prop :=
  ∀ m t : ℕ, 0 < m → m ≤ 10^(L/6) → m*t ≤ 10^L →
    ‖∑ n ∈ range (t+1), parityChar (m*n)‖ ≤
      1000 * (L+1:ℝ) * (10:ℝ)^((1-c/2)*L) * ((Nat.gcd m (10^(L/6)) : ℝ) / m)

lemma quant_first_typeI {c : ℝ} (L U N : ℕ) (hN : N ≤ 10^L) (hU : U ≤ 10^(L/6))
    (hp : progresses L c) :
    ‖∑ n ∈ Icc 1 N, ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ ≤
      360000 * (L+1:ℝ)^5 * (10:ℝ)^((1-c/2)*L) := by
  let W := (10:ℝ)^((1-c/2)*L)
  let B := 1000 * (L+1:ℝ) * W
  let F (m : ℕ) := (Nat.gcd m (10^(L/6)) : ℝ) / m
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hF (d : ℕ) : 0 ≤ F d := by unfold F; positivity
  rw [weighted_real_convolution_hyperbola_factored]
  apply (qnorm_sum_le N U _ (fun d => 2 * B * (9 * ((L:ℝ) + 2)) * F d)
    (fun d _ => mul_nonneg (by positivity) (hF d)) ?_ ?_).trans
  · rw [← mul_sum]
    have hs : ∑ d ∈ Icc 1 U, F d ≤ 10 * (L+1:ℝ)^3 := typeI_coeff_sum L U hU
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * B * (9 * ((L:ℝ)+2)))).trans
    have hll : (L:ℝ)+2 ≤ 2*((L:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) L]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hll (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 2*B)) (by positivity : 0 ≤ 10 * (L+1:ℝ)^3)).trans_eq
    unfold B W
    ring
  · intro d hd hdU
    have hd0 := (mem_Icc.mp hd).1
    have hdt : d * (N/d) ≤ 10^L := (Nat.mul_div_le N d).trans hN
    have hi := progression_log_initial (m := d) ((Nat.le_mul_of_pos_left _ hd0).trans hdt)
      (mul_nonneg hB.le (hF d)) (fun k hk => hp d k hd0 (hdU.trans hU)
        ((Nat.mul_le_mul_left d hk).trans hdt))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_right (abs_arithCut_muR_le_one U d) (norm_nonneg _)).trans
    rw [one_mul]
    exact hi.trans_eq (by ring)
  · intro d hd h
    simp [arithCut_apply, Nat.not_le_of_gt h]

omit [Phase] in
lemma quant_exponent_large {c : ℝ} (hc : c < 1/100) (L : ℕ) :
    ((10^(L/6) : ℕ) : ℝ) ≤ (10:ℝ)^((1-c/2)*L) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hd : ((L/6:ℕ) : ℝ) * 6 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 6
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc.le hL]

lemma quant_second_typeI {c : ℝ} (hc : c < 1/100) (L U N : ℕ) (hN : N ≤ 10^L)
    (hU : U * U ≤ 10^(L/6)) (hp : progresses L c) :
    ‖∑ n ∈ Icc 1 N, ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖ ≤
      90009 * (L+1:ℝ)^5 * (10:ℝ)^((1-c/2)*L) := by
  let W := (10:ℝ)^((1-c/2)*L)
  let B := 1000 * (L+1:ℝ) * W
  let G := 9 * (L+1:ℝ)
  let F (m : ℕ) := (Nat.gcd m (10^(L/6)) : ℝ) / m
  have hW : 0 < W := by unfold W; positivity
  have hB : 0 < B := by unfold B; positivity
  have hG : 0 < G := by unfold G; positivity
  have hF (d : ℕ) : 0 ≤ F d := by unfold F; positivity
  rw [weighted_real_convolution_hyperbola_factored]
  apply (qnorm_sum_le N (U*U) _ (fun d => G * (B * F d + 1))
    (fun d _ => mul_nonneg hG.le (add_nonneg (mul_nonneg hB.le (hF d)) zero_le_one)) ?_ ?_).trans
  · rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, mul_one]
    have hs : ∑ d ∈ Icc 1 (U*U), F d ≤ 10 * (L+1:ℝ)^3 := typeI_coeff_sum L _ hU
    have hM : ((U*U:ℕ) : ℝ) ≤ W :=
      (Nat.cast_le.mpr hU).trans (quant_exponent_large hc L)
    have hMW : ((U*U:ℕ) : ℝ) ≤ (L+1:ℝ)^4 * W :=
      hM.trans (le_mul_of_one_le_left hW.le (one_le_pow₀ (by simp)))
    apply (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hs hB.le) hMW) hG.le).trans_eq
    unfold G B W
    ring
  · intro d hd hdU
    have hd0 := (mem_Icc.mp hd).1
    have hdt : d * (N/d) ≤ 10^L := (Nat.mul_div_le N d).trans hN
    have hi := progression_initial (m := d) (t := N/d) (B := B*F d)
      (fun k hk => hp d k hd0 (hdU.trans hU) ((Nat.mul_le_mul_left d hk).trans hdt))
    have hz : (∑ m ∈ Icc 1 (N / d), (zetaR m : ℂ) * parityChar (d * m)) =
        ∑ m ∈ Icc 1 (N / d), parityChar (d * m) := by
      apply sum_congr rfl
      intro m hm
      have hm0 : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hm).1
      simp [zetaR, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]
    rw [norm_mul, hz, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((abs_vaughanA_le_log U U d).trans
      ((log_nat_le_decimal ((mem_Icc.mp hd).2.trans hN)).trans (log_decimal_le L))) hi
      (norm_nonneg _) hG.le
  · intro d hd h
    rw [vaughanA_eq_zero U U d h, Complex.ofReal_zero, zero_mul]

end P259
end

/- QFinish.lean -/
/- The polynomial prefactor is retained throughout. No implicit constant
depends on the two phases, or on the exponent c. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e46e788e37ec2f1dc97639d9641e4924cf388c8/proofs/oeis-a397047.lean#L9426-L9496 (via LTS Wiki)
noncomputable section
namespace P259
open Finset
variable [Phase]

lemma quant_tail_shells {C τ : ℝ} (hC : 0 ≤ C) (L : ℕ)
    (hτ : τ ≤ 1)
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → ((μ + ν : ℕ) : ℝ) / 18 ≤ μ → μ + ν ≤ L + 2 →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤ C * (10 : ℝ) ^ ((1 - τ) * (μ + ν : ℕ)))
    (N : ℕ) (hL : 4 ≤ L) (hN : N ≤ 10 ^ L) :
    let U : ℕ := 10 ^ (L / 12)
    ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤
      200 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by
  dsimp only
  let k : ℕ := (L / 12)
  let U : ℕ := 10 ^ k
  let G : ℝ := Real.log ((10 : ℝ) ^ L)
  let a : ℕ → ℂ := fun n => (arithTail U muR n : ℂ)
  let b : ℕ → ℂ := fun n => (vaughanB U n : ℂ) / (G : ℂ)
  have hG : 0 < G := by
    dsimp [G]
    rw [Real.log_pow]
    exact mul_pos (by exact_mod_cast (by omega : 0 < L)) (Real.log_pos (by norm_num))
  have hGc : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have ha (m : ℕ) (_ : m ∈ Icc 1 (10 ^ L)) : ‖a m‖ ≤ 1 := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using abs_arithTail_muR_le_one U m
  have hb (n : ℕ) (hn : n ∈ Icc 1 (10 ^ L)) : ‖b n‖ ≤ 1 := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (vaughanB_nonneg U n), abs_of_pos hG]
    apply (div_le_one hG).mpr
    exact (vaughanB_le_log U n).trans (log_nat_le_decimal (mem_Icc.mp hn).2)
  have ha0 (m : ℕ) (hm : m ≤ 10 ^ k) : a m = 0 := by
    simp [a, arithTail_apply, U, Nat.not_lt_of_ge hm]
  have hb0 (n : ℕ) (hn : n ≤ 10 ^ k) : b n = 0 := by
    simp only [b, vaughanB_eq_zero U n hn, Complex.ofReal_zero, zero_div]
  have hunit := norm_tail_square_of_rectangles L k N hN a b ha hb ha0 hb0
    C (1 - τ) hC (sub_nonneg.mpr hτ) (by
      intro μ ν hμν hμ hsize g hg
      have hnat : μ + ν ≤ μ * 18 := by unfold k at hμ; omega
      have hfrac : ((μ + ν : ℕ) : ℝ) / 18 ≤ μ :=
        (div_le_iff₀ (by norm_num : (0:ℝ) < 18)).mpr (by exact_mod_cast hnat)
      exact hrect μ ν hμν hfrac hsize g hg)
  have hU1 : 1 ≤ 10 ^ k := one_le_pow₀ (by decide)
  have hscale (n : ℕ) : (G : ℂ) * b n = (vaughanB U n : ℂ) := by
    dsimp [b]
    field_simp
  have he : (∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n) =
      (G : ℂ) * cutoffBilinearSum (Ioc 1 (10 ^ L)) (Ioc 1 (10 ^ L)) a b N := by
    rw [weighted_real_convolution_hyperbola,
      sum_hyperbola_eq_square N (10 ^ L) hN]
    rw [← cutoffBilinearSum_Icc_eq_Ioc _ _ a b (ha0 1 hU1) (hb0 1 hU1)]
    unfold cutoffBilinearSum
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro n hn
    by_cases hp : m * n ≤ N
    · simp only [if_pos hp]
      change (a m * (vaughanB U n : ℂ)) * parityChar (m * n) = _
      rw [← hscale n]
      ring
    · simp [hp]
  change ‖∑ n ∈ Icc 1 N, ((arithTail U muR * vaughanB U) n : ℂ) * parityChar n‖ ≤ _
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  calc
    _ ≤ G * (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_left hunit hG.le
    _ ≤ (9 * (L + 1 : ℝ)) *
        (22 * C * (L + 1 : ℝ) ^ 3 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ))) :=
      mul_le_mul_of_nonneg_right (log_decimal_le L) (by positivity)
    _ = 198 * C * (L + 1 : ℝ) ^ 4 * (10 : ℝ) ^ ((1 - τ) * (L + 2 : ℕ)) := by ring
    _ ≤ _ := by gcongr; norm_num

def shortVaughan (U N : ℕ) : ℝ :=
  ‖∑ n ∈ Icc 1 N,
      (arithCut U ArithmeticFunction.vonMangoldt n : ℂ) * parityChar n‖ +
  ‖∑ n ∈ Icc 1 N,
      ((arithCut U muR * ArithmeticFunction.log) n : ℂ) * parityChar n‖ +
  ‖∑ n ∈ Icc 1 N,
      ((vaughanA U U * zetaR) n : ℂ) * parityChar n‖

lemma quant_mangoldt {c K A : ℝ} {d : ℕ} (hc : 0 < c) (hc' : c < 1 / 100)
    (hK : 0 < K) (hA : 0 < A)
    (hshort : ∀ L N : ℕ, 4 ≤ L → N ≤ 10 ^ L →
      shortVaughan (10 ^ (L/12)) N ≤ A * (L + 1 : ℝ) ^ d * (10 : ℝ) ^ ((1-c/2) * L))
    (hrect : ∀ μ ν : ℕ, μ ≤ ν → ((μ + ν : ℕ) : ℝ) / 18 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤
          K * (((μ + ν : ℕ) : ℝ) + 1)^3 * (10 : ℝ)^((1 - c/512) * (μ + ν : ℕ)))
    (L N : ℕ) (hL : 4 ≤ L) (hN : N ≤ 10 ^ L) :
    ‖mangoldtSum N‖ ≤ (A + 540000 * K) * (L + 1 : ℝ) ^ (d + 7) *
      (10 : ℝ) ^ ((1-c/512)*L) := by
  let B := (L + 1 : ℝ)
  have hB : 1 ≤ B := by unfold B; simp
  have hB' : 0 < B := by linarith
  have htail := quant_tail_shells (C := K * (3 * B)^3) (τ := c/512)
    (by positivity) L (by linarith) (by
      intro μ ν hμ hbox hs b hb
      have ht : ((μ + ν : ℕ) : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hs
      have ht' : ((μ + ν : ℕ) : ℝ) + 1 ≤ 3 * B := by unfold B; linarith
      exact (hrect μ ν hμ hbox b hb).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ht' 3) hK.le) (by positivity))) N hL hN
  have hshift : (10 : ℝ) ^ ((1 - c/512) * ((L+2:ℕ) : ℝ)) ≤
      100 * (10 : ℝ) ^ ((1 - c/512) * L) := by
    push_cast
    calc
      _ ≤ (10 : ℝ) ^ ((1 - c/512) * L + 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith
      _ = _ := by
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 10)]
        norm_num
        ring
  have hshort' : shortVaughan (10 ^ (L/12)) N ≤
      A * B ^ (d + 7) * (10 : ℝ) ^ ((1-c/512) * L) := by
    apply (hshort L N hL hN).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hA.le)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)))
      (by positivity) (by positivity)
  let P := (10 : ℝ) ^ ((1 - c/512) * L)
  have hP : 0 < P := by unfold P; positivity
  have ht := htail.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
  have ht' : 200 * (K * (3 * B)^3) * B^4 * (100 * P) ≤ 540000 * K * B^(d+7) * P := by
    calc
      _ = 540000 * K * B^7 * P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB (by omega)) (by positivity)) hP.le
  exact (mangoldtSum_vaughan_norm_bound (10^(L/12)) N).trans
    ((add_le_add hshort' (ht.trans ht')).trans_eq (by unfold P B; ring))

lemma quant_short {c : ℝ} (hc : c < 1/100) (L N : ℕ) (hN : N ≤ 10^L)
    (hp : progresses L c) :
    shortVaughan (10^(L/12)) N ≤ 450018 * (L + 1 : ℝ)^5 * (10 : ℝ)^((1-c/2)*L) := by
  let U : ℕ := 10^(L/12)
  have hU : U ≤ 10^(L/6) := Nat.pow_le_pow_right (by decide) (by omega)
  have hU' : U*U ≤ 10^(L/6) := by
    unfold U
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs := vaughan_short_sum_le L U N hN
  have hW := (Nat.cast_le (α := ℝ)).mpr hU |>.trans (quant_exponent_large hc L)
  have hG := (log_decimal_le L).trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by simp : (1:ℝ) ≤ (L:ℝ)+1) (by decide : 5 ≠ (0:ℕ))) (by norm_num))
  have hx := hs.trans (mul_le_mul hW hG (Real.log_nonneg (one_le_pow₀ (by norm_num)))
    (by positivity))
  exact (add_le_add (add_le_add hx (quant_first_typeI L U N hN hU hp))
    (quant_second_typeI hc L U N hN hU' hp)).trans_eq (by ring)

omit [Phase] in
lemma quant_unweight {A : ℝ} (hA : 0 < A) (d : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ [Phase], ∀ (L : ℕ) (α : ℝ), 1/2 ≤ α →
      (∀ N : ℕ, N ≤ 10^L → ‖mangoldtSum N‖ ≤ A * ((L:ℝ)+1)^d * (10:ℝ)^(α*L)) →
      ∀ N : ℕ, N ≤ 10^L → ‖signedPrimeSum N‖ ≤ D * ((L:ℝ)+1)^d * (10:ℝ)^(α*L) := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := A + |K|
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D / Real.log 2, div_pos hD (Real.log_pos (by norm_num)), ?_⟩
  intro phase L α hα hM N hN
  let P := (10:ℝ)^(α*L)
  let T := ((L:ℝ)+1)^d
  have hP : 0 < P := by unfold P; positivity
  have hT : 1 ≤ T := one_le_pow₀ (by simp)
  have hT0 : 0 < T := by linarith
  have hW (n : ℕ) (hn : n ≤ 10^L) : ‖weightedPrimeSum n‖ ≤ D*T*P := by
    have hs : Real.sqrt (n:ℝ) ≤ T * P := by
      calc
        _ ≤ Real.sqrt ((10:ℝ)^L) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hn)
        _ = (10:ℝ) ^ ((1/2:ℝ)*L) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
        _ ≤ P := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _))
        _ ≤ _ := le_mul_of_one_le_left hP.le hT
    calc
      _ ≤ ‖mangoldtSum n‖ + ‖mangoldtSum n - weightedPrimeSum n‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le (mangoldtSum n)
          (mangoldtSum n - weightedPrimeSum n)
      _ ≤ A*T*P + K * Real.sqrt n :=
        add_le_add (hM n hn) ((norm_mangoldtSum_sub_weightedPrimeSum_le n).trans (hK n))
      _ ≤ A*T*P + |K| * (T*P) := add_le_add le_rfl
        (mul_le_mul (le_abs_self K) hs (Real.sqrt_nonneg _) (abs_nonneg _))
      _ = _ := by unfold D; ring
  cases N with
  | zero =>
    have he : signedPrimeSum 0 = 0 := by
      simp [signedPrimeSum, Finset.sum_filter, Nat.not_prime_zero]
    rw [he, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hD.le (Real.log_pos (by norm_num)).le)
      hT0.le) hP.le
  | succ n =>
    have ht (t : ℕ) (ht : t ≤ n) :
        ‖∑ j ∈ range t, (Real.log (j + 2 : ℕ) : ℂ) * primeChar (j + 2)‖ ≤ D*T*P := by
      rw [sum_shift_weightedPrime]
      exact hW _ ((Nat.succ_le_succ ht).trans hN)
    have h := norm_sum_le_of_log_weighted primeChar n _ (by positivity : 0 ≤ D*T*P) ht
    rw [sum_shift_primeChar] at h
    exact h.trans_eq (by unfold T P;ring)

omit [Phase] in
private lemma decimal_factors (N : ℕ) (hN : 2 ≤ N) :
    let L := Nat.log 10 N + 4
    N ≤ 10^L ∧ ((10^L:ℕ):ℝ) ≤ 10000 * (N:ℝ) ∧
      ((L:ℝ) + 1) ≤ 6 / (Real.log 2)^3 * (Real.log N)^3 := by
  let k := Nat.log 10 N
  have hp : 0 < N := by omega
  have hk : 10^k ≤ N := Nat.pow_log_le_self 10 hp.ne'
  have hkn : ((10:ℝ)^k) ≤ N := by exact_mod_cast hk
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNlog : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hkl : (k:ℝ) * Real.log 2 ≤ Real.log N := by
    calc
      _ ≤ k * Real.log 10 :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by norm_num)) (by positivity)
      _ = Real.log ((10:ℝ)^k) := (Real.log_pow 10 k).symm
      _ ≤ _ := Real.log_le_log (by positivity) hkn
  change N ≤ 10^(k+4) ∧ ((10^(k+4):ℕ):ℝ) ≤ 10000 * N ∧
    (((k+4:ℕ):ℝ) + 1) ≤ 6 / (Real.log 2)^3 * (Real.log N)^3
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < (10:ℕ)) N).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold k; omega)), ?_, ?_⟩
  · push_cast
    rw [pow_add]
    linarith
  · push_cast
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < (Real.log 2)^3)).mpr
    have hh : ((k:ℝ) + 4 + 1) * Real.log 2 ≤ 6 * Real.log N := by linarith
    have hs := mul_le_mul hh (pow_le_pow_left₀ hlog.le hNlog 2)
      (sq_nonneg (Real.log 2)) (by linarith : 0 ≤ 6 * Real.log N)
    linarith

private lemma signedPrimeSum_le_twice (N : ℕ) (hN : 2 ≤ N) :
    ‖signedPrimeSum N‖ ≤ 2 * (N:ℝ) := by
  unfold signedPrimeSum
  apply (norm_sum_le _ _).trans
  simp only [norm_parityChar, sum_const, nsmul_eq_mul, mul_one]
  have h := card_filter_le (range (N+1)) Nat.Prime
  rw [card_range] at h
  exact_mod_cast h.trans (by omega : N + 1 ≤ 2*N)

private lemma quant_interpolation {c D : ℝ} (hc : 0 < c) (hc' : c < 1/100) (hD : 0 < D)
    (hW : ∀ L N : ℕ, 4 ≤ L → N ≤ 10^L →
      ‖signedPrimeSum N‖ ≤ D * ((L:ℝ)+1)^12 * (10:ℝ)^((1-c/512)*L))
    (N : ℕ) (hN : 2 ≤ N) :
    ‖signedPrimeSum N‖ ≤ ((2 + 10000*D) * (6 / (Real.log 2)^3)) *
      (Real.log N)^3 * (N:ℝ)^(1-(1/6656)*c) := by
  let L := Nat.log 10 N + 4
  let t := (L:ℝ)+1
  let α := 1-c/512
  let δ := (1/6656)*c
  have hα : 0 < α := by unfold α; linarith
  have hα1 : α ≤ 1 := by unfold α; linarith
  have ht : 1 ≤ t := by unfold t; simp
  have ht' : 0 < t := by linarith
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨h1,h2,h3⟩ := decimal_factors N hN
  have hpow : (10:ℝ)^(α*L) ≤ 10000*(N:ℝ)^α := by
    calc
      _ = ((10:ℝ)^L)^α := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      _ ≤ (10000*(N:ℝ))^α :=
        Real.rpow_le_rpow (by positivity) (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2)
          hα.le
      _ ≤ 10000*(N:ℝ)^α := by
        rw [Real.mul_rpow (by norm_num) hNp.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10000) hα1
  have hsharp : ‖signedPrimeSum N‖ ≤ (2+10000*D)*t*(N:ℝ)^(1-δ) := by
    by_cases hs : (N:ℝ)^δ ≤ t
    · calc
        _ ≤ 2 * (N:ℝ) := signedPrimeSum_le_twice N hN
        _ = 2 * (N:ℝ)^δ * (N:ℝ)^(1-δ) := by
          rw [mul_assoc, ← Real.rpow_add hNp, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hs (by positivity) (by positivity)) (by positivity)
    · have hsmall := pow_le_pow_left₀ ht'.le (le_of_not_ge hs) 12
      have he : ((N:ℝ)^δ)^12 * (N:ℝ)^α = (N:ℝ)^(1-δ) := by
        rw [← Real.rpow_mul_natCast hNp.le, ← Real.rpow_add hNp]
        congr 1
        unfold α δ
        push_cast
        ring
      calc
        _ ≤ D * t^12 * (10:ℝ)^(α*L) := hW L N (by unfold L; omega) h1
        _ ≤ D * ((N:ℝ)^δ)^12 * (10000*(N:ℝ)^α) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsmall hD.le) hpow (by positivity) (by positivity)
        _ = 10000 * D * (N:ℝ)^(1-δ) := by rw [← he]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((le_mul_of_one_le_right (by positivity : 0 ≤ 10000*D) ht).trans
            (mul_le_mul_of_nonneg_right (by linarith) ht'.le)) (by positivity)
  exact hsharp.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2+10000*D))
    (by positivity : 0 ≤ (N:ℝ)^(1-δ))).trans_eq (by unfold δ;ring))

end P259
end

namespace P259
open Finset

lemma quant_prime_of_bounds {η : ℝ}
    (hi : ∀ c : ℝ, 0 < c → c < 1 / 100 → ∀ [Phase],
       (∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
         ‖blockPolynomial L z‖ ≤ 10 * (10:ℝ)^((1-c)*L)) → ∀ L : ℕ, progresses L c)
    (hii : ∃ K : ℝ, 0 < K ∧ ∀ c : ℝ, ∀ [Phase], DecimalBounds c η → ∀ μ ν : ℕ,
      μ ≤ ν → ((μ + ν : ℕ) : ℝ) / 18 ≤ μ →
      ∀ b : ℕ → ℂ, (∀ n ∈ Finset.Icc 1 (10 ^ ν), ‖b n‖ ≤ 1) →
        positiveBilinearL1 μ ν b ≤
          K * (((μ + ν : ℕ) : ℝ) + 1)^3 * (10 : ℝ)^((1 - c/512) * (μ + ν : ℕ))) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ c : ℝ, 0 < c → c < 1/100 →
      ∀ [Phase], DecimalBounds c η →
        (∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
          ‖blockPolynomial L z‖ ≤ 10 * (10:ℝ)^((1-c)*L)) →
        ∀ N : ℕ, 2 ≤ N → ‖signedPrimeSum N‖ ≤ A * (Real.log N)^3 * (N:ℝ)^(1-δ*c) := by
  obtain ⟨K,hK,hrect⟩ := hii
  obtain ⟨D,hD,hW⟩ := quant_unweight
    (show 0 < 450018 + 540000*K by positivity) 12
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 + 10000*D) * (6 / (Real.log 2)^3), 1/6656, by positivity, by norm_num, ?_⟩
  intro c hc hc' phase hdb hblock N hN
  refine quant_interpolation hc hc' hD ?_ N hN
  intro L n hL hn
  refine hW L (1-c/512) (by linarith) ?_ n hn
  intro M hM
  exact quant_mangoldt (d := 5) hc hc' hK (by norm_num : (0:ℝ) < 450018)
    (fun j t _ ht => quant_short hc' j t ht (hi c hc hc' hblock j))
    (hrect c hdb) L M hL hM

end P259

/- QEnd.lean -/
namespace P259

lemma quant_prime {η : ℝ} :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ c : ℝ, 0 < c → c < 1/100 →
      ∀ [Phase], DecimalBounds c η →
        (∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
          ‖blockPolynomial L z‖ ≤ 10 * (10:ℝ)^((1-c)*L)) →
        ∀ N : ℕ, 2 ≤ N → ‖signedPrimeSum N‖ ≤ A * (Real.log N)^3 * (N:ℝ)^(1-δ*c) := by
  refine quant_prime_of_bounds ?_ (quant_typeII (η := η))
  intro c hc hc' phase hblock L m t hm hmB hmt
  exact typeI_prefix L m t hm hmB hmt c hc hc' hblock

end P259

/- QLink.lean -/
namespace P259
open Finset OMA.S_oeis_a091366_c2

lemma quant_block [Phase] {c D : ℝ} (hc : c < 1/100)
    (hcD : c ≤ D / (2000 * Real.log 10)) (hg : Good (100 - D/10)) :
    ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
      ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1-c)*L) := by
  let r := (10 : ℝ) ^ (1-c)
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) (by linarith)
  have hr2 : 100 - D/10 ≤ r^2 := by
    have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have h := (le_div_iff₀ (by positivity : 0 < 2000 * Real.log 10)).mp hcD
    have hexp := Real.add_one_le_exp (-2 * c * Real.log 10)
    have he : r^2 = 100 * Real.exp (-2 * c * Real.log 10) := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num only [Nat.cast_ofNat]
      rw [show (1-c)*2 = (2:ℝ) + (-2*c) by ring,
          Real.rpow_add (by norm_num), Real.rpow_two]
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<10)]
      rw [mul_comm (Real.log 10)]
      norm_num
    rw [he]
    linarith only [h,hexp]
  have hpair (z : ℂ) (hz : ‖z‖ = 1) :
      ‖digitMask z * digitMask (z ^ 10)‖ ≤ r ^ 2 := (hg z hz).trans hr2
  intro L z hz
  rw [Real.rpow_mul_natCast (by norm_num)]
  change _ ≤ 10 * r^L
  have hmod : L % 2 = 0 ∨ L % 2 = 1 := by omega
  rcases hmod with he | ho
  · have hL : L = 2 * (L / 2) := by omega
    rw [hL]
    calc
      _ ≤ (r ^ 2) ^ (L / 2) := norm_blockPolynomial_even_le _ (sq_nonneg _) hpair _ z hz
      _ = r ^ (2 * (L / 2)) := (pow_mul _ _ _).symm
      _ ≤ 10 * r ^ (2 * (L / 2)) := by
        have hp : 0 ≤ r ^ (2 * (L / 2)) := pow_nonneg (by linarith) _
        linarith
  · have hL : L = 2 * (L / 2) + 1 := by omega
    rw [hL]
    calc
      _ ≤ 10 * (r ^ 2) ^ (L / 2) := norm_blockPolynomial_odd_le _ (sq_nonneg _) hpair _ z hz
      _ = 10 * r ^ (2 * (L / 2)) := by rw [pow_mul]
      _ ≤ 10 * r ^ (2 * (L / 2) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_right₀ hr (Nat.le_succ _)

lemma quant_shortBounds [Phase] {c η : ℝ} (hc : 0 < c) (hc' : c < 1/100)
    (hη : 0 < η) (hη' : η < 1/2)
    (hblock : ∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
       ‖blockPolynomial L z‖ ≤ 10 * (10 : ℝ) ^ ((1-c)*L)) :
    ShortBounds c η := by
  have hp (L n : ℕ) (z : ℂ) (hn : n ≤ 10^L+1) (hz : ‖z‖ = 1) :
      ‖prefixPolynomial n z‖ ≤ 100 * (L + 1 : ℝ) * (10 : ℝ) ^ ((1-c)*L) := by
    have hc₀ : 0 ≤ 1-c := by linarith
    have hpow : 1 ≤ (10 : ℝ)^((1-c)*L) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hblocks (j : ℕ) (hj : j ≤ L) : ‖blockPolynomial j z‖ ≤ 10 * (10 : ℝ)^((1-c)*L) := by
      exact (hblock j z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hc₀)) (by norm_num))
    have h := norm_prefixPolynomial_le_blocks_succ L n hn z hz _ (by linarith) hblocks
    linarith only [h]
  refine ⟨hc,hc',hη,hη',?_,?_⟩
  · intro L m t hm hmt
    rw [← multiples_filter_range_succ parityChar m t hm]
    exact norm_multiples_filter_le m (m * t + 1) hm _
      (fun z hz => hp L _ z (Nat.add_le_add_right hmt 1) hz)
  intro L m t hm hmt
  let H := (10 : ℝ) ^ ((1-c)*L)
  have hB : 0 ≤ 100 * (L + 1 : ℝ) * H := by unfold H; positivity
  have hprefix (s : ℕ) (hs : s ≤ t) :
      ‖∑ n ∈ Finset.range s, parityChar (m * n)‖ ≤ 100 * (L + 1 : ℝ) * H := by
    rw [← multiples_filter_range parityChar m s hm]
    exact norm_multiples_filter_le m (m * s) hm _
      (fun z hz => hp L _ z (((Nat.mul_le_mul_left m hs).trans hmt).trans (Nat.le_succ _)) hz)
  have ht : t ≤ 10 ^ L := (Nat.le_mul_of_pos_left t hm).trans hmt
  have hlog : Real.log t ≤ Real.log ((10 : ℝ) ^ L) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using monotone_log_nat ht
  have h := norm_sum_log_mul_le (fun n => parityChar (m * n)) t _ hB hprefix
  calc
    _ ≤ 2 * (100 * (L + 1 : ℝ) * H) * Real.log t := h
    _ ≤ 2 * (100 * (L + 1 : ℝ) * H) * Real.log ((10 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by unfold H; ring

def QuantPrimeBound : Prop :=
  ∀ η : ℝ, ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ c : ℝ, 0 < c → c < 1/100 → ∀ [Phase], DecimalBounds c η →
      (∀ (L : ℕ) (z : ℂ), ‖z‖ = 1 →
        ‖blockPolynomial L z‖ ≤ 10 * (10:ℝ)^((1-c)*L)) →
      ∀ N : ℕ, 2 ≤ N →
        ‖signedPrimeSum N‖ ≤ A * (Real.log N)^3 * (N:ℝ)^(1-δ*c)

theorem quant_untwisted (hprime : QuantPrimeBound) :
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ∀ u : ℝ,
    let ρ := fun v : ℝ => (v - (round v : ℤ)) ^ 2
    ‖∑ p ∈ (range (x+1)).filter Nat.Prime,
      Complex.exp (2 * Real.pi * Complex.I * ((u * (s3 p:ℝ)):ℂ))‖ ≤
    C * (Real.log x)^3 * (x : ℝ) ^ (1 - δ * (ρ (9*u) + ρ (6*u))) := by
  letI : Phase := ⟨1,1,by simp,by simp⟩
  obtain ⟨η, hη, hη', hf⟩ := exists_fourierFibre_bound
  obtain ⟨A, δ, hA, hδ, hbound⟩ := hprime η
  let ε := min (1/200 : ℝ) (min (1/(2000*Real.log 10)) ((1-2*η)/8))
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  let C := A + 2/(Real.log 2)^3
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨δ*ε,C,by positivity,hC,?_⟩
  intro N hN x
  let D := centeredDistance (9*x) + centeredDistance (6*x)
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hle (y : ℝ) : centeredDistance y ≤ 1/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round y) 2
    rw [sq_abs] at h
    unfold centeredDistance
    linarith only [h]
  have hD' : D ≤ 1 := by unfold D; linarith only [hle (9*x),hle (6*x)]
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  have hlogN : 0 < Real.log N := hlog2.trans_le hlog
  have hu : ‖expPhase x‖ = 1 := by simp [expPhase,Complex.norm_exp]
  letI : Phase := ⟨expPhase x,1,hu,by simp⟩
  have heq :
      ∑ p ∈ (range (N+1)).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * ((x * (s3 p:ℝ)):ℂ)) = signedPrimeSum N := by
    unfold signedPrimeSum
    apply Finset.sum_congr rfl
    intro p _
    change _ = expPhase x ^ s3 p * (1:ℂ) ^ (s1 p)
    rw [one_pow, mul_one, expPhase, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  change _ ≤ C * (Real.log N)^3 * (N:ℝ)^(1-δ*ε*D)
  rw [heq]
  rcases hD.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero, sub_zero, Real.rpow_one]
    have htriv : ‖signedPrimeSum N‖ ≤ (N:ℝ) + 1 := by
      unfold signedPrimeSum
      apply (norm_sum_le _ _).trans
      have hcard := Finset.card_filter_le (Finset.range (N+1)) Nat.Prime
      simp only [norm_parityChar, Finset.sum_const, nsmul_eq_mul, mul_one]
      simpa using (Nat.cast_le (α:=ℝ)).mpr hcard
    have hl : 2 ≤ C * (Real.log N)^3 := by
      have hpow := pow_le_pow_left₀ hlog2.le hlog 3
      calc
        (2:ℝ) = 2/(Real.log 2)^3 * (Real.log 2)^3 := by field_simp
        _ ≤ C * (Real.log N)^3 :=
          mul_le_mul (by unfold C; linarith only [hA]) hpow (by positivity) hC.le
    exact htriv.trans (by nlinarith only [hN',mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg N)])
  let c := ε * D
  have hc : 0 < c := mul_pos hε hpos
  have hce : c ≤ ε := mul_le_of_le_one_right hε.le hD'
  have hsm : c < 1/100 := lt_of_le_of_lt (hce.trans (min_le_left _ _)) (by norm_num)
  have heta : c ≤ (1-2*η)/8 := hce.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcD : c ≤ D/(2000*Real.log 10) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by
      rw [← one_div]
      exact (min_le_right _ _).trans (min_le_left _ _)) hpos.le
  have hg : Good (100-D/10) := fun z hz => cubicMask_distance x (v:=1) (by simp) (by simp) hz
  have hb := quant_block hsm hcD hg
  have hs := quant_shortBounds hc hsm hη hη' hb
  have hDcb : DecimalBounds c η := ⟨hc,hsm,hη,hη',heta,
    norm_decimalFourier_of_block_bound hb,hf,hs.progression,hs.typeI⟩
  rw [mul_assoc δ ε]
  exact (hbound c hc hsm hDcb hb N hN).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold C; exact le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity))

end P259

end A091366.LocalDigital

theorem GreathouseC2.distant : OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.H2 :=
  A091366.LocalDigital.P259.quant_untwisted (fun η => A091366.LocalDigital.P259.quant_prime (η := η))
end

theorem GreathouseC2.localLevel : OMA.R_oeis_a091366_c2_R1_H1_R1.H3 :=
  OMA.R_oeis_a091366_c2_R1_H1_R1_H3_R1.main GreathouseC2.arcs GreathouseC2.distant

theorem GreathouseC2.denominator : OMA.R_oeis_a091366_c2_R1.H1 :=
  OMA.R_oeis_a091366_c2_R1_H1_R1.main
    GreathouseC2.pnt GreathouseC2.modThree GreathouseC2.localLevel

theorem GreathouseC2.cancellation : OMA.R_oeis_a091366_c2_R1.H2 :=
  A091366.LocalDigital.P259.cubic_prime_bound

theorem OMA.solution : type_of% @OMA.S_oeis_a091366_c2.main :=
  OMA.R_oeis_a091366_c2_R1.main GreathouseC2.denominator GreathouseC2.cancellation
