import OMAStatements.S_oeis_a129962
import Mathlib

/-!
# Complete periods and a large-divisor criterion

Source: https://oeis.org/A129962. The complete residue calculation is
independent of the moving Liouville cutoff in #347759.
-/

namespace OMA.R_oeis_a129962_R2

open Finset OMA.S_oeis_a129962 Filter
open scoped ArithmeticFunction Topology

private def L (m : ℕ) := (Icc 1 m).lcm id
private def f (k : ℕ) := 2^k+k

private noncomputable def wt (n : ℕ) : ℝ :=
  if n.Prime then Real.log n else 0

private noncomputable def coeff (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℝ) * wt p.2

private noncomputable def largePart (m n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors with m < d, coeff d

private noncomputable def residual (M : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 M, ((∑ i ∈ range (L (M/j)), largePart (M/j) (f (M+i))) /
    (L (M/j) : ℝ)) / (j : ℝ)

private noncomputable def baseline (M : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, wt n / n

/-- Each block of length L(m) starting at b ≥ m is a permutation modulo L(m). -/
def H1 : Prop := ∀ m b : ℕ, m ≤ b →
  Set.BijOn (fun i => f (b+i) % L m) (↑(range (L m)) : Set ℕ) ↑(range (L m))

/-- Hyperbola summation of the short divisor averages. -/
def H2 : Prop := ∀ M : ℕ,
  (∑ j ∈ Icc 1 M, (∑ d ∈ Icc 1 (M/j), coeff d / d) / j) = baseline M

/-- One-sided cancellation of the signed large-divisor contribution
along an unbounded sequence of outer cutoffs. -/
def H3 : Prop := ∀ B : ℕ, ∃ M : ℕ, B < M ∧ -(baseline M)/2 ≤ residual M

section Period

private lemma posL (m : ℕ) : 0 < L m := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact (show 0 < x from (mem_Icc.mp hx).1).ne'

private lemma stepPow {d u v : ℕ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v)
    (prev : ∀ t : ℕ, 0 < t → t < d → u ≡ v [MOD t]) : 2^u ≡ 2^v [MOD d] := by
  induction d using Nat.strong_induction_on generalizing u v with
  | h d ih =>
    by_cases one : d = 1
    · subst d; simp [Nat.ModEq,Nat.mod_one]
    by_cases odd : Odd d
    · have e := prev d.totient (Nat.totient_pos.mpr hd) (Nat.totient_lt d (by omega))
      have hc := Nat.coprime_two_left.mpr odd
      unfold Nat.ModEq at *
      rw [Nat.pow_totient_mod (k := u) (by omega) hc,
        Nat.pow_totient_mod (k := v) (by omega) hc, e]
    · have he : 2*(d/2) = d := by rw [Nat.odd_iff] at odd;omega
      have r := ih (d/2) (by omega) (u := u-1) (v := v-1) (by omega)
        (by omega) (by omega) (fun t ht hlt => Nat.ModEq.sub_right (by omega)
          (by omega) (prev t ht (by omega)))
      have s := r.mul_left' 2
      rw [he,← pow_succ',← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ u),
        Nat.sub_add_cancel (by omega : 1 ≤ v)] at s
      exact s

private lemma unroll {m u v : ℕ} (hu : m ≤ u) (hv : m ≤ v)
    (h : f u ≡ f v [MOD L m]) : u ≡ v [MOD L m] := by
  have aux : ∀ d : ℕ, 0 < d → d ≤ m → u ≡ v [MOD d] := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd hm
      have hdL : d ∣ L m := dvd_lcm (f := id) (mem_Icc.mpr ⟨hd,hm⟩)
      exact (stepPow hd (hm.trans hu) (hm.trans hv)
        (fun t ht hlt => ih t hlt ht (by omega))).add_left_cancel (h.of_dvd hdL)
  rw [Nat.modEq_iff_dvd]
  by_cases huv : u ≤ v
  · rw [← Int.natCast_sub huv,Int.natCast_dvd_natCast]
    apply Finset.lcm_dvd
    intro d hd
    have h' := Nat.modEq_iff_dvd.mp (aux d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
    rwa [← Int.natCast_sub huv,Int.natCast_dvd_natCast] at h'
  · rw [← dvd_neg,neg_sub,← Int.natCast_sub (by omega : v ≤ u),Int.natCast_dvd_natCast]
    apply Finset.lcm_dvd
    intro d hd
    have h' := Nat.modEq_iff_dvd.mp (aux d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).symm
    rwa [← Int.natCast_sub (by omega : v ≤ u),Int.natCast_dvd_natCast] at h'

theorem H1_holds : H1 := by
  intro m b hb
  let A := range (L m)
  let g := fun i => f (b+i) % L m
  have maps : Set.MapsTo g (↑A) (↑A) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ (posL m))
  have inj : Set.InjOn g ↑A := by
    intro i hi j hj h
    exact (Nat.ModEq.add_left_cancel' b (unroll (u := b+i) (v := b+j) (m := m) (by omega) (by omega) h)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  exact ⟨maps,inj,Finset.surjOn_of_injOn_of_card_le g maps inj le_rfl⟩

private lemma inversion {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, coeff d = wt n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := coeff) (g := wt)).mpr
    (fun _ _ => rfl) n hn

theorem H2_holds : H2 := by
  intro M
  have base : baseline M = ∑ n ∈ Icc 1 M, ∑ d ∈ n.divisors, coeff d / n := by
    apply sum_congr rfl
    intro n hn
    rw [← Finset.sum_div, inversion (mem_Icc.mp hn).1]
  rw [base]
  simp only [Finset.sum_div]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => ⟨z.2*z.1,z.2⟩) (fun z _ => ⟨z.1/z.2,z.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,d⟩ hz
    simp only [mem_sigma,mem_Icc] at hz
    have e := (Nat.le_div_iff_mul_le hz.1.1).mp hz.2.2
    have hpos := Nat.mul_pos hz.2.1 hz.1.1
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors]
    exact ⟨⟨hpos,e⟩,dvd_mul_right _ _,hpos.ne'⟩
  · rintro ⟨n,d⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hz
    have e := Nat.mul_div_cancel' hz.2.1
    have hd := Nat.pos_of_dvd_of_pos hz.2.1 hz.1.1
    have hj : 0 < n/d := Nat.div_pos (Nat.le_of_dvd hz.1.1 hz.2.1) hd
    have hm := Nat.div_le_self n d
    simp only [mem_sigma,mem_Icc]
    exact ⟨⟨hj,hm.trans hz.1.2⟩,hd,(Nat.le_div_iff_mul_le hj).mpr (e.le.trans hz.1.2)⟩
  · rintro ⟨j,d⟩ hz
    simp only [mem_sigma,mem_Icc] at hz
    dsimp
    rw [Nat.mul_div_cancel_left j hz.2.1]
  · rintro ⟨n,d⟩ hz
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at hz
    dsimp
    rw [Nat.mul_div_cancel' hz.2.1]
  · intro z _
    simp only [Nat.cast_mul,div_div]

private lemma mult_card {n d : ℕ} (hd : 0 < d) (h : d ∣ n) :
    ((range n).filter fun j => d ∣ j).card = n / d := by
  have eq : ((range n).filter fun j => d ∣ j) =
      (range (n/d)).image (fun j => d*j) := by
    ext j
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hlt,⟨u,rfl⟩⟩
      exact ⟨u,mem_range.mpr ((Nat.mul_lt_mul_left hd).mp
        (by rw [Nat.mul_div_cancel' h];exact hlt)),rfl⟩
    · rintro ⟨u,hu,rfl⟩
      have e := (Nat.mul_lt_mul_left hd).mpr (mem_range.mp hu)
      rw [Nat.mul_div_cancel' h] at e
      exact ⟨e,dvd_mul_right _ _⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),card_range]

theorem complete_count (h1 : H1) {b m d : ℕ} (hb : m ≤ b) (hd : 0 < d) (hm : d ≤ m) :
    ((range (L m)).filter fun i => d ∣ f (b+i)).card = L m / d := by
  have hdl : d ∣ L m := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hd,hm⟩)
  obtain ⟨maps,inj,sur⟩ := h1 m b hb
  rw [← mult_card hd hdl]
  apply card_bij (fun i _ => f (b+i) % L m)
  · intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨maps h,(Nat.dvd_mod_iff hdl).mpr e⟩
  · intro i hi j hj e
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
  · intro j hj
    obtain ⟨h,e⟩ := mem_filter.mp hj
    obtain ⟨i,hi,rfl⟩ := sur h
    exact ⟨i,mem_filter.mpr ⟨hi,(Nat.dvd_mod_iff hdl).mp e⟩,rfl⟩

private lemma splitWt {n : ℕ} (hn : 0 < n) (m : ℕ) :
    wt n = (∑ d ∈ Icc 1 m, if d ∣ n then coeff d else 0) + largePart m n := by
  have eq : (Icc 1 m).filter (fun d => d ∣ n) =
      n.divisors.filter (fun d => ¬m < d) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,not_lt]
    exact ⟨fun h => ⟨⟨h.2,hn.ne'⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn,h.2⟩,h.1.1⟩⟩
  rw [← inversion hn,← sum_filter,eq,add_comm]
  exact (sum_filter_add_sum_filter_not _ (fun d => m < d) coeff).symm

private lemma block (h1 : H1) {b m : ℕ} (hb : m ≤ b) :
    (∑ i ∈ range (L m), wt (f (b+i))) / L m =
      (∑ d ∈ Icc 1 m, coeff d / d) +
      (∑ i ∈ range (L m), largePart m (f (b+i))) / L m := by
  have ht (i : ℕ) : 0 < f (b+i) := by unfold f; positivity
  simp_rw [fun i => splitWt (ht i) m]
  rw [sum_add_distrib,add_div,sum_comm,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro d hd
  obtain ⟨hpos,hle⟩ := mem_Icc.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,complete_count h1 hb hpos hle]
  have he : ((L m / d : ℕ) : ℝ) * d = L m := by
    exact_mod_cast Nat.div_mul_cancel (Finset.dvd_lcm (f := id) (s := Icc 1 m)
      (show d ∈ Icc 1 m from mem_Icc.mpr ⟨hpos,hle⟩))
  have hL : 0 < (L m : ℝ) := by exact_mod_cast posL m
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hpos
  rw [div_eq_div_iff hL.ne' hd'.ne']
  linear_combination coeff d * he

private noncomputable def score (M : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 M, ((∑ i ∈ range (L (M/j)), wt (f (M+i))) /
    (L (M/j) : ℝ)) / (j : ℝ)

/-- Exact identity at each outer cutoff, before any estimate on large
divisors. The prime-only weight also removes proper prime powers. -/
theorem decomposition (h1 : H1) (h2 : H2) (M : ℕ) :
    score M = baseline M + residual M := by
  unfold score residual
  rw [← h2 M,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [block h1 (Nat.div_le_self M j),add_div]

private lemma posBase {M : ℕ} (hM : 2 ≤ M) : 0 < baseline M := by
  apply sum_pos'
  · intro n hn
    have h : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    apply div_nonneg _ (by positivity)
    unfold wt
    split
    · exact Real.log_nonneg h
    · exact le_rfl
  · refine ⟨2,mem_Icc.mpr ⟨by decide,hM⟩,?_⟩
    unfold wt
    rw [if_pos Nat.prime_two]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

private lemma locate {M : ℕ} (hs : 0 < score M) :
    ∃ i < L M, (f (M+i)).Prime := by
  by_contra! h
  have hzero : score M = 0 := by
    unfold score
    apply sum_eq_zero
    intro j _
    have hn : L (M/j) ≤ L M := by
      apply Nat.le_of_dvd (posL M)
      apply Finset.lcm_dvd
      intro t ht
      exact Finset.dvd_lcm (f := id) (mem_Icc.mpr
        ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans (Nat.div_le_self M j)⟩)
    have eq : ∑ i ∈ range (L (M/j)), wt (f (M+i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact if_neg (h i ((mem_range.mp hi).trans_le hn))
    rw [eq,zero_div,zero_div]
  exact hs.ne' hzero

/-- Exactly φ(L) members per block escape all prime divisors up to m. -/
theorem complete_units {m b : ℕ} (hb : m ≤ b) :
    ((range (L m)).filter fun i => (L m).Coprime (f (b+i))).card = (L m).totient := by
  have eq (n : ℕ) : (L m).Coprime n ↔ (L m).Coprime (n % L m) := by
    unfold Nat.Coprime
    rw [Nat.gcd_rec (L m) n,Nat.gcd_comm (n % L m)]
  rw [Nat.totient_eq_card_coprime]
  obtain ⟨maps,inj,sur⟩ := H1_holds m b hb
  apply card_bij (fun i _ => f (b+i) % L m)
  · intro i hi
    obtain ⟨hh,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨maps hh,(eq _).mp he⟩
  · intro i hi j hj he
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
  · intro j hj
    obtain ⟨hh,he⟩ := mem_filter.mp hj
    obtain ⟨i,hi,rfl⟩ := sur hh
    exact ⟨i,mem_filter.mpr ⟨hi,(eq _).mpr he⟩,rfl⟩

theorem rough_in_every_block {m b : ℕ} (hm : 0 < m) (hb : m ≤ b) :
    ∃ i < L m, m < (f (b+i)).minFac := by
  have hpos := Nat.totient_pos.mpr (posL m)
  rw [← complete_units hb, card_pos] at hpos
  obtain ⟨i,hi⟩ := hpos
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  refine ⟨i,mem_range.mp hi,?_⟩
  have hval : 1 < f (b+i) := by
    unfold f
    have h := Nat.lt_two_pow_self (n := b+i)
    omega
  have hprime := Nat.minFac_prime hval.ne'
  by_contra! hle
  have d : (f (b+i)).minFac ∣ L m :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hprime.pos,hle⟩)
  exact hprime.ne_one (Nat.eq_one_of_dvd_coprimes hu d (Nat.minFac_dvd _))

/-- A quantitative consequence independent of H3. Large least prime
factors occur already at indices at most exponential in the cutoff. -/
theorem rough_size {m : ℕ} (hm : 0 < m) :
    ∃ k ≥ m, m < (f k).minFac ∧
      Real.log k ≤ Real.log 2 + (Real.log 4 + 4) * m := by
  obtain ⟨i,hi,h⟩ := rough_in_every_block hm le_rfl
  have hl : m ≤ L m := Nat.le_of_dvd (posL m)
    (Finset.dvd_lcm (f := id) (s := Icc 1 m) (mem_Icc.mpr ⟨hm,le_rfl⟩))
  refine ⟨m+i,by omega,h,?_⟩
  have hL : 0 < (L m : ℝ) := by exact_mod_cast posL m
  have hp : 0 < ((m+i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m+i)
  have bound : ((m+i : ℕ) : ℝ) ≤ 2 * L m := by exact_mod_cast (by omega : m+i ≤ 2*L m)
  refine (Real.log_le_log hp bound).trans ?_
  rw [Real.log_mul (by norm_num) hL.ne']
  apply add_le_add_right
  change Real.log (Nat.lcmUpto m : ℝ) ≤ _
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  exact Chebyshev.psi_le_const_mul_self (by positivity)

private lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split
  · rename_i h
    exact Real.log_nonneg (by exact_mod_cast h.one_le)
  · exact le_rfl

private lemma upper {M : ℕ} : baseline M ≤ M * Real.log 2 := by
  calc
    _ ≤ ∑ _n ∈ Icc 1 M, Real.log 2 := by
      apply sum_le_sum
      intro n hn
      have hp : 0 < n := (mem_Icc.mp hn).1
      have hp' : 0 < (n : ℝ) := by exact_mod_cast hp
      unfold wt
      split
      · have e := Real.log_le_log hp' (show (n : ℝ) ≤ 2^n by
          exact_mod_cast (Nat.lt_two_pow_self (n := n)).le)
        rw [Real.log_pow] at e
        rw [div_le_iff₀ hp',mul_comm]
        exact e
      · simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    _ = M * Real.log 2 := by simp [Nat.card_Icc,nsmul_eq_mul]

private lemma spike {M : ℕ} (hm : 0 < M) (p : (f M).Prime) :
    (M : ℝ) * Real.log 2 / 2 ≤ score M := by
  let T := Icc (M/2+1) M
  have sub : T ⊆ Icc 1 M := by
    intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,hi⟩
  have hwt : (M : ℝ) * Real.log 2 ≤ wt (f M) := by
    rw [wt, if_pos p,← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.le_add_right (2^M) M)
  have hcard : (M : ℝ) ≤ 2 * (T.card : ℝ) := by
    exact_mod_cast (show M ≤ 2*T.card by unfold T;rw [Nat.card_Icc];omega)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hp : 0 < (M : ℝ) := by exact_mod_cast hm
  let term := fun j : ℕ => ((∑ i ∈ range (L (M/j)), wt (f (M+i))) /
    (L (M/j) : ℝ)) / (j : ℝ)
  calc
    _ ≤ ∑ _j ∈ T, Real.log 2 := by
      rw [sum_const,nsmul_eq_mul]
      nlinarith
    _ ≤ ∑ j ∈ T, term j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨lo,hi⟩ := mem_Icc.mp hj
      have jp : 0 < j := by omega
      have e : M/j = 1 := by
        have := Nat.div_pos hi jp
        have : M/j < 2 := (Nat.div_lt_iff_lt_mul jp).mpr (by omega)
        omega
      have l : L 1 = 1 := by simp [L]
      unfold term
      rw [e,l,sum_range_one,add_zero,Nat.cast_one,div_one,le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hi : (j : ℝ) ≤ M) hlog).trans
        (by rw [mul_comm];exact hwt)
    _ ≤ score M := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro j _ _
      exact div_nonneg (div_nonneg (sum_nonneg (fun i _ => wt_nonneg _)) (by positivity))
        (by positivity)

/-- The signed-tail criterion loses no solutions at infinity. -/
theorem necessary (hs : S.Infinite) : H3 := by
  intro B
  obtain ⟨n,⟨p,M,rfl⟩,h⟩ := hs.exists_gt (2^B+B)
  have hm : B < M := by
    by_contra! hle
    exact (not_le_of_gt h) (Nat.add_le_add (Nat.pow_le_pow_right (by decide) hle) hle)
  refine ⟨M,hm,?_⟩
  have u := upper (M := M)
  have v := spike (by omega : 0 < M) p
  rw [decomposition H1_holds H2_holds] at v
  linarith

end Period

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a129962.main := by
  intro h1 h2 h3
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨M,hM,hr⟩ := h3 (B+1)
  have hb := posBase (show 2 ≤ M by omega)
  have hs : 0 < score M := by
    rw [decomposition h1 h2]
    linarith
  obtain ⟨i,_,hp⟩ := locate hs
  exact ⟨f (M+i),⟨hp,M+i,rfl⟩,lt_of_lt_of_le (show B < M+i by omega) (Nat.le_add_left _ _)⟩

end OMA.R_oeis_a129962_R2
