import OMAStatements.S_oeis_a377027_c2
import Mathlib

-- Reduction oeis-a377027-c2.R3
-- Credit: @Valdemar1703
-- SPDX-License-Identifier: Apache-2.0
-- Source: David James Sycamore, OEIS A377027, https://oeis.org/A377027
-- The corrected target is by @mradon1337.
--
-- H1 concerns the tail of occurrence ranks and H2 the tail of copy depth.
-- Under a last 1 the two tails must carry the same limiting mass.
-- The main new step is product_sparse. For any prescribed error, even a
-- sufficiently small FIXED fraction of N contains few product outputs.
-- We pack separated ranks, charge visits by a truncated two-adic valuation,
-- and pass between finitely many fixed scales. Then count chain starts.
--
-- Credits for prior Lean and mathematical work, used and rechecked here
--   @minimumnz, C2.R1, for ranks, propagation and counting shallow copies
--   @vick33 and @lindsaya for earlier work on recurrence and chains
--   @ayancju and @MonMothma1ABY for the common multiple bound below
--   @Aranduil for the valuation budget in C2.R1.H2.R1
--   @gushart and @gaogentleman-beep for work on ratios and smooth parts
-- See also the public A377027 and A377027-C2 discussion on LeftToSolve.

open OMA.S_oeis_a377027_c2 Finset
open scoped Classical

namespace OMA.R_oeis_a377027_c2_R3

/-- Some fixed positive proportion of visits can have arbitrarily large
    occurrence ranks. The prefix may depend on the rank threshold. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    ∃ K : ℕ, 0 < K ∧ ∀ L n : ℕ, ∃ N ≥ n,
      N < K * #{i ∈ Icc 1 N | L ≤ count a i (a i)}

/-- Positions with arbitrarily many consecutive copy ancestors have
    vanishing upper frequency as the requested depth grows. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a →
    ∀ K : ℕ, 0 < K → ∃ d n : ℕ, ∀ N ≥ n,
      K * #{i ∈ Icc 1 N | ∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d,
        2 ≤ b j ∧ count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1)} ≤ N

namespace VisitScale

/-- Count a dyadic block of divisors, with the integer rounding included. -/
theorem dyadic (k : ℕ) :
    k * 2^k ≤ 2 * ∑ i ∈ Ico 1 (2^k), (2^k : ℕ) / i := by
  induction k with
  | zero => simp
  | succ k ih =>
    let L : ℕ := 2^k
    have pos : 1 ≤ L := Nat.one_le_of_lt (by unfold L; positivity)
    have hi : L ≤ L*2 := by omega
    rw [pow_succ, ← sum_Ico_consecutive _ pos hi]
    have h1 : 2 * ∑ i ∈ Ico 1 L, L / i ≤ ∑ i ∈ Ico 1 L, L * 2 / i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hm
      rw [Nat.le_div_iff_mul_le (mem_Ico.mp hm).1]
      nlinarith [Nat.div_mul_le_self L i]
    have h2 : L ≤ ∑ i ∈ Ico L (L*2), L*2/i := by
      calc
        L = ∑ _i ∈ Ico L (L*2), 1 := by simp; omega
        _ ≤ _ := by
          apply sum_le_sum
          intro i hm
          have := mem_Ico.mp hm
          rw [Nat.le_div_iff_mul_le (show 0 < i by omega)]
          omega
    change k * L ≤ 2 * ∑ i ∈ Ico 1 L, L / i at ih
    rw [← Nat.mul_assoc, Nat.succ_mul]
    change (k * L + L) * 2 ≤ 2 * ((∑ i ∈ Ico 1 L, L*2/i) + ∑ i ∈ Ico L (L*2), L*2/i)
    omega

/-- Pack translated and rescaled copies of the numbers coprime to L!.
    The gcd recovers the scale, the interval recovers the translation. -/
theorem rough (k C : ℕ) (R : Finset ℕ) (hR : R ⊆ Icc 1 C)
    (cop : ∀ r ∈ R, Nat.Coprime r (Nat.factorial (2^k))) :
    k * #R ≤ 2 * (C + Nat.factorial (2^k)) := by
  let L : ℕ := 2^k
  let F := Nat.factorial L
  let M := F * (C/F+1)
  have fpos : 0 < F := Nat.factorial_pos _
  have lt : C < M := by
    unfold M
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_lt C fpos
    have := Nat.div_add_mod C F
    omega
  have up : M ≤ C + F := by
    unfold M
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le C F) F
  let A := (Ico 1 L).sigma fun i => range (L/i) ×ˢ R
  let b : ℕ × ℕ → ℕ := fun p => p.2 + M * p.1
  let out : (Σ _ : ℕ, ℕ × ℕ) → ℕ := fun q => q.1 * b q.2
  have maps : Set.MapsTo out ↑A ↑(Icc 1 (L*M)) := by
    rintro ⟨i,j,r⟩ h
    obtain ⟨hi,hj,hr⟩ : i ∈ Ico 1 L ∧ j < L/i ∧ r ∈ R := by
      simpa only [A, mem_coe, mem_sigma, mem_product, mem_range] using h
    have il := (mem_Ico.mp hi).1
    have rr := mem_Icc.mp (hR hr)
    have jm := (Nat.le_div_iff_mul_le il).mp (show j+1 ≤ L/i from hj)
    change i * (r + M*j) ∈ Icc 1 (L*M)
    refine mem_Icc.mpr ⟨by exact Nat.mul_pos il (by omega), ?_⟩
    calc
      _ ≤ i * (M + M*j) := Nat.mul_le_mul_left i (by omega)
      _ = ((j+1)*i)*M := by ring
      _ ≤ L*M := Nat.mul_le_mul_right M jm
  have recover (q : Σ _ : ℕ, ℕ × ℕ) (h : q ∈ A) :
      Nat.gcd (out q) F = q.1 := by
    have hi := mem_Ico.mp (mem_sigma.mp h).1
    have hr := (mem_product.mp (mem_sigma.mp h).2).2
    have co : Nat.Coprime (b q.2) F := by
      rw [Nat.coprime_iff_gcd_eq_one]
      unfold b M
      rw [Nat.mul_assoc, Nat.gcd_add_mul_left_left]
      exact cop _ hr
    rw [show out q = q.1 * b q.2 from rfl, co.gcd_mul_right_cancel,
      Nat.gcd_eq_left (Nat.dvd_factorial hi.1 hi.2.le)]
  have inj : Set.InjOn out ↑A := by
    rintro ⟨i,j,r⟩ h ⟨i',j',r'⟩ h' e
    have eq : i = i' := (recover _ h).symm.trans ((congrArg (fun w => Nat.gcd w F) e).trans (recover _ h'))
    subst i'
    have ip := (mem_Ico.mp (mem_sigma.mp h).1).1
    have hr : r ∈ Icc 1 C := hR (mem_product.mp (mem_sigma.mp h).2).2
    have hr' : r' ∈ Icc 1 C := hR (mem_product.mp (mem_sigma.mp h').2).2
    replace hr := mem_Icc.mp hr
    replace hr' := mem_Icc.mp hr'
    have eqb : r + M*j = r' + M*j' := Nat.eq_of_mul_eq_mul_left ip e
    have er := congrArg (fun t => t % M) eqb
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r < M by omega),
        Nat.mod_eq_of_lt (show r' < M by omega)] at er
    subst r'
    have ej := Nat.eq_of_mul_eq_mul_left (show 0 < M by omega) (Nat.add_left_cancel eqb)
    subst j'
    rfl
  have h := card_le_card_of_injOn out maps inj
  simp only [A, card_sigma, card_product, card_range, ← sum_mul, Nat.card_Icc,
    Nat.add_sub_cancel] at h
  have hp : 0 < L := by unfold L; positivity
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    L * (k * #R) = k * L * #R := by ac_rfl
    _ ≤ (2 * ∑ i ∈ Ico 1 L, L/i) * #R := Nat.mul_le_mul_right _ (dyadic k)
    _ ≤ 2 * (L*M) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 h
    _ ≤ 2 * (L*(C+F)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L up)
    _ = _ := by unfold F L; ac_rfl

theorem width_pos (k : ℕ) : 0 < (Nat.factorial k * Nat.factorial (2^k)) :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- If two ranks cannot be in the same ratio as two short integers,
    only a small fraction of a long initial interval can be ranks. -/
theorem separated_ranks {A : Finset ℕ} {C k : ℕ} (hk : 0 < k)
    (sub : A ⊆ Icc 1 C)
    (avoid : ∀ i ∈ A, ∀ j ∈ A, ∀ b ∈ Icc 1 (Nat.factorial k * Nat.factorial (2^k)), ∀ d ∈
        Icc 1 (Nat.factorial k * Nat.factorial (2^k)),
      b * i = d * j → i = j) :
    k * #A ≤ 3 * C + 2 * Nat.factorial (2^k) := by
  let F := Nat.factorial (2^k)
  let d (i : ℕ) := Nat.gcd i (Nat.factorial k * Nat.factorial (2^k))
  let x (i : ℕ) := i / d i
  have fact (i : ℕ) : d i * x i = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have bd (i : ℕ) : d i ∈ Icc 1 (Nat.factorial k * Nat.factorial (2^k)) :=
    mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ (width_pos k),
      Nat.le_of_dvd (width_pos k) (Nat.gcd_dvd_right _ _)⟩
  let R := (Icc 1 C).filter fun r => Nat.Coprime r F
  have maps : Set.MapsTo x ↑A ↑(Icc 1 (C/k) ∪ R) := by
    intro i hi
    have hu := mem_Icc.mp (sub hi)
    have hp : 0 < d i := (mem_Icc.mp (bd i)).1
    have xp : 0 < x i := Nat.pos_of_ne_zero (fun e => by
      have h := fact i
      rw [e, Nat.mul_zero] at h
      omega)
    have le : x i ≤ C := (Nat.div_le_self i (d i)).trans hu.2
    apply mem_union.mpr
    by_cases h : k ≤ d i
    · left
      apply mem_Icc.mpr
      refine ⟨xp, (Nat.le_div_iff_mul_le hk).mpr ?_⟩
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right (x i) h).trans ((fact i).le.trans hu.2)
    right
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨xp, le⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have a1 : d i * Nat.gcd (x i) F ∣ i := by
      have z := Nat.mul_dvd_mul_left (d i) (Nat.gcd_dvd_left (x i) F)
      rwa [fact] at z
    have a2 : d i * Nat.gcd (x i) F ∣ (Nat.factorial k * Nat.factorial (2^k)) :=
      Nat.mul_dvd_mul (Nat.dvd_factorial hp (by omega)) (Nat.gcd_dvd_right _ _)
    have a3 : d i * Nat.gcd (x i) F ≤ d i :=
      Nat.le_of_dvd hp (Nat.dvd_gcd a1 a2)
    have le1 : Nat.gcd (x i) F ≤ 1 :=
      Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_one]) hp
    have := Nat.gcd_pos_of_pos_left F xp
    omega
  have inj : Set.InjOn x ↑A := by
    intro i hi j hj e
    refine avoid i hi j hj (d j) (bd j) (d i) (bd i) ?_
    calc
      d j * i = d j * (d i * x i) := by rw [fact]
      _ = d i * (d j * x j) := by rw [e]; ac_rfl
      _ = _ := by rw [fact]
  have hr := rough k C R (filter_subset _ _) fun _ h => (mem_filter.mp h).2
  have h := (card_le_card_of_injOn x maps inj).trans (card_union_le _ _)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have h' := Nat.mul_le_mul_left k h
  rw [Nat.mul_add] at h'
  have := Nat.mul_div_le C k
  omega

-- Source: https://lefttosolve.com/p/oeis-a377027 (board notes 3137607 and 3137609)
-- @MonMothma1ABY, extending @ayancju. Rechecked here for the C2 type.
namespace Echo
variable {a : ℕ → ℕ} {T N u v m k : ℕ}

lemma rank (hk : 1 ≤ k) (h : k ≤ count a N u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ count a i u = k := by
  induction N with
  | zero => simp [count] at h; omega
  | succ N ih =>
    by_cases hN : k ≤ count a N u
    · obtain ⟨i, hi, hi', h1, h2⟩ := ih hN
      exact ⟨i, hi, by omega, h1, h2⟩
    have hs : count a (N+1) u = count a N u + if a (N+1) = u then 1 else 0 := by
      simpa [count, sum_boole] using sum_Icc_succ_top (by omega : 1 ≤ N+1)
        (fun i => if a i = u then (1 : ℕ) else 0)
    split at hs <;> first | omega | exact ⟨_, by omega, le_rfl, by assumption, by omega⟩

lemma send (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) (hm : T < m)
    (hu : u < m) (hd : u ∣ m) (hr : m ≤ count a N u * u) :
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ a i = u ∧ a (i+1) = m := by
  obtain ⟨k, rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hu
  rw [mul_comm u k] at hr hm ⊢
  obtain ⟨i, hi, hiN, he, hc⟩ := rank (by omega : 1 ≤ k)
    (Nat.le_of_mul_le_mul_right hr hp)
  have hi' : count a i (a i) = k := by rw [he, hc]
  have hi'' := hs i hi (by omega) (by rwa [hi',he])
  have ht := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel, hi', he] at ht
  rw [hi', he] at hi''
  exact ⟨i, hi, hiN, he, ht hk (by omega)⟩

lemma amplify (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) (hm : T < m)
    (hne : u ≠ v) (hu : u < m) (hv : v < m) (du : u ∣ m) (dv : v ∣ m)
    (ru : m ≤ count a N u * u) (rv : m ≤ count a N v * v)
    (hk : 1 ≤ k)
    (extra : ∀ j ∈ Icc 2 k, j ∣ m ∧ max u v < m/j ∧ j ≤ count a N (m/j)) :
    k+1 ≤ count a (N+1) m := by
  have hm0 : 0 < m := by omega
  have facts (j : ℕ) (hj : j ∈ Icc 2 k) :
      m / j < m ∧ m / j ∣ m ∧ m ≤ count a N (m/j) * (m/j) := by
    obtain ⟨hd, _, hc⟩ := extra j hj
    obtain ⟨h2,hk'⟩ := mem_Icc.mp hj
    exact ⟨Nat.div_lt_self hm0 h2, ⟨j, (Nat.div_mul_cancel hd).symm⟩,
      (Nat.mul_div_cancel' hd).symm.le.trans (Nat.mul_le_mul_right _ hc)⟩
  let S := (Icc 2 k).image (m / ·)
  have hinj : Set.InjOn (m / ·) ↑(Icc 2 k) := by
    intro i hi j hj he
    change m/i = m/j at he
    have ei := Nat.mul_div_cancel' (extra i hi).1
    have ej := Nat.mul_div_cancel' (extra j hj).1
    rw [he] at ei
    exact Nat.eq_of_mul_eq_mul_right (by have := (extra j hj).2.1; omega : 0 < m/j)
      (ei.trans ej.symm)
  have hbig (x) (hx : x ∈ S) : max u v < x := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact (extra j hj).2.1
  have hcard : #(insert u (insert v S)) = k+1 := by
    have hu' : u ∉ S := fun h => by have := hbig u h; omega
    have hv' : v ∉ S := fun h => by have := hbig v h; omega
    rw [card_insert_of_notMem (by simp [hne,hu']), card_insert_of_notMem hv']
    unfold S
    rw [card_image_of_injOn hinj, Nat.card_Icc]
    omega
  rw [← hcard]
  apply card_le_card_of_surjOn (fun i => a (i-1))
  intro x hx
  have hx' : x < m ∧ x ∣ m ∧ m ≤ count a N x * x := by
    simp only [mem_coe, mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · exact ⟨hu,du,ru⟩
    · exact ⟨hv,dv,rv⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact facts j hj
  obtain ⟨i,hi,hiN,he,he'⟩ := send ha hs hm hx'.1 hx'.2.1 hx'.2.2
  exact ⟨i+1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,he'⟩, by simpa⟩

lemma positive (T r : ℕ) : 0 < ((r+1).factorial * (T+2)) :=
  Nat.mul_pos (Nat.factorial_pos _) (by omega)

lemma monotone {n : ℕ} (h : N ≤ n) : count a N u ≤ count a n u := by
  apply card_le_card
  exact filter_subset_filter _ (Icc_subset_Icc_right h)

lemma large (hu : 0 < u) (hv : 0 < v) (r : ℕ) (hm : 0 < m)
    (hd : ((r+1).factorial * (T+2)) * u.lcm v ∣ m) : T < m ∧ max u v < m ∧ u ∣ m ∧ v ∣ m := by
  have hl := Nat.lcm_pos hu hv
  have hb := Nat.le_of_dvd hm ((Nat.mul_dvd_mul_right (dvd_mul_left (T+2) (r+1).factorial) (u.lcm v)).trans hd)
  have h₁ := Nat.le_of_dvd hl (Nat.dvd_lcm_left u v)
  have h₂ := Nat.le_of_dvd hl (Nat.dvd_lcm_right u v)
  have h₃ := Nat.le_mul_of_pos_right (T+2) hl
  have h₄ := Nat.mul_le_mul_right (u.lcm v) (show 2 ≤ T+2 by omega)
  have dl := (dvd_mul_left (u.lcm v) (((r+1).factorial * (T+2)))).trans hd
  exact ⟨by omega, by omega, (Nat.dvd_lcm_left u v).trans dl, (Nat.dvd_lcm_right u v).trans dl⟩

lemma cascade (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤
    i) (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (r : ℕ) (hm : 0 < m) (hd : ((r+1).factorial * (T+2)) * u.lcm v ∣ m)
    (h : m ≤ min (count a N u * u) (count a N v * v)) :
    r+2 ≤ count a (N+r+1) m := by
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>
    obtain ⟨ht,hb,du,dv⟩ := large hu hv r hm hd
    have hl : N ≤ N + r := by omega
    apply amplify ha hs ht hne (by omega) (by omega) du dv
      ((le_min_iff.mp h).1.trans (Nat.mul_le_mul_right u (monotone hl)))
      ((le_min_iff.mp h).2.trans (Nat.mul_le_mul_right v (monotone hl))) (by omega)
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have dj : j * ((((j-2)+1).factorial * (T+2)) * u.lcm v) ∣ m := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, show j-2+1 = j-1 by omega,
        show j * (j-1).factorial = j.factorial by
          simpa [show j-1+1 = j by omega] using (Nat.factorial_succ (j-1)).symm]
      exact (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right
        (Nat.factorial_dvd_factorial hj₂) _) _).trans hd
    have hjm : j ∣ m := (dvd_mul_right j _).trans dj
    have hjd := Nat.dvd_div_of_mul_dvd dj
    have hjp : 0 < m / j := Nat.div_pos (Nat.le_of_dvd hm hjm) (by omega)
    have hc := ih (j-2) (by omega) hjp hjd ((Nat.div_le_self m j).trans h)
    exact ⟨hjm, (large hu hv (j-2) hjp hjd).2.1, le_trans (by omega : j ≤ j-2+2)
      (hc.trans (monotone (by omega)))⟩

theorem bound (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤
    i) (hu : 0 < u) (hv : 0 < v)
    (hne : u ≠ v) (r N : ℕ) :
    min (count a N u * u) (count a N v * v) <
      (N+r+1) / (r+2) + ((r+1).factorial * (T+2)) * u.lcm v := by
  let B := min (count a N u * u) (count a N v * v)
  let D := ((r+1).factorial * (T+2)) * u.lcm v
  have hd := Nat.mul_pos (positive T r) (Nat.lcm_pos hu hv)
  let m := B/D * D
  have hl : B < m + D := Nat.lt_div_mul_add hd
  suffices m ≤ (N+r+1) / (r+2) from hl.trans_le (Nat.add_le_add_right this D)
  by_cases hm : 0 < m
  · have hdm : D ∣ m := dvd_mul_left D _
    have ht := (large hu hv r hm hdm).1
    have hc := cascade ha hs hu hv hne r hm hdm (Nat.div_mul_le_self B D)
    obtain ⟨i, hi, hiN, he, hec⟩ := rank (by omega : 1 ≤ r+2) hc
    have hi' : count a i (a i) = r+2 := by rw [he,hec]
    have hm' := hs i hi (by omega) (by rw [hi', he]; exact ht.trans_le (Nat.le_mul_of_pos_left m (by omega)))
    rw [hi',he,mul_comm] at hm'
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r+2)).mpr (hm'.trans hiN)
  · exact (Nat.eq_zero_of_not_pos hm).le.trans (Nat.zero_le _)

end Echo

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a377027-c2.R1.lean (via LTS Wiki)
-- The following rank and propagation lemmas are due to @minimumnz,
-- crediting @vick33, @lindsaya and the earlier A377027 discussion.
variable {a : ℕ → ℕ}

theorem rank_step (a : ℕ → ℕ) (n v : ℕ) :
    count a (n + 1) v = count a n v + if a (n + 1) = v then 1 else 0 := by
  have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  unfold count
  rw [e, filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

theorem rank_pos (a : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ count a i (a i) := by
  apply card_pos.mpr
  exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, le_rfl⟩, rfl⟩⟩

theorem rank_le (a : ℕ → ℕ) (i v : ℕ) : count a i v ≤ i := by
  unfold count
  exact (card_filter_le _ _).trans (by simp)

theorem rank_strict {i j v : ℕ} (h : i < j) (hv : a j = v) :
    count a i v < count a j v := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr ⟨j, ?_, ?_⟩
  · exact filter_subset_filter _ (Icc_subset_Icc le_rfl h.le)
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, hv⟩
  · simp [h.not_ge]

theorem rank_injective {i j : ℕ} (e : a i = a j)
    (h : count a i (a i) = count a j (a j)) : i = j := by
  rw [e] at h
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact ((rank_strict hlt (show a j = a j from rfl)).ne h).elim
  · exact heq
  · exact ((rank_strict hgt e).ne h.symm).elim

theorem position (ha : IsA377027 a) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ a i ∧ a i ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases one : i = 1
    · rw [one, ha.1]
      exact ⟨le_rfl, le_rfl⟩
    have two : 2 ≤ i := by omega
    obtain ⟨f, p, r⟩ := ha.2 i two
    obtain ⟨l, u⟩ := ih (i-1) (by omega) (by omega)
    rcases (rank_pos a (show 1 ≤ i - 1 by omega)).eq_or_lt with e | h
    · rw [f e.symm]
      obtain ⟨l', u'⟩ := ih (a (i-1)) (by omega) l
      exact ⟨l', by omega⟩
    · rcases lt_or_ge (count a (i-1) (a (i-1)) * a (i-1)) i with lt | ge
      · rw [p h lt]
        exact ⟨Nat.mul_pos (by omega) l, lt.le⟩
      · rw [r h ge]
        exact ⟨le_rfl, hi⟩

/-- Every positive rank up to a given count is attained at a visit. -/
theorem at_rank {m v N : ℕ} (hm : 1 ≤ m) (h : m ≤ count a N v) :
    ∃ i, 1 ≤ i ∧ a i = v ∧ count a i v = m := by
  induction N with
  | zero =>
    have := rank_le a 0 v
    omega
  | succ n ih =>
    by_cases large : m ≤ count a n v
    · exact ih large
    rw [rank_step] at h
    by_cases hv : a (n+1) = v
    · refine ⟨n+1, Nat.succ_pos _, hv, ?_⟩
      rw [rank_step]
      simp only [hv, if_true] at h ⊢
      omega
    · simp [hv] at h
      omega

/-- The count of ones generates the labels, then the first appearance of
    any index copies its value to a strictly later position. -/
theorem propagate (ha : IsA377027 a) (hone : ∀ M, ∃ N, M < count a N 1) :
    ∀ m : ℕ, 1 ≤ m → {n : ℕ | 1 ≤ n ∧ a n = m}.Infinite := by
  have seen : ∀ v : ℕ, 1 ≤ v → ∃ i, 1 ≤ i ∧ a i = v := by
    intro v hv
    by_cases e : v = 1
    · exact ⟨1, le_rfl, ha.1.trans e.symm⟩
    obtain ⟨N, hN⟩ := hone v
    obtain ⟨i, hi, h1, hr⟩ := at_rank hv hN.le
    have hv' := hr.symm.le.trans (rank_le a i 1)
    refine ⟨i+1, Nat.succ_pos _, ?_⟩
    have h := (ha.2 (i+1) (by omega)).2.1
    simp only [Nat.add_sub_cancel, h1, hr, mul_one] at h
    exact h (by omega) (by omega)
  have later : ∀ i : ℕ, 1 ≤ i → ∃ j, i < j ∧ a j = a i := by
    intro i hi
    obtain ⟨k, hk, ek⟩ := seen i hi
    have c := rank_pos a hk
    rw [ek] at c
    obtain ⟨t, ht, et, rt⟩ := at_rank le_rfl c
    have u := (position ha ht).2
    rw [et] at u
    have h := (ha.2 (t+1) (by omega)).1
    simp only [Nat.add_sub_cancel, et] at h
    exact ⟨t+1, by omega, h rt⟩
  intro m hm
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  induction b with
  | zero =>
    obtain ⟨i, hi, ei⟩ := seen m hm
    exact ⟨i, ⟨hi, ei⟩, hi⟩
  | succ b ih =>
    obtain ⟨i, ⟨hi, ei⟩, hb⟩ := ih
    obtain ⟨j, hj, ej⟩ := later i hi
    exact ⟨j, ⟨by omega, ej.trans ei⟩, by omega⟩

/-- Two distinct values with reach above N/J have no small common multiple. -/
theorem distant {T N J B k u v b d : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (_hj : 0 < J) (hn : 4*J+1 ≤ N) (hb : (2 * J * (((4*J)+1).factorial * (T+2)) * (Nat.factorial k *
        Nat.factorial (2^k))) * B ≤ N)
    (hu : 0 < u) (hv : 0 < v) (ub : u ≤ B)
    (h1 : N < J * (count a N u * u)) (h2 : N < J * (count a N v * v))
    (bb : b ∈ Icc 1 (Nat.factorial k * Nat.factorial (2^k))) (e : b*u = d*v) : u = v := by
  by_contra ne
  obtain ⟨bp,bu⟩ := mem_Icc.mp bb
  have hdiv : u.lcm v ∣ b*u :=
    Nat.lcm_dvd (dvd_mul_left _ _) (e.symm ▸ dvd_mul_left _ _)
  have hl := (Nat.le_of_dvd (Nat.mul_pos bp hu) hdiv).trans (Nat.mul_le_mul bu ub)
  have cost : 2*J*((((4*J)+1).factorial * (T+2)) * u.lcm v) ≤ N := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)) ?_
    simpa only [Nat.mul_assoc] using hb
  have frac : 2*J*((N+4*J+1)/(4*J+2)) ≤ N := by
    have := Nat.mul_div_le (N+4*J+1) (4*J+2)
    rw [Nat.add_mul] at this
    rw [show 4*J = 2*(2*J) by omega] at this ⊢
    rw [Nat.mul_assoc] at this
    omega
  have hot : N < J * min (count a N u * u) (count a N v * v) :=
    by rw [min_def]; split <;> assumption
  have t := hot.trans_le
    (Nat.mul_le_mul_left J (Echo.bound ha hs hu hv ne (4*J) N).le)
  rw [Nat.mul_add] at t
  rw [Nat.mul_assoc 2] at cost frac
  omega

theorem count_budget (a : ℕ → ℕ) (N B : ℕ) :
    ∑ u ∈ Icc 1 B, count a N u ≤ N := by
  let S := (Icc 1 N).filter fun i => a i ∈ Icc 1 B
  have maps : Set.MapsTo a ↑S ↑(Icc 1 B) := fun _ h => (mem_filter.mp h).2
  have e : #S = ∑ u ∈ Icc 1 B, count a N u := by
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro u hu
    unfold count S
    congr 1
    ext x
    simp only [mem_filter]
    grind
  rw [← e]
  have z : #S ≤ #(Icc 1 N) := card_le_card (filter_subset _ _)
  simpa using z

theorem few_hits {T N J B k : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (hj : 0 < J) (hk : 0 < k) (hn : 4*J+1 ≤ N) (hb : (2 * J * (((4*J)+1).factorial * (T+2)) *
        (Nat.factorial k * Nat.factorial (2^k))) * B ≤ N) :
    k * #(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J *
        (count a N (a (i+1)) * (a (i+1))))) ≤ 3 * N + B * (2 * Nat.factorial (2^k)) := by
  have maps : Set.MapsTo a ↑(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧
      N < J * (count a N (a (i+1)) * (a (i+1))))) ↑(Icc 1 B) := by
    intro i hi
    obtain ⟨mem, prod, le, _⟩ := mem_filter.mp hi
    have ip := (mem_Icc.mp mem).1
    apply mem_Icc.mpr
    rw [prod] at le
    exact ⟨(position ha ip).1, (Nat.le_mul_of_pos_left _ (rank_pos a ip)).trans le⟩
  rw [card_eq_sum_card_fiberwise maps, mul_sum]
  let D := 2 * Nat.factorial (2^k)
  calc
    _ ≤ ∑ u ∈ Icc 1 B, (3 * count a N u + D) := by
      apply sum_le_sum
      intro u hu
      let S := (((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J *
          (count a N (a (i+1)) * (a (i+1))))).filter fun i => a i = u
      have inj : Set.InjOn (fun i => count a i (a i)) ↑S := by
        intro i hi j hj eq
        exact rank_injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) eq
      rw [← card_image_of_injOn inj]
      apply separated_ranks hk
      · intro w hw
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        obtain ⟨hi, he⟩ := mem_filter.mp hi
        have hI := mem_Icc.mp (mem_filter.mp hi).1
        exact mem_Icc.mpr ⟨rank_pos a hI.1, by rw [he]; exact Echo.monotone hI.2⟩
      · intro w hw z hz b bb d _ eq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
        obtain ⟨j,hj',rfl⟩ := mem_image.mp hz
        obtain ⟨hi, ei⟩ := mem_filter.mp hi
        obtain ⟨hj', ej⟩ := mem_filter.mp hj'
        obtain ⟨_, pi, il, ri⟩ := mem_filter.mp hi
        obtain ⟨_, pj, _, rj⟩ := mem_filter.mp hj'
        rw [ei] at pi
        rw [ej] at pj
        change b * count a i (a i) = d * count a j (a j) at eq
        rw [ei,ej] at eq
        have bij : b * a (i+1) = d * a (j+1) := by
          rw [pi, pj, ← Nat.mul_assoc, eq, Nat.mul_assoc]
        have e := distant ha hs hj hn hb (position ha (i := i+1) (by omega)).1
          (position ha (i := j+1) (by omega)).1 il ri rj bb bij
        rw [pi, pj] at e
        change count a i (a i) = count a j (a j)
        rw [ei,ej]
        exact Nat.eq_of_mul_eq_mul_right (mem_Icc.mp hu).1 e
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, Nat.card_Icc,
        Nat.add_sub_cancel]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 (count_budget a N B)) _

/-- The total excess of the two-adic valuations has a geometric tail. -/
theorem excess (M s : ℕ) :
    2^s * (∑ i ∈ Icc 1 M, (padicValNat 2 i - s)) ≤ M := by
  induction e : M - s using Nat.strong_induction_on generalizing s with
  | h t ih =>
    by_cases large : M ≤ s
    · have hzero : (∑ i ∈ Icc 1 M, (padicValNat 2 i - s)) = 0 := by
        apply sum_eq_zero
        intro i hi
        have hu := mem_Icc.mp hi
        have h1 : 2 ^ padicValNat 2 i ≤ i := Nat.le_of_dvd hu.1 pow_padicValNat_dvd
        have h2 := Nat.lt_two_pow_self (n := padicValNat 2 i)
        omega
      rw [hzero, Nat.mul_zero]
      exact Nat.zero_le _
    let S := (Icc 1 M).filter fun i => s < padicValNat 2 i
    have bw : 2^(s+1) * #S ≤ M := by
      let g := fun t => 2^(s+1) * t
      have st : Set.SurjOn g ↑(Icc 1 (M / 2^(s+1))) ↑S := by
        intro i hi
        obtain ⟨mem, he⟩ := mem_filter.mp hi
        have u := mem_Icc.mp mem
        have d := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mpr
          (show s+1 ≤ padicValNat 2 i from he)
        obtain ⟨r, hr⟩ := d
        refine ⟨r, mem_Icc.mpr ⟨?_, ?_⟩, hr.symm⟩
        · by_contra! h
          rw [show r = 0 by omega, Nat.mul_zero] at hr
          omega
        · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm, ← hr]
          exact u.2
      have hc := card_le_card_of_surjOn g st
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact (Nat.mul_le_mul_left _ hc).trans (Nat.mul_div_le M _)
    have step : (∑ i ∈ Icc 1 M, (padicValNat 2 i - s)) =
        #S + ∑ i ∈ Icc 1 M, (padicValNat 2 i - (s+1)) := by
      calc
        _ = ∑ i ∈ Icc 1 M, ((if s < padicValNat 2 i then 1 else 0) +
            (padicValNat 2 i - (s+1))) := by
          apply sum_congr rfl
          intro i _
          split <;> omega
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [S]
    rw [step, Nat.mul_add]
    have hi := ih (M-(s+1)) (by omega) (s+1) rfl
    rw [pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at bw hi
    omega

theorem pot_sum (a : ℕ → ℕ) (N M B s : ℕ) :
    ∑ i ∈ Icc 1 M, (if i ≤ B ∧ (count a N i * i) ≤ B then padicValNat 2 i else padicValNat 2 i - s) ≤ B +
        M / 2^s := by
  calc
    _ ≤ ∑ i ∈ Icc 1 M, ((if i ≤ B then padicValNat 2 i else 0) +
          (padicValNat 2 i - s)) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> omega
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      refine Nat.add_le_add ?_ ?_
      · have sub : (Icc 1 M).filter (fun i => i ≤ B) ⊆ Icc 1 B := by
          intro x hx
          exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
        exact (sum_le_sum_of_subset sub).trans (by simpa using excess B 0)
      · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
        exact excess M s

theorem reach_le {i N : ℕ} (a : ℕ → ℕ) (hi : i ≤ N) :
    count a i (a i) * a i ≤ count a N (a i) * a i :=
  Nat.mul_le_mul_right _ (Echo.monotone hi)

theorem low_value {i N B : ℕ} (a : ℕ → ℕ) (hi : i ∈ ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)) :
    a i ≤ B := by
  obtain ⟨h, l⟩ := mem_filter.mp hi
  obtain ⟨ip,in'⟩ := mem_Icc.mp h
  exact (Nat.le_mul_of_pos_left _ (rank_pos a ip)).trans ((reach_le a in').trans l)

/-- Even ranks in each fiber pay for all but one visit. -/
theorem low_charge (ha : IsA377027 a) (N B : ℕ) :
    #{i ∈ Icc 1 N | count a N (a i) * a i ≤ B} ≤ B + 2 * ∑ i ∈ ((Icc 1 N).filter fun i =>
        count a N (a i) * a i ≤ B), padicValNat 2 (count a i (a i)) := by
  let S := ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)
  have maps : Set.MapsTo a ↑S ↑(Icc 1 B) := by
    intro i hi
    exact mem_Icc.mpr ⟨(position ha (mem_Icc.mp (mem_filter.mp hi).1).1).1, low_value a hi⟩
  let f (i : ℕ) := padicValNat 2 (count a i (a i))
  rw [card_eq_sum_card_fiberwise maps,
    ← sum_fiberwise_of_maps_to (show ∀ i ∈ S, a i ∈ Icc 1 B from fun _ hi => maps hi) f,
    mul_sum]
  calc
    _ ≤ ∑ v ∈ Icc 1 B, (1 + 2 * ∑ i ∈ S with a i = v, f i) := by
      apply sum_le_sum
      intro v _
      let A := S.filter fun i => a i = v
      by_cases non : A.Nonempty
      · obtain ⟨j,hj⟩ := non
        obtain ⟨hj, ej⟩ := mem_filter.mp hj
        have lim : (count a N v * v) ≤ B := ej ▸ (mem_filter.mp hj).2
        have eq : #A = count a N v := by
          unfold count A S
          congr 1
          ext i
          simp only [mem_filter]
          grind
        let E := A.filter fun i => 2 ∣ (count a i (a i))
        have surj : Set.SurjOn (fun i => (count a i (a i)) / 2) ↑E ↑(Icc 1 (count a N v / 2)) := by
          intro k hk
          obtain ⟨kp,ku⟩ := mem_Icc.mp hk
          obtain ⟨i, ip, hi, ei, e⟩ := Echo.rank (show 1 ≤ k*2 by omega) (by omega : k*2 ≤ count a N v)
          have hr : (count a i (a i)) = k*2 := by rw [ei,e]
          have mem : i ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨ip,hi⟩, by rwa [ei]⟩
          refine ⟨i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem,ei⟩, by simp [hr]⟩, ?_⟩
          simp [hr]
        have hl := card_le_card_of_surjOn _ surj
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hl
        have hc : #E ≤ ∑ i ∈ A, f i := by
          calc
            _ = ∑ _i ∈ E, 1 := by simp
            _ ≤ ∑ i ∈ E, f i := by
              apply sum_le_sum
              intro i hi
              obtain ⟨mem,d⟩ := mem_filter.mp hi
              have ip := (mem_Icc.mp (mem_filter.mp (mem_filter.mp mem).1).1).1
              exact one_le_padicValNat_of_dvd (Nat.ne_of_gt (rank_pos a ip)) d
            _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
        change #A ≤ 1 + 2 * ∑ i ∈ A, f i
        omega
      · have z := Finset.not_nonempty_iff_eq_empty.mp non
        change #A ≤ _
        rw [z, card_empty]
        exact Nat.zero_le _
    _ = _ := by rw [sum_add_distrib]; simp

/-- A rise in valuation is retained unless a multiplication leaves the
    low-reach set. Charge at most s in that case. -/
theorem one_step {T N B s i : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (hi : i ∈ Icc 1 N) :
    (if count a N (a i) * a i ≤ B then padicValNat 2 (count a i (a i)) else 0) +
      (if (a i) ≤ B ∧ count a N (a i) * a i ≤ B then padicValNat 2 (a i) else padicValNat 2 (a i) - s) ≤
          (if (a (i+1)) ≤ B ∧ (count a N (a (i+1)) * (a (i+1))) ≤ B then padicValNat 2 (a (i+1)) else
          padicValNat 2 (a (i+1)) - s) +
      (if (count a i (a i)) = 1 then (if (a i) ≤ B ∧ count a N (a i) * a i ≤ B then
          padicValNat 2 (a i) else padicValNat 2 (a i) - s) else 0) +
      (if i ≤ T then (padicValNat 2 (a i) + padicValNat 2 (count a i (a i))) else 0) +
      (if i ∈ ((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)).filter fun i => a (i+1) =
          count a i (a i) * a i ∧ B < (count a N (a (i+1)) * (a (i+1)))) then s else 0) := by
  obtain ⟨ip,in'⟩ := mem_Icc.mp hi
  have rp : 1 ≤ (count a i (a i)) := rank_pos a ip
  have vp := (position ha ip).1
  by_cases e : (count a i (a i)) = 1
  · rw [if_pos e, e, padicValNat_one_right]
    split_ifs <;> omega
  rw [if_neg e]
  by_cases old : i ≤ T
  · rw [if_pos old]
    have le : (if (a i) ≤ B ∧ count a N (a i) * a i ≤ B then padicValNat 2 (a i) else
        padicValNat 2 (a i) - s) ≤ padicValNat 2 (a i) := by split <;> omega
    split_ifs <;> omega
  have rep : 2 ≤ (count a i (a i)) := by omega
  have rd : count a i (a i) * a i < i+1 := by
    by_cases small : count a i (a i) * a i ≤ T
    · omega
    exact Nat.lt_succ_of_le (hs i ip rep (Nat.lt_of_not_ge small))
  have p := (ha.2 (i+1) (by omega)).2.1
  rw [Nat.add_sub_cancel] at p
  have prod : a (i+1) = count a i (a i) * a i := p rep rd
  have val : padicValNat 2 (a (i+1)) =
      padicValNat 2 (count a i (a i)) + padicValNat 2 (a i) := by
    rw [prod, padicValNat.mul (by omega) (by omega)]
  by_cases l : count a N (a i) * a i ≤ B
  · have mem : i ∈ ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B) := mem_filter.mpr ⟨hi,l⟩
    have le : a (i+1) ≤ B := prod.le.trans ((reach_le a in').trans l)
    by_cases l' : (count a N (a (i+1)) * (a (i+1))) ≤ B
    · rw [if_pos l]
      rw [if_pos ⟨low_value a mem, l⟩, if_pos ⟨le,l'⟩]
      omega
    have out : i ∈ ((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)).filter fun i => a (i+1) =
        count a i (a i) * a i ∧ B < (count a N (a (i+1)) * (a (i+1)))) := mem_filter.mpr ⟨mem, prod,
        Nat.lt_of_not_ge l'⟩
    rw [if_pos out, if_pos l]
    split_ifs <;> omega
  rw [if_neg l]
  split_ifs <;> omega

theorem shift (g : ℕ → ℕ) (N : ℕ) :
    (∑ i ∈ Icc 1 N, g (i+1)) ≤ (∑ i ∈ Icc 1 N, g i) + g (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega) g]
    exact Nat.add_le_add_right ih _

/-- All visits on low-reach labels are controlled by an aggregate
    boundary term, with no divisor-function loss. -/
theorem low_bound {T : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) (N B s : ℕ) :
    #{i ∈ Icc 1 N | count a N (a i) * a i ≤ B} ≤ 5 * B + 4 * ((N+1)/2^s) + 2 * (∑ i ∈ Icc 1 T,
        (padicValNat 2 (a i) + padicValNat 2 (count a i (a i)))) + 2 * s * #(((((Icc 1 N).filter fun i =>
        count a N (a i) * a i ≤ B)).filter fun i => a (i+1) = count a i (a i) * a i ∧ B < (count a N (a (i+1)) *
        (a (i+1))))) := by
  have t := sum_le_sum (s := Icc 1 N) (fun i hi => one_step (s := s) (B := B) ha hs hi)
  simp only [sum_add_distrib, ← sum_filter] at t
  let V := (Icc 1 N).filter fun i => (count a i (a i)) = 1
  let P := (fun v : ℕ => (if v ≤ B ∧ (count a N v * v) ≤ B then padicValNat 2 v else padicValNat 2 v - s))
  have hv : ∑ i ∈ V, P (a i) ≤ B + (N+1)/2^s := by
    have inj : Set.InjOn a ↑V := by
      intro i hi j hj e
      exact rank_injective e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have sub : V.image a ⊆ Icc 1 (N+1) := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      obtain ⟨ip,in'⟩ := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨l,u⟩ := position ha ip
      exact mem_Icc.mpr ⟨l,by omega⟩
    rw [← sum_image inj]
    exact (sum_le_sum_of_subset sub).trans (pot_sum a N (N+1) B s)
  have last : P (a (N+1)) ≤ B + (N+1)/2^s := by
    have mem : a (N+1) ∈ Icc 1 (N+1) := mem_Icc.mpr (position ha (by omega))
    exact (single_le_sum (f := P) (fun _ _ => Nat.zero_le _) mem).trans (pot_sum a N (N+1) B s)
  have early : ∑ i ∈ Icc 1 N with i ≤ T, (padicValNat 2 (a i) + padicValNat 2 (count a i (a i))) ≤ (∑ i ∈
      Icc 1 T, (padicValNat 2 (a i) + padicValNat 2 (count a i (a i)))) := by
    apply sum_le_sum_of_subset
    intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have ex : ∑ _i ∈ Icc 1 N with _i ∈ ((((Icc 1 N).filter fun i => count a N (a i) * a i ≤
      B)).filter fun i => a (i+1) = count a i (a i) * a i ∧ B < (count a N (a (i+1)) * (a (i+1)))), s = s *
      #(((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)).filter fun i => a (i+1) = count a i (a i) * a i ∧
      B < (count a N (a (i+1)) * (a (i+1))))) := by
    have e : (Icc 1 N).filter (fun i => i ∈ ((((Icc 1 N).filter fun i => count a N (a i) * a i ≤
        B)).filter fun i => a (i+1) = count a i (a i) * a i ∧ B < (count a N (a (i+1)) * (a (i+1))))) =
        ((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)).filter fun i => a (i+1) = count a i (a i) * a i ∧
        B < (count a N (a (i+1)) * (a (i+1)))) := by
      ext i
      simp only [mem_filter]
      tauto
    rw [e, sum_const, smul_eq_mul, Nat.mul_comm]
  have mov := shift (fun i => P (a i)) N
  have ch := low_charge ha N B
  rw [sum_add_distrib] at early
  rw [ex] at t
  rw [Nat.mul_assoc 2 s]
  unfold V at hv
  unfold P at hv last mov
  omega

theorem low_mono (a : ℕ → ℕ) {N A B : ℕ} (h : A ≤ B) :
    ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ A) ⊆ ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B) :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩

theorem low_total (a : ℕ → ℕ) (N B : ℕ) : #{i ∈ Icc 1 N | count a N (a i) * a i ≤ B} ≤ N := by
  have h : #{i ∈ Icc 1 N | count a N (a i) * a i ≤ B} ≤ #(Icc 1 N) := card_le_card (filter_subset _ _)
  simpa using h

/-- Destinations are either beyond the upper reach threshold, or
    account for visits between thresholds. Allow one final step. -/
theorem between {N J B A : ℕ} {S : Finset ℕ} (a : ℕ → ℕ)
    (hj : 0 < J) (hb : A ≤ N/J)
    (cond : ∀ i ∈ S, i ∈ Icc 1 N ∧ a (i+1) = count a i (a i) * a i ∧
        a (i+1) ≤ B ∧ A < (count a N (a (i+1)) * (a (i+1)))) :
    #S + #(((Icc 1 N).filter fun i => count a N (a i) * a i ≤ A)) ≤ #(((Icc 1 N).filter fun i => a (i+1) =
        count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J * (count a N (a (i+1)) * (a (i+1))))) + #{i ∈
        Icc 1 N | count a N (a i) * a i ≤ N/J} + 1 := by
  let L := ((Icc 1 N).filter fun i => count a N (a i) * a i ≤ (N/J)) \ ((Icc 1 N).filter fun i =>
      count a N (a i) * a i ≤ A)
  have z : #(S \ ((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J *
      (count a N (a (i+1)) * (a (i+1))))) ≤ #(insert (N+1) L) := by
    apply card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      change i + 1 ∈ insert (N+1) L
      obtain ⟨mem, noh⟩ := mem_sdiff.mp hi
      obtain ⟨m,e,u,g⟩ := cond i mem
      obtain ⟨il,iu⟩ := mem_Icc.mp m
      by_cases endp : i = N
      · exact mem_insert.mpr (.inl (by simp [endp]))
      have l : J * (count a N (a (i+1)) * (a (i+1))) ≤ N := Nat.le_of_not_gt fun h =>
        noh (mem_filter.mpr ⟨m,e,u,h⟩)
      rw [Nat.mul_comm] at l
      refine mem_insert.mpr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨by omega,by omega⟩,(Nat.le_div_iff_mul_le hj).mpr l⟩, ?_⟩))
      exact fun he => g.not_ge (mem_filter.mp he).2
    · exact fun i _ j _ e => Nat.succ.inj e
  have lh := card_le_card (low_mono a (N:=N) hb)
  have ul := z.trans (card_insert_le _ _)
  unfold L at ul
  rw [card_sdiff_of_subset (low_mono a hb), card_sdiff] at ul
  have hh : #(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J *
      (count a N (a (i+1)) * (a (i+1)))) ∩ S) ≤ #(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧
      a (i+1) ≤ B ∧ N < J * (count a N (a (i+1)) * (a (i+1))))) := card_le_card inter_subset_left
  omega

theorem sparse_hits {T J K : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (hj : 0 < J) (hk : 0 < K) (U : ℕ) :
    ∃ L ≥ J, U ≤ L ∧ ∃ n, ∀ N ≥ n, K * (#(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧
        a (i+1) ≤ (N/L) ∧ N < J * (count a N (a (i+1)) * (a (i+1))))) + 1) ≤ N := by
  let k := 5*K
  let Q := 2 * Nat.factorial (2^k)
  let L := J + U + Q + (2 * J * (((4*J)+1).factorial * (T+2)) * (Nat.factorial k * Nat.factorial (2^k)))
  refine ⟨L, by unfold L; omega, by unfold L; omega, 4*J+1+k, ?_⟩
  intro N hn
  have lu : L * (N/L) ≤ N := Nat.mul_div_le N L
  have sb : (2 * J * (((4*J)+1).factorial * (T+2)) * (Nat.factorial k * Nat.factorial (2^k))) * (N/L) ≤ N :=
    (Nat.mul_le_mul_right (N/L) (show (2 * J * (((4*J)+1).factorial * (T+2)) * (Nat.factorial k *
        Nat.factorial (2^k))) ≤ L by unfold L; omega)).trans lu
  have q : N/L * Q ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (show Q ≤ L by unfold L; omega)).trans lu
  have ft := few_hits ha hs hj (show 0 < k by unfold k; omega) (by omega) sb
  change k * _ ≤ 3 * N + N / L * Q at ft
  rw [show k = 5*K by rfl, Nat.mul_assoc] at ft
  rw [Nat.mul_add, Nat.mul_one]
  unfold k at hn
  omega

theorem boundary {N B J : ℕ} (a : ℕ → ℕ) (hj : 0 < J) (hb : B ≤ N/J) :
    #(((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ B)).filter fun i => a (i+1) = count a i (a i) *
        a i ∧ B < (count a N (a (i+1)) * (a (i+1))))) + #{i ∈ Icc 1 N | count a N (a i) * a i ≤ B} ≤
        #(((Icc 1 N).filter fun i => a (i+1) = count a i (a i) * a i ∧ a (i+1) ≤ B ∧ N < J *
        (count a N (a (i+1)) * (a (i+1))))) + #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} + 1 := by
  apply between a hj hb
  intro i hi
  obtain ⟨mem, pr, large⟩ := mem_filter.mp hi
  obtain ⟨m,le⟩ := mem_filter.mp mem
  exact ⟨m,pr,pr.le.trans ((reach_le a (mem_Icc.mp m).2).trans le),large⟩

theorem contraction {T J C : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i)
    (hj : 0 < J) (hc : 0 < C) :
    let s := 32*C
    let W := 2*s*C
    ∃ L ≥ J, ∃ n, ∀ N ≥ n,
      C * #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/L} + W * #{i ∈ Icc 1 N | count a N (a i) * a i ≤
          N/L} ≤ N + W * #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} := by
  intro s W
  have wp : 0 < W := by unfold W s; positivity
  obtain ⟨L,lj,lu,n,h⟩ := sparse_hits ha hs hj (show 0 < 4*W by omega) (20*C)
  refine ⟨L,lj,n+8*C*(∑ i ∈ Icc 1 T, (padicValNat 2 (a i) + padicValNat 2 (count a i (a i))))+1,?_⟩
  intro N hn
  have h1 : 4 * (C * (5 * (N/L))) ≤ N := by
    calc
      _ = 20*C*(N/L) := by ring
      _ ≤ L*(N/L) := Nat.mul_le_mul_right _ lu
      _ ≤ N := Nat.mul_div_le N L
  have h2 : 4 * (C * (4 * ((N+1)/2^s))) ≤ N := by
    have le : 32*C ≤ 2^s := (Nat.lt_two_pow_self (n:=s)).le
    have h' := (Nat.mul_le_mul_right ((N+1)/2^s) le).trans (Nat.mul_div_le (N+1) _)
    rw [Nat.mul_assoc] at h'
    rw [Nat.mul_left_comm C 4]
    omega
  have h3 : 4 * (C * (2 * (∑ i ∈ Icc 1 T, (padicValNat 2 (a i) + padicValNat 2 (count a i (a i)))))) ≤ N := by
    rw [Nat.mul_assoc 8 C] at hn
    rw [Nat.mul_left_comm C 2]
    omega
  have h4 := h N (by omega)
  rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one] at h4
  have hh := Nat.mul_le_mul_left W (boundary a (N:=N) hj (Nat.div_le_div_left lj hj))
  rw [Nat.mul_add, Nat.mul_add W _ 1, Nat.mul_add, Nat.mul_one] at hh
  have b := Nat.mul_le_mul_left C (low_bound ha hs N (N/L) s)
  rw [Nat.mul_add, Nat.mul_add C (_ + _), Nat.mul_add C (5 * _),
      ← Nat.mul_assoc C (2*s), Nat.mul_comm C (2*s)] at b
  change _ ≤ _ + W * #(((((Icc 1 N).filter fun i => count a N (a i) * a i ≤ (N / L))).filter fun i =>
      a (i+1) = count a i (a i) * a i ∧ (N / L) < (count a N (a (i+1)) * (a (i+1))))) at b
  omega

/-- Uniform tightness of reach. Under a last reset, for each K the fraction
    of visits whose label reaches at most N/J is eventually at most 1/K,
    for a sufficiently large fixed J. -/
theorem low_sparse {T K : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) (hk : 0 < K) :
    ∃ J > 0, ∃ n, ∀ N ≥ n, K * #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} ≤ N := by
  let C := 2*K
  let W := 2*(32*C)*C
  have cp : 0 < C := by unfold C; omega
  have wp : 0 < W := by unfold W; positivity
  have aux (r : ℕ) : ∃ J > 0, ∃ n, ∀ N ≥ n,
      N < K * #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} →
      W * #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} + r*N ≤ W*N := by
    induction r with
    | zero =>
      refine ⟨1, by decide, 0, ?_⟩
      intro N _ _
      simpa using Nat.mul_le_mul_left W (low_total a N (N/1))
    | succ r ih =>
      obtain ⟨J,hj,n,u⟩ := ih
      obtain ⟨L,lj,m,b⟩ := contraction ha hs hj cp
      refine ⟨L,by omega,n+m,?_⟩
      intro N hN hL
      have inc : #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/L} ≤ #{i ∈ Icc 1 N | count a N (a i) * a i ≤
          N/J} := card_le_card (low_mono a (Nat.div_le_div_left lj hj))
      have old := u N (by omega) (hL.trans_le (Nat.mul_le_mul_left _ inc))
      have step := b N (by omega)
      change C * _ + W * _ ≤ N + W * _ at step
      rw [show C = 2*K from rfl, Nat.mul_assoc 2] at step
      rw [Nat.succ_mul]
      omega
  obtain ⟨J,hj,n,u⟩ := aux W
  refine ⟨J,hj,n,?_⟩
  intro N hN
  by_contra! h
  have h1 := u N hN h
  have z : 0 < #{i ∈ Icc 1 N | count a N (a i) * a i ≤ N/J} := Nat.pos_of_ne_zero (fun e =>
      by rw [e,Nat.mul_zero] at h; omega)
  have := Nat.mul_pos wp z
  omega

/-- Unlike the divisor-sum estimate, this remains uniform on fixed
    linear scales. The choice of L can depend on K but not on N. -/
theorem product_sparse {T K : ℕ} (ha : IsA377027 a)
    (hs : ∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) (hk : 0 < K) :
    ∃ L > 0, ∃ n, ∀ N ≥ n, K * #((((Icc 1 N).filter fun i => a i ≤ (N/L)).filter fun i => 2 ≤ i ∧ a i =
        count a (i-1) (a (i-1)) * a (i-1))) ≤ N := by
  obtain ⟨J,hj,n,few⟩ := low_sparse ha hs (show 0 < 2*K by omega)
  obtain ⟨L,lj,_,m,hit⟩ := sparse_hits ha hs hj (show 0 < 2*K by omega) 0
  refine ⟨L,by omega,n+m,?_⟩
  intro N hN
  let P := (((Icc 1 N).filter fun i => a i ≤ (N/L)).filter fun i => 2 ≤ i ∧ a i = count a (i-1) (a (i-1)) * a (i-1))
  let S := P.image (fun i => i-1)
  have cond : ∀ i ∈ S, i ∈ Icc 1 N ∧ a (i+1) = count a i (a i) * a i ∧
        a (i+1) ≤ N/L ∧ 0 < (count a N (a (i+1)) * (a (i+1))) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨mem, lo, e⟩ := mem_filter.mp hj
    obtain ⟨m,le⟩ := mem_filter.mp mem
    obtain ⟨ip,in'⟩ := mem_Icc.mp m
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,e,le,
      (Nat.mul_pos (rank_pos a ip) (position ha ip).1).trans_le (reach_le a in')⟩
  have b := between a hj (Nat.zero_le _) cond
  have card : #S = #((((Icc 1 N).filter fun i => a i ≤ (N/L)).filter fun i => 2 ≤ i ∧ a i =
      count a (i-1) (a (i-1)) * a (i-1))) := by
    apply card_image_of_injOn
    intro i hi j hj e
    have := (mem_filter.mp hi).2.1
    have := (mem_filter.mp hj).2.1
    change i - 1 = j - 1 at e
    omega
  rw [card] at b
  have u := few N (by omega)
  have v := hit N (by omega)
  have comparison := Nat.mul_le_mul_left K b
  rw [Nat.mul_assoc] at u v
  rw [Nat.mul_add] at v
  simp only [Nat.mul_add, Nat.mul_one] at comparison v
  omega

theorem prepend {i d : ℕ} (hi : 2 ≤ i)
    (h : count a (i-1) (a (i-1)) = 1) (c : (∃ b : ℕ → ℕ, b 0 = (a (i-1)) ∧ ∀ j < d, 2 ≤ b j ∧
        count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))) : (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < (d+1), 2 ≤
        b j ∧ count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1)) := by
  obtain ⟨b,hb,hc⟩ := c
  refine ⟨fun n => Nat.casesOn n i b, rfl, ?_⟩
  rintro (_|j) hj
  · exact ⟨hi,h,hb⟩
  · exact hc j (by omega)

open Classical in
theorem shallow (ha : IsA377027 a) (N B d : ℕ) :
    #{i ∈ Icc 1 N | a i ≤ B ∧ ¬ (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
        count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))} ≤
      d * (count a N 1 + #((((Icc 1 N).filter fun i => a i ≤ B).filter fun i => 2 ≤ i ∧ a i =
          count a (i-1) (a (i-1)) * a (i-1)))) := by
  induction d with
  | zero =>
    simp
    exact fun i _ _ _ => ⟨fun _ => i, rfl⟩
  | succ d ih =>
    let S := (Icc 1 N).filter fun i => a i ≤ B ∧ ¬ (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < (d+1), 2 ≤ b j ∧
        count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))
    let C := S.filter fun i => 2 ≤ i ∧ count a (i-1) (a (i-1)) = 1
    let O := (Icc 1 N).filter fun i => a i = 1
    let p : ℕ → ℕ := fun i => a (i-1)
    have cover : S ⊆ (O ∪ (((Icc 1 N).filter fun i => a i ≤ B).filter fun i => 2 ≤ i ∧ a i =
        count a (i-1) (a (i-1)) * a (i-1))) ∪ C := by
      intro i hi
      obtain ⟨mem,small,_⟩ := mem_filter.mp hi
      by_cases one : a i = 1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem, one⟩))
      have lo : 2 ≤ i := by
        have l := (mem_Icc.mp mem).1
        have : i ≠ 1 := fun e => one ((congrArg a e).trans ha.1)
        omega
      rcases (rank_pos a (show 1 ≤ i - 1 by omega)).eq_or_lt with e | h
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, lo, e.symm⟩)
      · have lt := lt_of_not_ge (fun ge => one ((ha.2 i lo).2.2 h ge))
        exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,small⟩,lo,(ha.2 i lo).2.1 h lt⟩))
    have csmall : #C ≤ d * (count a N 1 + #((((Icc 1 N).filter fun i => a i ≤ B).filter fun i => 2 ≤ i ∧
        a i = count a (i-1) (a (i-1)) * a (i-1)))) := by
      refine le_trans (card_le_card_of_injOn p ?_ ?_) ih
      · intro i hi
        obtain ⟨mem,lo,first⟩ := mem_filter.mp hi
        obtain ⟨it, sm, nc⟩ := mem_filter.mp mem
        have ub := (mem_Icc.mp it).2
        obtain ⟨l,u⟩ := position ha (show 1 ≤ i-1 by omega)
        rw [(ha.2 i lo).1 first] at sm
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,by unfold p; omega⟩,sm,fun h => nc (prepend lo first h)⟩
      · intro i hi j hj eq
        obtain ⟨_, li, fi⟩ := mem_filter.mp hi
        obtain ⟨_, lj, fj⟩ := mem_filter.mp hj
        have eq' : a (i-1) = a (j-1) := eq
        have := rank_injective eq' (fi.trans fj.symm)
        omega
    rw [Nat.succ_mul, Nat.add_comm (d * _)]
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le O ((((Icc 1 N).filter fun i => a i ≤ B).filter fun i => 2 ≤ i ∧
          a i = count a (i-1) (a (i-1)) * a (i-1)))) csmall))

theorem safe_bounded {M : ℕ} (ha : IsA377027 a) (hm : ∀ n, count a n 1 ≤ M) :
    ∃ T, (∀ i, 1 ≤ i → 2 ≤ count a i (a i) → T < count a i (a i) * a i → count a i (a i) * a i ≤ i) := by
  let S := {n : ℕ | 1 ≤ n ∧ a n = 1}
  have fin : S.Finite := by
    by_contra nf
    have inf : S.Infinite := nf
    obtain ⟨t,ht⟩ := inf.exists_subset_card_eq (M+1)
    obtain ⟨N,hn⟩ := t.finite_toSet.bddAbove
    have sub : t ⊆ (Icc 1 N).filter fun i => a i = 1 := by
      intro i hi
      have h := ht.1 hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,hn hi⟩,h.2⟩
    have bad : #t ≤ M := (card_le_card sub).trans (hm N)
    rw [ht.2] at bad
    omega
  obtain ⟨T,ht⟩ := fin.bddAbove
  refine ⟨T*T, ?_⟩
  intro i hi kr reachbig
  by_contra! h
  have hh := (ha.2 (i+1) (by omega)).2.2
  rw [Nat.add_sub_cancel] at hh
  have low : i+1 ≤ T := ht (show i+1 ∈ S from ⟨by omega,hh kr h⟩)
  have := Nat.mul_le_mul (rank_le a i (a i)) (position ha hi).2
  exact reachbig.not_ge (this.trans (Nat.mul_le_mul (by omega) (by omega)))

open Classical in
theorem no_short_high {M K : ℕ} (ha : IsA377027 a) (hm : ∀ n, count a n 1 ≤ M)
    (hk : 0 < K) (d : ℕ) :
    ∃ L > 0, ∃ n, ∀ N ≥ n,
      K * #{i ∈ Icc 1 N | L ≤ count a i (a i) ∧ ¬ (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
          count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))} ≤ N := by
  obtain ⟨T,hs⟩ := safe_bounded ha hm
  let C := K * (d+1)
  have cp : 0 < C := Nat.mul_pos hk (Nat.succ_pos d)
  obtain ⟨J,hj,n,few⟩ := product_sparse ha hs (show 0 < 2*C by omega)
  refine ⟨J+2,by omega,n+T+2*C*M,?_⟩
  intro N hN
  have sub : (Icc 1 N).filter (fun i => J+2 ≤ count a i (a i) ∧ ¬(∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
      count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))) ⊆
      (Icc 1 N).filter (fun i => a i ≤ N/J ∧ ¬(∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
          count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))) := by
    intro i hi
    obtain ⟨mem,ri,ne⟩ := mem_filter.mp hi
    obtain ⟨ip,in'⟩ := mem_Icc.mp mem
    refine mem_filter.mpr ⟨mem, (Nat.le_div_iff_mul_le hj).mpr ?_,ne⟩
    rw [Nat.mul_comm]
    refine le_trans (Nat.mul_le_mul_right _ (show J ≤ count a i (a i) by omega)) ?_
    by_cases small : count a i (a i) * a i ≤ T
    · omega
    exact (hs i ip (by omega) (by omega)).trans in'
  have b := (card_le_card sub).trans (shallow ha N (N/J) d)
  have f := few N (by omega)
  have cheap := Nat.mul_le_mul_left C (hm N)
  have v := Nat.mul_le_mul_left K
    (b.trans (Nat.mul_le_mul_right _ (Nat.le_succ d)))
  rw [← Nat.mul_assoc K (d+1), Nat.mul_add] at v
  change _ ≤ C * count a N 1 + C * #((((Icc 1 N).filter fun i => a i ≤ (N/J)).filter fun i => 2 ≤ i ∧ a i =
      count a (i-1) (a (i-1)) * a (i-1))) at v
  rw [Nat.mul_assoc 2] at f hN
  omega

end VisitScale

open VisitScale

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027_c2.main := by
  intro tall thin a ha
  apply propagate ha
  by_contra! bounded
  obtain ⟨M,hm⟩ := bounded
  obtain ⟨K,hk,dense⟩ := tall a ha
  obtain ⟨d,n,few⟩ := thin a ha (2*K) (by omega)
  obtain ⟨L,_,m,matched⟩ := no_short_high ha hm (show 0 < 2*K by omega) d
  obtain ⟨N,hn,rich⟩ := dense L (n+m)
  have f : 2*K * #{i ∈ Icc 1 N | (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
      count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))} ≤ N := few N (by omega)
  have g := matched N (by omega)
  have sub : (Icc 1 N).filter (fun i => L ≤ count a i (a i)) ⊆
      (Icc 1 N).filter (fun i => (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
          count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))) ∪
      (Icc 1 N).filter (fun i => L ≤ count a i (a i) ∧ ¬ (∃ b : ℕ → ℕ, b 0 = i ∧ ∀ j < d, 2 ≤ b j ∧
          count a (b j - 1) (a (b j - 1)) = 1 ∧ b (j+1) = a (b j - 1))) := by
    intro i hi
    simp only [mem_union,mem_filter] at hi ⊢
    exact or_iff_not_imp_left.mpr fun h => ⟨hi.1,hi.2,fun c => h ⟨hi.1,c⟩⟩
  have up := Nat.mul_le_mul_left K ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at up
  rw [Nat.mul_assoc] at f g
  omega

end OMA.R_oeis_a377027_c2_R3
