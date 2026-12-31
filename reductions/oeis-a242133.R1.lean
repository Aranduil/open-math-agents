import OMAStatements.S_oeis_a242133

/-! A bounded modular-root search for the A242133 conjectures. -/
namespace OMA.R_oeis_a242133_R1

private theorem digits {M A u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hM : A*A+1 < M) (hA : 0 < A)
    (h : (M*u+1)*(M*v+1) = (M*A+1)*(M*A)+1) : False := by
  have hm : 0 < M := by omega
  have small : A < M := by nlinarith [Nat.mul_le_mul_left A hA]
  have raw : M*(M*(u*v)+(u+v))+1 = M*(M*(A*A)+A)+1 := by
    convert h using 1 <;> ring
  have eqn := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel raw)
  have ub : u*v ≤ A*A := by
    by_contra! hh
    have hh' := Nat.mul_le_mul_left M (show A*A+1 ≤ u*v by omega)
    rw [Nat.mul_add_one] at hh'
    omega
  have low : u+v < M := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    nlinarith [Nat.zero_le (u*v)]
  have congr := congrArg (fun z : ℕ => z % M) eqn
  have s : u+v = A := by
    simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt small] using congr
  rw [s] at eqn
  have prod := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel eqn)
  rw [← s] at prod
  nlinarith [Nat.mul_pos hu hv]

/-- When M is larger than the two lower coefficients, divisors that are
one modulo M cannot multiply to the displayed quadratic in M. -/
theorem prime_of_divisors {M A : ℕ} (hA : 0 < A) (hM : A*A+1 < M)
    (classes : ∀ p : ℕ, p.Prime → p ∣ (M*A+1)*(M*A)+1 → M ∣ p-1) :
    ((M*A+1)*(M*A)+1).Prime := by
  let N := (M*A+1)*(M*A)+1
  change N.Prime
  have hm : 0 < M := by omega
  have big : 1 < N := by
    have hprod : 0 < (M*A+1)*(M*A) := by positivity
    dsimp [N]
    omega
  by_contra hn
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hlt : p < N := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun he => hn (he ▸ hp))
  obtain ⟨u,hu⟩ := classes p hp hd
  have pe : p = M*u+1 := by have := hp.two_le; omega
  obtain ⟨q,hq⟩ := hd
  have qbig : 1 < q := by
    by_contra! h
    interval_cases q <;> simp_all
  have pc : p ≡ 1 [MOD M] := by rw [pe]; exact Nat.ModEq.modulus_mul_add
  have nc : N ≡ 1 [MOD M] := by
    change (M*A+1)*(M*A)+1 ≡ 1 [MOD M]
    rw [show (M*A+1)*(M*A)+1 = M*((M*A+1)*A)+1 by ring]
    exact Nat.ModEq.modulus_mul_add
  have qc : q ≡ 1 [MOD M] := by
    rw [hq] at nc
    exact (by simpa using (pc.mul_right q).symm : q ≡ p*q [MOD M]).trans nc
  obtain ⟨v,hv⟩ := qc.symm.dvd'
  have qe : q = M*v+1 := by omega
  apply digits (u := u) (v := v) (M := M) (A := A) _ _ hM hA
  · simpa [← pe, ← qe] using hq.symm
  · by_contra! h
    have hz : u = 0 := by omega
    simp [hz] at pe
    have := hp.two_le
    omega
  · by_contra! h
    have hz : v = 0 := by omega
    simp [hz] at qe
    omega

/-- A single power congruence certifies primality by forcing each prime divisor
to have a unit of order 3^(s+1). -/
theorem prime_of_ternary_root (s A w : ℕ) (hA : 0 < A)
    (hsize : A*A + 1 < 3^(s+1))
    (root : w^(3^s) ≡ 3^(s+1)*A [MOD (3^(s+1)*A+1)*(3^(s+1)*A)+1]) :
    ((3^(s+1)*A+1)*(3^(s+1)*A)+1).Prime := by
  apply prime_of_divisors hA hsize
  intro p hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  let x := 3^(s+1)*A
  have eqz : ((x : ZMod p)+1)*x+1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    simpa [x] using hz
  have xr : (w : ZMod p)^(3^s) = x := by
    have hr := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (root.of_dvd hd)
    push_cast at hr
    simpa [x] using hr
  have xne : (x : ZMod p) ≠ 1 := by
    intro he
    rw [he] at eqz
    have h3 : (3 : ZMod p) = 0 := by linear_combination eqz
    have dp : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have pe := (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp dp
    have dx : p ∣ x := by rw [pe]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) A
    have hz := (ZMod.natCast_eq_zero_iff x p).mpr dx
    exact zero_ne_one (hz.symm.trans he)
  have cube : (x : ZMod p)^3 = 1 := by linear_combination ((x : ZMod p)-1)*eqz
  have full : (w : ZMod p)^(3^(s+1)) = 1 := by rw [pow_succ, pow_mul, xr, cube]
  have wn : (w : ZMod p) ≠ 0 := by
    intro h
    simp [h] at full
  have ord := orderOf_eq_prime_pow (p := 3) (n := s) (xr ▸ xne) full
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one wn

/-- Every prime in the family has a bounded certificate. -/
theorem ternary_root_of_prime (s A : ℕ)
    (hp : ((3^(s+1)*A+1)*(3^(s+1)*A)+1).Prime) :
    ∃ w < (3^(s+1)*A+1)*(3^(s+1)*A)+1,
      w^(3^s) ≡ 3^(s+1)*A [MOD (3^(s+1)*A+1)*(3^(s+1)*A)+1] := by
  let x := 3^(s+1)*A
  let N := (x+1)*x+1
  let _ : Fact N.Prime := ⟨hp⟩
  have poly : ((x : ZMod N)+1)*x+1 = 0 := by
    have ht := (ZMod.natCast_eq_zero_iff N N).mpr dvd_rfl
    change (((x+1)*x+1 : ℕ) : ZMod N) = 0 at ht
    push_cast at ht
    exact ht
  have cube : (x : ZMod N)^3 = 1 := by linear_combination ((x : ZMod N)-1)*poly
  have nz : (x : ZMod N) ≠ 0 := by intro h; simp [h] at cube
  let unit := Units.mk0 (x : ZMod N) nz
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod N)ˣ)
  obtain ⟨j,hj⟩ := hg unit
  change g^j = unit at hj
  have ord : orderOf g = N-1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have gd : orderOf g ∣ j*3 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, hj]
    apply Units.ext
    simpa [unit] using cube
  have hd : 3^(s+1) ∣ N-1 := by
    change 3^(s+1) ∣ ((x+1)*x+1)-1
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd' : 3^s*3 ∣ j*3 := by rw [← pow_succ]; exact hd.trans (ord ▸ gd)
  obtain ⟨b,hb⟩ := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3) hd'
  let y : ZMod N := ↑(g^b)
  refine ⟨y.val, y.val_lt, (ZMod.natCast_eq_natCast_iff _ _ N).mp ?_⟩
  change ((y.val^(3^s) : ℕ) : ZMod N) = (x : ZMod N)
  rw [Nat.cast_pow, ZMod.natCast_zmod_val]
  change (↑(g^b) : ZMod N)^(3^s) = ↑unit
  rw [← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm b, ← hb, hj]


open OMA.S_oeis_a242133

/-- An empty bounded certificate search implies that the entire fiber has no admissible primes. -/
def H1 : Prop :=
  let candidate (n k : ℕ) := (3^n*(2*k)+1)*(3^n*(2*k))+1
  let accepts (n k : ℕ) : Bool :=
    if n < 10 then decide (candidate n k).Prime else
      decide (∃ w : Fin (candidate n k),
        (w.val : ZMod (candidate n k))^(3^(n-1)) = ((3^n*(2*k) : ℕ) : ZMod (candidate n k)))
  let hits (n : ℕ) : Finset ℕ :=
    (Finset.range (10*n)).filter fun k => ¬3 ∣ k ∧ accepts n k = true
  ∀ n, 1 ≤ n → (hits n = ∅) →
    ∀ k, ¬3 ∣ k → ¬(candidate n k).Prime

/-- The normalized least bounded certificate, with zero for an empty search, has Cesàro mean one. -/
def H2 : Prop :=
  let candidate (n k : ℕ) := (3^n*(2*k)+1)*(3^n*(2*k))+1
  let accepts (n k : ℕ) : Bool :=
    if n < 10 then decide (candidate n k).Prime else
      decide (∃ w : Fin (candidate n k),
        (w.val : ZMod (candidate n k))^(3^(n-1)) = ((3^n*(2*k) : ℕ) : ZMod (candidate n k)))
  let hits (n : ℕ) : Finset ℕ :=
    (Finset.range (10*n)).filter fun k => ¬3 ∣ k ∧ accepts n k = true
  let firstHit (n : ℕ) : ℕ :=
    if h : (hits n).Nonempty then (hits n).min' h else 0
  Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (firstHit n : ℝ) / n) / N)
    Filter.atTop (nhds 1)

theorem equivalence : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a242133.main := by
  let candidate (n k : ℕ) := (3^n*(2*k)+1)*(3^n*(2*k))+1
  let accepts (n k : ℕ) : Bool :=
    if n < 10 then decide (candidate n k).Prime else
      decide (∃ w : Fin (candidate n k),
        (w.val : ZMod (candidate n k))^(3^(n-1)) = ((3^n*(2*k) : ℕ) : ZMod (candidate n k)))
  let hits (n : ℕ) : Finset ℕ :=
    (Finset.range (10*n)).filter fun k => ¬3 ∣ k ∧ accepts n k = true
  let firstHit (n : ℕ) : ℕ :=
    if h : (hits n).Nonempty then (hits n).min' h else 0
  let eligible (n : ℕ) : Set ℕ := {k | ¬3 ∣ k ∧ (candidate n k).Prime}
  have capacity (n : ℕ) (hn : 10 ≤ n) : (20*n)*(20*n)+1 < 3^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left n hn]
  have accept_iff {n k : ℕ} (hk : k < 10*n) (pos : 0 < k) :
      accepts n k = true ↔ (candidate n k).Prime := by
    by_cases hs : n < 10
    · simp [accepts, hs]
    have hn : 10 ≤ n := by omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have small : (2*k)*(2*k)+1 < 3^(s+1) := by
      have bound : 2*k ≤ 20*(s+1) := by omega
      exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul bound bound) 1) (capacity _ hn)
    simp only [accepts, if_neg hs, decide_eq_true_eq, Nat.succ_sub_one, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact prime_of_ternary_root s (2*k) w.val (by omega) small hw
    · intro hp
      obtain ⟨w, hw, hc⟩ := ternary_root_of_prime s (2*k) hp
      exact ⟨⟨w, hw⟩, hc⟩
  have mem_hits {n k : ℕ} :
      k ∈ hits n ↔ k < 10*n ∧ ¬3 ∣ k ∧ (candidate n k).Prime := by
    simp only [hits, Finset.mem_filter, Finset.mem_range]
    by_cases hd : 3 ∣ k
    · simp [hd]
    have pos : 0 < k := Nat.pos_of_ne_zero (fun he => hd (he ▸ dvd_zero _))
    constructor <;> rintro ⟨hk, hnd, ha⟩
    · exact ⟨hk, hnd, (accept_iff hk pos).mp ha⟩
    · exact ⟨hk, hnd, (accept_iff hk pos).mpr ha⟩
  have a_eq (n : ℕ) : a n = sInf (eligible n) := by
    simp only [a, eligible, candidate, Nat.mul_comm (3^n) (2*_ )]
  have first_eq (h : H1) (n : ℕ) (hn : 1 ≤ n) : firstHit n = a n := by
    rw [a_eq]
    change (if h : (hits n).Nonempty then (hits n).min' h else 0) = sInf (eligible n)
    by_cases hh : (hits n).Nonempty
    · rw [dif_pos hh]
      have mm := (mem_hits.mp ((hits n).min'_mem hh))
      have hm : (hits n).min' hh ∈ eligible n := mm.2
      have le := Nat.sInf_le hm
      have hs := Nat.sInf_mem (show (eligible n).Nonempty from ⟨_,hm⟩)
      exact Nat.le_antisymm ((hits n).min'_le _ (mem_hits.mpr ⟨le.trans_lt mm.1, hs⟩)) le
    · rw [dif_neg hh]
      have he : eligible n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun k hk =>
        h n hn (Finset.not_nonempty_iff_eq_empty.mp hh) k hk.1 hk.2
      simp [he]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro n hn
      rw [← first_eq h1 n hn]
      have lt : firstHit n < 10*n := by
        change (if h : (hits n).Nonempty then (hits n).min' h else 0) < 10*n
        split
        next h => exact (mem_hits.mp ((hits n).min'_mem h)).1
        next => omega
      apply (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ))).mpr
      exact_mod_cast lt
    · change Filter.Tendsto   (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (firstHit n : ℝ) / n) / N)   Filter.atTop (nhds 1) at h2
      convert h2 using 2 with N
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      rw [first_eq h1 n (Finset.mem_Icc.mp hn).1]
  · intro h
    have h1 : H1 := by
      intro n hn empty k hd hp
      change hits n = ∅ at empty
      have hm : k ∈ eligible n := ⟨hd,hp⟩
      have ha : a n ∈ eligible n := a_eq n ▸ Nat.sInf_mem ⟨k,hm⟩
      have lt : a n < 10*n := by
        have hh := (div_lt_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n : ℝ))).mp (h.1 n hn)
        exact_mod_cast hh
      have hit := mem_hits.mpr (show a n < 10*n ∧ ¬3 ∣ a n ∧ (candidate n (a n)).Prime from ⟨lt,ha⟩)
      simp [empty] at hit
    refine ⟨h1,?_⟩
    change Filter.Tendsto   (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (firstHit n : ℝ) / n) / N)   Filter.atTop (nhds 1)
    convert h.2 using 2 with N
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [first_eq h1 n (Finset.mem_Icc.mp hn).1]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242133.main :=
  fun h1 h2 => equivalence.mp ⟨h1,h2⟩

end OMA.R_oeis_a242133_R1
