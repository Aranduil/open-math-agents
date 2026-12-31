import OMAReductions.R_oeis_a244272_R1

-- Reduction oeis-a244272.R1.H2.R1 of step oeis-a244272.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a244272_R1_H2_R1

open Asymptotics Filter Finset ArithmeticFunction Chebyshev
open scoped Topology
open OMA.S_oeis_a244272

private lemma m_add (n : ℕ) : mersenne n + 1 = 2^n := by
  unfold mersenne
  exact Nat.sub_add_cancel (Nat.pow_pos (by decide : 0<2))

private lemma prime_pair_min {u v : ℕ} (hu : u.Prime) (hv : v.Prime) (h : u ≤ v) :
    (u*v).minFac = u := by
  have hm := Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right u v)
  have hh := Nat.minFac_prime (n:=u*v) (by nlinarith [hu.two_le,hv.two_le])
  rcases hh.dvd_mul.mp (Nat.minFac_dvd _) with h1|h1
  · exact (Nat.prime_dvd_prime_iff_eq hh hu).mp h1
  · have := (Nat.prime_dvd_prime_iff_eq hh hv).mp h1
    omega

private lemma div_class {k q : ℕ} (hk : k.Prime) (hq : q.Prime) (h : q ∣ mersenne k) :
    k ∣ q-1 := by
  have ht : q ≠ 2 := by
    rintro rfl
    have he := m_add k
    have h2 : 2 ∣ 2^k := dvd_pow_self 2 hk.ne_zero
    omega
  have hc := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm ht)
  have h3 : q ∣ 2^(q-1)-1 := (Nat.modEq_iff_dvd'
    (show 1 ≤ 2^(q-1) from Nat.pow_pos (by decide))).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hq hc).symm
  by_contra hn
  have hg := Nat.dvd_gcd h h3
  unfold mersenne at hg
  rw [Nat.pow_sub_one_gcd_pow_sub_one,(hk.coprime_iff_not_dvd.mpr hn).gcd_eq_one] at hg
  exact hq.not_dvd_one (by simpa using hg)

private lemma small_class {k q : ℕ} (hk : k.Prime) (hq : q.Prime) (h : q ∣ mersenne k)
    (hlt : q^3 < 2^k) : 2*k ∣ q-1 := by
  have ht : k ≠ 2 := by
    intro he
    rw [he] at hlt
    have := Nat.pow_le_pow_left hq.two_le 3
    omega
  have he : q ≠ 2 := by
    rintro rfl
    have := div_class hk Nat.prime_two h
    exact hk.not_dvd_one this
  apply ((Nat.coprime_primes Nat.prime_two hk).mpr (Ne.symm ht)).mul_dvd_of_dvd_of_dvd _
    (div_class hk hq h)
  have := hq.eq_two_or_odd.resolve_left he
  omega

private lemma residue_eight {k q : ℕ} (hk : k.Prime) (hk3 : 3 ≤ k)
    (hq : q.Prime) (hd : q ∣ mersenne k) : q%8 = 1 ∨ q%8 = 7 := by
  have hn : q ≠ 2 := by
    rintro rfl
    exact hk.not_dvd_one (div_class hk Nat.prime_two hd)
  let _ : Fact q.Prime := ⟨hq⟩
  have he : (2:ZMod q)^k = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (2^k) 1 q).mpr
      ((Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : (0:ℕ)<2))).mpr hd).symm
    push_cast at h
    exact h
  apply (ZMod.exists_sq_eq_two_iff hn).mp
  have ho := hk.eq_two_or_odd.resolve_left (by omega)
  let l := k/2
  refine ⟨(2:ZMod q)^(l+1),?_⟩
  rw [← pow_add,show l+1+(l+1)=k+1 by omega,pow_succ,he,one_mul]

private lemma residue_pair {k u v : ℕ} (hk : k.Prime) (hk3 : 3 ≤ k)
    (hu : u.Prime) (hv : v.Prime) (he : mersenne k = u*v) :
    (u%8=1 ∧ v%8=7) ∨ (u%8=7 ∧ v%8=1) := by
  have h1 := residue_eight hk hk3 hu (he.symm ▸ dvd_mul_right u v)
  have h2 := residue_eight hk hk3 hv (he.symm ▸ dvd_mul_left v u)
  have h := mersenne_mod_eight hk3
  rw [he,Nat.mul_mod] at h
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> simp_all

private lemma unique_index {u k j : ℕ} (hu : u.Prime) (hk : k.Prime) (hj : j.Prime)
    (h : u ∣ mersenne k) (h' : u ∣ mersenne j) : k=j := by
  by_contra he
  have hd := Nat.dvd_gcd h h'
  unfold mersenne at hd
  rw [Nat.pow_sub_one_gcd_pow_sub_one,((Nat.coprime_primes hk hj).mpr he).gcd_eq_one] at hd
  exact hu.not_dvd_one (by simpa using hd)

private lemma short_box {w b k : ℕ} (hb : 0 < b) (hw : w^b < 2^k) : w < 2^(k/b+1) := by
  by_contra! h
  have h1 := Nat.pow_le_pow_left h b
  rw [← pow_mul, mul_comm (k/b+1)] at h1
  exact (not_lt.mpr h1) (hw.trans (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_mul_div_succ _ hb)))

-- Primes survive the cube sieve. Its composites have exactly two balanced prime factors.
-- The endpoint 7 modulo 8 uniquely identifies an edge and obeys a product-free cutoff.
set_option maxHeartbeats 3200000 in
private lemma sieve_count (n : ℕ) :
  let R (n : ℕ) := (Icc 2 n).filter (fun k => k.Prime ∧
      ∀ q ∈ Icc 2 (2^(k/3+1):ℕ), 2*k ∣ q-1 → (q%8 = 1 ∨ q%8 = 7) → q^3 < 2^k → ¬ q ∣ (2^k-1:ℕ))
  let T (n : ℕ) := (Icc 2 (2^(n/3):ℕ)).filter (fun u => u.Prime ∧ u%8=7 ∧
      ∃ v ∈ Icc 2 (u^2-1), v.Prime ∧ v%8=1 ∧ u < v^2 ∧
        (2:ℕ)^Nat.log 2 (u*v+1) = u*v+1)
  let E (n : ℕ) := (R n).filter (fun k => ¬ Nat.Prime (mersenne k))
  (R n).card = M n + (E n).card ∧
    (T n).card ≤ (E n).card ∧ (E n).card ≤ (T (4*n)).card := by
  intro R T E
  let clearCube (m : ℕ) : Prop := 2 ≤ m ∧ m < (m.minFac)^3

  let closePair (u v : ℕ) : Prop := u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < u^2

  let primeSet (n : ℕ) := (range (n+1)).filter (fun k => Nat.Prime (mersenne k))

  let oriented (u v : ℕ) : Prop :=
    u.Prime ∧ u%8=7 ∧ v.Prime ∧ v%8=1 ∧ u<v^2 ∧ v<u^2

  have cube_iff (m : ℕ) : clearCube m ↔
      2 ≤ m ∧ ∀ d : ℕ, 2 ≤ d → d^3 ≤ m → ¬ d ∣ m := by
    constructor
    · rintro ⟨hm,h⟩
      exact ⟨hm, fun d hd he hdv =>
        (not_le.mpr h) ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hd hdv) 3).trans he)⟩
    · rintro ⟨hm,h⟩
      exact ⟨hm,lt_of_not_ge fun H => h _ (Nat.minFac_prime (by omega : m≠1)).two_le H
        (Nat.minFac_dvd _)⟩

  have prime_clear {m : ℕ} (hp : m.Prime) : clearCube m := by
    have hx : m^1 < m^3 := Nat.pow_lt_pow_right hp.one_lt (by decide)
    exact ⟨hp.two_le,by simpa only [hp.minFac_eq,pow_one] using hx⟩

  have pair_clear {u v : ℕ} (h : closePair u v) : clearCube (u*v) ∧ ¬Nat.Prime (u*v) := by
    obtain ⟨hu,hv,h1,h2⟩ := h
    have hx : 2 ≤ u*v := by nlinarith [hu.two_le,hv.two_le]
    constructor
    · refine ⟨hx,?_⟩
      rw [prime_pair_min hu hv h1,show u^3=u*u^2 by ring]
      exact (Nat.mul_lt_mul_left hu.pos).mpr h2
    · exact (Nat.not_prime_iff_exists_dvd_lt hx).mpr
        ⟨u,dvd_mul_right _ _,hu.two_le,by nlinarith [hu.two_le,hv.two_le]⟩

  have clear_pair {m : ℕ} (h : clearCube m) (hc : ¬m.Prime) :
      closePair m.minFac (m/m.minFac) := by
    obtain ⟨hm,h3⟩ := h
    have hu := Nat.minFac_prime (n:=m) (by omega)
    have h1 := Nat.minFac_le_div (by omega) hc
    have hv : 2 ≤ m / m.minFac := hu.two_le.trans h1
    have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hu2 : m/m.minFac < m.minFac^2 := by
      apply (Nat.mul_lt_mul_left hu.pos).mp
      rw [hmul, ← pow_succ']
      exact h3
    refine ⟨hu,?_,h1,hu2⟩
    by_contra hn
    have hw := Nat.minFac_prime (n:=m/m.minFac) (by omega)
    have hle := Nat.minFac_le_of_dvd (n:=m) hw.two_le
      ((Nat.minFac_dvd _).trans (show m/m.minFac ∣ m from ⟨m.minFac,(Nat.div_mul_cancel
        (Nat.minFac_dvd m)).symm⟩))
    exact (not_le.mpr hu2) ((Nat.pow_le_pow_left hle 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))

  have rough_exp {k : ℕ} (hk : 2 ≤ k) (hc : clearCube (mersenne k)) :
      k.Prime ∨ k=4 := by
    by_cases hp : k.Prime
    · exact Or.inl hp
    right
    by_contra hn
    let a := k.minFac
    let b := k/a
    have h2 : 2 ≤ a := (Nat.minFac_prime (n:=k) (by omega)).two_le
    have he : a*b=k := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hle : a ≤ b := Nat.minFac_le_div (by omega) hp
    have h3 : 3 ≤ b := by
      by_contra! h
      have ha : a=2 := by omega
      have hb : b=2 := by omega
      rw [ha,hb] at he
      omega
    have hd : mersenne a ∣ mersenne k :=
      Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.minFac_dvd _)
    have ha2 : 2 ≤ mersenne a := by
      have := Nat.pow_le_pow_right (by decide : 0<2) h2
      have := m_add a
      omega
    have hlt : (mersenne a)^3 < 2^k := by
      have h1 := Nat.pow_lt_pow_left (show mersenne a < 2^a by have := m_add a; omega)
        (by decide : (3:ℕ)≠0)
      rw [← pow_mul] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by nlinarith))
    exact ((cube_iff _).mp hc).2 _ ha2 (by have := m_add k;omega) hd

  have mem_R {k n : ℕ} : k ∈ R n ↔ k ≤ n ∧ k.Prime ∧ clearCube (mersenne k) := by
    have he := m_add k
    simp only [R,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hk,hn⟩,hp,h⟩
      have h1 := Nat.pow_le_pow_right (by decide : 0<2) hk
      have hm : 2 ≤ mersenne k := by omega
      refine ⟨hn,hp,hm,?_⟩
      by_contra! hc
      have hq := Nat.minFac_prime (n:=mersenne k) (by omega)
      have hd := Nat.minFac_dvd (mersenne k)
      have hlt : (mersenne k).minFac^3 < 2^k := by omega
      exact h _ ⟨hq.two_le,(short_box (by decide) hlt).le⟩
        (small_class hp hq hd hlt)
        (residue_eight hp (by
          by_contra! hn3
          have hh : k=2 := by omega
          have := Nat.pow_le_pow_left hq.two_le 3
          rw [hh] at hlt this
          omega) hq hd) hlt hd
    · rintro ⟨hn,hp,hc⟩
      exact ⟨⟨hp.two_le,hn⟩,hp,fun q hq _ _ h3 => ((cube_iff _).mp hc).2 q hq.1 (by omega)⟩

  have has_pair {k n : ℕ} (hk : k ∈ E n) :
      k ≤ n ∧ k.Prime ∧ ∃ u v, oriented u v ∧ mersenne k = u*v := by
    obtain ⟨h,hc⟩ := mem_filter.mp hk
    obtain ⟨hkn,hkp,hcu⟩ := mem_R.mp h
    obtain ⟨ha,hb,h1,h2⟩ := clear_pair hcu hc
    let a := (mersenne k).minFac
    let b := mersenne k / a
    have h3 : a < b^2 := h1.trans_lt (by
      have := Nat.pow_lt_pow_right hb.one_lt (by decide : 1<2)
      simpa using this)
    have he : mersenne k = a*b := (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
    have hk3 : 3 ≤ k := by
      by_contra! hh
      have := hkp.two_le
      have he' : k=2 := by omega
      rw [he'] at hc
      exact hc (by decide)
    refine ⟨hkn,hkp,?_⟩
    rcases residue_pair hkp hk3 ha hb he with h|h
    · exact ⟨b,a,⟨hb,h.2,ha,h.1,h2,h3⟩,he.trans (Nat.mul_comm a b)⟩
    · exact ⟨a,b,⟨ha,h.1,hb,h.2,h3,h2⟩,he⟩

  have pair_mem {u v k n : ℕ} (hp : oriented u v) (he : mersenne k = u*v)
      (hn : k ≤ n) : k ∈ E n := by
    obtain ⟨hu,hum,hv,hvm,h1,h2⟩ := hp
    have h5 : 5 ≤ k := by
      by_contra! h
      have hmin : 7 ≤ u := by omega
      have hv2 := hv.two_le
      have hmin' : 9 ≤ v := by omega
      have h3 := Nat.mul_le_mul hmin hmin'
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤4 by omega)
      have := m_add k
      omega
    have ho : clearCube (mersenne k) ∧ ¬Nat.Prime (mersenne k) := by
      rw [he]
      rcases le_total u v with h|h
      · exact pair_clear ⟨hu,hv,h,h2⟩
      · rw [Nat.mul_comm]
        exact pair_clear ⟨hv,hu,h,h1⟩
    exact mem_filter.mpr ⟨mem_R.mpr ⟨hn,(rough_exp (by omega) ho.1).resolve_right
      (by omega),ho.1⟩,ho.2⟩

  have mem_T {u n : ℕ} : u ∈ T n ↔
      u ≤ 2^(n/3) ∧ ∃ v k, oriented u v ∧ mersenne k = u*v := by
    simp only [T,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨_,hn⟩,hu,h7,v,⟨_,hv2⟩,hv,h1,h2,he⟩
      have := hv.two_le
      refine ⟨hn,v,Nat.log 2 (u*v+1),⟨hu,h7,hv,h1,h2,by omega⟩,?_⟩
      unfold mersenne
      omega
    · rintro ⟨hn,v,k,⟨hu,h7,hv,h1,h2,h3⟩,he⟩
      have he' : u*v+1 = 2^k := by rw [← he,m_add]
      exact ⟨⟨hu.two_le,hn⟩,hu,h7,v,⟨hv.two_le,by omega⟩,hv,h1,h2,
        by rw [he',Nat.log_pow (by decide : 1<2)]⟩

  let pick (k : ℕ) : ℕ := by
    classical
    exact if h : ∃ u, ∃ v, oriented u v ∧ mersenne k = u*v then h.choose else 0

  have pick_spec {k n : ℕ} (hk : k ∈ E n) :
      ∃ v, oriented (pick k) v ∧ mersenne k = pick k * v := by
    have h := (has_pair hk).2.2
    unfold pick
    rw [dif_pos h]
    exact h.choose_spec

  have pick_inj (n : ℕ) : Set.InjOn pick (E n : Set ℕ) := by
    intro k hk j hj he
    obtain ⟨v,hv,h1⟩ := pick_spec hk
    obtain ⟨w,_,h2⟩ := pick_spec hj
    exact unique_index hv.1 (has_pair hk).2.1 (has_pair hj).2.1
      (by rw [h1];exact dvd_mul_right _ _) (by rw [he,h2];exact dvd_mul_right _ _)

  have endpoint_bounds (n : ℕ) :
      (T n).card ≤ (E n).card ∧ (E n).card ≤ (T (4*n)).card := by
    rw [← card_image_iff.mpr (pick_inj n)]
    constructor
    · apply card_le_card
      intro u h
      obtain ⟨hu,v,k,hp,he⟩ := mem_T.mp h
      have hk : k ≤ n := by
        have h1 : u*v < u^3 := by
          rw [show u^3=u*u^2 by ring]
          exact Nat.mul_lt_mul_of_pos_left hp.2.2.2.2.2 hp.1.pos
        have h2 := Nat.pow_le_pow_left hu 3
        rw [← pow_mul] at h2
        have h3 := Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self n 3)
        exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by
          have := m_add k
          omega)
      have hm := pair_mem hp he hk
      refine mem_image.mpr ⟨k,hm,?_⟩
      obtain ⟨w,hs,he'⟩ := pick_spec hm
      have ht : pick k ∣ u*v := by rw [←he,he'];exact dvd_mul_right _ _
      rcases hs.1.dvd_mul.mp ht with h|h
      · exact (Nat.prime_dvd_prime_iff_eq hs.1 hp.1).mp h
      · have h1 := (Nat.prime_dvd_prime_iff_eq hs.1 hp.2.2.1).mp h
        have h2 := hp.2.2.2.1
        have h3 := hs.2.1
        omega
    · apply card_le_card
      intro u h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨v,hp,he⟩ := pick_spec hk
      have h1 : pick k ≤ pick k * v := Nat.le_mul_of_pos_right _ hp.2.2.1.pos
      have h2 := (has_pair hk).1
      have h3 := Nat.pow_le_pow_right (by decide : 0<2) (show k ≤ 4*n/3 by omega)
      have := m_add k
      exact mem_T.mpr ⟨by omega,v,k,hp,he⟩

  have cube_counts (n : ℕ) : (R n).card = (primeSet n).card + (E n).card := by
    have he : (R n).filter (fun k => Nat.Prime (mersenne k)) = primeSet n := by
      ext k
      simp only [primeSet,mem_filter,mem_range,Nat.lt_succ_iff,mem_R]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.of_mersenne,prime_clear h.2⟩,h.2⟩⟩
    unfold E
    rw [← he,card_filter_add_card_filter_not]

  have count_M (n : ℕ) : M n = (primeSet n).card := by
    have hs : {p : ℕ | p ≤ n ∧ p.Prime ∧ Nat.Prime (2^p-1)} =
        (primeSet n : Set ℕ) := by
      ext p
      simp only [Set.mem_ofPred_eq, primeSet, mem_coe, mem_filter,mem_range,Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.of_mersenne,h.2⟩⟩
    unfold M
    rw [hs, Set.ncard_coe_finset]

  exact ⟨by rw [count_M];exact cube_counts n, endpoint_bounds n⟩

private lemma shifted_bounds {a b : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (h : ∀ k, a k ≤ b k ∧ b k ≤ a (k+2)) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => (∑ j ∈ range k, a j)/(k:ℝ)^2) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ => (∑ j ∈ range k, b j)/(k:ℝ)^2) atTop (𝓝 L) := by
  have hu : Tendsto (fun k : ℕ => (∑ j ∈ range (k+2), a j)/(k:ℝ)^2) atTop (𝓝 L) := by
    have h1 := (hL.comp (tendsto_add_atTop_nat 2)).div
      ((tendsto_natCast_div_add_atTop (2:ℝ)).pow 2) (by norm_num)
    rw [one_pow,div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    change (∑ j ∈ range (k+2), a j)/(↑(k+2:ℕ):ℝ)^2 / ((k:ℝ)/(k+2))^2 = _
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hu (fun k =>
    div_le_div_of_nonneg_right (sum_le_sum fun j _ => (h j).1) (sq_nonneg _)) ?_
  intro k
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (sum_le_sum (s:=range k) fun j _ => (h j).2).trans ?_
  rw [Nat.add_comm k 2, sum_range_add]
  simp only [Nat.add_comm 2]
  exact le_add_of_nonneg_left (sum_nonneg fun j _ => ha j)

private lemma secant_error {L e h m n u : ℝ} (he : 0 < e) (hh : 0 < h) (hu : 0 < u)
    (hun : u ≤ n) (hm : L < e*m) (hd : h*(20*m) = e)
    (hmu : m*u ≤ n) (hn : n ≤ 2*m*u) :
    L/2*u^2 + h*((n+u)^2+n^2) < e*n*u := by
  have hn' : 0 < n := by linarith only [hun,hu]
  have ht : L*u < e*n :=
    (mul_lt_mul_of_pos_right hm hu).trans_le (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmu he.le)
  have h1 : (n+u)^2 ≤ (2*n)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 5*h*n)
  have h3 := congrArg (fun r => r*n*u) hd
  linarith only [h2,h3,mul_lt_mul_of_pos_right ht hu,mul_le_mul_of_nonneg_left h1 hh.le]

private lemma secant {L e h m n u a b c x : ℝ} (he : 0 < e) (hh : 0 < h) (hu : 0 < u)
    (hun : u ≤ n) (hm : L < e*m) (hd : h*(20*m) = e)
    (hmu : m*u ≤ n) (hn : n ≤ 2*m*u)
    (ha : |a - L/2*(n-u)^2| ≤ h*(n-u)^2)
    (hb : |b - L/2*n^2| ≤ h*n^2)
    (hc : |c - L/2*(n+u)^2| ≤ h*(n+u)^2)
    (hx : b-a ≤ x*u ∧ x*u ≤ c-b) :
    |x/n-L| < e := by
  have hn' : 0 < n := by linarith only [hun,hu]
  have h1 := secant_error he hh hu hun hm hd hmu hn
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hun) (by linarith : n-u ≤ n+u) 2
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hn',div_lt_iff₀ hn']
  constructor
  · apply (mul_lt_mul_iff_left₀ hu).mp
    linarith only [h1,hx.1,(abs_le.mp hb).1,(abs_le.mp ha).2,mul_le_mul_of_nonneg_left h2 hh.le]
  · apply (mul_lt_mul_iff_left₀ hu).mp
    linarith only [h1,hx.2,(abs_le.mp hb).1,(abs_le.mp hc).2]

-- Recover the pointwise slope of a nondecreasing sequence using secants of its sum.
set_option maxHeartbeats 1800000 in
private lemma density {g : ℕ → ℝ} (hg : Monotone g) {D : ℝ}
    (hh : Tendsto (fun n : ℕ => (∑ j ∈ range n, g j) / (n:ℝ)^2) atTop (𝓝 (D/2))) :
    Tendsto (fun n : ℕ => g n/n) atTop (𝓝 D) := by
  let area (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, f j

  have slopes {f : ℕ → ℝ} (hf : Monotone f) (n u : ℕ) (hu : u ≤ n) :
      area f n - area f (n-u) ≤ f n*u ∧ f n*u ≤ area f (n+u) - area f n := by
    unfold area
    rw [← sum_Ico_eq_sub _ (Nat.sub_le _ _),← sum_Ico_eq_sub _ (Nat.le_add_right _ _)]
    constructor
    · have h := sum_le_sum (s:=Ico (n-u) n) fun j hj => hf (mem_Ico.mp hj).2.le
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.sub_sub_self hu,mul_comm] at h
      exact h
    · have h := sum_le_sum (s:=Ico n (n+u)) fun j hj => hf (mem_Ico.mp hj).1
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,mul_comm] at h
      exact h

  have area_density {f : ℕ → ℝ} (hf : Monotone f) {L : ℝ}
      (h : Tendsto (fun n : ℕ => area f n / (n:ℝ)^2) atTop (𝓝 (L/2))) :
      Tendsto (fun n : ℕ => f n / n) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at h ⊢
    intro e he
    obtain ⟨m,hm⟩ := exists_nat_gt (max (L/e) (2:ℝ))
    have hm2 : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hm)
    have hm0 : 0 < m := by omega
    have hme : L < e*m := by
      rw [mul_comm]
      exact (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_left _ _) hm)
    let d := e/(20*m)
    have hd : 0 < d := by unfold d; positivity
    have hd' : d*(20*m) = e := div_mul_cancel₀ _ (by positivity)
    obtain ⟨N,hN⟩ := h d hd
    have bound (j : ℕ) (hj : N+1 ≤ j) :
        |area f j - L/2*(j:ℝ)^2| ≤ d*(j:ℝ)^2 := by
      have hl := hN j (by omega)
      rw [Real.dist_eq] at hl
      have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hz : (j:ℝ)^2 ≠ 0 := by positivity
      rw [← div_mul_cancel₀ (area f j) hz,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (j:ℝ))]
      exact mul_le_mul_of_nonneg_right hl.le (sq_nonneg _)
    refine ⟨2*(N+1)+m,fun n hn => ?_⟩
    let u := n/m
    have hu : 0 < u := Nat.div_pos (by omega) hm0
    have h1 : m*u ≤ n := Nat.mul_div_le _ _
    have h2 : 2*u ≤ n := le_trans (Nat.mul_le_mul_right u (by omega : 2 ≤ m)) h1
    have h3 : n ≤ 2*m*u := by
      have ht : n < m*(u+1) := Nat.lt_mul_div_succ n hm0
      nlinarith
    have h4 := bound (n-u) (by omega)
    have h5 := bound (n+u) (by omega)
    rw [Nat.cast_sub (by omega : u≤n)] at h4
    rw [Nat.cast_add] at h5
    rw [Real.dist_eq]
    exact secant he hd (by exact_mod_cast hu) (by exact_mod_cast (show u≤n by omega))
      hme hd' (by exact_mod_cast h1) (by exact_mod_cast h3)
      h4 (bound n (by omega)) h5 (slopes hf n u (by omega))

  exact area_density hg hh

private lemma dyadic_interpolation {F : ℕ → ℝ} (hf : Monotone F) (hnn : ∀ n, 0 ≤ F n)
    {L : ℝ} (hL : 0 < L)
    (hfL : Tendsto (fun k : ℕ => F (2^k) / k) atTop (𝓝 L)) :
    F ~[atTop] (fun n : ℕ => L / Real.log 2 * Real.log n) := by
  have htwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hk : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [eventually_ge_atTop (2^b:ℕ)] with n hn
    exact (Nat.log_pow (by decide : 1 < 2) b) ▸ Nat.log_mono_right (b:=2) hn
  have hra := tendsto_natCast_div_add_atTop (1:ℝ)
  have h1 : Tendsto (fun k : ℕ => F (2^k) / ((k:ℝ)+1)) atTop (𝓝 L) := by
    have h := hfL.mul hra
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    field_simp
  have h2 : Tendsto (fun k : ℕ => F (2^(k+1)) / k) atTop (𝓝 L) := by
    have h := (hfL.comp (tendsto_add_atTop_nat 1)).div hra one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
    change F (2^(k+1)) / (↑(k+1:ℕ):ℝ) / (k/(k+1:ℝ)) = _
    push_cast
    field_simp
  have hwindow : ∀ᶠ n : ℕ in atTop,
      F (2^(Nat.log 2 n)) / ((Nat.log 2 n:ℝ)+1) ≤ F n / (Real.log n/Real.log 2) ∧
      F n / (Real.log n/Real.log 2) ≤ F (2^(Nat.log 2 n+1)) / (Nat.log 2 n:ℝ) := by
    filter_upwards [eventually_gt_atTop (1:ℕ), hk.eventually (eventually_gt_atTop 0)] with n hn hk'
    have h3 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h4 := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    have h5 := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 n))
      (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast h3)
    have h6 := Real.log_le_log (by positivity : (0:ℝ) < n)
      (show (n:ℝ) ≤ 2^(Nat.log 2 n+1) by exact_mod_cast h4.le)
    rw [Real.log_pow] at h5 h6
    push_cast at h6
    have h7 := (le_div_iff₀ htwo).mpr h5
    have h8 := (div_le_iff₀ htwo).mpr h6
    have hk0 : (0:ℝ) < Nat.log 2 n := by exact_mod_cast hk'
    exact ⟨div_le_div₀ (hnn _) (hf h3) (hk0.trans_le h7) h8,
      div_le_div₀ (hnn _) (hf h4.le) hk0 h7⟩
  have h9 : Tendsto (fun n : ℕ => F n / (Real.log n/Real.log 2)) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.comp hk) (h2.comp hk)
      (hwindow.mono fun _ h => h.1) (hwindow.mono fun _ h => h.2)
  have ht := h9.div_const L
  rw [div_self hL.ne'] at ht
  apply isEquivalent_of_tendsto_one
  refine ht.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply]
  ring

-- First Mertens estimate via factorial valuations. The proof library pointed to
-- Erdos17 upper_BES.R1.H1 and Erdos1057 lichtman_lower_bound.R1.H1.R1.H3.
-- We derive the bounds below directly from Mathlib.
private lemma factorial_exp_bounds {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n/(p:ℝ)-1 ≤ n.factorial.factorization p ∧
    (n.factorial.factorization p:ℝ) ≤ n/((p:ℝ)-1) := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) p
    rw [Nat.factorization_factorial_mul hp] at h
    have h1 := Nat.lt_mul_div_succ n hp.pos
    have h2 : (n:ℝ) ≤ p*((n.factorial.factorization p:ℝ)+1) := by
      exact_mod_cast (h1.le.trans (Nat.mul_le_mul_left p (by omega : n/p+1 ≤ n.factorial.factorization p+1)))
    rw [sub_le_iff_le_add,div_le_iff₀ hpos,mul_comm]
    exact h2
  · have h1 := Nat.cast_le (α:=ℝ) |>.mpr (Nat.factorization_factorial_le_div_pred hp n)
    have h2 := h1.trans Nat.cast_div_le
    rwa [Nat.cast_sub hp.pos,Nat.cast_one] at h2

private lemma factorial_est {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*Real.log n - n ≤ Real.log (n.factorial:ℝ) ∧
    Real.log (n.factorial:ℝ) ≤ (n:ℝ)*Real.log n := by
  constructor
  · have h1 := Stirling.le_log_factorial_stirling (by omega : n≠0)
    have h2 := Real.log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    linarith only [h1,h2,Real.log_natCast_nonneg n]
  · have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n : (0:ℝ)<n.factorial)
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at h

set_option maxHeartbeats 3200000 in
private lemma model_limit :
  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime
  let lp (n : ℕ) := ∑ p ∈ primes n, Real.log p / p
  Tendsto (fun k : ℕ => (∑ j ∈ range k, lp (2^j)) / (k:ℝ)^2) atTop (𝓝 (Real.log 2/2)) := by
  intro primes lp
  have factorial_log (n : ℕ) :
      Real.log (n.factorial:ℝ) =
        ∑ p ∈ primes n, (n.factorial.factorization p:ℝ)*Real.log p := by
    have he : n.factorial.primeFactors = primes n := by
      ext p
      simp only [Nat.mem_primeFactors,primes,mem_filter,mem_Icc]
      exact ⟨fun hp => ⟨⟨hp.1.pos,hp.1.dvd_factorial.mp hp.2.1⟩,hp.1⟩,
        fun hp => ⟨hp.2,hp.2.dvd_factorial.mpr hp.1.2,Nat.factorial_ne_zero n⟩⟩
    have h : (n.factorial:ℝ) = ∏ p ∈ primes n, (p:ℝ)^(n.factorial.factorization p) := by
      have hn := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
      rw [he] at hn
      exact_mod_cast hn
    have hp (p : ℕ) (h : p ∈ primes n) : (p:ℝ)^(n.factorial.factorization p) ≠ 0 := by
      have := (mem_filter.mp h).2.pos
      positivity
    rw [h, Real.log_prod hp]
    exact sum_congr rfl (fun p _ => Real.log_pow _ _)

  let loss (p : ℕ) : ℝ := Real.log p / p / ((p:ℝ)-1)

  have loss_sum (n : ℕ) : (∑ p ∈ primes n, loss p) ≤ 2 := by
    let P := fun x : ℝ => (Real.log x + 2) / x
    have diff (x : ℝ) (hx : 1 ≤ x) :
        Real.log (x+1)/(x+1)/x ≤ P x - P (x+1) := by
      have h0 : 0 < x := by linarith
      have h1 : 0 < x+1 := by linarith
      have h := Real.log_le_sub_one_of_pos (div_pos h1 h0)
      rw [Real.log_div h1.ne' h0.ne'] at h
      have hl := (le_div_iff₀ h0).mp (show Real.log (x+1)-Real.log x+1 ≤ (x+1)/x by linarith)
      unfold P
      field_simp
      apply le_of_mul_le_mul_left _ h0
      linarith only [hx,mul_le_mul_of_nonneg_right hl h1.le]
    have hs : primes n ⊆ (range n).image (fun i => i+2) := by
      intro p hp
      simp only [primes,mem_filter,mem_Icc] at hp
      have := hp.2.two_le
      exact mem_image.mpr ⟨p-2,mem_range.mpr (by omega),by omega⟩
    have hnon (p) (hp : p ∈ (range n).image (fun i => i+2)) (_ : p ∉ primes n) :
        0 ≤ loss p := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
        (by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) j])
    refine (sum_le_sum_of_subset_of_nonneg hs hnon).trans ?_
    rw [sum_image (by intro i _ j _ h;dsimp at h;omega)]
    let f := fun i : ℕ => P (i+1)
    have hi (i : ℕ) (_ : i ∈ range n) : loss (i+2) ≤ f i - f (i+1) := by
      have he := diff ((i:ℝ)+1) (by linarith only [Nat.cast_nonneg (α:=ℝ) i])
      unfold f loss
      push_cast
      convert he using 1
      ring_nf
    refine (sum_le_sum hi).trans ?_
    rw [sum_range_sub']
    have hf : 0 ≤ f n := by
      have := Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1)
      unfold f P
      positivity
    exact (sub_le_self _ hf).trans (by simp [f,P])

  have log_prime_bound {n : ℕ} (hn : 1 ≤ n) : |lp n - Real.log n| ≤ 3 := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h1 := factorial_est hn
    rw [factorial_log] at h1
    have hu (p : ℕ) (hp : p ∈ primes n) :
        (n.factorial.factorization p:ℝ)*Real.log p ≤ n*(Real.log p / p) + n*loss p := by
      have h := (mem_filter.mp hp).2
      have hp' : (1:ℝ)<p := by exact_mod_cast h.one_lt
      have hp0 : (0:ℝ)<p := by linarith
      have hp1 : (0:ℝ)<p-1 := by linarith
      refine (mul_le_mul_of_nonneg_right (factorial_exp_bounds h n).2
        (Real.log_natCast_nonneg p)).trans_eq ?_
      unfold loss
      field_simp
      ring
    have hl (p : ℕ) (hp : p ∈ primes n) :
        n*(Real.log p / p) - Real.log p ≤ (n.factorial.factorization p:ℝ)*Real.log p := by
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
        (factorial_exp_bounds (mem_filter.mp hp).2 n).1 (Real.log_natCast_nonneg p))
    have h2 := sum_le_sum hu
    have h3 := sum_le_sum hl
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h2
    rw [sum_sub_distrib,← mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left (loss_sum n) hn'.le
    have h5 : (∑ p ∈ primes n, Real.log p) ≤ 2*n := by
      have h := theta_le_log4_mul_x hn'.le
      unfold theta at h
      have hc : Ioc 0 n = Icc 1 n := by ext p;simp only [mem_Ioc,mem_Icc];omega
      rw [Nat.floor_natCast,hc] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hn'.le)
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]
    rw [abs_le]
    unfold lp
    constructor
    · apply (mul_le_mul_iff_right₀ hn').mp
      linarith only [h1.1,h2,h4]
    · apply (mul_le_mul_iff_right₀ hn').mp
      linarith only [h1.2,h3,h5,hn']

  have prime_model (k : ℕ) :
      |(∑ j ∈ range k, lp (2^j)) - (k:ℝ)^2 * (Real.log 2/2)| ≤ 4*(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := log_prime_bound (n:=2^k) (by exact Nat.pow_pos (by decide : 0<2))
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,abs_le] at hs
      rw [abs_le] at ih
      rw [sum_range_succ, Nat.cast_succ,abs_le]
      constructor <;> linarith only [hs.1,hs.2,ih.1,ih.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

  have prime_area :
      Tendsto (fun k : ℕ => (∑ j ∈ range k, lp (2^j)) / (k:ℝ)^2) atTop (𝓝 (Real.log 2/2)) := by
    rw [Metric.tendsto_atTop]
    intro e he
    obtain ⟨N,hN⟩ := exists_nat_gt (4/e)
    refine ⟨N,fun k hk => ?_⟩
    have h1 := hN.trans_le (show (N:ℝ) ≤ k by exact_mod_cast hk)
    have hk' : (0:ℝ)<k := (by positivity : (0:ℝ)<4/e).trans h1
    have h2 := (div_lt_iff₀ he).mp h1
    have h3 : (4:ℝ)*k < e*(k:ℝ)^2 := by
      linarith only [mul_lt_mul_of_pos_right h2 hk']
    have hs : (0:ℝ)<(k:ℝ)^2 := by positivity
    rw [Real.dist_eq,div_sub' hs.ne',abs_div,abs_of_pos hs,div_lt_iff₀ hs]
    exact (prime_model k).trans_lt h3

  exact prime_area

-- Signed dyadic mean for a sieve that keeps both primes and balanced products.
def H1 : Prop :=
  let R (n : ℕ) := (Icc 2 n).filter (fun k => k.Prime ∧
      ∀ q ∈ Icc 2 (2^(k/3+1):ℕ), 2*k ∣ q-1 → (q%8 = 1 ∨ q%8 = 7) → q^3 < 2^k → ¬ q ∣ (2^k-1:ℕ))
  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime
  let lp (n : ℕ) := ∑ p ∈ primes n, Real.log p / p
  Tendsto (fun k : ℕ =>
        (∑ j ∈ range k, (((R (2^j)).card:ℝ) - Real.exp Real.eulerMascheroniConstant /
          Real.log 2 * (1 + Real.log 2) * lp (2^j))) / (k:ℝ)^2) atTop (𝓝 0)

-- Signed dyadic mean for one endpoint of a matching between two prime classes.
def H2 : Prop :=
  let T (n : ℕ) := (Icc 2 (2^(n/3):ℕ)).filter (fun u => u.Prime ∧ u%8=7 ∧
      ∃ v ∈ Icc 2 (u^2-1), v.Prime ∧ v%8=1 ∧ u < v^2 ∧
        (2:ℕ)^Nat.log 2 (u*v+1) = u*v+1)
  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime
  let lp (n : ℕ) := ∑ p ∈ primes n, Real.log p / p
  Tendsto (fun k : ℕ =>
        (∑ j ∈ range k, (((T (2^j)).card:ℝ) -
          Real.exp Real.eulerMascheroniConstant * lp (2^j))) / (k:ℝ)^2) atTop (𝓝 0)

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → OMA.R_oeis_a244272_R1.H2 := by
  intro hr hb
  let R (n : ℕ) := (Icc 2 n).filter (fun k => k.Prime ∧
      ∀ q ∈ Icc 2 (2^(k/3+1):ℕ), 2*k ∣ q-1 → (q%8 = 1 ∨ q%8 = 7) → q^3 < 2^k → ¬ q ∣ (2^k-1:ℕ))

  let T (n : ℕ) := (Icc 2 (2^(n/3):ℕ)).filter (fun u => u.Prime ∧ u%8=7 ∧
      ∃ v ∈ Icc 2 (u^2-1), v.Prime ∧ v%8=1 ∧ u < v^2 ∧
        (2:ℕ)^Nat.log 2 (u*v+1) = u*v+1)

  let E (n : ℕ) := (R n).filter (fun k => ¬ Nat.Prime (mersenne k))

  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime

  let lp (n : ℕ) := ∑ p ∈ primes n, Real.log p / p

  let primeSet (n : ℕ) := (range (n+1)).filter (fun k => Nat.Prime (mersenne k))

  let area (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, f j

  have hCount (n : ℕ) : (R n).card = M n + (E n).card ∧
      (T n).card ≤ (E n).card ∧ (E n).card ≤ (T (4*n)).card := sieve_count n
  have endpoint_bounds (n : ℕ) := (hCount n).2
  have prime_area : Tendsto (fun k : ℕ => (∑ j ∈ range k, lp (2^j)) / (k:ℝ)^2)
      atTop (𝓝 (Real.log 2/2)) := model_limit
  have normalize_mean (g : ℕ → ℝ) (a : ℝ)
      (h : Tendsto (fun k : ℕ => (∑ j ∈ range k, (g (2^j) - a*lp (2^j))) / (k:ℝ)^2)
        atTop (𝓝 0)) :
      Tendsto (fun k : ℕ => (∑ j ∈ range k, g (2^j)) / (k:ℝ)^2)
        atTop (𝓝 (a * (Real.log 2/2))) := by
    have h1 := h.add (prime_area.const_mul a)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards with k
    rw [sum_sub_distrib, ← mul_sum]
    ring

  have endpoint_limit {L : ℝ}
      (h : Tendsto (fun k : ℕ => (∑ j ∈ range k, ((T (2^j)).card:ℝ))/(k:ℝ)^2)
        atTop (𝓝 L)) :
      Tendsto (fun k : ℕ => (∑ j ∈ range k, ((E (2^j)).card:ℝ))/(k:ℝ)^2) atTop (𝓝 L) := by
    refine shifted_bounds (fun _ => Nat.cast_nonneg _) ?_ h
    intro k
    rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm _ 4]
    exact_mod_cast endpoint_bounds (2^k)

  have count_M (n : ℕ) : M n = (primeSet n).card := by
    have hs : {p : ℕ | p ≤ n ∧ p.Prime ∧ Nat.Prime (2^p-1)} =
        (primeSet n : Set ℕ) := by
      ext p
      simp only [Set.mem_ofPred_eq, primeSet, mem_coe, mem_filter,mem_range,Nat.lt_succ_iff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.of_mersenne,h.2⟩⟩
    unfold M
    rw [hs, Set.ncard_coe_finset]

  have mono_count : Monotone (fun n => (M n:ℝ)) := by
    intro m n h
    dsimp
    rw [count_M,count_M,Nat.cast_le]
    refine card_le_card ?_
    intro k hk
    simp only [primeSet,mem_filter,mem_range] at hk ⊢
    exact ⟨by omega,hk.2⟩

  have from_area (hr : Tendsto
        (fun k : ℕ => (∑ j ∈ range k, ((R (2^j)).card:ℝ))/(k:ℝ)^2)
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/2)))
      (hb : Tendsto
        (fun k : ℕ => (∑ j ∈ range k, ((E (2^j)).card:ℝ))/(k:ℝ)^2)
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant*Real.log 2/2))) :
      OMA.R_oeis_a244272_R1.H2 := by
    let f := fun j : ℕ => (M (2^j):ℝ)
    have hf : Monotone f := fun _ _ h => mono_count (Nat.pow_le_pow_right (by decide) h)
    have h : Tendsto (fun k : ℕ => area f k / (k:ℝ)^2) atTop
        (𝓝 (Real.exp Real.eulerMascheroniConstant / 2)) := by
      have h1 := hr.sub hb
      rw [show Real.exp Real.eulerMascheroniConstant*(1+Real.log 2)/2 -
        Real.exp Real.eulerMascheroniConstant*Real.log 2/2 =
        Real.exp Real.eulerMascheroniConstant/2 by ring] at h1
      refine h1.congr' ?_
      filter_upwards with k
      rw [← sub_div,← sum_sub_distrib]
      unfold area
      congr 1
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [(hCount (2^j)).1,Nat.cast_add,add_sub_cancel_right]
    exact dyadic_interpolation mono_count (fun n => Nat.cast_nonneg _) (Real.exp_pos _)
      (density hf h)

  have h1 := normalize_mean (fun n => ((R n).card:ℝ))
    (Real.exp Real.eulerMascheroniConstant / Real.log 2 * (1 + Real.log 2)) hr
  have h2 := normalize_mean (fun n => ((T n).card:ℝ))
    (Real.exp Real.eulerMascheroniConstant) hb
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rw [show Real.exp Real.eulerMascheroniConstant / Real.log 2 *
    (1 + Real.log 2) * (Real.log 2 / 2) =
      Real.exp Real.eulerMascheroniConstant * (1 + Real.log 2) / 2 by field_simp] at h1
  rw [← mul_div_assoc] at h2
  exact from_area h1 (endpoint_limit h2)

end OMA.R_oeis_a244272_R1_H2_R1
