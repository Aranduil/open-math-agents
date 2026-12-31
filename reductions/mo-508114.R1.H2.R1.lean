import OMAReductions.R_mo_508114_R1

-- Reduction mo-508114.R1.H2.R1 of step mo-508114.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_508114_R1_H2_R1

open Finset ArithmeticFunction Chebyshev

private lemma prime_six {p : ℕ} (hp : p.Prime) (h5 : 5≤p) : Nat.Coprime 6 p := by
  rw [show (6:ℕ)=2*3 by decide,Nat.coprime_mul_iff_left]
  exact ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
    (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)⟩

/- For unequal small primes use the Chinese remainder theorem. For equal primes
   neither difference can be divisible by that prime. This gives an upper
   bound on the small-small term, whose sign reverses in the final identity. -/
set_option maxHeartbeats 2400000 in
private lemma small_bounds (s u t : ℕ) (hs : s ≤ u) :
  let small (t : ℕ) := (Icc 5 t).filter Nat.Prime
  let sLog (t n : ℕ) := ∑ p ∈ small t, Real.log p * ((if p ∣ n then (1:ℝ) else 0) - 1/p)
  (∀ b : ℕ, b=1 ∨ b=7 →
      ∑ i ∈ Ico s u, sLog t (6*i+5)*sLog t (6*i+b) ≤ (16:ℝ)*t^2) ∧
  (∀ a : ℕ, -(4:ℝ)*t ≤ ∑ i ∈ Ico s u, sLog t (6*i+a)) := by
  intro small sLog
  let hit (m a i : ℕ) : ℝ := if m ∣ 6*i+a then 1 else 0

  let res (m a i : ℕ) : ℝ := hit m a i - 1/m

  have one_period {m : ℕ} (hm : 1 < m) (hc : Nat.Coprime 6 m) (a : ℕ) :
      ∑ i ∈ range m, hit m a i = 1 := by
    obtain ⟨x,_,hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm
    have he : 6*x ≡ 1 [MOD m] := by
      unfold Nat.ModEq
      rwa [Nat.mod_eq_of_lt hm]
    let t := x*(a*(m-1)) % m
    have ht : t < m := Nat.mod_lt _ (by omega)
    have hd : m ∣ 6*t+a := by
      have h1 : 6*t ≡ 6*(x*(a*(m-1))) [MOD m] := (Nat.mod_modEq _ _).mul_left _
      have h2 := he.mul_right (a*(m-1))
      rw [mul_assoc,one_mul] at h2
      have h3 := (h1.trans h2).add_right a
      rw [show a*(m-1)+a=a*m by rw [Nat.mul_sub,mul_one,Nat.sub_add_cancel
        (Nat.le_mul_of_pos_right _ (by omega))]] at h3
      exact (h3.dvd_iff (dvd_refl _)).mpr (dvd_mul_left _ _)
    rw [sum_eq_single t]
    · simp [hit,hd]
    · intro i hi hne
      apply if_neg
      intro h
      have h1 := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      have h2 := (Nat.ModEq.add_right_cancel' a h1).cancel_left_of_coprime hc.symm
      exact hne (h2.eq_of_lt_of_lt (mem_range.mp hi) ht)
    · exact fun h => (h (mem_range.mpr ht)).elim

  have hit_prefix {m : ℕ} (hm : 1 < m) (hc : Nat.Coprime 6 m) (a n : ℕ) :
      |(∑ i ∈ range n, hit m a i) - n / (m:ℝ)| ≤ 1 := by
    have h1 := one_period hm hc a
    have hm' : 0 < (m:ℝ) := by positivity
    have hn : ∀ i, 0 ≤ hit m a i := by intro i;unfold hit; split <;> norm_num
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < m
      · have hl := sum_nonneg (s:=range n) fun i _ => hn i
        have hu := (sum_le_sum_of_subset_of_nonneg (range_mono h.le)
          (fun i _ _ => hn i)).trans h1.le
        have hd : (n:ℝ)/m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast h.le)
        rw [abs_le]
        constructor <;> linarith [show (0:ℝ) ≤ n/m by positivity]
      have hp (i : ℕ) : hit m a (m+i) = hit m a i := by
        unfold hit
        simp only [show 6*(m+i)+a=6*m+(6*i+a) by ring,Nat.dvd_add_right (dvd_mul_left m 6)]
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      rw [sum_range_add,h1,Nat.cast_add,add_div,div_self hm'.ne']
      simp only [hp,add_sub_add_left_eq_sub]
      exact ih k (by omega)

  have hit_error {m s t : ℕ} (hm : 1 < m) (hc : Nat.Coprime 6 m) (a : ℕ) (hst : s ≤ t) :
      |(∑ i ∈ Ico s t, hit m a i) - ((t-s:ℕ):ℝ)/m| ≤ 2 := by
    rw [sum_Ico_eq_sub _ hst,Nat.cast_sub hst,sub_div,abs_le]
    have h1 := abs_le.mp (hit_prefix hm hc a s)
    have h2 := abs_le.mp (hit_prefix hm hc a t)
    constructor <;> linarith

  have joint_hit {p q : ℕ} (hc : p.Coprime q) (a b : ℕ) :
      ∃ c : ℕ, ∀ i, hit p a i * hit q b i = hit (p*q) c i := by
    obtain ⟨c,hp,hq⟩ := Nat.chineseRemainder hc a b
    refine ⟨c,?_⟩
    intro i
    have he : p*q ∣ 6*i+c ↔ p ∣ 6*i+a ∧ q ∣ 6*i+b := by
      rw [← (hp.add_left (6*i)).dvd_iff (dvd_refl p),← (hq.add_left (6*i)).dvd_iff (dvd_refl q)]
      exact ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold hit
    simp only [he]
    split_ifs <;> simp_all

  have centering {p q a b s t : ℕ} (_hst : s ≤ t) :
      ∑ i ∈ Ico s t, res p a i * res q b i =
        (∑ i ∈ Ico s t, hit p a i * hit q b i) -
        (∑ i ∈ Ico s t, hit p a i)*(1/q) - (∑ i ∈ Ico s t, hit q b i)*(1/p) +
        ((t-s:ℕ):ℝ)*(1/p)*(1/q) := by
    rw [mul_assoc (((t-s:ℕ):ℝ)) (1/(p:ℝ)),← Nat.card_Ico s t,← nsmul_eq_mul,← sum_const,
      sum_mul,sum_mul,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold res
    ring

  have weight_bound (t : ℕ) : (∑ p ∈ small t, Real.log p) ≤ 2*(t:ℝ) := by
    have ht := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) t)
    rw [theta_eq_sum_Icc,Nat.floor_natCast] at ht
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => Real.log_natCast_nonneg n)).trans
      (ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    · intro p h
      simp only [small,mem_filter,mem_Icc] at h ⊢
      exact ⟨⟨Nat.zero_le _,h.1.2⟩,h.2⟩
    · rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]

  have res_upper {p q : ℕ} (hp : p.Prime) (h5p : 5 ≤ p) (hq : q.Prime) (h5q : 5 ≤ q)
      {b : ℕ} (hb : b=1 ∨ b=7) {s t : ℕ} (hst : s ≤ t) :
      (∑ i ∈ Ico s t, res p 5 i * res q b i) ≤ 4 := by
    have ap := prime_six hp h5p
    have aq := prime_six hq h5q
    have hp1 := (abs_le.mp (hit_error hp.one_lt ap 5 hst)).1
    have hq1 := (abs_le.mp (hit_error hq.one_lt aq b hst)).1
    have h1 := mul_le_mul_of_nonneg_right hp1 (show (0:ℝ) ≤ 1/q by positivity)
    have h2 := mul_le_mul_of_nonneg_right hq1 (show (0:ℝ) ≤ 1/p by positivity)
    have hip : (1:ℝ)/p ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by exact_mod_cast hp.two_le)
    have hiq : (1:ℝ)/q ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num)
      (by norm_num) (by exact_mod_cast hq.two_le)
    rw [centering hst]
    have ht : (∑ i ∈ Ico s t, hit p 5 i * hit q b i) - ((t-s:ℕ):ℝ)/(p*q:ℕ) ≤ 2 := by
      by_cases he : p=q
      · subst q
        have h0 (i : ℕ) : hit p 5 i * hit p b i = 0 := by
          unfold hit
          split_ifs with ha hb' <;> try norm_num
          rcases hb with rfl|rfl
          · have hd : p ∣ 4 := by
              simpa only [show 6*i+5-(6*i+1)=4 by omega] using Nat.dvd_sub ha hb'
            have := Nat.le_of_dvd (by decide : 0 < 4) hd
            omega
          · have hd : p ∣ 2 := by
              simpa only [show 6*i+7-(6*i+5)=2 by omega] using Nat.dvd_sub hb' ha
            have := Nat.le_of_dvd (by decide : 0 < 2) hd
            omega
        simp only [h0, sum_const_zero]
        linarith [show (0:ℝ) ≤ ((t-s:ℕ):ℝ)/(p*p:ℕ) by positivity]
      obtain ⟨c,hc⟩ := joint_hit ((Nat.coprime_primes hp hq).mpr he) 5 b
      simp only [hc]
      exact (abs_le.mp (hit_error (by nlinarith : 1<p*q) (ap.mul_right aq) c hst)).2
    simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev] at ht h1 h2 hip hiq ⊢
    linarith only [ht,h1,h2,hip,hiq]

  have ws_upper {s u t p q : ℕ} (hp : p ∈ small t) (hq : q ∈ small t)
      {b : ℕ} (hb : b=1 ∨ b=7) (hs : s ≤ u) :
      ∑ i ∈ Ico s u, (Real.log p * res p 5 i) * (Real.log q * res q b i) ≤
         4*Real.log p*Real.log q := by
    simp only [small,mem_filter,mem_Icc] at hp hq
    have hx := mul_le_mul_of_nonneg_left (res_upper hp.2 hp.1.1 hq.2 hq.1.1 hb hs)
      (mul_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg q))
    refine le_trans (le_of_eq ?_) (hx.trans_eq (by ring))
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

  have ws_bound {s u b : ℕ} (t : ℕ) (hb : b=1 ∨ b=7) (hs : s ≤ u) :
      ∑ i ∈ Ico s u, sLog t (6*i+5)*sLog t (6*i+b) ≤ (16:ℝ)*t^2 := by
    have hn := pow_le_pow_left₀
      (sum_nonneg (s:=small t) (fun p _ => Real.log_natCast_nonneg p)) (weight_bound t) 2
    have h := sum_le_sum (s:=small t) fun p hp =>
      sum_le_sum (s:=small t) fun q hq => ws_upper hp hq hb hs
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · symm
      unfold sLog
      rw [sum_comm (s:=small t)]
      simp only [sum_mul,mul_sum]
      simp only [res, hit]
      conv_lhs =>
        arg 2; ext q
        rw [sum_comm]
      rw [sum_comm]
    · simp only [← mul_sum,← sum_mul]
      linarith only [hn]

  have ws_mean {s u : ℕ} (t a : ℕ) (hs : s ≤ u) :
      -(4:ℝ)*t ≤ ∑ i ∈ Ico s u, sLog t (6*i+a) := by
    have h (p : ℕ) (hp : p ∈ small t) :
        -2*Real.log p ≤ ∑ i ∈ Ico s u, Real.log p * res p a i := by
      simp only [small,mem_filter,mem_Icc] at hp
      have he := (abs_le.mp (hit_error hp.2.one_lt (prime_six hp.2 hp.1.1) a hs)).1
      rw [mul_comm,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
      unfold res
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul,Nat.card_Ico,mul_one_div]
      exact he
    have h1 := sum_le_sum h
    rw [← mul_sum, sum_comm] at h1
    exact le_trans (by linarith only [weight_bound t]) h1

  exact ⟨fun _ hb => ws_bound t hb hs,fun a => ws_mean t a hs⟩

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p%6=1 ∨ p%6=5 := by
  have h2 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : ¬ 3 ∣ p := fun hd => (by omega : 3 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  omega

private lemma lam_union (S T : Finset ℕ) :
    ∑ i ∈ S ∪ T, Λ i ≤ (∑ i ∈ S, Λ i) + ∑ i ∈ T, Λ i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => vonMangoldt_nonneg))

private lemma lam_image (s u a : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ (Ico s u).image (fun i => 6*i+a), g n =
      ∑ i ∈ Ico s u, g (6*i+a) := by
  apply sum_image
  intro i _ j _ h
  dsimp at h
  omega

/- Both orientations cover each interior prime, including the shift of the
   class 1 mod 6 at the right end. -/
private lemma lam_covers (s u b : ℕ) (hb : b=1 ∨ b=7) :
    θ (↑(6*u:ℕ)) - θ (↑(6*s+6:ℕ)) ≤
      ∑ i ∈ Ico s u, (Λ (6*i+5) + Λ (6*i+b)) := by
  let P := fun n : ℕ => (Icc 0 n).filter Nat.Prime
  have he (n : ℕ) : θ (n:ℝ) = ∑ p ∈ P n, Λ p := by
    rw [theta_eq_sum_Icc, Nat.floor_natCast]
    exact sum_congr rfl (fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm)
  let S := fun d : ℕ => (Ico s u).image (fun i => 6*i+d)
  have hc : P (6*u) ⊆ (S 5 ∪ S b) ∪ P (6*s+6) := by
    intro p hp
    simp only [S,P,mem_filter,mem_Icc,mem_union,mem_image,mem_Ico] at hp ⊢
    by_cases h : p ≤ 6*s+6
    · exact Or.inr ⟨⟨Nat.zero_le _,h⟩,hp.2⟩
    left
    rcases prime_mod_six hp.2 (by omega) with h1|h5
    · right
      exact ⟨(p-b)/6,by omega,by omega⟩
    · left
      exact ⟨p/6,by omega,by omega⟩
  rw [he,he,sub_le_iff_le_add,sum_add_distrib]
  refine (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => vonMangoldt_nonneg)).trans
    ((lam_union _ _).trans (add_le_add_left ?_ _))
  unfold S
  rw [← lam_image s u 5 (fun n => Λ n),← lam_image s u b (fun n => Λ n)]
  exact lam_union _ _

/- With no prime pair above s, each nonzero product has a higher prime
   power as an endpoint. Its total weight is controlled by psi minus theta. -/
set_option maxHeartbeats 2400000 in
private lemma cover_bounds (s u : ℕ) :
  let pairs (s u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ Ico s u, (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))
  (2 * (θ (↑(6*u:ℕ)) - θ (↑(6*s+6:ℕ))) ≤ pairs s u (fun x y => Λ x + Λ y)) ∧
  ((¬ ∃ p : ℕ, (p.Prime ∧ ((p+2).Prime ∨ (p+4).Prime)) ∧ s < p) →
    pairs s u (fun x y => Λ x * Λ y) ≤
    4*Real.log (↑(6*u+1:ℕ))*(ψ (↑(6*u+1:ℕ)) - θ (↑(6*u+1:ℕ)))) := by
  intro pairs
  let excess (n : ℕ) : ℝ := if ¬ n.Prime then Λ n else 0

  have excess_sum (s u a : ℕ) (ha : 1 ≤ a ∧ a ≤ 7) :
      ∑ i ∈ Ico s u, excess (6*i+a) ≤ ψ (↑(6*u+1:ℕ)) - θ (↑(6*u+1:ℕ)) := by
    rw [← lam_image s u a excess, psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
      simp only [mem_Ico,mem_Ioc] at hi ⊢
      omega
    · intro n _ _
      unfold excess
      split
      · exact vonMangoldt_nonneg
      · exact le_rfl

  have lam_lo (s u : ℕ) :
      2 * (θ (↑(6*u:ℕ)) - θ (↑(6*s+6:ℕ))) ≤ pairs s u (fun x y => Λ x + Λ y) := by
    unfold pairs
    rw [sum_add_distrib,two_mul]
    exact add_le_add (lam_covers _ _ _ (Or.inl rfl)) (lam_covers _ _ _ (Or.inr rfl))

  have exc_lo (x : ℕ) : 0 ≤ excess x := by
    unfold excess
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl

  have lam_product_le (X x y : ℕ) (hx : 0 < x ∧ x ≤ X) (hy : 0 < y ∧ y ≤ X)
      (hp : ¬ (x.Prime ∧ y.Prime)) :
      Λ x * Λ y ≤ Real.log X * (excess x + excess y) := by
    have ht {n : ℕ} (hn : 0 < n ∧ n ≤ X) : Λ n ≤ Real.log X :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
    by_cases h : x.Prime
    · have hny : ¬ y.Prime := fun hy' => hp ⟨h,hy'⟩
      refine mul_le_mul (ht hx) ?_ vonMangoldt_nonneg (Real.log_natCast_nonneg _)
      exact le_trans (show Λ y ≤ excess y by simp [excess,hny]) (le_add_of_nonneg_left (exc_lo x))
    · rw [mul_comm (Λ x)]
      refine mul_le_mul (ht hy) ?_ vonMangoldt_nonneg (Real.log_natCast_nonneg _)
      exact le_trans (show Λ x ≤ excess x by simp [excess,h]) (le_add_of_nonneg_right (exc_lo y))

  have no_pair_le {N s u : ℕ} (hs : N ≤ s)
      (hn : ¬ ∃ p : ℕ, (p.Prime ∧ ((p+2).Prime ∨ (p+4).Prime)) ∧ N < p) :
      pairs s u (fun x y => Λ x * Λ y) ≤
      4*Real.log (↑(6*u+1:ℕ))*(ψ (↑(6*u+1:ℕ)) - θ (↑(6*u+1:ℕ))) := by
    let X := 6*u+1
    have h (i : ℕ) (hi : i ∈ Ico s u) :
        Λ (6*i+5)*Λ (6*i+1) + Λ (6*i+5)*Λ (6*i+7) ≤ Real.log X *
          ((excess (6*i+5)+excess (6*i+1)) + (excess (6*i+5)+excess (6*i+7))) := by
      rw [mem_Ico] at hi
      unfold X
      rw [mul_add]
      refine add_le_add (lam_product_le _ _ _ (by omega) (by omega) ?_)
        (lam_product_le _ _ _ (by omega) (by omega) ?_)
      · exact fun hp => hn ⟨6*i+1,⟨hp.2,Or.inr hp.1⟩,by omega⟩
      · exact fun hp => hn ⟨6*i+5,⟨hp.1,Or.inl hp.2⟩,by omega⟩
    refine (sum_le_sum h).trans ?_
    rw [← mul_sum]
    simp only [sum_add_distrib]
    rw [mul_comm 4, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
    linarith only [excess_sum s u 5 (by decide), excess_sum s u 1 (by decide),
      excess_sum s u 7 (by decide)]

  exact ⟨lam_lo s u,no_pair_le le_rfl⟩

private lemma log_and_sqrt {r : ℝ} (hr : 16 ≤ r) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 6*r^12+2) :
    Real.log x ≤ 15*r ∧ √x ≤ 3*r^6 := by
  have hr1 : 1 ≤ r := by linarith
  have h12 : 1 ≤ r ^ 12 := one_le_pow₀ hr1
  constructor
  · have h3 : 8 ≤ r^3 := by
      exact le_trans (b:=(2:ℝ)^3) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    have h : x ≤ r^15 := by
      rw [show (15:ℕ)=12+3 by decide,pow_add]
      linarith only [hu,h12,mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ r^12)]
    have he := Real.log_le_log (by linarith : 0 < x) h
    rw [Real.log_pow] at he
    push_cast at he
    linarith only [he,Real.log_le_self (by linarith : 0 ≤ r)]
  · rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith only [hu,h12]⟩

private lemma theta_large {r : ℝ} (hr : 16 ≤ r) {u : ℕ} (hu : (u:ℝ) = r^12) :
    4*(r:ℝ)^12-105*(r:ℝ)^8 ≤ θ (↑(6*u:ℕ)) := by
  have h := theta_ge (6*u)
  have hr1 : (1:ℝ) ≤ r := by linarith
  have h12 := one_le_pow₀ hr1 (n:=12)
  have h1 := log_and_sqrt hr (x:=6*r^12+1) (by linarith) (by linarith)
  have h2 := log_and_sqrt hr (x:=6*r^12) (by linarith) (by linarith)
  have hb := mul_le_mul h2.2 h2.1 (Real.log_nonneg (by linarith)) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show (0:ℝ) ≤ 6*r^12 by positivity)
  push_cast at h ⊢
  rw [hu] at h ⊢
  linarith only [ha,hb,h,h1.1, pow_le_pow_right₀ hr1 (by decide : 7 ≤ 8),
    pow_le_pow_right₀ hr1 (by decide : 1 ≤ 8)]

private lemma theta_short {r : ℝ} (hr : 16 ≤ r) {s : ℕ} (hs : (s:ℝ) = r^8) :
    θ (↑(6*s+6:ℕ)) ≤ 24*(r:ℝ)^8 := by
  have hr1 : (1:ℝ) ≤ r := by linarith
  have h := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (6*s+6))
  have h2 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  refine (h.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans ?_
  push_cast
  rw [hs]
  linarith only [one_le_pow₀ hr1 (n:=8)]

private lemma excess_small {r : ℝ} (hr : 16 ≤ r) {u : ℕ} (hu : (u:ℝ) = r^12) :
    4*Real.log (↑(6*u+1:ℕ))*(ψ (↑(6*u+1:ℕ)) - θ (↑(6*u+1:ℕ))) ≤
      5400*(r:ℝ)^8 := by
  let x := ((6*u+1:ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ 6*u+1 by omega)
  have h := log_and_sqrt hr hx (by unfold x;push_cast;rw [hu];linarith)
  have hl := Real.log_nonneg hx
  have he := (abs_le.mp (abs_psi_sub_theta_le_sqrt_mul_log hx)).2
  have hl' := mul_le_mul (mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ)≤2)) h.1 hl (by positivity)
  refine (mul_le_mul_of_nonneg_left (he.trans hl') (show 0 ≤ 4*Real.log x by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans_eq ?_
  ring

/- The gain in the main term dominates both the boundary contribution
   from the congruence sums and the contribution of higher powers. -/
private lemma growth {t : ℕ} (ht : 65536 ≤ t) :
    4*Real.log (↑(6*t^3+1:ℕ))*(ψ (↑(6*t^3+1:ℕ)) - θ (↑(6*t^3+1:ℕ))) <
      (49/16) * (θ (↑(6*t^3:ℕ)) - θ (↑(6*t^2+6:ℕ))) -
        (45/4)*((t^3-t^2:ℕ):ℝ) - 64*(t:ℝ)^2 := by
  let r := √(√(t:ℝ))
  have h0 : r^4 = t := by
    unfold r
    rw [show (4:ℕ)=2*2 by decide, pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hr : 16 ≤ r := by
    have h : (16:ℝ)^4 ≤ r^4 := by rw [h0]; norm_num; exact_mod_cast ht
    exact le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by unfold r;positivity) h
  have hu : (↑(t^3:ℕ):ℝ) = r^12 := by push_cast;rw [← h0];ring
  have hs : (↑(t^2:ℕ):ℝ) = r^8 := by push_cast;rw [← h0];ring
  have h := excess_small hr hu
  have h1 := theta_large hr hu
  have h2 := theta_short hr hs
  have h3 : (6000:ℝ) < (r:ℝ)^4 :=
    lt_of_lt_of_le (by norm_num : (6000:ℝ)<16^4) (pow_le_pow_left₀ (by norm_num) hr _)
  have h4 := mul_lt_mul_of_pos_right h3 (show 0 < (r:ℝ)^8 by positivity)
  have h6 : ((t^3-t^2:ℕ):ℝ) ≤ r^12 := le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) hu.le
  rw [Nat.cast_pow] at hs
  linarith only [h,h1,h2,h4,h6,hs,show 0 < (r:ℝ)^8 by positivity]

/- Reciprocate the long proper divisors. The missing factor 1 accounts
   for the von Mangoldt term at the integer itself. -/
private lemma long_band {t n : ℕ} (ht : 0 < t) (hn : t^2 < n) (hu : n ≤ 6*t^3+1) :
    ∑ d ∈ n.divisors with t^2 < d ∧ d < n, Λ d =
      ∑ c ∈ Icc 2 (6*t) with c ∣ n ∧ t^2 < n/c, Λ (n/c) := by
  have hn0 : n ≠ 0 := by omega
  refine sum_bij' (fun d _ => n/d) (fun c _ => n/c) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter,Nat.mem_divisors,mem_Icc] at hd ⊢
    have e := Nat.div_mul_cancel hd.1.1
    have h1 : 2 ≤ n/d := by
      by_contra! h
      have := Nat.mul_le_mul_right d (show n/d ≤ 1 by omega)
      omega
    have h2 : n/d ≤ 6*t := by
      by_contra! h
      have h3 := Nat.mul_le_mul h hd.2.1
      nlinarith
    exact ⟨⟨h1,h2⟩,⟨d,e.symm⟩,by rw [Nat.div_div_self hd.1.1 hn0];exact hd.2.1⟩
  · intro c hc
    simp only [mem_filter,Nat.mem_divisors,mem_Icc] at hc ⊢
    have e := Nat.div_mul_cancel hc.2.1
    exact ⟨⟨⟨c,e.symm⟩,hn0⟩,hc.2.2,by nlinarith [hc.1.1,hc.2.2]⟩
  · intro d hd
    exact Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn0
  · intro c hc
    exact Nat.div_div_self (mem_filter.mp hc).2.1 hn0
  · intro d hd
    rw [Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hn0]

set_option maxHeartbeats 2400000 in
private lemma expansion_full {t n : ℕ} (ht : 0 < t) (hn : t^2 < n) (hu : n ≤ 6*t^3+1)
    (hc : Nat.Coprime 6 n) :
  let small (t : ℕ) := (Icc 5 t).filter Nat.Prime
  let sLog (t n : ℕ) := ∑ p ∈ small t, Real.log p * ((if p ∣ n then (1:ℝ) else 0) - 1/p)
  let band (t : ℕ) := (Icc 1 (t^2)).filter (Nat.Coprime 6)
  let mLog (t n : ℕ) := ∑ d ∈ band t \ small t, Λ d * ((if d ∣ n then (1:ℝ) else 0) - 1/d)
  let lLog (t n : ℕ) :=
    (∑ c ∈ Icc 2 (6*t) with c ∣ n ∧ t^2 < n/c, Λ (n/c)) +
      2 + (∑ d ∈ band t, Λ d / d) - Real.log n
  sLog t n + mLog t n + lLog t n = 2 - Λ n := by
  intro small sLog band mLog lLog
  have short_band {t n : ℕ} (hn : t^2 < n) (hc : Nat.Coprime 6 n) :
      sLog t n + mLog t n + (∑ d ∈ band t, Λ d / d) =
        ∑ d ∈ n.divisors with d ≤ t^2, Λ d := by
    have sub : small t ⊆ band t := by
      intro p hp
      simp only [small,band,mem_filter,mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by nlinarith [hp.1.2]⟩,prime_six hp.2 hp.1.1⟩
    let f := fun d : ℕ => Λ d * ((if d ∣ n then (1:ℝ) else 0) - 1/d)
    have h1 : sLog t n = ∑ p ∈ small t, f p := by
      unfold sLog
      exact sum_congr rfl fun p hp => by
        dsimp [f]
        rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
    have he : n.divisors.filter (· ≤ t^2) = (band t).filter (· ∣ n) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, band, mem_Icc]
      exact ⟨fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega),h.2⟩,hc.of_dvd_right h.1.1⟩,h.1.1⟩,
        fun h => ⟨⟨h.2,by omega⟩,h.1.1.2⟩⟩
    rw [h1, add_comm (∑ p ∈ small t, f p),he]
    change ((∑ d ∈ band t \ small t, f d) + (∑ p ∈ small t, f p)) + _ = _
    rw [sum_sdiff sub, ← sum_add_distrib]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun d hd => ?_
    dsimp [f]
    split <;> ring

  have expansion {t n : ℕ} (ht : 0 < t) (hn : t^2 < n) (hu : n ≤ 6*t^3+1)
      (hc : Nat.Coprime 6 n) :
      sLog t n + mLog t n + lLog t n = 2 - Λ n := by
    have h : ((n.divisors.filter (fun d => ¬ d ≤ t^2)).filter (fun d => ¬ d < n)) = {n} := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_singleton]
      constructor
      · intro he
        have := Nat.le_of_dvd (by omega : 0 < n) he.1.1.1
        omega
      · rintro rfl
        exact ⟨⟨⟨dvd_refl _,by omega⟩,by omega⟩,by omega⟩
    have hv := vonMangoldt_sum (n:=n)
    rw [← sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ t^2),
        ← sum_filter_add_sum_filter_not (n.divisors.filter (fun d => ¬ d ≤ t^2)) (fun d => d < n),
        h,sum_singleton,filter_filter] at hv
    simp only [not_le] at hv
    rw [long_band ht hn hu, ← short_band hn hc] at hv
    unfold lLog
    linarith only [hv]

  exact expansion ht hn hu hc

private lemma edge_coprime (i b : ℕ) (hb : b = 1 ∨ b = 7) :
    Nat.Coprime (6*i+5) (6*i+b) := by
  rcases hb with rfl|rfl
  · apply Nat.Coprime.symm
    rw [show 6*i+5=4+(6*i+1) by omega,Nat.coprime_add_self_right]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : (6*i+1)%2=1))).pow_right 2
  · rw [show 6*i+7=2+(6*i+5) by omega,Nat.coprime_add_self_right,
      Nat.coprime_two_right,Nat.odd_iff]
    omega

private lemma edge_six (i a : ℕ) (ha : a=1 ∨ a=5 ∨ a=7) : Nat.Coprime 6 (6*i+a) := by
  rw [add_comm,Nat.coprime_add_mul_left_right]
  rcases ha with rfl|rfl|rfl <;> decide

set_option maxHeartbeats 2400000 in
private lemma corr_large (t : ℕ) :
  let pairs (s u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ Ico s u, (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))
  let band (t : ℕ) := (Icc 1 (t^2)).filter (Nat.Coprime 6)
  let lLog (t n : ℕ) :=
    (∑ c ∈ Icc 2 (6*t) with c ∣ n ∧ t^2 < n/c, Λ (n/c)) +
      2 + (∑ d ∈ band t, Λ d / d) - Real.log n
  let cf (t c n : ℕ) : ℝ := if c ∣ n ∧ t^2 < n/c then Λ (n/c) else 0
  let top (t n : ℕ) : ℝ := ∑ c ∈ Icc 5 (6*t), cf t c n
  let bal (t n : ℕ) : ℝ := 2 + (∑ d ∈ band t, Λ d / d) - Real.log n
  let mix (t x y : ℕ) := bal t x*bal t y + bal t x*top t y + top t x*bal t y
  pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y) =
    pairs (t^2) (t^3) (mix t) +
    ∑ c ∈ Icc 5 (6*t), ∑ d ∈ Icc 5 (6*t) with c.Coprime d,
      pairs (t^2) (t^3) (fun x y => cf t c x * cf t d y) := by
  intro pairs band lLog cf top bal mix
  let joint (t x y : ℕ) :=
    ∑ c ∈ Icc 5 (6*t), ∑ d ∈ Icc 5 (6*t) with c.Coprime d, cf t c x * cf t d y
  have l_eq (t n : ℕ) (hn : Nat.Coprime 6 n) : lLog t n = top t n + bal t n := by
    have h : ((Icc 2 (6*t)).filter fun c => c ∣ n ∧ t^2 < n/c) =
        ((Icc 5 (6*t)).filter fun c => c ∣ n ∧ t^2 < n/c) := by
      ext c
      simp only [mem_filter,mem_Icc]
      constructor
      · intro hc
        have hc6 := hn.of_dvd_right hc.2.1
        suffices 5 ≤ c from ⟨⟨this,hc.1.2⟩,hc.2⟩
        by_contra! he
        have h1 := hc.1.1
        interval_cases c <;> revert hc6 <;> decide
      · intro hc
        exact ⟨⟨by omega,hc.1.2⟩,hc.2⟩
    unfold lLog top bal cf
    rw [h,sum_filter]
    ring

  have joint_eq (t x y : ℕ) (hc : Nat.Coprime x y) :
      joint t x y = top t x * top t y := by
    unfold joint top
    rw [sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    by_cases he : c.Coprime d
    · rw [if_pos he]
    rw [if_neg he]
    unfold cf
    split_ifs with hx hy
    · exact (he ((hc.of_dvd_left hx.1).of_dvd_right hy.1)).elim
    all_goals ring

  have pairs_over (s u : ℕ) (D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
      pairs s u (fun x y => ∑ c ∈ D, g c x y) =
        ∑ c ∈ D, pairs s u (g c) := by
    unfold pairs
    simp only [← sum_add_distrib]
    rw [sum_comm]

  have proper_correlation (t : ℕ) :
      pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y) =
        pairs (t^2) (t^3) (mix t) +
        ∑ c ∈ Icc 5 (6*t), ∑ d ∈ Icc 5 (6*t) with c.Coprime d,
          pairs (t^2) (t^3) (fun x y => cf t c x * cf t d y) := by
    have he (i b : ℕ) (hb : b=1 ∨ b=7) :
        lLog t (6*i+5)*lLog t (6*i+b) =
          mix t (6*i+5) (6*i+b) + joint t (6*i+5) (6*i+b) := by
      rw [l_eq _ _ (edge_six i _ (by simp)), l_eq _ _ (edge_six i _ (by omega)),
        joint_eq _ _ _ (edge_coprime _ _ hb)]
      unfold mix
      ring
    have hs : pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y) =
        pairs (t^2) (t^3) (mix t) + pairs (t^2) (t^3) (joint t) := by
      unfold pairs
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun i hi => ?_)
      dsimp only
      rw [he i 1 (Or.inl rfl),he i 7 (Or.inr rfl)]
      ring
    rw [hs]
    congr 1
    unfold joint
    refine (pairs_over (t^2) (t^3) (Icc 5 (6*t)) (fun c x y =>
      ∑ d ∈ Icc 5 (6*t) with c.Coprime d, cf t c x * cf t d y)).trans ?_
    exact sum_congr rfl (fun c _ => pairs_over _ _ _ (fun d x y => cf t c x * cf t d y))

  exact proper_correlation t

/- The change from 1/p to 1/(p-1) has a summable cost. Bound this
   cost by telescoping a potential over the odd numbers from five on. -/
set_option maxHeartbeats 2400000 in
private lemma bias_est (t : ℕ) :
  let small (t : ℕ) := (Icc 5 t).filter Nat.Prime
  let bias (p : ℕ) : ℝ := Real.log p / p / ((p:ℝ)-1)
  ∑ p ∈ small t, bias p ≤ 15/32 := by
  intro small bias
  let pot (x : ℝ) : ℝ := (Real.log x + 5/3)/x

  have pot_step (x : ℝ) (hx : 3 ≤ x) :
      Real.log (x+2)/(x+2)/(x+2-1) ≤ (pot x - pot (x+2))/2 := by
    have h0 : 0 < x := by linarith
    have h1 : 0 < x+2-1 := by linarith
    have h2 : 0 < x+2 := by linarith
    have he := Real.log_le_sub_one_of_pos (div_pos h2 h0)
    rw [Real.log_div h2.ne' h0.ne'] at he
    have he' := (le_div_iff₀ h0).mp (show Real.log (x+2) - Real.log x + 1 ≤ (x+2)/x by linarith)
    have hlog := Real.log_nonneg (by linarith : 1 ≤ x+2)
    refine le_trans (div_le_div_of_nonneg_left (div_nonneg hlog h2.le) h0
      (by linarith : x ≤ x+2-1)) ?_
    unfold pot
    field_simp
    apply le_of_mul_le_mul_left _ h0
    linarith only [hx,mul_le_mul_of_nonneg_right he' h2.le]

  have pot_initial : pot 3/2 ≤ 15/32 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2^2)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h
    unfold pot
    norm_num at h ⊢
    linarith only [h, Real.log_two_lt_d9]

  have bias_bound (t : ℕ) : ∑ p ∈ small t, bias p ≤ 15/32 := by
    have h : small t ⊆ (range t).image (fun i => 2*i+5) := by
      intro p hp
      simp only [small,mem_filter,mem_Icc] at hp
      have ho := hp.2.eq_two_or_odd
      exact mem_image.mpr ⟨(p-5)/2,mem_range.mpr (by omega),by omega⟩
    have hn (p : ℕ) (hp : p ∈ (range t).image (fun i => 2*i+5)) (_ : p ∉ small t) :
        0 ≤ bias p := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact div_nonneg (div_nonneg (Real.log_natCast_nonneg _) (by positivity))
        (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i])
    refine (sum_le_sum_of_subset_of_nonneg h hn).trans ?_
    rw [sum_image (by intro i _ j _ h;dsimp at h;omega)]
    let f := fun i : ℕ => pot (2*i+3)/2
    have ht (i : ℕ) (_ : i ∈ range t) : bias (2*i+5) ≤ f i - f (i+1) := by
      have he := pot_step (2*i+3) (by linarith [Nat.cast_nonneg (α:=ℝ) i])
      unfold f bias
      push_cast
      convert he using 1 <;> ring_nf
    refine (sum_le_sum ht).trans ?_
    rw [sum_range_sub']
    have hf : 0 ≤ f t := by
      unfold f pot
      have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t] : 1 ≤ 2*(t:ℝ)+3)
      positivity
    exact (sub_le_self _ hf).trans (by simpa [f] using pot_initial)

  exact bias_bound t

/- The two adjacent residue classes give two orientations of the count.
   At scale t write M = t³ - t².  All averages below sum both orientations
   and use M as the denominator. -/

/-- One-sided progression error for a single von Mangoldt weight.
    A prime modulus p sees one of the p-1 admissible classes. -/
def H1 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    let P := fun (g : ℕ → ℕ → ℝ) =>
      ∑ i ∈ Ico (t^2) (t^3), (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))
    let R := fun (p n : ℕ) => (if p ∣ n then (1:ℝ) else 0) - 1/((p:ℝ)-1)
    (∑ p ∈ Icc 5 t with Nat.Prime p,
       Real.log p * P (fun x y => R p x * Λ y + Λ x * R p y)) ≤ ((t^3-t^2:ℕ):ℝ)/4

/-- The middle range contains prime powers up to t², excluding primes
    up to t. Its mixed moment uses at most one longer proper divisor. -/
def H2 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    let P := fun (g : ℕ → ℕ → ℝ) =>
      ∑ i ∈ Ico (t^2) (t^3), (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))
    let D := (Icc 1 (t^2)).filter (Nat.Coprime 6)
    let S := (Icc 5 t).filter Nat.Prime
    let B := fun (n : ℕ) =>
      ∑ d ∈ D \ S, Λ d * ((if d ∣ n then (1:ℝ) else 0) - 1/d)
    let L := fun (n : ℕ) =>
      (∑ c ∈ Icc 2 (6*t) with c ∣ n ∧ t^2 < n/c, Λ (n/c)) +
        2 + (∑ d ∈ D, Λ d / d) - Real.log n
    (-((t^3-t^2:ℕ):ℝ)) ≤ P (fun x y => B x * B y + B x * L y + L x * B y)

/-- Average over coprime, necessarily distinct, complementary factors.
    Each factor is at least five. Only unboundedly many scales are needed. -/
def H3 : Prop :=
  ∀ R : ℕ, ∃ t : ℕ, R ≤ t ∧
    let P := fun (g : ℕ → ℕ → ℝ) =>
      ∑ i ∈ Ico (t^2) (t^3), (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))
    let D := (Icc 1 (t^2)).filter (Nat.Coprime 6)
    let C := Icc 5 (6*t)
    let V := fun (c n : ℕ) => if c ∣ n ∧ t^2 < n/c then Λ (n/c) else 0
    let U := fun (n : ℕ) => ∑ c ∈ C, V c n
    let Z := fun (n : ℕ) => 2 + (∑ d ∈ D, Λ d / d) - Real.log n
    (-2)*((t^3-t^2:ℕ):ℝ) ≤
      P (fun x y => Z x*Z y + Z x*U y + U x*Z y) +
      ∑ c ∈ C, ∑ d ∈ C with c.Coprime d, P (fun x y => V c x * V d y)

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_508114_R1.H2 := by
  intro h1 h2 h3
  let pairs (s u : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
    ∑ i ∈ Ico s u, (g (6*i+5) (6*i+1) + g (6*i+5) (6*i+7))

  let small (t : ℕ) := (Icc 5 t).filter Nat.Prime

  let sLog (t n : ℕ) := ∑ p ∈ small t, Real.log p * ((if p ∣ n then (1:ℝ) else 0) - 1/p)

  let band (t : ℕ) := (Icc 1 (t^2)).filter (Nat.Coprime 6)

  let mLog (t n : ℕ) := ∑ d ∈ band t \ small t, Λ d * ((if d ∣ n then (1:ℝ) else 0) - 1/d)

  let lLog (t n : ℕ) :=
    (∑ c ∈ Icc 2 (6*t) with c ∣ n ∧ t^2 < n/c, Λ (n/c)) +
      2 + (∑ d ∈ band t, Λ d / d) - Real.log n

  let cf (t c n : ℕ) : ℝ := if c ∣ n ∧ t^2 < n/c then Λ (n/c) else 0

  let top (t n : ℕ) : ℝ := ∑ c ∈ Icc 5 (6*t), cf t c n

  let bal (t n : ℕ) : ℝ := 2 + (∑ d ∈ band t, Λ d / d) - Real.log n

  let mix (t x y : ℕ) := bal t x*bal t y + bal t x*top t y + top t x*bal t y

  let prog (t x y : ℕ) := sLog t x * Λ y + Λ x * sLog t y

  let middle (t x y : ℕ) :=
    mLog t x * mLog t y + mLog t x * lLog t y + lLog t x * mLog t y

  let bias (p : ℕ) : ℝ := Real.log p / p / ((p:ℝ)-1)

  let rc (p n : ℕ) : ℝ := (if p ∣ n then 1 else 0) - 1/((p:ℝ)-1)

  let apLine (p x y : ℕ) : ℝ := rc p x * Λ y + Λ x * rc p y

  have pairs_over (s u : ℕ) (D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℝ) :
      pairs s u (fun x y => ∑ c ∈ D, g c x y) =
        ∑ c ∈ D, pairs s u (g c) := by
    unfold pairs
    simp only [← sum_add_distrib]
    rw [sum_comm]

  /- Substitute the three divisor ranges for 2 minus the von Mangoldt
     weight. Substitute back on just the mixed small terms. -/
  have expand_pair (t x y : ℕ) (hx : sLog t x + mLog t x + lLog t x = 2 - Λ x)
      (hy : sLog t y + mLog t y + lLog t y = 2 - Λ y) :
      Λ x * Λ y = 2*(Λ x+Λ y) - 4 + 2*(sLog t x+sLog t y)
        - prog t x y - sLog t x*sLog t y + middle t x y + lLog t x*lLog t y := by
    unfold prog middle
    rw [show Λ x = 2-(sLog t x + mLog t x + lLog t x) by linarith only [hx],
      show Λ y = 2-(sLog t y + mLog t y + lLog t y) by linarith only [hy]]
    ring

  have split_all (t : ℕ) (ht : 0 < t) :
      pairs (t^2) (t^3) (fun x y => Λ x*Λ y) =
        2*pairs (t^2) (t^3) (fun x y => Λ x+Λ y) - 8*((t^3-t^2:ℕ):ℝ) +
        2*pairs (t^2) (t^3) (fun x y => sLog t x + sLog t y) -
        pairs (t^2) (t^3) (prog t) - pairs (t^2) (t^3) (fun x y => sLog t x*sLog t y) +
        pairs (t^2) (t^3) (middle t) + pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y) := by
    let g := fun (x y : ℕ) => 2*(Λ x+Λ y) - 4 + 2*(sLog t x+sLog t y)
        - prog t x y - sLog t x*sLog t y + middle t x y + lLog t x*lLog t y
    have h : pairs (t^2) (t^3) (fun x y => Λ x*Λ y) = pairs (t^2) (t^3) g := by
      unfold pairs
      refine sum_congr rfl (fun i hi => ?_)
      rw [mem_Ico] at hi
      have he (a : ℕ) (ha : a=1 ∨ a=5 ∨ a=7) :
          sLog t (6*i+a) + mLog t (6*i+a) + lLog t (6*i+a) = 2 - Λ (6*i+a) :=
        expansion_full ht (by omega) (by omega) (edge_six i a ha)
      exact congrArg₂ (· + ·) (expand_pair t _ _ (he 5 (by simp)) (he 1 (by simp)))
        (expand_pair t _ _ (he 5 (by simp)) (he 7 (by simp)))
    rw [h]
    unfold g pairs
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ico,nsmul_eq_mul,← mul_sum]
    ring

  have recenter (t n : ℕ) :
      sLog t n = (∑ p ∈ small t, Real.log p * rc p n) + ∑ p ∈ small t, bias p := by
    unfold sLog
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hp' : (5:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have h0 : (0:ℝ) < p := by linarith
    have h1 : (0:ℝ) < p-1 := by linarith
    unfold bias rc
    field_simp
    ring

  have progression_eq (t : ℕ) :
      pairs (t^2) (t^3) (prog t) =
        (∑ p ∈ small t, Real.log p * pairs (t^2) (t^3) (apLine p)) +
        (∑ p ∈ small t, bias p) * pairs (t^2) (t^3) (fun x y => Λ x+Λ y) := by
    let h := fun (x y : ℕ) => ∑ p ∈ small t, Real.log p * apLine p x y
    have h1 (x y : ℕ) : prog t x y = h x y + (∑ p ∈ small t, bias p)*(Λ x+Λ y) := by
      unfold prog h apLine
      rw [recenter,recenter]
      simp only [← sum_add_distrib,sum_mul,mul_sum]
      exact sum_congr rfl (fun p _ => by ring)
    have h2 : pairs (t^2) (t^3) h =
        ∑ p ∈ small t, Real.log p * pairs (t^2) (t^3) (apLine p) := by
      unfold h
      refine (pairs_over (t^2) (t^3) (small t) (fun p x y => Real.log p * apLine p x y)).trans ?_
      refine sum_congr rfl fun p _ => ?_
      unfold pairs
      simp only [mul_sum,mul_add]
    rw [← h2]
    unfold pairs
    simp only [h1,mul_sum,mul_add,sum_add_distrib]
    ring

  have scale_force {t : ℕ} (ht : 65536 ≤ t)
      (ha : (∑ p ∈ small t, Real.log p * pairs (t^2) (t^3) (apLine p)) ≤ ((t^3-t^2:ℕ):ℝ)/4)
      (hb : -((t^3-t^2:ℕ):ℝ) ≤ pairs (t^2) (t^3) (middle t))
      (hc : -2*((t^3-t^2:ℕ):ℝ) ≤ pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y)) :
      ∃ p : ℕ, (p.Prime ∧ ((p+2).Prime ∨ (p+4).Prime)) ∧ t^2 < p := by
    by_contra hn
    have htu : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
    obtain ⟨ws_bound,ws_mean⟩ := small_bounds (t^2) (t^3) t htu
    change ∀ a : ℕ, -(4:ℝ)*t ≤ ∑ i ∈ Ico (t^2) (t^3), sLog t (6*i+a) at ws_mean
    change ∀ b : ℕ, b=1 ∨ b=7 → ∑ i ∈ Ico (t^2) (t^3), sLog t (6*i+5)*sLog t (6*i+b) ≤ (16:ℝ)*t^2 at ws_bound
    have hμ : -16*(t:ℝ) ≤ pairs (t^2) (t^3) (fun x y => sLog t x + sLog t y) := by
      unfold pairs
      simp only [sum_add_distrib]
      linarith only [ws_mean 1,ws_mean 5,ws_mean 7]
    have hσ : pairs (t^2) (t^3) (fun x y => sLog t x*sLog t y) ≤ 32*(t:ℝ)^2 := by
      unfold pairs
      rw [sum_add_distrib]
      linarith only [ws_bound 1 (Or.inl rfl),ws_bound 7 (Or.inr rfl)]
    obtain ⟨hl,hhi⟩ := cover_bounds (t^2) (t^3)
    change 2*(θ (↑(6*t^3:ℕ)) - θ (↑(6*t^2+6:ℕ))) ≤ pairs (t^2) (t^3) (fun x y => Λ x+Λ y) at hl
    have hu := (hhi hn).trans_lt (growth ht)
    change pairs (t^2) (t^3) (fun x y => Λ x*Λ y) < _ at hu
    have hne : 0 ≤ pairs (t^2) (t^3) (fun x y => Λ x+Λ y) :=
      sum_nonneg fun i _ => add_nonneg (add_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
        (add_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    have hbias : ∑ p ∈ small t, bias p ≤ 15/32 := bias_est t
    have hd := mul_le_mul_of_nonneg_right hbias hne
    rw [split_all t (by omega),progression_eq] at hu
    have hx : (t:ℝ) ≤ (t:ℝ)^2 := by
      have : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
      nlinarith
    linarith only [hu, hl, hd, hμ, hσ, ha, hb, hc, hx]

  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  unfold OMA.R_mo_508114_R1.H2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hc⟩ := h3 (N+a+b+65536)
  have hl : -2*((t^3-t^2:ℕ):ℝ) ≤ pairs (t^2) (t^3) (fun x y => lLog t x*lLog t y) := by
    exact le_trans hc (corr_large t).symm.le
  obtain ⟨p,hp,hgt⟩ := scale_force (t:=t) (by omega) (ha t (by omega)) (hb t (by omega)) hl
  exact ⟨p,hp,lt_of_le_of_lt (by nlinarith) hgt⟩

end OMA.R_mo_508114_R1_H2_R1
