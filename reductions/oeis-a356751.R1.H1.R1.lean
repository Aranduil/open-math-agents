import OMAReductions.R_oeis_a356751_R1

-- Reduction oeis-a356751.R1.H1.R1 of step oeis-a356751.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a356751_R1_H1_R1

open OMA.S_oeis_a356751 Finset

/-!
For x from 0 through m-1, let D count the primes below m dividing x(x+1)+m.
G j counts simultaneous hits of j distinct primes, including all complete
periods and the last shorter interval. Thus G j is the sum of D choose j.

The three estimates concern single hits, pair intersections, and the excess
of triple over quadruple intersections when the mean of D is at most 21/20.
A prime majority forces the support of D to have size below m/2.
Cauchy then forces the mean into the low range by the pair estimate.
There the integer inequality (D-1)(D-2)(D-3)(D-4) ≥ 0 gives a sharper
support bound using the two higher moments. The finite checks and the
restriction to forty residue classes do not use any of these estimates.
-/

/-- Lower bound for the total number of single congruence hits with multiplicity. -/
def H1 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    m % 210 ∈ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] →
  let P := Nat.primesLE (m-1)
  let L := fun E : Finset ℕ => ∏ p ∈ E, p
  let hit := fun (E : Finset ℕ) (x : ℕ) => ∀ p ∈ E, p ∣ x*(x+1)+m
  let N := fun E => m / L E * Nat.count (hit E) (L E) + Nat.count (hit E) (m % L E)
  let G := fun j => ∑ E ∈ P.powersetCard j, N E
  4*m ≤ 5*G 1

/-- Upper bound for pair intersections in terms of the first moment. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    m % 210 ∈ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] →
  let P := Nat.primesLE (m-1)
  let L := fun E : Finset ℕ => ∏ p ∈ E, p
  let hit := fun (E : Finset ℕ) (x : ℕ) => ∀ p ∈ E, p ∣ x*(x+1)+m
  let N := fun E => m / L E * Nat.count (hit E) (L E) + Nat.count (hit E) (m % L E)
  let G := fun j => ∑ E ∈ P.powersetCard j, N E
  40*m*G 2 ≤ 20*(G 1)^2 + m*G 1

/-- In the low mean regime a lower bound on the difference of two higher intersections. -/
def H3 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    m % 210 ∈ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] →
  let P := Nat.primesLE (m-1)
  let L := fun E : Finset ℕ => ∏ p ∈ E, p
  let hit := fun (E : Finset ℕ) (x : ℕ) => ∀ p ∈ E, p ∣ x*(x+1)+m
  let N := fun E => m / L E * Nat.count (hit E) (L E) + Nat.count (hit E) (m % L E)
  let G := fun j => ∑ E ∈ P.powersetCard j, N E
  20*G 1 ≤ 21*m → m + 24*G 4 ≤ 24*G 3

lemma integral_minorant (k : ℕ) :
    let d := (k : ℤ)
    let t := d*(d-1)*(d-2)*(7-d)
    36*d - 12*d^2 + t ≤ if k = 0 then 0 else 24 := by
  intro d t
  have hh : (0:ℤ) ≤ d := Int.natCast_nonneg _
  have hprod : 0 ≤ (d-1)*(d-2)*(d-3)*(d-4) := by
    by_cases h : d ≤ 4
    · have hk : k ≤ 4 := by unfold d at h; omega
      unfold d
      interval_cases k <;> norm_num
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
  split
  · rename_i he; simp [he,t,d]
  · unfold t
    linarith only [hprod]

lemma four_moments {m a b c : ℤ} (hm : 0 < m)
    (hlo : 4*m ≤ 5*a)
    (hvar : 20*(m*b-a^2) ≤ 21*m*a)
    (ht : 20*a ≤ 21*m → m ≤ c)
    (hs : 2*a^2 < m*b) (hn : 36*a - 12*b + c < 12*m) : False := by
  have hp : 0 < a := by omega
  have he : 20*a ≤ 21*m := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hvar,hs]
  have sq := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr he)
  have g := mul_lt_mul_of_pos_left hn hm
  have f := mul_le_mul_of_nonneg_left (ht he) hm.le
  have l := mul_le_mul_of_nonneg_left hlo hm.le
  have u := mul_le_mul_of_nonneg_left he hm.le
  linarith only [g,hvar,sq,f,l,u,sq_nonneg m]

lemma choose_id (k : ℕ) :
    (k:ℤ)^2 = k + 2*(k.choose 2:ℤ) ∧
    (k:ℤ)*((k:ℤ)-1)*((k:ℤ)-2)*(7-(k:ℤ)) = 24*((k.choose 3:ℤ)-(k.choose 4:ℤ)) := by
  rcases lt_or_ge k 4 with h|h
  · interval_cases k <;> decide +kernel
  have id (j : ℕ) :
      (k.descFactorial j : ℤ) = (Nat.factorial j : ℤ)*(k.choose j:ℤ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k j
  have h2 := id 2
  have h3 := id 3
  have h4 := id 4
  norm_num [Nat.descFactorial_succ,Nat.factorial,Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_sub (show 2 ≤ k by omega),Nat.cast_sub (show 3 ≤ k by omega)] at h2 h3 h4
  constructor <;> linarith only [h2,h3,h4]

lemma choose_aggregate (D : ℕ → ℕ) (m : ℕ) :
    let M := fun j => ∑ x ∈ range m, (D x).choose j
    (∑ x ∈ range m, D x^2 : ℕ) = M 1 + 2*M 2 ∧
      (∑ x ∈ range m, (D x:ℤ)*((D x:ℤ)-1)*((D x:ℤ)-2)*(7-(D x:ℤ))) =
        24*((M 3:ℤ)-(M 4:ℤ)) := by
  intro M
  constructor
  · unfold M
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.choose_one_right]
    exact_mod_cast (choose_id (D i)).1
  · unfold M
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => (choose_id (D i)).2

lemma support_estimate {S : Finset ℕ} (W : ℕ → ℕ) :
    (∑ x ∈ S, W x)^2 ≤ (S.filter (fun x => 0 < W x)).card * ∑ x ∈ S, W x^2 := by
  let J := S.filter (fun x => 0 < W x)
  have he : (∑ x ∈ S, W x) = ∑ x ∈ J, W x :=
    (sum_filter_of_ne (fun x _ hx => Nat.pos_of_ne_zero hx)).symm
  rw [he]
  have h := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℕ)) W
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one] at h
  apply h.trans
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))

lemma support_four (D : ℕ → ℕ) (m : ℕ) :
    let J := (range m).filter (fun i => 0 < D i)
    let M := fun k => ∑ i ∈ range m, (D i).choose k
    2*J.card < m →
    4*m ≤ 5*M 1 →
    40*m*M 2 ≤ 20*(M 1)^2 + m*M 1 →
    (20*M 1 ≤ 21*m → m + 24*M 4 ≤ 24*M 3) → False := by
  intro J M hj hm hv ht
  let a := ∑ i ∈ range m, D i
  let b := ∑ i ∈ range m, D i^2
  have eq1 : M 1 = a := by simp [M,a]
  rw [eq1] at hm hv ht
  have eq2 : b = a+2*M 2 := by
    rw [← eq1]
    exact (choose_aggregate D m).1
  have hpos : 0 < b := by omega
  have hcs : a^2 ≤ J.card*b := support_estimate D
  have hs : (2:ℤ)*(a:ℤ)^2 < (m:ℤ)*b := by
    exact_mod_cast (show 2*a^2 < m*b by linarith only [Nat.mul_lt_mul_of_pos_right hj hpos,hcs])
  let c := 24*((M 3:ℤ)-(M 4:ℤ))
  have hminor : 36*(a:ℤ)-12*(b:ℤ)+c ≤ 24*(J.card:ℤ) := by
    have pt (i : ℕ) (_ : i ∈ range m) :
        36*(D i:ℤ)-12*(D i:ℤ)^2+(D i:ℤ)*((D i:ℤ)-1)*((D i:ℤ)-2)*(7-(D i:ℤ)) ≤
        if 0 < D i then 24 else 0 := by
      have hk := integral_minorant (D i)
      by_cases hx : D i = 0
      · simp [hx]
      · simpa only [if_neg hx, if_pos (Nat.pos_of_ne_zero hx)] using hk
    have h := sum_le_sum pt
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,(choose_aggregate D m).2,
      ← sum_filter,sum_const,nsmul_eq_mul] at h
    rw [mul_comm 24 (J.card:ℤ)]
    unfold a b c J M
    rw [Nat.cast_sum,Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact h
  have hh : 36*(a:ℤ)-12*(b:ℤ)+c < 12*(m:ℤ) := by omega
  have hbound : (20:ℤ)*((m:ℤ)*(b:ℤ)-(a:ℤ)^2) ≤ 21*(m:ℤ)*a := by
    have hv' : 40*(m:ℤ)*(M 2:ℤ) ≤ 20*(a:ℤ)^2 + (m:ℤ)*a := by exact_mod_cast hv
    rw [eq2,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hv']
  exact four_moments (by omega) (by omega) hbound (fun he => by
    have := ht (by omega)
    unfold c
    omega) hs hh

lemma card_prime_pos (m : ℕ) :
    ((Icc 1 m).filter fun x => (x^2-x+m).Prime).card =
      Nat.count (fun i => (i*(i+1)+m).Prime) m := by
  have he : Icc 1 m = Ico 1 (m+1) := by ext; simp
  rw [he,card_filter,sum_Ico_eq_sum_range, Nat.count_eq_card_filter_range,
    card_filter, show m+1-1=m by omega]
  apply sum_congr rfl
  intro i _
  have h : (1+i)^2-(1+i)+m = i*(i+1)+m := by
    rw [Nat.sub_eq_of_eq_add (show (1+i)^2 = i*(i+1)+(1+i) by ring)]
  simp only [h]

lemma count_period (p : ℕ → Prop) [DecidablePred p] (d : ℕ)
    (hp : ∀ i, p (d+i) ↔ p i) (k t : ℕ) :
    Nat.count p (d*k+t) = k*Nat.count p d + Nat.count p t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm (d*k) d, add_assoc,Nat.count_add]
    have he : Nat.count (fun n => p (d+n)) (d*k+t) = Nat.count p (d*k+t) :=
      le_antisymm (Nat.count_mono_left fun i _ => (hp i).mp)
        (Nat.count_mono_left fun i _ => (hp i).mpr)
    rw [he,ih,Nat.succ_mul]
    omega

lemma local_profile {m d : ℕ} (h : T m) (hd : 0 < d) (hdm : d < m) :
    let p := fun i : ℕ => Nat.gcd (i*(i+1)+m%d) d = 1
    m < 2*((m/d)*Nat.count p d + Nat.count p (m%d)) := by
  intro p
  have ht : m < 2*Nat.count (fun i => (i*(i+1)+m).Prime) m := by
    simpa only [card_prime_pos] using h.2
  have hp (i : ℕ) : p (d+i) ↔ p i := by
    have h1 : d+i ≡ i [MOD d] := Nat.add_modEq_left
    have h2 : (d+i)*(d+i+1)+m%d ≡ i*(i+1)+m%d [MOD d] :=
      (h1.mul (h1.add (Nat.ModEq.refl _))).add (Nat.ModEq.refl _)
    unfold p
    rw [h2.gcd_eq]
  have hmono : Nat.count (fun i => (i*(i+1)+m).Prime) m ≤ Nat.count p m := by
    apply Nat.count_mono_left
    intro i _ hi
    have e : i*(i+1)+m%d ≡ i*(i+1)+m [MOD d] :=
      (Nat.ModEq.refl _).add (Nat.mod_modEq _ _)
    unfold p
    rw [e.gcd_eq,← Nat.coprime_iff_gcd_eq_one,hi.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hd (by omega)
  have C := count_period p d hp (m/d) (m%d)
  rw [Nat.div_add_mod] at C
  rw [← C]
  exact ht.trans_le (Nat.mul_le_mul_left 2 hmono)

lemma modular_moments (m : ℕ) :
  let P := Nat.primesLE (m-1)
  let L := fun E : Finset ℕ => ∏ p ∈ E, p
  let hit := fun (E : Finset ℕ) (x : ℕ) => ∀ p ∈ E, p ∣ x*(x+1)+m
  let N := fun E => m / L E * Nat.count (hit E) (L E) + Nat.count (hit E) (m % L E)
  let G := fun j => ∑ E ∈ P.powersetCard j, N E
  let D := fun x : ℕ => (P.filter fun p => p ∣ x*(x+1)+m).card
  ∀ j, G j = ∑ x ∈ range m, (D x).choose j := by
  intro P L hit N G D j
  have full (E : Finset ℕ) : N E = ∑ x ∈ range m, if hit E x then 1 else 0 := by
    have hp (x : ℕ) : hit E (L E + x) ↔ hit E x := by
      have e (p : ℕ) (h : p ∈ E) :
          p ∣ (L E+x)*(L E+x+1)+m ↔ p ∣ x*(x+1)+m := by
        have he : L E+x ≡ x [MOD L E] := Nat.add_modEq_left
        have eq : (L E+x)*(L E+x+1)+m ≡ x*(x+1)+m [MOD L E] :=
          (he.mul (he.add (Nat.ModEq.refl _))).add (Nat.ModEq.refl _)
        exact eq.dvd_iff (dvd_prod_of_mem (fun i => i) h)
      exact ⟨fun h p hp => (e p hp).mp (h p hp),fun h p hp => (e p hp).mpr (h p hp)⟩
    have c := count_period (hit E) (L E) hp (m/L E) (m%L E)
    rw [Nat.div_add_mod,Nat.count_eq_card_filter_range (hit E) m,card_filter] at c
    exact c.symm
  unfold G
  simp_rw [full]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have eq : (P.powersetCard j).filter (fun E => hit E x) =
      (P.filter fun p => p ∣ x*(x+1)+m).powersetCard j := by
    ext E
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    exact ⟨fun ⟨⟨hP,hj⟩,hh⟩ => ⟨fun p hp => mem_filter.mpr ⟨hP hp,hh p hp⟩,hj⟩,
      fun ⟨h,hj⟩ => ⟨⟨fun _ hp => (mem_filter.mp (h hp)).1,hj⟩,fun _ hp => (mem_filter.mp (h hp)).2⟩⟩
  rw [← card_filter,eq,card_powersetCard]

lemma root_support {m : ℕ} (h : T m) :
    let P := Nat.primesLE (m-1)
    let D := fun x : ℕ => (P.filter fun p => p ∣ x*(x+1)+m).card
    2*((range m).filter (fun x => 0 < D x)).card < m := by
  intro P D
  let good := fun x : ℕ => (x*(x+1)+m).Prime
  have hn : m < 2*((range m).filter good).card := by
    simpa only [card_prime_pos,Nat.count_eq_card_filter_range] using h.2
  have hs : (range m).filter (fun x => 0 < D x) ⊆
      (range m).filter (fun x => ¬ good x) := by
    intro i hi
    obtain ⟨hi,hpos⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    intro he
    obtain ⟨p,hp⟩ := card_pos.mp hpos
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hp,pr⟩ := Nat.mem_primesLE.mp hp
    have hlt : p < i*(i+1)+m := by have := h.1; omega
    exact pr.ne_one ((Nat.prime_def_lt.mp he).2 p hlt hdiv)
  have hc := card_le_card hs
  have eq := card_filter_add_card_filter_not (s:=range m) good
  rw [card_range] at eq
  omega

lemma local_exclude {m d : ℕ} (h : T m) (hd : 0 < d) (hdm : d < m) :
    let p := fun i : ℕ => Nat.gcd (i*(i+1)+m%d) d = 1
    2*Nat.count p d ≤ d → 2*(Nat.count p d + Nat.count p (m%d)) ≤ d+m%d → False := by
  intro p ha hb
  have hl : 1 ≤ m/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have ht : m < 2*((m/d)*Nat.count p d + Nat.count p (m%d)) := local_profile h hd hdm
  have hc := Nat.mul_le_mul_left (m/d-1) ha
  have hu : m/d = (m/d-1)+1 := by omega
  have eq := Nat.div_add_mod m d
  rw [hu] at ht eq
  linarith only [ht,eq,hb,hc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma screen210 (m : ℕ) (hm : 210 < m) (h : T m) :
    m % 210 ∈ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] := by
  have H : ∀ t : Fin 210,
      let p := fun i : ℕ => Nat.gcd (i*(i+1)+t.val) 210 = 1
      t.val ∈ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] ∨
      (2*Nat.count p 210 ≤ 210 ∧ 2*(Nat.count p 210 + Nat.count p t.val) ≤ 210+t.val) := by
    decide +kernel
  rcases H ⟨m%210, Nat.mod_lt _ (by decide)⟩ with he|⟨ha,hb⟩
  · exact he
  · exact (local_exclude h (by decide) hm ha hb).elim

lemma factorial_test {m n : ℕ} (hm : T m) (hn : n < m) :
    m < 2*Nat.count (fun i => Nat.gcd (i*(i+1)+m) (Nat.factorial n) = 1) m := by
  have h : m < 2*Nat.count (fun i => (i*(i+1)+m).Prime) m := by
    simpa only [card_prime_pos] using hm.2
  apply h.trans_le
  apply Nat.mul_le_mul_left
  apply Nat.count_mono_left
  intro i _ hi
  exact hi.coprime_factorial_of_lt (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
lemma small_cases {m : ℕ} (hm : T m) (hl : m ≤ 377) :
    m ∈ ([3,5,7,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ) := by
  have h : ∀ t : Fin 378,
     t.val ≤ 2 ∨ t.val ∈ ([3,5,7,11,17,41,47,59,67,101,107,161,221,227,347,377] : List ℕ) ∨
      2*Nat.count (fun i => Nat.gcd (i*(i+1)+t.val) (Nat.factorial (t.val-1)) = 1) t.val ≤
        t.val := by
    decide +kernel
  rcases h ⟨m,by omega⟩ with he|he|he
  · change m ≤ 2 at he
    have hpos := hm.1
    have h1 : ¬ T 1 := by unfold T; decide +kernel
    have h2 : ¬ T 2 := by unfold T; decide +kernel
    interval_cases m <;> contradiction
  · exact he
  · exact ((factorial_test hm (show m-1 < m by have := hm.1; omega)).not_ge he).elim

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
lemma middle_cases {m : ℕ} (h : T m) (hl : 377 < m) (hu : m < 1000) : False := by
  have C : ∀ t : Fin 1000,
      t.val ≤ 377 ∨ t.val%210 ∉ [11,17,23,29,31,37,41,47,53,59,65,67,71,77,83,89,95,97,101,107,109,119,121,125,131,137,139,143,149,151,157,161,167,179,181,185,191,197,199,209] ∨
      2*Nat.count (fun i => Nat.gcd (i*(i+1)+t.val) (Nat.factorial 377) = 1) t.val ≤
        t.val := by
    decide +kernel
  rcases C ⟨m,hu⟩ with he|he|he
  · exact hl.not_ge he
  · exact he (screen210 m (by omega) h)
  · exact (factorial_test h hl).not_ge he

theorem main : H1 → H2 → H3 → OMA.R_oeis_a356751_R1.H1 := by
  intro h1 h2 h3 m hm
  change T m at hm
  rcases le_or_gt m 377 with hl|hl
  · have h := small_cases hm hl
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil,
      or_false] using h
  rcases lt_or_ge m 1000 with h|h
  · exact (middle_cases hm hl h).elim
  have hres := screen210 m (by omega) hm
  let P := Nat.primesLE (m-1)
  let L := fun E : Finset ℕ => ∏ p ∈ E, p
  let hit := fun (E : Finset ℕ) (x : ℕ) => ∀ p ∈ E, p ∣ x*(x+1)+m
  let N := fun E => m / L E * Nat.count (hit E) (L E) + Nat.count (hit E) (m % L E)
  let G := fun j => ∑ E ∈ P.powersetCard j, N E
  let D := fun x : ℕ => (P.filter fun p => p ∣ x*(x+1)+m).card
  have lo : 4*m ≤ 5*G 1 := h1 m h hres
  have upper : 40*m*G 2 ≤ 20*(G 1)^2 + m*G 1 := h2 m h hres
  have higher : 20*G 1 ≤ 21*m → m + 24*G 4 ≤ 24*G 3 := h3 m h hres
  have eq (j : ℕ) : G j = ∑ x ∈ range m, (D x).choose j := modular_moments m j
  simp_rw [eq] at lo upper higher
  exact (support_four D m (root_support hm) lo upper higher).elim

end OMA.R_oeis_a356751_R1_H1_R1
