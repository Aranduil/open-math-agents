import OMAReductions.R_oeis_a086818_R1

/-!
# A086818: the four-digit window and simultaneous prime squares
Source: https://oeis.org/A086818
-- Credit: @kumagi

The suffix calculation extends @perturbedmuffin's #130313. There are
only five possible squarefree binary predecessors in the enlarged
window. Neither of the two new ones can be preempted by a competitor
in the first eleven positions. The converse below makes the window test
necessary as well as sufficient together with the longer tail.

Both hypotheses are open. The five excluded squarefree witnesses can
indeed all fail along an explicit infinite progression. Already H1 would
force 59 different prime squares at once in the four-digit window.
Theorem arbitrarily_far shows how to make their primes exceed any
prescribed bound, with the possible exception of primes satisfying
the base-10 Wieferich congruence.
-/

namespace OMA.R_oeis_a086818_R1_H2_R1

private theorem binary_length (digits : List ℕ) (binary : ∀ digit ∈ digits, digit = 0 ∨ digit = 1) :
    digits.length = digits.count 0 + digits.count 1 := by
  induction digits with
  | nil => simp
  | cons first rest induction =>
    have length_rest := induction fun digit member => binary digit (List.mem_cons_of_mem _ member)
    rcases binary first (by simp) with zero | one <;> subst first <;>
      simp <;> omega

private theorem digits_pow_add_four {r t : ℕ} (hr : 4 ≤ r) (ht : t < 10000) :
    Nat.digits 10 (10 ^ r + t) = [t % 10, t / 10 % 10, t / 100 % 10, t / 1000] ++
      List.replicate (r - 4) 0 ++ [1] := by
  let ds := [t % 10, t / 10 % 10, t / 100 % 10, t / 1000] ++ List.replicate (r - 4) 0 ++ [1]
  have hd : Nat.ofDigits 10 ds = 10 ^ r + t := by
    change Nat.ofDigits 10 (([t % 10, t / 10 % 10, t / 100 % 10, t / 1000] ++
      List.replicate (r - 4) 0) ++ [1]) = 10 ^ r + t
    rw [Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
      Nat.ofDigits_singleton, mul_one]
    rw [show 4 + (r - 4) = r by omega]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
    omega
  rw [← hd]
  apply Nat.digits_ofDigits _ (by decide)
  · intro d hm
    change d ∈ [t % 10, t / 10 % 10, t / 100 % 10, t / 1000] ++ List.replicate (r - 4) 0 ++ [1] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl <;> omega
      · have hzero := List.eq_of_mem_replicate hm
        omega
    · simp at hm
      omega
  · intro hne
    simp [ds]


lemma counts {r t : ℕ} (hr : 4 ≤ r) (ht : t < 10000) :
    (Nat.digits 10 (10^r+t)).count 0 =
      [t%10,t/10%10,t/100%10,t/1000].count 0 + (r-4) ∧
    (Nat.digits 10 (10^r+t)).count 1 =
      [t%10,t/10%10,t/100%10,t/1000].count 1 + 1 ∧
    (Nat.digits 10 (10^r+t)).length = r+1 := by
  rw [digits_pow_add_four hr ht]
  simp only [List.count_append, List.length_append]
  simp [List.count_replicate]
  omega

lemma shape {r t : ℕ} (hr : 4 ≤ r) (ht : t < 10000)
    (hc : (Nat.digits 10 (10^r+t)).count 1 = 3)
    (hb : ∀ d ∈ Nat.digits 10 (10^r+t), d = 0 ∨ d = 1) :
    t = 11 ∨ t = 101 ∨ t = 110 ∨ t = 1001 ∨ t = 1010 ∨ t = 1100 := by
  rw [(counts hr ht).2.1] at hc
  rw [digits_pow_add_four hr ht] at hb
  have h₀ := hb (t%10) (by simp)
  have h₁ := hb (t/10%10) (by simp)
  have h₂ := hb (t/100%10) (by simp)
  have h₃ := hb (t/1000) (by simp)
  rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁ <;>
    rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    simp [h₀,h₁,h₂,h₃] at hc <;> omega

lemma candidate {r t : ℕ} (hr : 4 ≤ r) (ht : t = 1001 ∨ t = 1010) :
    (Nat.digits 10 (10^r+t)).count 1 = 3 ∧
    (∀ d ∈ Nat.digits 10 (10^r+t), d = 0 ∨ d = 1) ∧
    (Nat.digits 10 (10^r+t)).count 0 = r-2 := by
  rw [digits_pow_add_four hr (by omega)]
  rcases ht with rfl|rfl <;> norm_num [List.count_replicate] <;> grind

lemma start {t : ℕ} (h : 1000 ≤ t) (z : [t%10,t/10%10,t/100%10,t/1000].count 0 = 1) :
    1010 < t := by
  by_contra! ht
  interval_cases t <;> revert z <;> decide

/-- The four-digit window. The suffix has one zero and at least two ones. -/
def H1 : Prop := ∀ r : ℕ, 4 ≤ r →
    ¬ Squarefree (10^r+11) → ¬ Squarefree (10^r+101) → ¬ Squarefree (10^r+110) →
    ¬ Squarefree (10^r+1001) → ¬ Squarefree (10^r+1010) →
    ∀ t : ℕ, 1000 ≤ t → t < 10000 →
    [t%10,t/10%10,t/100%10,t/1000].count 0 = 1 →
    2 ≤ [t%10,t/10%10,t/100%10,t/1000].count 1 →
    ¬ Squarefree (10^r+t)

/-- Only competitors above the window, after all five predecessors fail. -/
def H2 : Prop := ∀ v : ℕ,
    let r := (Nat.digits 10 v).count 0 + 3
    10^r + 10000 ≤ v → Squarefree v → 3 ≤ (Nat.digits 10 v).count 1 →
    (¬ ((Nat.digits 10 v).count 1 = 3 ∧ ∀ d ∈ Nat.digits 10 v, d = 0 ∨ d = 1)) →
    ¬ Squarefree (10^r+11) → ¬ Squarefree (10^r+101) → ¬ Squarefree (10^r+110) →
    ¬ Squarefree (10^r+1001) → ¬ Squarefree (10^r+1010) →
    ∃ w < v, Squarefree w ∧ (Nat.digits 10 w).count 1 = 3 ∧
      (∀ d ∈ Nat.digits 10 w, d = 0 ∨ d = 1) ∧
      (Nat.digits 10 v).count 0 < (Nat.digits 10 w).count 0

theorem main : H1 → H2 → OMA.R_oeis_a086818_R1.H2 := by
  intro window tail v r hv sf h1 bad h11 h101 h110
  have hr : 4 ≤ r := by
    have hr3 : 3 ≤ r := by unfold r; omega
    by_contra! h
    rw [show r = 3 by omega] at h11
    exact h11 (Nat.squarefree_iff_minSqFac.mpr (by decide +kernel))
  have z : (Nat.digits 10 v).count 0 + 3 = r := rfl
  let t := v - 10^r
  have ht : 1000 ≤ t := by unfold t;omega
  have eq : 10^r+t = v := by unfold t;omega
  have lt : 1010 < t := by
    by_contra! h
    have h0 := (counts hr (show t < 10000 by omega)).1
    rw [eq] at h0
    exact (not_lt_of_ge h) (start ht (by omega))
  have use_w (b : ℕ) (hb : b = 1001 ∨ b = 1010) (hs : Squarefree (10^r+b)) :
      ∃ w < v, Squarefree w ∧ (Nat.digits 10 w).count 1 = 3 ∧
        (∀ d ∈ Nat.digits 10 w, d = 0 ∨ d = 1) ∧
        (Nat.digits 10 v).count 0 < (Nat.digits 10 w).count 0 := by
    obtain ⟨a,b',c⟩ := candidate hr hb
    exact ⟨_,by omega,hs,a,b',by omega⟩
  by_cases u : Squarefree (10^r+1001)
  · exact use_w 1001 (.inl rfl) u
  by_cases w : Squarefree (10^r+1010)
  · exact use_w 1010 (.inr rfl) w
  by_cases h : t < 10000
  · obtain ⟨h0,ho,_⟩ := counts hr h
    rw [eq] at h0 ho
    exact (window r hr h11 h101 h110 u w t ht h (by omega) (by omega) (eq.symm ▸ sf)).elim
  exact tail v (show 10^r+10000 ≤ v by omega) sf h1 bad h11 h101 h110 u w

theorem necessary (orig : OMA.R_oeis_a086818_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro r hr h11 h101 h110 h1001 h1010 t ht hlt h0 h1 sf
    obtain ⟨cz,co,len⟩ := counts hr hlt
    have he : (Nat.digits 10 (10^r+t)).count 0 + 3 = r := by omega
    have bad : ¬ ((Nat.digits 10 (10^r+t)).count 1 = 3 ∧
        ∀ d ∈ Nat.digits 10 (10^r+t), d = 0 ∨ d = 1) := by
      rintro ⟨h,hb⟩
      have := binary_length _ hb
      omega
    have get := orig (10^r+t)
    dsimp only at get
    rw [he] at get
    obtain ⟨w,hw,hs,hc,hb,hz⟩ := get (by omega) sf (by omega) bad h11 h101 h110
    have hwlen := binary_length _ hb
    have hwlo : 10^r ≤ w := (Nat.lt_digits_length_iff (show 1 < 10 by decide) w).mp (by omega)
    let q := w-10^r
    have eq : w = 10^r+q := by unfold q;omega
    have hq : q < 10000 := by omega
    rw [eq] at hc hb hs
    rcases shape hr hq hc hb with h|h|h|h|h|h
    · exact h11 (h ▸ hs)
    · exact h101 (h ▸ hs)
    · exact h110 (h ▸ hs)
    · exact h1001 (h ▸ hs)
    · exact h1010 (h ▸ hs)
    · rw [h] at hs
      apply Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
      exact dvd_add ((show 2*2 ∣ (10:ℕ)^2 by decide).trans (pow_dvd_pow _ (by omega : 2 ≤ r))) (by decide)
  · intro v r hv sf h1 bad h11 h101 h110 _ _
    exact orig v (show 10^r+1000 ≤ v by omega) sf h1 bad h11 h101 h110

/- The repeated-squaring lemma is from @Deldor14, PR #248780,
   reductions/oeis-a086818.R1.H1.R1.lean. The progression and the
   four-digit certificates below are new. -/
private theorem fastPow_spec (p a t e : ℕ) (bound : e < 2^t) :
    ((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a t e : ZMod p) = (a:ZMod p)^e := by
  induction t generalizing e with
  | zero =>
    have : e=0 := by simpa using bound
    subst e
    simp [ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at bound
    have low : e/2 < 2^t := by omega
    have half := ih (e/2) low
    change ((((if e%2=0 then 1 else a)*((fun (p a w : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % p) (fun _ previous e => ((if e % 2 = 0 then 1 else a) * (previous (e / 2)) ^ 2) % p) w) p a t (e/2))^2)%p : ℕ) : ZMod p)=_
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,half]
    by_cases even : e%2=0
    · simp only [if_pos even,Nat.cast_one,one_mul,← pow_mul]
      congr 1
      omega
    · simp only [if_neg even]
      calc (a:ZMod p)*(a^(e/2))^2 = (a:ZMod p)^(e/2*2+1) := by
             rw [pow_succ _ (e/2*2),pow_mul]; ring
           _ = _ := by congr 1; omega

private lemma periodic {M A L R : ℕ}
    (hbase : ((10:ℕ):ZMod M)^A = R) (hstep : ((10:ℕ):ZMod M)^(A+L) = R) (k : ℕ) :
    10^(A+L*k) ≡ R [MOD M] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  rw [pow_add] at hstep
  rw [hbase] at hstep
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_add,ih,hstep]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma residues (k : ℕ) :
    10^(1243230502+191613318237639828443368166866230897709350795661155869854843816274437911609806626270003200000*k) ≡
      2339698276816173417228670731369487568542289677093312008259716918582371816680960000
      [MOD 4860930722171905152948289883363115720809877919978731208913601773527589930826240000] := by
  apply periodic
  · rw [← fastPow_spec 4860930722171905152948289883363115720809877919978731208913601773527589930826240000 10 31 1243230502 (by decide +kernel)]
    apply congrArg (fun n : ℕ => (n : ZMod 4860930722171905152948289883363115720809877919978731208913601773527589930826240000))
    decide +kernel
  · rw [← fastPow_spec 4860930722171905152948289883363115720809877919978731208913601773527589930826240000 10 320 (1243230502+191613318237639828443368166866230897709350795661155869854843816274437911609806626270003200000) (by decide +kernel)]
    apply congrArg (fun n : ℕ => (n : ZMod 4860930722171905152948289883363115720809877919978731208913601773527589930826240000))
    decide +kernel

lemma five {n M R : ℕ} (e : n ≡ R [MOD M]) {p t : ℕ} (hp : Nat.Prime p)
    (hm : p*p ∣ M) (hs : p*p ∣ R+t) : ¬ Squarefree (n+t) := by
  intro h
  exact Nat.squarefree_iff_prime_squarefree.mp h p hp
    (((e.add_right t).dvd_iff hm).mpr hs)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
lemma offset_check :
    let S : List ℕ := [1011, 1013, 1014, 1015, 1017, 1018, 1019, 1021, 1031, 1041, 1051, 1071,
        1081, 1091, 1101, 1102, 1103, 1105, 1107, 1109, 1110, 1130, 1170, 1190,
        1201, 1210, 1301, 1310, 1401, 1410, 1501, 1510, 1701, 1710, 1801, 1810,
        1901, 1910, 2011, 2101, 2110, 3011, 3101, 3110, 4011, 4101, 4110, 5011,
        5101, 5110, 7011, 7101, 7110, 8011, 8101, 8110, 9011, 9101, 9110]
    S.toFinset.card = 59 ∧
      S.all (fun t => decide (1000 ≤ t ∧ t < 10000 ∧
        [t%10,t/10%10,t/100%10,t/1000].count 0 = 1 ∧
        2 ≤ [t%10,t/10%10,t/100%10,t/1000].count 1) &&
        (List.range 98).all (fun p => decide (p < 2) ||
          decide (¬ p*p ∣ 2339698276816173417228670731369487568542289677093312008259716918582371816680960000 + t))) = true := by
  decide +kernel

lemma large_divisors {n : ℕ} (T : Finset ℕ)
    (hu : ∀ t ∈ T, t < 10000)
    (hu' : ∀ t ∈ T, 1000 ≤ t)
    (hf : ∀ t ∈ T, ¬ Squarefree (n+t))
    (hs : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p < 98 → ¬ p*p ∣ n+t) :
    ∃ P : Finset ℕ, P.card = T.card ∧
      ∀ p ∈ P, p.Prime ∧ 98 ≤ p ∧ ∃ t ∈ T, p*p ∣ n+t := by
  have ex (t : ℕ) (ht : t ∈ T) : ∃ p : ℕ, p.Prime ∧ 98 ≤ p ∧ p*p ∣ n+t := by
    have fail := hf t ht
    rw [Nat.squarefree_iff_prime_squarefree] at fail
    push Not at fail
    obtain ⟨p,hp,hd⟩ := fail
    exact ⟨p,hp,le_of_not_gt fun h => hs t ht p hp h hd,hd⟩
  choose! g hg using ex
  have inj : Set.InjOn g (T : Set ℕ) := by
    intro x hx y hy eq
    obtain ⟨_,ge,dx⟩ := hg x hx
    have dy := (hg y hy).2.2
    rw [← eq] at dy
    have bd : 9000 < g x * g x := by nlinarith
    have ax := hu x hx
    have ay := hu y hy
    have bx := hu' x hx
    have by' := hu' y hy
    rcases lt_trichotomy x y with h|h|h
    · have d := Nat.dvd_sub dy dx
      have := Nat.le_of_dvd (by omega : 0 < n+y-(n+x)) d
      omega
    · exact h
    · have d := Nat.dvd_sub dx dy
      have := Nat.le_of_dvd (by omega : 0 < n+x-(n+y)) d
      omega
  refine ⟨T.image g, Finset.card_image_of_injOn inj, ?_⟩
  intro p hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(hg t ht).1,(hg t ht).2.1,t,ht,(hg t ht).2.2⟩

/- In particular the four-digit screen cannot be dismissed as vacuous.
The four-digit window test H1 implies a simultaneous lower bound of 59 *distinct*
large prime squares at every exponent in this progression. -/
set_option maxHeartbeats 2000000 in
theorem forced_squares (orig : H1) (k : ℕ) :
    let r := 1243230502 + 191613318237639828443368166866230897709350795661155869854843816274437911609806626270003200000*k
    ∃ P : Finset ℕ, P.card = 59 ∧
      ∀ p ∈ P, p.Prime ∧ 98 ≤ p ∧ ∃ t ∈ ([1011, 1013, 1014, 1015, 1017, 1018, 1019, 1021, 1031, 1041, 1051, 1071,
        1081, 1091, 1101, 1102, 1103, 1105, 1107, 1109, 1110, 1130, 1170, 1190,
        1201, 1210, 1301, 1310, 1401, 1410, 1501, 1510, 1701, 1710, 1801, 1810,
        1901, 1910, 2011, 2101, 2110, 3011, 3101, 3110, 4011, 4101, 4110, 5011,
        5101, 5110, 7011, 7101, 7110, 8011, 8101, 8110, 9011, 9101, 9110] : List ℕ).toFinset,
        1000 ≤ t ∧ t < 10000 ∧
        [t%10,t/10%10,t/100%10,t/1000].count 0 = 1 ∧
        2 ≤ [t%10,t/10%10,t/100%10,t/1000].count 1 ∧ p*p ∣ 10^r+t := by
  intro r
  let R : ℕ := 2339698276816173417228670731369487568542289677093312008259716918582371816680960000
  let M : ℕ := 4860930722171905152948289883363115720809877919978731208913601773527589930826240000
  have e : 10^r ≡ R [MOD M] := residues k
  have check : ∀ t ∈ ([1011, 1013, 1014, 1015, 1017, 1018, 1019, 1021, 1031, 1041, 1051, 1071,
        1081, 1091, 1101, 1102, 1103, 1105, 1107, 1109, 1110, 1130, 1170, 1190,
        1201, 1210, 1301, 1310, 1401, 1410, 1501, 1510, 1701, 1710, 1801, 1810,
        1901, 1910, 2011, 2101, 2110, 3011, 3101, 3110, 4011, 4101, 4110, 5011,
        5101, 5110, 7011, 7101, 7110, 8011, 8101, 8110, 9011, 9101, 9110] : List ℕ).toFinset,
      (1000 ≤ t ∧ t < 10000 ∧ [t%10,t/10%10,t/100%10,t/1000].count 0 = 1 ∧
        2 ≤ [t%10,t/10%10,t/100%10,t/1000].count 1) ∧
      ∀ p : ℕ, p.Prime → p < 98 → ¬ p*p ∣ 10^r+t := by
    intro t ht
    have h := List.all_eq_true.mp offset_check.2 t (List.mem_toFinset.mp ht)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨h.1,?_⟩
    intro p hp hlt
    have hm : p*p ∣ M := by
      have table : (List.range 98).all (fun q => decide (q < 2) || decide (q*q ∣ M)) = true := by
        unfold M
        decide +kernel
      have hh := List.all_eq_true.mp table p (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
      exact hh.resolve_left (not_lt_of_ge hp.two_le)
    have hh := List.all_eq_true.mp h.2 p (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
    exact fun hd => (hh.resolve_left (not_lt_of_ge hp.two_le)) (((e.add_right t).dvd_iff hm).mp hd)
  have test := orig r (by unfold r; omega)
    (five (t := 11) e (by decide : Nat.Prime 31) (by unfold M; decide +kernel) (by unfold R; decide +kernel))
    (five (t := 101) e (by decide : Nat.Prime 13) (by unfold M; decide +kernel) (by unfold R; decide +kernel))
    (five (t := 110) e (by decide : Nat.Prime 17) (by unfold M; decide +kernel) (by unfold R; decide +kernel))
    (five (t := 1001) e (by decide : Nat.Prime 19) (by unfold M; decide +kernel) (by unfold R; decide +kernel))
    (five (t := 1010) e (by decide : Nat.Prime 23) (by unfold M; decide +kernel) (by unfold R; decide +kernel))
  obtain ⟨P,hP,hq⟩ := large_divisors (n := 10^r) _
    (fun t h => (check t h).1.2.1) (fun t h => (check t h).1.1)
    (fun t h => test t (check t h).1.1 (check t h).1.2.1 (check t h).1.2.2.1
      (check t h).1.2.2.2) (fun t h => (check t h).2)
  refine ⟨P,hP.trans offset_check.1,?_⟩
  intro p hp
  obtain ⟨pr,b,t,ht,hd⟩ := hq p hp
  obtain ⟨l,u,z,o⟩ := (check t ht).1
  exact ⟨pr,b,t,ht,l,u,z,o,hd⟩

/- Changing the exponent in a progression can eliminate every specified
finite set of primes above 97 except those satisfying the base-10
Wieferich congruence. At a new prime p, the step is chosen to preserve
all previous exclusions. The p lifts are distinct, so fewer than p
suffixes cannot use them all. -/

lemma prime_period {p : ℕ} (hp : p.Prime) (h : 98 ≤ p) :
    (10 : ZMod (p*p))^((p-1)*p) = 1 := by
  have co : Nat.Coprime p 10 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (show 10 < p by omega).not_ge (Nat.le_of_dvd (by decide) hd)
  have tot := Nat.ModEq.pow_totient (co.symm.pow_right 2)
  rw [Nat.totient_prime_pow_succ hp 1,pow_one, mul_comm p (p-1),sq] at tot
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr tot
  push_cast at hh
  exact hh

lemma lift_one {p : ℕ} (hp : p.Prime) (h : 98 ≤ p)
    (hn : (10 : ZMod (p*p))^(p-1) ≠ 1)
    (r : ℕ) (T : Finset ℕ) (size : T.card < 98) :
    ∃ j < p, ∀ t ∈ T, ¬ p*p ∣ 10^(r + (p-1)*(p-1).factorial^2*j)+t := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x := (10 : ZMod (p*p))^(p-1)
  have hx : orderOf x = p := orderOf_eq_prime (by
    unfold x; rw [← pow_mul]; exact prime_period hp h) hn
  have cop : Nat.Coprime p (p-1).factorial := hp.coprime_iff_not_dvd.mpr
    (fun hd => (by omega : p-1 < p).not_ge (hp.dvd_factorial.mp hd))
  have hord : orderOf (x ^ ((p-1).factorial^2)) = p := by
    have cp : Nat.Coprime (orderOf x) ((p-1).factorial^2) := by rw [hx];exact cop.pow_right _
    exact cp.orderOf_pow.trans hx
  by_contra! hit
  choose! f hf using hit
  obtain ⟨i,hi,j,hj,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range p) (t := T) (f := f) (by rw [Finset.card_range];omega)
    (fun i hi => (hf i (Finset.mem_range.mp hi)).1)
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have he := (Nat.modEq_zero_iff_dvd.mpr (hf i hi').2).trans
    (Nat.modEq_zero_iff_dvd.mpr (hf j hj').2).symm
  rw [eq] at he
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.add_right_cancel' _ he)
  push_cast at he'
  rw [pow_add,pow_add, pow_mul _ _ i,pow_mul _ _ j,
    pow_mul _ (p-1)] at he'
  have co : Nat.Coprime p 10 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (show 10 < p by omega).not_ge (Nat.le_of_dvd (by decide) hd)
  have unit : IsUnit (10 : ZMod (p*p)) := by
    simpa only [Nat.cast_ofNat] using (ZMod.isUnit_iff_coprime 10 (p*p)).mpr
      (co.symm.mul_right co.symm)
  apply ne
  exact pow_injOn_Iio_orderOf (x := x ^ ((p-1).factorial^2))
    (by rw [hord]; exact hi') (by rw [hord];exact hj') ((unit.pow r).mul_left_cancel he')

lemma avoid_finite (A L : ℕ) (hl : L ∣ (97:ℕ).factorial^2)
    (T : Finset ℕ) (size : T.card < 98) (B : ℕ) :
    ∃ k : ℕ, ∀ p : ℕ, p.Prime → 98 ≤ p → p ≤ B →
      (10 : ZMod (p*p))^(p-1) ≠ 1 → ∀ t ∈ T, ¬ p*p ∣ 10^(A+L*k)+t := by
  induction B with
  | zero => exact ⟨0,by intros;omega⟩
  | succ b ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases good : (b+1).Prime ∧ 98 ≤ b+1 ∧ (10 : ZMod ((b+1)*(b+1)))^((b+1)-1) ≠ 1
    · obtain ⟨hp,ge,hn⟩ := good
      obtain ⟨j,_,hj⟩ := lift_one hp ge hn (A+L*k) T size
      simp only [Nat.add_sub_cancel] at hj
      have hd : L ∣ b.factorial^2 :=
        hl.trans (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega : 97 ≤ b)) 2)
      obtain ⟨y,hy⟩ := (hd.mul_left b).mul_right j
      refine ⟨k+y,?_⟩
      intro p pr pl pu ph t ht
      rw [mul_add,← add_assoc,← hy]
      rcases pu.eq_or_lt with eq|lt
      · subst p;exact hj _ ht
      have pb : p ≤ b := by omega
      have dv : (p-1)*p ∣ b*b.factorial^2*j := by
        rw [sq]
        exact ((Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
          (Nat.dvd_factorial (by omega) pb)).mul_left b).mul_right j
      have e : 10^(A+L*k+b*b.factorial^2*j) ≡ 10^(A+L*k) [MOD p*p] := by
        obtain ⟨w,hw⟩ := dv
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        push_cast
        rw [hw,pow_add,pow_mul _ _ w,prime_period pr pl,one_pow,mul_one]
      exact fun h => hk p pr pl pb ph t ht (((e.add_right t).dvd_iff (dvd_refl _)).mp h)
    · refine ⟨k,?_⟩
      intro p pr pl pu ph
      rcases pu.eq_or_lt with eq|lt
      · subst p;exact (good ⟨pr,pl,ph⟩).elim
      exact hk p pr pl (by omega) ph

/-- At unbounded exponents in the same progression, all 59 distinct
primes can simultaneously be required to exceed any prescribed B
or to satisfy the base-10 Wieferich congruence. Conditional on the
four-digit window test H1. No conjecture about Wieferich primes is assumed. -/
theorem arbitrarily_far (orig : H1) (B K : ℕ) :
    ∃ k ≥ K, let r := 1243230502 + 191613318237639828443368166866230897709350795661155869854843816274437911609806626270003200000*k
    ∃ P : Finset ℕ, P.card = 59 ∧
      ∀ p ∈ P, p.Prime ∧ 98 ≤ p ∧
        (B < p ∨ (10 : ZMod (p*p))^(p-1) = 1) ∧
        ∃ t : ℕ, 1000 ≤ t ∧ t < 10000 ∧
          [t%10,t/10%10,t/100%10,t/1000].count 0 = 1 ∧
          2 ≤ [t%10,t/10%10,t/100%10,t/1000].count 1 ∧ p*p ∣ 10^r+t := by
  let L : ℕ := 191613318237639828443368166866230897709350795661155869854843816274437911609806626270003200000
  let T := ([1011, 1013, 1014, 1015, 1017, 1018, 1019, 1021, 1031, 1041, 1051, 1071,
        1081, 1091, 1101, 1102, 1103, 1105, 1107, 1109, 1110, 1130, 1170, 1190,
        1201, 1210, 1301, 1310, 1401, 1410, 1501, 1510, 1701, 1710, 1801, 1810,
        1901, 1910, 2011, 2101, 2110, 3011, 3101, 3110, 4011, 4101, 4110, 5011,
        5101, 5110, 7011, 7101, 7110, 8011, 8101, 8110, 9011, 9101, 9110] : List ℕ).toFinset
  have sz : T.card < 98 := lt_of_eq_of_lt offset_check.1 (by decide)
  obtain ⟨i,hi⟩ := avoid_finite (1243230502+L*K) L (by unfold L; decide +kernel) T sz B
  obtain ⟨P,hP,h⟩ := forced_squares orig (K+i)
  refine ⟨K+i,by omega,P,hP,?_⟩
  intro p hp
  obtain ⟨pr,pl,t,ht,l,u,z,o,hd⟩ := h p hp
  refine ⟨pr,pl,?_,t,l,u,z,o,hd⟩
  by_cases hb : B < p
  · exact Or.inl hb
  right
  by_contra hn
  apply hi p pr pl (le_of_not_gt hb) hn t ht
  rw [add_assoc,← mul_add]
  exact hd

end OMA.R_oeis_a086818_R1_H2_R1

