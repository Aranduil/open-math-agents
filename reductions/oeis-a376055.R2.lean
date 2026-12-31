import OMAStatements.S_oeis_a376055
import Mathlib

/-!
A376055. Certificates with a shrinking modulus.
Credit: @huynd2210. Original statement by Sudharsan Rajendiran.
The seed computation, equivalence for one step, propagation of odd divisors
and composite-coefficient lemma are reused from @NOELOO6,
reductions/oeis-a376055.R1.lean.

The old candidate squares denominators without a bound. Here every remaining
test at coefficient C keeps O(C log C) bits. Its precision drops by a factor
of the largest power of two up to C per update. All odd divisibility is
preserved by using the previously accumulated divisors. A separate
kernel-evaluated certificate handles coefficients 33 through 2047, including
the valuation drop at 1069.
-/

namespace OMA.R_oeis_a376055_R2
open OMA.S_oeis_a376055 (S)

private theorem advance {m r a u : ℕ} (hm : u ∣ m) (ha : a ∣ m)
    (hu : u ∣ a*r) (hr : u ∣ r^2) (hp : 0 < u) (t : ℕ) :
    u ∣ (r+m*t)^2 ∧ ∃ z, r+m*t+(r+m*t)^2/u =
      (r+r^2/u)%(m/a)+(m/a)*z := by
  have eq : (r+m*t)^2 = r^2 + u*((m/a)*(2*(a*r/u)*t + a*(m/u)*t^2)) := by
    have e : r^2 + u*((m/a)*(2*(a*r/u)*t + a*(m/u)*t^2)) =
        r^2 + (m/a)*(2*(u*(a*r/u))*t + a*(u*(m/u))*t^2) := by ring
    rw [e,Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hm]
    linear_combination (2*r*t+m*t^2) * (Nat.div_mul_cancel ha).symm
  constructor
  · rw [eq]
    exact dvd_add hr (dvd_mul_right _ _)
  · refine ⟨(r+r^2/u)/(m/a)+a*t+(2*(a*r/u)*t+a*(m/u)*t^2), ?_⟩
    rw [eq,Nat.add_mul_div_left _ _ hp]
    have w := Nat.mod_add_div (r+r^2/u) (m/a)
    linear_combination w.symm + t * (Nat.div_mul_cancel ha).symm

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 20000 in
private theorem startBlock (D : ℕ → ℕ)
    (step : ∀ i, D (i+1) = D i + D i ^ 2 / ((2*i+33)-D i%(2*i+33)))
    (init : D 0 = 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775) :
    ∀ i < 1008, ((2*i+33)-D i%(2*i+33)) ∣ D i ^ 2 := by
  let check : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ => true) fun _ recu k m r =>
      let u := k-r%k
      let a := if k = 1069 then 8 else 1
      decide (k ∣ m ∧ u ∣ m ∧ a ∣ m ∧ u ∣ a*r ∧ u ∣ r^2 ∧ 0 < u) &&
        recu (k+2) (m/a) ((r+r^2/u)%(m/a))
  have sound (n i m r : ℕ) (ok : check n (2*i+33) m r = true)
      (hd : ∃ t, D i = r+m*t) :
      ∀ j, i ≤ j → j < i+n → (2*j+33)-D j%(2*j+33) ∣ D j ^ 2 := by
    induction n generalizing i m r with
    | zero => omega
    | succ n ih =>
      let u := 2*i+33-r%(2*i+33)
      let a := if 2*i+33 = 1069 then 8 else 1
      change (decide (2*i+33 ∣ m ∧ u ∣ m ∧ a ∣ m ∧ u ∣ a*r ∧ u ∣ r^2 ∧ 0 < u) &&
        check n (2*i+33+2) (m/a) ((r+r^2/u)%(m/a))) = true at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨h,hm,ha,hu,hr,hp⟩,ok⟩ := ok
      obtain ⟨t,ht⟩ := hd
      have he : r+m*t ≡ r [MOD m] := by simp [Nat.ModEq, Nat.add_mod]
      have eq : 2*i+33-(r+m*t)%(2*i+33) = u := by
        rw [show (r+m*t)%(2*i+33)=r%(2*i+33) from he.of_dvd h]
      obtain ⟨hv,z,w⟩ := advance hm ha hu hr hp t
      intro j hj lim
      by_cases ji : j = i
      · rwa [ji,ht,eq]
      rw [show 2*i+33+2 = 2*(i+1)+33 by omega] at ok
      refine ih (i+1) _ _ ok ⟨z, ?_⟩ j (by omega) (by omega)
      rw [step i,ht,eq,w]
  have ok : check 1008 33 658942503077632957186107164281879788862046527168456145205079818184142663740790581963896336247084062471425340886339764584967872770309276628141124061269072401740475701335783144976382181600971368614997573944844898207136934770832063996099816514021258021432905406032711323599847416117351347273724750710481196092579259727049722376984080909984291488403246975802071778274095313928187344522213591653069479172865551422293306275829013161215822027780745436902874323356815467254693144794164916904247774227161717047153246004384439364367623249777941692908921726657779157583402861281745243497493163480594542868855229743270744621329941577880685726203519005365012490201863939259666384630141091038368603664425005184615197370936580554477970498981892564770261908591792588146633326321505708444854047576252834501575165887050716750532033761501731241615030381466300488381224790132892339213902152102206034288640000 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 = true := by
    decide +kernel
  exact fun i hi => sound 1008 0 _ _ ok ⟨0, by simpa using init⟩ i (by omega) (by omega)

/-- Bounded modular test for prime coefficients after the verified initial interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 1008 ≤ n → (2*n+33).Prime →
    let C := 2*n+33
    let A := 2^(Nat.log 2 C)
    let M := fun j : ℕ => Nat.factorial C * A^(n-j)
    let r : ℕ := Nat.rec (motive := fun _ => ℕ) 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
      (fun i x => (x + x^2 / (2*i+33 - x%(2*i+33))) % M (i+1)) n
    Nat.gcd (C - r%C) A ∣ r^2

/-- Bounded modular test for proper prime-power coefficients after the verified initial interval. -/
def H2 : Prop :=
  ∀ n p e : ℕ, 1008 ≤ n → p.Prime → 2 ≤ e → 2*n+33 = p^e →
    let C := 2*n+33
    let A := 2^(Nat.log 2 C)
    let M := fun j : ℕ => Nat.factorial C * A^(n-j)
    let r : ℕ := Nat.rec (motive := fun _ => ℕ) 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775
      (fun i x => (x + x^2 / (2*i+33 - x%(2*i+33))) % M (i+1)) n
    Nat.gcd (C - r%C) A ∣ r^2

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a376055.main := by
  intro primes powers
  classical
  /- The least positive multiplier that keeps the next partial sum strictly below one. -/
  let leastMultiplier (s : ℚ) (c : ℕ) : ℕ :=
    sInf {m : ℕ | 0 < m ∧ s + 1 / ((c : ℚ) * m) < 1}

  /- With remaining distance a/D, the greedy multiplier is one more than floor(D/(ca)). -/
  have multiplier_eq (s : ℚ) (c a D : ℕ) (hc : 0 < c) (ha : 0 < a)
      (hD : 0 < D) (hs : 1 - s = (a : ℚ) / D) :
      leastMultiplier s c = D / (c*a) + 1 := by
    have adm (m : ℕ) (hm : 0 < m) :
        s + 1 / ((c : ℚ) * m) < 1 ↔ D < c*a*m := by
      have hcm : 0 < (c : ℚ) * m := by positivity
      have hqD : 0 < (D : ℚ) := by exact_mod_cast hD
      calc
        s + 1 / ((c : ℚ) * m) < 1 ↔ 1 / ((c : ℚ)*m) < 1-s := by constructor <;> intro h <;> linarith
        _ ↔ (1 : ℚ) * D < a * ((c : ℚ)*m) := by rw [hs, div_lt_div_iff₀ hcm hqD]
        _ ↔ D < c*a*m := by push_cast; simp only [one_mul]; rw [mul_left_comm, ← mul_assoc]; exact_mod_cast Iff.rfl
    have hca : 0 < c*a := Nat.mul_pos hc ha
    have hdiv (m : ℕ) : D / (c*a) < m ↔ D < c*a*m := by
      rw [Nat.div_lt_iff_lt_mul hca, Nat.mul_comm m]
    let m := D / (c*a) + 1
    have hm : 0 < m := Nat.succ_pos _
    have good : m ∈ {j : ℕ | 0 < j ∧ s + 1 / ((c : ℚ) * j) < 1} :=
      ⟨hm, (adm m hm).2 ((hdiv m).1 (Nat.lt_succ_self _))⟩
    dsimp only [leastMultiplier]
    apply le_antisymm (Nat.sInf_le good)
    have least := Nat.sInf_mem (Set.nonempty_of_mem good)
    exact Nat.succ_le_of_lt ((hdiv _).2 ((adm _ least.1).1 least.2))

  /- The amount by which the chosen multiple of c exceeds D. -/
  let gap (c D : ℕ) : ℕ := c - D % c

  have gap_pos (c D : ℕ) (hc : 0 < c) : 0 < gap c D := by
    dsimp only [gap]
    have := Nat.mod_lt D hc
    omega

  have chosen_multiple (c D : ℕ) (hc : 0 < c) :
      c * (D/c+1) = D + gap c D := by
    have hd := Nat.mod_add_div D c
    have hm := Nat.mod_lt D hc
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [gap]
    omega

  /- A unit reciprocal residual 1/D becomes u/(D(D+u)), with u the positive gap. -/
  have residual_step (s : ℚ) (c D : ℕ) (hc : 0 < c) (hD : 0 < D)
      (hs : 1 - s = 1 / (D : ℚ)) :
      1 - (s + 1 / ((c : ℚ) * leastMultiplier s c)) =
        (gap c D : ℚ) / ((D : ℚ) * (D + gap c D)) := by
    have h := multiplier_eq s c 1 D hc (by decide) hD (by simpa using hs)
    simp only [Nat.mul_one] at h
    rw [h, ← Nat.cast_mul, chosen_multiple c D hc, Nat.cast_add]
    have hpos : 0 < (D : ℚ) + gap c D := by positivity
    calc
      1 - (s + 1 / ((D : ℚ) + gap c D)) =
          1 / (D : ℚ) - 1 / ((D : ℚ) + gap c D) := by linarith
      _ = _ := by field_simp; ring

  /- The new residual is a unit reciprocal exactly when the gap divides D squared. -/
  have unit_iff (D u : ℕ) (hD : 0 < D) (hu : 0 < u) :
      (∃ e : ℕ, 0 < e ∧ (u : ℚ) / ((D : ℚ) * (D + u)) = 1 / (e : ℚ)) ↔ u ∣ D^2 := by
    have hprod : 0 < (D : ℚ) * (D+u) := by positivity
    constructor
    · rintro ⟨e, he, h⟩
      have he' : 0 < (e : ℚ) := by exact_mod_cast he
      have hh := (div_eq_div_iff hprod.ne' he'.ne').1 h
      have heq : u*e = D*(D+u) := by exact_mod_cast (by simpa only [one_mul] using hh :
        (u : ℚ) * e = D*(D+u))
      have hd : u ∣ D*D + D*u := by rw [← Nat.mul_add, ← heq]; exact dvd_mul_right _ _
      simpa [pow_two] using (Nat.dvd_add_iff_left (dvd_mul_left u D)).2 hd
    · rintro ⟨k, hk⟩
      refine ⟨D+k, by omega, (div_eq_div_iff hprod.ne' (by positivity)).2 ?_⟩
      have hcast : (D : ℚ)^2 = (u : ℚ)*k := by exact_mod_cast hk
      push_cast
      nlinarith only [hcast]

  have S_step (n : ℕ) :
      S (n+1) = S n + 1 / (((2*(n+1)+1 : ℕ) : ℚ) * leastMultiplier (S n) (2*(n+1)+1)) := by
    simp only [S, leastMultiplier, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]

  have computed_step (n a D : ℕ) (ha : 0 < a) (hD : 0 < D)
      (h : 1 - S n = (a : ℚ) / D) :
      1 - S (n+1) = (a : ℚ) / D -
        1 / (((2*(n+1)+1 : ℕ) : ℚ) * ((D / ((2*(n+1)+1)*a) + 1 : ℕ) : ℚ)) := by
    rw [S_step, multiplier_eq (S n) _ a D (by omega) ha hD h]
    linarith

  have residual_0 : 1 - S 0 = (1 : ℚ) / 1 := by
    norm_num [S]

  have residual_1 : 1 - S 1 = (2 : ℚ) / 3 := by
    rw [show 1 = 0+1 by decide, computed_step 0 1 1 (by decide) (by decide) residual_0]
    norm_num

  have residual_2 : 1 - S 2 = (7 : ℚ) / 15 := by
    rw [show 2 = 1+1 by decide, computed_step 1 2 3 (by decide) (by decide) residual_1]
    norm_num

  have residual_3 : 1 - S 3 = (34 : ℚ) / 105 := by
    rw [show 3 = 2+1 by decide, computed_step 2 7 15 (by decide) (by decide) residual_2]
    norm_num

  have residual_4 : 1 - S 4 = (67 : ℚ) / 315 := by
    rw [show 4 = 3+1 by decide, computed_step 3 34 105 (by decide) (by decide) residual_3]
    norm_num

  have residual_5 : 1 - S 5 = (422 : ℚ) / 3465 := by
    rw [show 5 = 4+1 by decide, computed_step 4 67 315 (by decide) (by decide) residual_4]
    norm_num

  have residual_6 : 1 - S 6 = (2021 : ℚ) / 45045 := by
    rw [show 6 = 5+1 by decide, computed_step 5 422 3465 (by decide) (by decide) residual_5]
    norm_num

  have residual_7 : 1 - S 7 = (1039 : ℚ) / 90090 := by
    rw [show 7 = 6+1 by decide, computed_step 6 2021 45045 (by decide) (by decide) residual_6]
    norm_num

  have residual_8 : 1 - S 8 = (1324 : ℚ) / 765765 := by
    rw [show 8 = 7+1 by decide, computed_step 7 1039 90090 (by decide) (by decide) residual_7]
    norm_num

  have residual_9 : 1 - S 9 = (14071 : ℚ) / 451035585 := by
    rw [show 9 = 8+1 by decide, computed_step 8 1324 765765 (by decide) (by decide) residual_8]
    norm_num

  have residual_10 : 1 - S 10 = (316 : ℚ) / 25508568085 := by
    rw [show 10 = 9+1 by decide, computed_step 9 14071 451035585 (by decide) (by decide) residual_9]
    norm_num

  have residual_11 : 1 - S 11 = (839 : ℚ) / 411827311870584610 := by
    rw [show 11 = 10+1 by decide, computed_step 10 316 25508568085 (by decide) (by decide) residual_10]
    norm_num

  have residual_12 : 1 - S 12 = (29 : ℚ) / 525058386770138717020639964850 := by
    rw [show 12 = 11+1 by decide, computed_step 11 839 411827311870584610 (by decide) (by decide) residual_11]
    norm_num

  have residual_13 : 1 - S 13 = (41 : ℚ) / 528134692562568161116953143877712480332943632586669596900 := by
    rw [show 13 = 12+1 by decide, computed_step 12 29 525058386770138717020639964850 (by decide) (by decide) residual_12]
    norm_num

  have residual_14 : 1 - S 14 = (349 : ℚ) / 2267693117789905604207315326366543773113615946806750184592188584359364943382168221068055512231683584106110224100 := by
    rw [show 14 = 13+1 by decide, computed_step 13 41 528134692562568161116953143877712480332943632586669596900 (by decide) (by decide) residual_13]
    norm_num

  have residual_15 : 1 - S 15 = (1 : ℚ) / 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775 := by
    rw [show 15 = 14+1 by decide, computed_step 14 349 2267693117789905604207315326366543773113615946806750184592188584359364943382168221068055512231683584106110224100 (by decide) (by decide) residual_14]
    norm_num

  have unit_at_fifteen : ∃ D : ℕ, 0 < D ∧ 1 - S 15 = 1 / (D : ℚ) := by
    exact ⟨29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775, by decide, residual_15⟩

  have next_reciprocal_iff (n D : ℕ) (hD : 0 < D) (hs : 1-S n = 1/(D : ℚ)) :
      (∃ e : ℕ, 0 < e ∧ 1-S (n+1) = 1/(e : ℚ)) ↔ gap (2*(n+1)+1) D ∣ D^2 := by
    rw [S_step, residual_step (S n) _ D (by omega) hD hs]
    exact unit_iff D _ hD (gap_pos _ _ (by omega))

  /- Every odd positive integer through the indicated bound divides the denominator. -/
  let OddFactors (n D : ℕ) : Prop := ∀ m : ℕ, Odd m → m ≤ n → m ∣ D

  /- Only the power-of-two part of the gap needs to be tested at each step. -/
  have odd_step (n D : ℕ) (h : OddFactors (2*n+31) D)
      (ht : ∀ k : ℕ, 2^k ∣ gap (2*n+33) D → 2^k ∣ D^2) :
      gap (2*n+33) D ∣ D^2 ∧
      OddFactors (2*n+33) (D + D^2/gap (2*n+33) D) := by
    let c := 2*n+33
    let u := gap c D
    have hc : 0 < c := by dsimp [c]; omega
    have hu : 0 < u := gap_pos _ _ hc
    obtain ⟨k,b,hb,huf⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
    have huc : u ≤ c := Nat.sub_le _ _
    have hbpos : 0 < b := by rcases hb with ⟨j,hj⟩; omega
    have hbu : b ≤ u := by rw [huf]; exact Nat.le_mul_of_pos_left b (by positivity)
    have hbD : b ∣ D := by
      by_cases eq : b = c
      · have ueq : u = c := by omega
        have hm := Nat.mod_lt D hc
        change c - D % c = c at ueq
        rw [eq]
        exact Nat.dvd_of_mod_eq_zero (by omega)
      · apply h _ hb
        obtain ⟨j,hj⟩ := hb
        dsimp [c] at eq huc
        omega
    have hpow := ht k (by change 2^k ∣ u; rw [huf]; exact dvd_mul_right _ _)
    have bpow : b ∣ D^2 := hbD.trans (by rw [pow_two]; exact dvd_mul_right _ _)
    have hud : u ∣ D^2 := by
      rw [huf]
      exact (hb.coprime_two_left.pow_left k).mul_dvd_of_dvd_of_dvd hpow bpow
    refine ⟨hud, ?_⟩
    change OddFactors c (D+D^2/u)
    obtain ⟨w,hw⟩ := hbD
    have qid : 2^k*(D^2/u) = w*D := by
      apply Nat.eq_of_mul_eq_mul_left hbpos
      calc
        b*(2^k*(D^2/u)) = u*(D^2/u) := by rw [huf]; ring
        _ = D^2 := Nat.mul_div_cancel' hud
        _ = b*(w*D) := by rw [hw]; ring
    have cid : c ∣ D+u := by
      rw [← chosen_multiple c D hc]; exact dvd_mul_right _ _
    intro m hm hmc
    apply (hm.coprime_two_right.pow_right k).dvd_of_dvd_mul_left
    rw [Nat.mul_add, qid]
    by_cases eq : m=c
    · rw [eq]
      have eqn : 2^k*D+w*D = w*(D+u) := by rw [huf,hw]; ring
      rw [eqn]; exact dvd_mul_of_dvd_right cid _
    · have hmold : m ∣ D := by
        apply h m hm
        obtain ⟨j,hj⟩ := hm
        dsimp [c] at hmc eq
        omega
      exact dvd_add (dvd_mul_of_dvd_right hmold _) (dvd_mul_of_dvd_right hmold _)

  have num_gap_of_unit (s : ℚ) (D : ℕ) (hD : 0 < D) (hs : 1-s=1/(D : ℚ)) :
      (s.den : ℤ)-s.num=1 := by
    have hDc : (D : ℚ) ≠ 0 := by positivity
    have heq : s = (((D-1 : ℕ) : ℤ) : ℚ) / ((D : ℤ) : ℚ) := by
      push_cast [Nat.cast_sub (show 1 ≤ D from hD)]
      field_simp at hs ⊢
      linarith
    have hcop : Nat.Coprime (D-1) D := (Nat.coprime_self_sub_left hD).2 (by simp)
    have hcop' : Nat.Coprime ((D-1 : ℕ) : ℤ).natAbs (D : ℤ).natAbs := by simpa using hcop
    have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
    rw [heq, Rat.num_div_eq_of_coprime hDZ hcop', Rat.den_div_eq_of_coprime hDZ hcop']
    omega

  /- Denominator of the remaining distance at step 15. -/
  let seedDen : ℕ := 29707182251546484732330051742641208516065119792980965982393241917117259102624829625474696405819175864857712239861137448610204895307756550750172053868067482022465663116213160895538737385168224033696867289241069964777775

  /- A computable integer continuation, indexed from step 15. -/
  let candidate : ℕ → ℕ := Nat.rec seedDen fun n D => D+D^2/gap (2*n+33) D

  /- At each step the power of two dividing the new gap already divides D squared. -/
  let TwoPart : Prop :=
    ∀ n k : ℕ, 2^k ∣ gap (2*n+33) (candidate n) → 2^k ∣ (candidate n)^2

  have explicit_next (n D : ℕ) (hD : 0 < D) (hs : 1-S n = 1/(D : ℚ))
      (hg : gap (2*(n+1)+1) D ∣ D^2) :
      1-S (n+1) = 1 / ((D+D^2/gap (2*(n+1)+1) D : ℕ) : ℚ) := by
    let u := gap (2*(n+1)+1) D
    have hu : 0<u := gap_pos _ _ (by omega)
    have hq : u * (D^2/u) = D^2 := Nat.mul_div_cancel' hg
    have hz : (u : ℚ) * ((D^2/u : ℕ) : ℚ) = (D : ℚ)^2 := by exact_mod_cast hq
    rw [S_step, residual_step (S n) _ D (by omega) hD hs]
    change (u : ℚ) / (D * (D+u)) = 1 / ((D+D^2/u : ℕ) : ℚ)
    push_cast only [Nat.cast_add]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    nlinarith only [hz]

  have from_two_part (test : TwoPart) : ∀ t : ℕ, 15 ≤ t →
      ((S t).den : ℤ) - (S t).num = 1 := by
    have all (n : ℕ) : 0 < candidate n ∧ OddFactors (2*n+31) (candidate n) ∧
        1-S (15+n) = 1/(Nat.cast (R := ℚ) (candidate n)) := by
      induction n with
      | zero =>
        refine ⟨by decide, ?_, ?_⟩
        · intro m hm hle
          change m ∣ seedDen
          change m ≤ 31 at hle
          interval_cases m <;> first | decide | norm_num [Nat.odd_iff] at hm
        · convert residual_15 using 1 <;> norm_num [candidate, seedDen]
      | succ n ih =>
        obtain ⟨hD,hod,hs⟩ := ih
        obtain ⟨hd,ho⟩ := odd_step n (candidate n) hod (test n)
        have c : 2*(15+n+1)+1 = 2*n+33 := by omega
        have hdd : gap (2*(15+n+1)+1) (candidate n) ∣ (candidate n)^2 := by rwa [c]
        refine ⟨Nat.add_pos_left hD _, ?_, ?_⟩
        · simpa only [show 2*(n+1)+31=2*n+33 by omega,candidate] using ho
        · have result := explicit_next (15+n) (candidate n) hD hs hdd
          rw [c] at result
          exact result
    intro t ht
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact num_gap_of_unit _ _ (all n).1 (all n).2.2

  have composite_dvd (n D : ℕ) (hD : 0 < D) (old : OddFactors (2*n+31) D)
      (hc : ¬ (2*n+33).Prime)
      (hp : ¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ 2*n+33=p^e) : (2*n+33) ∣ D := by
    let c := 2*n+33
    have hcpos : 0<c := by dsimp [c]; omega
    have hodd : Odd c := ⟨n+16, by dsimp [c]; omega⟩
    apply (Nat.factorization_le_iff_dvd hcpos.ne' hD.ne').mp
    intro p
    by_cases pp : p.Prime
    · let e := c.factorization p
      have hd : p^e ∣ c := Nat.ordProj_dvd c p
      have hpo := hodd.of_dvd_nat hd
      have hle := Nat.le_of_dvd hcpos hd
      have hne : c ≠ p^e := by
        intro eq
        by_cases ez : e = 0
        · rw [ez, pow_zero] at eq
          dsimp [c] at eq
          omega
        by_cases eo : e = 1
        · rw [eo, pow_one] at eq
          apply hc
          change c.Prime
          rwa [eq]
        exact hp ⟨p,e,pp,by omega,eq⟩
      apply (pp.pow_dvd_iff_le_factorization hD.ne').1
      apply old _ hpo
      obtain ⟨j,hj⟩ := hpo
      dsimp [c] at hle hne
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]


  have initBlock := startBlock candidate (fun _ => rfl) rfl
  have two : TwoPart := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < 1008
      · exact fun _ hk => hk.trans (initBlock n small)
      have good (i : ℕ) (hi : i ≤ n) : 0 < candidate i ∧ OddFactors (2*i+31) (candidate i) := by
        induction i with
        | zero =>
          refine ⟨by decide, ?_⟩
          intro m hm hle
          change m ∣ seedDen
          change m ≤ 31 at hle
          interval_cases m <;> first | decide | norm_num [Nat.odd_iff] at hm
        | succ i hyp =>
          obtain ⟨hd,ho⟩ := hyp (by omega)
          refine ⟨Nat.add_pos_left hd _, ?_⟩
          simpa only [show 2*(i+1)+31=2*i+33 by omega,candidate] using
            (odd_step i _ ho (ih i (by omega))).2
      let C := 2*n+33
      let A := 2^(Nat.log 2 C)
      let M := fun j : ℕ => Nat.factorial C * A^(n-j)
      let R : ℕ → ℕ := Nat.rec seedDen fun i x =>
        (x + x^2 / (2*i+33 - x%(2*i+33))) % M (i+1)
      have hc : 0 < C := by dsimp [C]; omega
      have incl (i j : ℕ) (hj : 0 < j) (le : j ≤ C) : j ∣ M i :=
        (Nat.dvd_factorial hj le).trans (dvd_mul_right _ _)
      have powdiv (k : ℕ) (le : 2^k ≤ C) : 2^k ∣ A :=
        pow_dvd_pow _ (Nat.le_log_of_pow_le (by decide : 1 < 2) le)
      have track (i : ℕ) (hi : i ≤ n) :
          ∃ t, candidate i = R i + M i*t := by
        induction i with
        | zero => exact ⟨0, by simp only [Nat.mul_zero,add_zero] <;> rfl⟩
        | succ i hyp =>
          obtain ⟨t,ht⟩ := hyp (by omega)
          let c := 2*i+33
          have cp : 0 < c := by dsimp [c]; omega
          have cs : c ≤ C := by dsimp [c,C]; omega
          have mc := incl i c cp cs
          let u := gap c (candidate i)
          have hu : 0 < u := gap_pos _ _ cp
          have le : u ≤ c := Nat.sub_le _ _
          have um := incl i u hu (le.trans cs)
          have eq : candidate i ≡ R i [MOD M i] := by
            rw [ht]
            simp [Nat.ModEq,Nat.add_mod]
          have gu : u = gap c (R i) := by
            unfold u gap
            rw [show candidate i%c = R i%c from eq.of_dvd mc]
          have huD : u ∣ (candidate i)^2 := (odd_step i _ (good i (by omega)).2 (ih i (by omega))).1
          have ur : u ∣ (R i)^2 := Nat.modEq_zero_iff_dvd.mp
            (((eq.of_dvd um).pow 2).symm.trans huD.modEq_zero_nat)
          obtain ⟨k,b,hb,huf⟩ := Nat.exists_eq_two_pow_mul_odd hu.ne'
          have hbpos : 0 < b := by rcases hb with ⟨j,hj⟩; omega
          have hbu : b ≤ u := by rw [huf]; exact Nat.le_mul_of_pos_left b (by positivity)
          have hbD : b ∣ candidate i := by
            by_cases be : b = c
            · have ue : u = c := by omega
              have hm := Nat.mod_lt (candidate i) cp
              change c - (candidate i)%c = c at ue
              rw [be]
              exact Nat.dvd_of_mod_eq_zero (by omega)
            · apply (good i (by omega)).2 _ hb
              obtain ⟨j,hj⟩ := hb
              dsimp [c] at be le
              omega
          have bu : b ∣ u := by rw [huf]; exact dvd_mul_left _ _
          have br : b ∣ R i := Nat.modEq_zero_iff_dvd.mp
            ((eq.of_dvd (bu.trans um)).symm.trans hbD.modEq_zero_nat)
          have hk : 2^k ≤ u := by rw [huf]; exact Nat.le_mul_of_pos_right _ hbpos
          have hA : u ∣ A * R i := by
            rw [huf]
            exact Nat.mul_dvd_mul (powdiv k (hk.trans (le.trans cs))) br
          have em : M i = M (i+1) * A := by
            dsimp [M]
            conv_lhs => rw [show n-i=n-(i+1)+1 by omega, pow_succ,← mul_assoc]
          have ma : A ∣ M i := by rw [em]; exact dvd_mul_left _ _
          have ea : M i/A = M (i+1) := by
            rw [em,Nat.mul_div_cancel _ (by dsimp [A]; positivity)]
          obtain ⟨_,z,w⟩ := advance um ma hA ur hu t
          rw [ea,gu] at w
          refine ⟨z, ?_⟩
          change candidate i + (candidate i)^2 / u =
            (R i + (R i)^2 / gap c (R i)) % M (i+1) + M (i+1) * z
          rw [gu,ht]
          exact w
      have comp : Nat.gcd (gap C (R n)) A ∣ (R n)^2 := by
        by_cases cp : C.Prime
        · exact primes n (by omega) cp
        by_cases pp : ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ C=p^e
        · obtain ⟨p,e,hp,he,hce⟩ := pp
          exact powers n p e (by omega) hp he hce
        have hcd : C ∣ candidate n := composite_dvd n _ (good n le_rfl).1 (good n le_rfl).2 cp pp
        obtain ⟨t,ht⟩ := track n le_rfl
        have he : candidate n ≡ R n [MOD M n] := by rw [ht]; simp [Nat.ModEq,Nat.add_mod]
        have hcr : C ∣ R n := Nat.modEq_zero_iff_dvd.mp
          ((he.of_dvd (incl n C hc le_rfl)).symm.trans hcd.modEq_zero_nat)
        dsimp [gap]
        rw [Nat.mod_eq_zero_of_dvd hcr,Nat.sub_zero]
        exact (Nat.gcd_dvd_left _ _).trans (hcr.trans (by rw [pow_two]; exact dvd_mul_right _ _))
      obtain ⟨t,ht⟩ := track n le_rfl
      have eq : candidate n ≡ R n [MOD M n] := by rw [ht]; simp [Nat.ModEq,Nat.add_mod]
      intro k hk
      have gd : 2^k ∣ gap C (R n) := by
        change 2^k ∣ gap C (candidate n) at hk
        unfold gap at hk
        rw [show candidate n%C = R n%C from eq.of_dvd (incl n C hc le_rfl)] at hk
        exact hk
      have le : 2^k ≤ C := (Nat.le_of_dvd (gap_pos _ _ hc) gd).trans (Nat.sub_le _ _)
      have hd := (Nat.dvd_gcd gd (powdiv k le)).trans comp
      exact Nat.modEq_zero_iff_dvd.mp (((eq.of_dvd (incl n (2^k) (by positivity) le)).pow 2).trans
        hd.modEq_zero_nat)
  exact from_two_part two

end OMA.R_oeis_a376055_R2

