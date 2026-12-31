import OMAReductions.R_oeis_a259645_R1
import Mathlib

-- Reduction oeis-a259645.R1.H2.R2 of step oeis-a259645.R1.H2
-- Credit: @GTXFerrari

/-!
# Simultaneous prime values by two divisor sums

Source https://oeis.org/A259645. First require that every prime divisor
of the product has cube larger than the larger quadratic. The linear
value is then prime. Each quadratic contributes exactly one incidence
if composite, including squares, and zero if prime. Two sums of
incidences and their overlap therefore give the exact number of hits.

The three estimates at the end are hypotheses, not an assertion that
these simultaneous prime values are known to occur infinitely often.
-/

namespace OMA.R_oeis_a259645_R1_H2_R2

open Finset

/-- For any fixed finite sieve there is a full progression of survivors.
Use zero modulo every prime except 41, where one works. -/
theorem no_local_obstruction (P : Finset ℕ) (pr : ∀ p ∈ P, Nat.Prime p) :
    ∃ a d : ℕ, 0 < d ∧ ∀ k : ℕ, let m := a+d*k
      1 ≤ m ∧ ∀ p ∈ P, ¬ p ∣ (m^2+1)*(3*m-1)*(m^2+m+41) := by
  let D := ∏ p ∈ P.erase 41, p
  have hp : Nat.Prime 41 := by decide
  have dp : 0 < D := prod_pos fun p h => (pr p (mem_erase.mp h).2).pos
  have co : Nat.Coprime 41 D := by
    apply Nat.Coprime.prod_right
    intro p h
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact hp.coprime_iff_not_dvd.mpr (fun h => ne.symm
      ((Nat.prime_dvd_prime_iff_eq hp (pr p mem)).mp h))
  obtain ⟨b,l,r⟩ := Nat.chineseRemainder co 1 0
  refine ⟨b+41*D,41*D,by positivity,?_⟩
  intro k m
  have hm : 1 ≤ m := by unfold m; omega
  refine ⟨hm,?_⟩
  intro p h
  have pp := pr p h
  by_cases e : p = 41
  · subst p
    have l' : m ≡ 1 [MOD 41] := by
      have u := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 41 D)
      have v := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right 41 D).mul_right k)
      exact (l.add u).add v
    have f : (m^2+1)*(3*m-1)*(m^2+m+41) ≡
        (1^2+1)*(3*1-1)*(1^2+1+41) [MOD 41] :=
      (((l'.pow 2).add_right 1).mul
        (Nat.ModEq.sub (by omega) (by decide) ((Nat.ModEq.refl 3).mul l') (Nat.ModEq.refl 1))).mul
          (((l'.pow 2).add l').add_right 41)
    exact fun h => (by decide : ¬ 41 ∣ (1^2+1)*(3*1-1)*(1^2+1+41)) ((f.dvd_iff dvd_rfl).mp h)
  have q : p ∣ D := dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨e,h⟩)
  have u : p ∣ 41*D := q.mul_left _
  have v : p ∣ m := dvd_add (dvd_add (q.trans (Nat.modEq_zero_iff_dvd.mp r)) u) (u.mul_right k)
  have sq : p ∣ m^2 := by rw [sq]; exact v.mul_right _
  intro bad
  rcases pp.dvd_mul.mp bad with ab | c
  · rcases pp.dvd_mul.mp ab with a | b
    · exact pp.not_dvd_one ((Nat.dvd_add_iff_right sq).mpr a)
    · have sub : p ∣ 3*m-(3*m-1) := Nat.dvd_sub (v.mul_left 3) b
      rw [show 3*m-(3*m-1) = 1 by omega] at sub
      exact pp.not_dvd_one sub
  · exact e ((Nat.prime_dvd_prime_iff_eq pp hp).mp
      ((Nat.dvd_add_iff_right (dvd_add sq v)).mpr c))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04d951223bb1e472b502afb2eac436492e5e9659/reductions/OeisA135508.conjecture.R1.H2.R2.lean#L107-L127 (via LTS Wiki)
theorem minFac_cube_le_of_not_semiprime {N : ℕ} (two : 2 ≤ N) (composite : ¬ N.Prime)
    (not_two : ¬ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ N = u * v) : N.minFac ^ 3 ≤ N := by
  let q := N.minFac
  let r := N / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have prod : q * r = N := Nat.mul_div_cancel' (Nat.minFac_dvd N)
  have square : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) composite
  have hqr : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    simpa only [← pow_two, prod] using square
  have hr : 2 ≤ r := hq.two_le.trans hqr
  have composite_r : ¬ r.Prime := fun prime => not_two ⟨q, r, hq, prime, prod.symm⟩
  have r_dvd : r ∣ N := by rw [← prod]; exact dvd_mul_left _ _
  have least : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans r_dvd)
  have bound : q ^ 2 ≤ r := (Nat.pow_le_pow_left least 2).trans
    (Nat.minFac_sq_le_self (by omega) composite_r)
  calc
    q ^ 3 = q * q ^ 2 := by ring
    _ ≤ q * r := Nat.mul_le_mul_left q bound
    _ = N := prod

/-- There is a unique prime divisor at or below the square root in
the composite case, provided all primes up to the cube root have gone. -/
lemma single_charge {x z p : ℕ} (hx : 1 < x) (xz : x ≤ z)
    (rough : z < x.minFac^3) :
    p.Prime ∧ z < p^3 ∧ p^2 ≤ x ∧ p ∣ x ↔ ¬ x.Prime ∧ p = x.minFac := by
  have inc : x < x.minFac^3 := xz.trans_lt rough
  constructor
  · rintro ⟨pp,_,sq,dv⟩
    have comp : ¬ x.Prime := by
      intro xp
      have eq := (Nat.prime_dvd_prime_iff_eq pp xp).mp dv
      rw [eq] at sq
      nlinarith
    have decomp : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ x = a*b := by
      by_contra h
      exact inc.not_ge (minFac_cube_le_of_not_semiprime hx comp h)
    obtain ⟨a,b,pa,pb,prod⟩ := decomp
    refine ⟨comp,le_antisymm ?_ (Nat.minFac_le_of_dvd pp.two_le dv)⟩
    rw [prod] at dv sq ⊢
    have mp := Nat.minFac_prime (show a*b ≠ 1 by omega)
    have d := mp.dvd_mul.mp (Nat.minFac_dvd (a*b))
    rw [Nat.prime_dvd_prime_iff_eq mp pa,Nat.prime_dvd_prime_iff_eq mp pb] at d
    rw [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp pa,Nat.prime_dvd_prime_iff_eq pp pb] at dv
    rcases dv with rfl | rfl
    · have l : p ≤ b := Nat.le_of_mul_le_mul_left (by simpa only [pow_two] using sq) pp.pos
      omega
    · have l : p ≤ a := Nat.le_of_mul_le_mul_right (by simpa only [pow_two] using sq) pp.pos
      omega
  · rintro ⟨comp,rfl⟩
    exact ⟨Nat.minFac_prime hx.ne',rough,Nat.minFac_sq_le_self (by omega) comp,Nat.minFac_dvd _⟩

lemma rough_dvd {n x z : ℕ} (hx : 1 < x) (d : x ∣ n) (h : z < n.minFac^3) :
    z < x.minFac^3 :=
  h.trans_le (Nat.pow_le_pow_left
    (Nat.minFac_le_of_dvd (Nat.minFac_prime hx.ne').two_le ((Nat.minFac_dvd x).trans d)) _)

theorem cube_sieve {n z : ℕ} (hn : 1 < n) :
    z < n.minFac^3 ↔ ∀ p : ℕ, p.Prime → p^3 ≤ z → ¬ p ∣ n := by
  constructor
  · intro h p hp bound dv
    exact h.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le dv) _).trans bound)
  · intro h
    by_contra! le
    exact h _ (Nat.minFac_prime hn.ne') le (Nat.minFac_dvd n)

/-- The linear member cannot be composite in the surviving set. -/
lemma linear_prime {m : ℕ} (hm : 41 ≤ m)
    (s : m^2 + m + 41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3) :
    Nat.Prime (3*m-1) := by
  let v := 3*m-1
  have hv : 1 < v := by unfold v; omega
  have dv : v ∣ (m^2+1)*(3*m-1)*(m^2+m+41) := (dvd_mul_left v _).mul_right _
  have lr := rough_dvd hv dv s
  by_contra comp
  have sq := Nat.minFac_sq_le_self (by omega : 0 < v) comp
  have a : (m^2 + m + 41)^2 < v^3 := by
    apply (Nat.pow_lt_pow_left lr (by decide : 2 ≠ 0)).trans_le
    rw [← pow_mul,show 3*2 = 2*3 by decide,pow_mul]
    exact Nat.pow_le_pow_left sq _
  have b : v^3 ≤ (m^2 + m + 41)^2 := by
    calc
      _ ≤ (3*m)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = 27*m^3 := by ring
      _ ≤ m*m^3 := Nat.mul_le_mul_right _ (by omega)
      _ = (m^2)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  exact a.not_ge b

lemma triple_survives {m : ℕ} (hm : 41 ≤ m) (a : Nat.Prime (m^2+1))
    (b : Nat.Prime (3*m-1)) (c : Nat.Prime (m^2+m+41)) :
    m^2 + m + 41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3 := by
  have bnd : m^2 + m + 41 < m^3 := by
    nlinarith [Nat.mul_le_mul_right (m^2) hm]
  have gt := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le a.one_lt b.one_lt.le) c.one_lt.le
  apply (cube_sieve gt).mpr
  intro p pp le dv
  have low : m ≤ p := by
    rw [pp.dvd_mul,pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp a,
        Nat.prime_dvd_prime_iff_eq pp b,Nat.prime_dvd_prime_iff_eq pp c] at dv
    rcases dv with (rfl | rfl) | rfl
    · nlinarith
    · omega
    · omega
  exact bnd.not_ge ((Nat.pow_le_pow_left low 3).trans le)

/-- Interchange the input and prime sums. Roughness makes the
inner count a zero-one indicator, so there is no multiplicity loss. -/
theorem incidence (S : Finset ℕ) (f g : ℕ → ℕ) (B : ℕ)
    (size : ∀ m ∈ S, 1 < f m ∧ f m ≤ g m ∧ g m < (B+1)^2)
    (rough : ∀ m ∈ S, g m < (f m).minFac^3) :
    (∑ p ∈ Icc 2 B, (S.filter fun m => p.Prime ∧ g m < p^3 ∧
      p^2 ≤ f m ∧ p ∣ f m).card) = (S.filter fun m => ¬ (f m).Prime).card := by
  let hit (p m : ℕ) : Prop := p.Prime ∧ g m < p^3 ∧ p^2 ≤ f m ∧ p ∣ f m
  let inst (p m : ℕ) : Decidable (hit p m) := by unfold hit; infer_instance
  have col (m) (mem : m ∈ S) :
      (∑ p ∈ Icc 2 B, if hit p m then 1 else 0) =
        if ¬ (f m).Prime then (1:ℕ) else 0 := by
    obtain ⟨lo,hi,sq⟩ := size m mem
    have eq (p) : hit p m ↔ ¬ (f m).Prime ∧ p = (f m).minFac :=
      single_charge lo hi (rough m mem)
    by_cases hp : (f m).Prime
    · simp [eq,hp]
    have le : (f m).minFac < B+1 :=
      (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        ((Nat.minFac_sq_le_self (by omega) hp).trans_lt (hi.trans_lt sq))
    have mem' : (f m).minFac ∈ Icc 2 B :=
      mem_Icc.mpr ⟨(Nat.minFac_prime lo.ne').two_le,by omega⟩
    simp [eq,hp,mem']
  calc
    _ = ∑ p ∈ Icc 2 B, ∑ m ∈ S, if hit p m then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro p _
      rw [sum_boole,Nat.cast_id]
    _ = ∑ m ∈ S, ∑ p ∈ Icc 2 B, if hit p m then (1:ℕ) else 0 := sum_comm
    _ = ∑ m ∈ S, if ¬ (f m).Prime then (1:ℕ) else 0 := sum_congr rfl col
    _ = _ := by rw [sum_boole,Nat.cast_id]

lemma two_tests (S : Finset ℕ) (a c : ℕ → Prop) [DecidablePred a] [DecidablePred c] :
    (S.filter fun m => a m ∧ c m).card + (S.filter fun m => ¬ a m).card +
      (S.filter fun m => ¬ c m).card =
      S.card + (S.filter fun m => ¬ a m ∧ ¬ c m).card := by
  have one := card_filter_add_card_filter_not (s := S) a
  have two := card_filter_add_card_filter_not (s := S.filter a) c
  have three := card_filter_add_card_filter_not (s := S.filter fun m => ¬ c m) a
  rw [filter_filter,filter_filter] at two three
  have e : (S.filter fun m => ¬ c m ∧ a m) = S.filter fun m => a m ∧ ¬ c m :=
    filter_congr fun _ _ => and_comm
  have f : (S.filter fun m => ¬ c m ∧ ¬ a m) = S.filter fun m => ¬ a m ∧ ¬ c m :=
    filter_congr fun _ _ => and_comm
  rw [e,f] at three
  omega

/-- Exact accounting on a dyadic interval. A simultaneous failure of
the two quadratic tests has been subtracted twice and is added back. -/
theorem count_identity (N : ℕ) (lo : 41 ≤ N) :
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    let A := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card
    let C := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card
    ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card +
      A + C = S.card + (S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card := by
  intro S A C
  have range' (m) (h : m ∈ S) : 41 ≤ m ∧ m ≤ 2*N := by
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp h).1
    omega
  have size (m) (h : m ∈ S) : 1 < m^2+1 ∧ m^2+m+41 < (2*N+1)^2 := by
    obtain ⟨l,u⟩ := range' m h
    have s := Nat.pow_le_pow_left u 2
    constructor <;> nlinarith
  have a : A = (S.filter fun m => ¬ (m^2+1).Prime).card := by
    refine incidence S (fun m => m^2+1) (fun m => m^2+m+41) (2*N)
      (fun m h => ⟨(size m h).1,by omega,(size m h).2⟩) ?_
    intro m h
    exact rough_dvd (size m h).1 ((dvd_mul_right _ (3*m-1)).mul_right _) (mem_filter.mp h).2
  have c : C = (S.filter fun m => ¬ (m^2+m+41).Prime).card := by
    refine incidence S (fun m => m^2+m+41) (fun m => m^2+m+41) (2*N)
      (fun m h => ⟨by omega,le_rfl,(size m h).2⟩) ?_
    intro m h
    exact rough_dvd (by omega : 1 < m^2+m+41) (dvd_mul_left _ _) (mem_filter.mp h).2
  have hits : ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime) =
      S.filter fun m => (m^2+1).Prime ∧ (m^2+m+41).Prime := by
    ext m
    simp only [S,mem_filter]
    constructor
    · rintro ⟨mem,ha,hb,hc⟩
      have lm := (mem_Ioc.mp mem).1
      exact ⟨⟨mem,triple_survives (by omega) ha hb hc⟩,ha,hc⟩
    · rintro ⟨⟨mem,h⟩,ha,hc⟩
      have lm := (mem_Ioc.mp mem).1
      exact ⟨mem,ha,linear_prime (by omega) h,hc⟩
  rw [hits,a,c]
  exact two_tests S (fun m => (m^2+1).Prime) (fun m => (m^2+m+41).Prime)

/-- The intersection is also a sum of congruence counts. A repeated prime
inside either quadratic contributes once, just as for the marginal sums. -/
theorem intersection (N : ℕ) (lo : 41 ≤ N) :
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    let D := ∑ p ∈ Icc 2 (2*N), ∑ q ∈ Icc 2 (2*N),
      ((S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧ p^2 ≤ m^2+1 ∧ p ∣ m^2+1).filter
        fun m => q.Prime ∧ m^2+m+41 < q^3 ∧ q^2 ≤ m^2+m+41 ∧ q ∣ m^2+m+41).card
    D = (S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card := by
  intro S D
  let g (m : ℕ) := m^2+m+41
  let f (m : ℕ) := m^2+1
  let U (p : ℕ) := S.filter fun m => p.Prime ∧ g m < p^3 ∧ p^2 ≤ f m ∧ p ∣ f m
  let T := S.filter fun m => ¬ (g m).Prime
  have size (m) (h : m ∈ S) : 1 < f m ∧ f m ≤ g m ∧ g m < (2*N+1)^2 := by
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp h).1
    have s := Nat.pow_le_pow_left u 2
    unfold f g
    constructor
    · nlinarith
    exact ⟨by omega,by nlinarith⟩
  have col (p) : (∑ q ∈ Icc 2 (2*N),
      ((U p).filter fun m => q.Prime ∧ g m < q^3 ∧ q^2 ≤ g m ∧ q ∣ g m).card) =
      (T.filter fun m => p.Prime ∧ g m < p^3 ∧ p^2 ≤ f m ∧ p ∣ f m).card := by
    have sz (m) (h : m ∈ U p) : 1 < g m ∧ g m ≤ g m ∧ g m < (2*N+1)^2 := by
      obtain ⟨l,r,s⟩ := size m (mem_filter.mp h).1
      exact ⟨l.trans_le r,le_rfl,s⟩
    have rg (m) (h : m ∈ U p) : g m < (g m).minFac^3 :=
      rough_dvd (sz _ h).1 (dvd_mul_left _ _) (mem_filter.mp (mem_filter.mp h).1).2
    rw [incidence _ g g _ sz rg]
    unfold T U
    rw [filter_filter]
    conv_rhs => rw [filter_filter]
    exact congrArg Finset.card (filter_congr fun _ _ => and_comm)
  have rt (m) (h : m ∈ T) : g m < (f m).minFac^3 :=
    rough_dvd (size _ (mem_filter.mp h).1).1
      ((dvd_mul_right _ (3*m-1)).mul_right _) (mem_filter.mp (mem_filter.mp h).1).2
  calc
    D = ∑ p ∈ Icc 2 (2*N), (T.filter fun m =>
        p.Prime ∧ g m < p^3 ∧ p^2 ≤ f m ∧ p ∣ f m).card :=
      sum_congr rfl fun p _ => col p
    _ = (T.filter fun m => ¬ (f m).Prime).card :=
      incidence T f g _ (fun m h => size m (mem_filter.mp h).1) rt
    _ = _ := by
      unfold T
      rw [filter_filter]
      exact congrArg Finset.card (filter_congr fun _ _ => and_comm)

/-- An exact criterion involving only primes up to twice the start of
the interval and the small-prime sieve. -/
theorem interval_iff (N : ℕ) (lo : 41 ≤ N) :
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    let A := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card
    let C := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card
    let D := ∑ p ∈ Icc 2 (2*N), ∑ q ∈ Icc 2 (2*N),
      ((S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧ p^2 ≤ m^2+1 ∧ p ∣ m^2+1).filter
        fun m => q.Prime ∧ m^2+m+41 < q^3 ∧ q^2 ≤ m^2+m+41 ∧ q ∣ m^2+m+41).card
    (∃ m ∈ Ioc N (2*N), (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime) ↔
      A+C < S.card+D := by
  intro S A C D
  have h : ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card + A + C = S.card + D := by
    have eq : D = (S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card := intersection N lo
    rw [eq]
    exact count_identity N lo
  rw [← h,← filter_nonempty_iff,← card_pos]
  omega

theorem tail_iff : OMA.R_oeis_a259645_R1.H2 ↔
    ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧ 41 ≤ N ∧
      let S := (Ioc N (2*N)).filter fun m =>
        m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
      let A := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
        p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card
      let C := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
        p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card
      let D := ∑ p ∈ Icc 2 (2*N), ∑ q ∈ Icc 2 (2*N),
        ((S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧ p^2 ≤ m^2+1 ∧ p ∣ m^2+1).filter
          fun m => q.Prime ∧ m^2+m+41 < q^3 ∧ q^2 ≤ m^2+m+41 ∧ q ∣ m^2+m+41).card
      A+C < S.card+D := by
  constructor
  · intro tail X
    obtain ⟨m,hm,triple⟩ := tail (X+1000) (by omega)
    refine ⟨m-1,by omega,by omega,(interval_iff _ (by omega)).mp ?_⟩
    exact ⟨m,mem_Ioc.mpr ⟨by omega,by omega⟩,triple⟩
  · intro sieve X _
    obtain ⟨N,h,l,pass⟩ := sieve X
    obtain ⟨m,mem,triple⟩ := (interval_iff N l).mpr pass
    exact ⟨m,h.trans_lt (mem_Ioc.mp mem).1,triple⟩

/-- A common divisor of the two quadratic values is supported at 1601.
Subtract the polynomials, then set m equal to −40 modulo that divisor. -/
lemma collision {m d : ℕ} (a : d ∣ m^2+1) (c : d ∣ m^2+m+41) : d ∣ 1601 := by
  have t : d ∣ m+40 := (Nat.dvd_add_iff_right a).mpr (by
    rw [show m^2+1+(m+40) = m^2+m+41 by ring]
    exact c)
  have u := dvd_add a (t.mul_left 40)
  rw [show m^2+1+40*(m+40) = m*(m+40)+1601 by ring] at u
  exact (Nat.dvd_add_iff_right (t.mul_left m)).mpr u

/-- Beyond this cutoff the double sum for the intersection has no
diagonal terms. -/
theorem off_diagonal {m p q : ℕ} (lo : 65536 ≤ m)
    (hp : m^2+m+41 < p^3) (a : p ∣ m^2+1) (c : q ∣ m^2+m+41) : p ≠ q := by
  rintro rfl
  have l := Nat.le_of_dvd (by decide : 0 < 1601) (collision a c)
  have v := Nat.pow_le_pow_left l 3
  have u := Nat.pow_le_pow_left lo 2
  omega

lemma left_residue {m p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (a : p ∣ m^2+1) :
    p % 4 = 1 := by
  have inst : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr a
  push_cast at h
  have sq : IsSquare (-1 : ZMod p) := by
    rw [← eq_neg_of_add_eq_zero_left h]
    exact IsSquare.sq _
  exact (Nat.odd_mod_four_iff.mp (hp.mod_two_eq_one_iff_ne_two.mpr odd)).resolve_right
    (ZMod.exists_sq_eq_neg_one_iff.mp sq)

/-- Completing the square produces the discriminant −163. Reciprocity
turns this into a condition modulo a fixed prime for the outer sum. -/
lemma right_residue {m p : ℕ} (hp : p.Prime) (odd : p ≠ 2) (c : p ∣ m^2+m+41) :
    IsSquare (p : ZMod 163) := by
  have inst : Fact p.Prime := ⟨hp⟩
  have fact : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  by_cases eq : p = 163
  · rw [eq,ZMod.natCast_self]
    exact ⟨0,by simp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr c
  push_cast at h
  have sq : IsSquare (-((163:ℕ) : ZMod p)) := by
    have u : (2*(m:ZMod p)+1)^2 = -((163:ℕ) : ZMod p) := by
      push_cast
      linear_combination 4*h
    rw [← u]
    exact IsSquare.sq _
  rcases Nat.odd_mod_four_iff.mp (hp.mod_two_eq_one_iff_ne_two.mpr odd) with one | three
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 163) one (by decide)).mp
    have neg : IsSquare (-1 : ZMod p) :=
      ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    simpa using neg.mul sq
  · by_contra ns
    have s := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three three
      (by decide : (163:ℕ)%4 = 3) eq).mpr ns
    have nz : ((163:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hp fact.out]
      exact eq
    have neg : IsSquare (-1 : ZMod p) := by
      simpa only [neg_mul,mul_inv_cancel₀ nz] using sq.mul s.inv
    exact ZMod.exists_sq_eq_neg_one_iff.mp neg three

lemma square_class (p : ℕ) :
    IsSquare (p : ZMod 163) ↔
      (p : ZMod 163) ∈ (univ : Finset (ZMod 163)).image (fun a => a^2) := by
  simp only [mem_image,mem_univ,true_and,pow_two,IsSquare,eq_comm]

/-- No information is lost when the outer indices are restricted to
one class modulo 4 for the first quadratic or squares modulo 163 for
the second quadratic. -/
theorem classes (N : ℕ) (S : Finset ℕ) :
    (∑ p ∈ (Icc 2 (2*N)).filter (fun p => p % 4 = 1), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card) =
      (∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card) ∧
    (∑ p ∈ (Icc 2 (2*N)).filter (fun p : ℕ =>
      (p : ZMod 163) ∈ (univ : Finset (ZMod 163)).image (fun a => a^2)), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card) =
      (∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card) := by
  have ne (m p : ℕ) (h : m^2+m+41 < p^3) : p ≠ 2 := by
    rintro rfl
    omega
  constructor
  · rw [sum_filter]
    apply sum_congr rfl
    intro p _
    split
    · rfl
    next no =>
      symm
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro m _ ⟨hp,lt,_,dv⟩
      exact no (left_residue hp (ne m p lt) dv)
  · rw [sum_filter]
    apply sum_congr rfl
    intro p _
    split
    · rfl
    next no =>
      symm
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro m _ ⟨hp,lt,_,dv⟩
      exact no ((square_class p).mp (right_residue hp (ne m p lt) dv))


/-- Production of survivors with all three values free of the small primes.
Only nonempty intervals are required, with no specified rate. -/
def H1 : Prop :=
  ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    0 < S.card

/-- Marginal upper estimate for the medium prime divisors of m²+1. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    let A := ∑ p ∈ (Icc 2 (2*N)).filter (fun p => p % 4 = 1), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card
    20*A ≤ 9*S.card

/-- The corresponding marginal estimate for m²+m+41. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    let C := ∑ p ∈ (Icc 2 (2*N)).filter (fun p : ℕ =>
      (p : ZMod 163) ∈ (univ : Finset (ZMod 163)).image (fun a => a^2)), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card
    20*C ≤ 9*S.card

/-- With the proposed margins, at least one tenth of the survivors
work. The double failures give an additional term in this lower bound. -/
theorem positive_share (ha : H2) (hc : H3) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N →
    let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
    S.card + 10*(S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card ≤
      10 * ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card := by
  obtain ⟨ka,aa⟩ := ha
  obtain ⟨kc,cc⟩ := hc
  refine ⟨ka+kc+41,?_⟩
  intro N lo S
  let A := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+1 ∧ p ∣ m^2+1).card
  let C := ∑ p ∈ Icc 2 (2*N), (S.filter fun m => p.Prime ∧ m^2+m+41 < p^3 ∧
      p^2 ≤ m^2+m+41 ∧ p ∣ m^2+m+41).card
  have a : 20*A ≤ 9*S.card := by
    unfold A
    rw [← (classes N S).1]
    exact aa N (by omega)
  have c : 20*C ≤ 9*S.card := by
    unfold C
    rw [← (classes N S).2]
    exact cc N (by omega)
  have eq : ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card +
      A + C = S.card + (S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card := count_identity N (by omega)
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a259645_R1.H2 := by
  intro pop ha hc M _
  obtain ⟨K,share⟩ := positive_share ha hc
  obtain ⟨N,lo,nonempty⟩ := pop (M+K)
  let S := (Ioc N (2*N)).filter fun m =>
      m^2+m+41 < ((m^2+1)*(3*m-1)*(m^2+m+41)).minFac^3
  have spos : 0 < S.card := nonempty
  have lower : S.card + 10*(S.filter fun m => ¬ (m^2+1).Prime ∧ ¬ (m^2+m+41).Prime).card ≤
      10 * ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card := share N (by omega)
  have hits : 0 < ((Ioc N (2*N)).filter fun m => (m^2+1).Prime ∧ (3*m-1).Prime ∧ (m^2+m+41).Prime).card := by omega
  obtain ⟨m,mem⟩ := card_pos.mp hits
  obtain ⟨b,triple⟩ := mem_filter.mp mem
  exact ⟨m,lt_of_le_of_lt (by omega : M ≤ N) (mem_Ioc.mp b).1,triple⟩

end OMA.R_oeis_a259645_R1_H2_R2
