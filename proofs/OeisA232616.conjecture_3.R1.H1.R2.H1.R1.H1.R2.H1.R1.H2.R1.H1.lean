import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1

/-
Use the one-row Smith factor in simultaneous adelic comparison
(OpenAI, Simultaneous adelic comparison and arithmetic tensor geometry,
Theorem 1.3 and the discussion of rank and height).
For the nonzero integral row [u,v] at scale one, the total finite loss
is log(gcd(u,v)). Contraction against [-1,1] bounds this by log(v-u).
We prove the multiplicative version here. After removing the common
content, each primitive coordinate divides a power of a separate factor
of the base. The argument also works when the base and t share primes.
-/
namespace SquareExponent

/-- Split the primitive coordinates over the base, using a single gcd. -/
private lemma primitive {U V x n : ℕ} (h : U.Coprime V)
    (hu : U ∣ x^n) (hv : V ∣ x^n) :
    ∃ a b : ℕ, a*b = x ∧ U ∣ a^n ∧ V ∣ b^n := by
  let a := U.gcd x
  let b := x / a
  have hab : a*b = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right U x)
  refine ⟨a, b, hab, ?_, ?_⟩
  · have hpow : gcd U (x^n) ∣ (gcd U x)^n := gcd_pow_right_dvd_pow_gcd
    rw [gcd_eq_nat_gcd, gcd_eq_nat_gcd, Nat.gcd_eq_left_iff_dvd.mpr hu] at hpow
    exact hpow
  · have hcop : V.Coprime a := h.symm.coprime_dvd_right (Nat.gcd_dvd_left U x)
    apply (hcop.pow_right n).dvd_of_dvd_mul_left
    rw [← mul_pow, hab]
    exact hv

/-- The common finite loss is bounded by the difference of the coordinates. -/
private lemma row_bound {u v x n : ℕ} (hx : 0 < x) (hu : 0 < u) (hlt : u < v)
    (hprod : u*v = x^n) :
    ∃ a b : ℕ, a*b = x ∧ u ≤ (v-u)*(min a b)^n := by
  let g := u.gcd v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have gu : g ∣ u := Nat.gcd_dvd_left _ _
  have gv : g ∣ v := Nat.gcd_dvd_right _ _
  have hcost : g ≤ v-u := Nat.le_of_dvd (by omega) (Nat.dvd_sub gv gu)
  have hU : u/g ∣ x^n := by
    rw [← hprod]
    exact dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd gu) _
  have hV : v/g ∣ x^n := by
    rw [← hprod]
    exact dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd gv) _
  obtain ⟨a,b,hab,ha,hb⟩ := primitive (Nat.coprime_div_gcd_div_gcd hg) hU hV
  have ha' : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hab; omega)
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hab; omega)
  refine ⟨a,b,hab,?_⟩
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact (Nat.mul_div_cancel' gu).symm.le.trans
      (Nat.mul_le_mul hcost (Nat.le_of_dvd (pow_pos ha' n) ha))
  · rw [min_eq_right h]
    exact hlt.le.trans ((Nat.mul_div_cancel' gv).symm.le.trans
      (Nat.mul_le_mul hcost (Nat.le_of_dvd (pow_pos hb' n) hb)))

/-- Two different integral factors of a nonsquare up to 600 have a
multiplicative gap of at least 25/24. -/
private lemma gap {a b x : ℕ} (he : a*b=x) (hh : x ≤ 600) (hn : ¬ IsSquare x) :
    25 * (min a b)^2 ≤ 24*x := by
  have step (u v : ℕ) (h : u*v = x) (hle : u ≤ v) : 25*u^2 ≤ 24*x := by
    have hlt : u < v := hle.lt_of_ne (fun e => hn ⟨u, by rw [← h,e]⟩)
    have h24 : u ≤ 24 := by
      by_contra! ht
      have hlarge := Nat.mul_le_mul (show 25 ≤ u by omega) (show 25 ≤ v by omega)
      omega
    nlinarith [Nat.mul_le_mul_left u (show u+1 ≤ v by omega)]
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact step a b he h
  · rw [min_eq_right h]
    exact step b a ((mul_comm b a).trans he) h

private lemma exponential (n : ℕ) (h : 225 ≤ n) : 8*n*24^n < 25^n := by
  induction n, h using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    calc
      8*(n+1)*(24^n*24) = (8*(n+1)*24)*24^n := by ring
      _ ≤ (8*n*25)*24^n := Nat.mul_le_mul_right _ (by omega)
      _ = 8*n*24^n*25 := by ring
      _ < 25^n*25 := Nat.mul_lt_mul_of_pos_right ih (by decide)

private lemma cutoff {x z n t : ℕ} (hl : 300 < x) (hh : x ≤ 600)
    (hn : 1 < n) (hnx : ¬ IsSquare x) (ht : n = t^2)
    (he : x^n + n = z^2) : n < 225 := by
  have hv : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega] at ht
    norm_num at ht
    omega
  have hlt : t < z := by
    by_contra! h
    have hh' := Nat.pow_le_pow_left h 2
    have hp : 0 < x^n := pow_pos (by omega) _
    omega
  let u := z-t
  let v := z+t
  have hu : 0 < u := by dsimp [u]; omega
  have hz : u+t = z := by dsimp [u]; omega
  have hd : v = u+2*t := by dsimp [u,v]; omega
  have hp : u*v = x^n := by
    rw [hd]
    rw [← hz] at he
    nlinarith only [he, ht]
  obtain ⟨a,b,hab,hrow⟩ := row_bound (by omega : 0 < x) hu (by omega : u < v) hp
  have hclose : v ≤ 2*u := by
    have hlow : 8*n < x^n := by
      have h2 : n < 2^n := Nat.lt_two_pow_self
      have h8 : 8 ≤ 4^n :=
        (show 8 ≤ (4:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hn)
      calc
        8*n < 8*2^n := by omega
        _ ≤ 4^n*2^n := Nat.mul_le_mul_right _ h8
        _ = 8^n := by rw [← mul_pow, show (4:ℕ)*2 = 8 by decide]
        _ ≤ x^n := Nat.pow_le_pow_left (by omega) n
    by_contra! h
    have hmul := Nat.mul_le_mul (show u ≤ 2*t by omega) (show v ≤ 4*t by omega)
    nlinarith only [hmul, hp, ht, hlow]
  have hsize : x^n ≤ 8*n*((min a b)^2)^n := by
    rw [show v-u = 2*t by omega] at hrow
    calc
      x^n = u*v := hp.symm
      _ ≤ u*(2*u) := Nat.mul_le_mul_left _ hclose
      _ = 2*u^2 := by ring
      _ ≤ 2*(2*t*(min a b)^n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow 2)
      _ = 8*n*((min a b)^2)^n := by rw [ht, Nat.pow_right_comm (min a b) 2]; ring
  have hgap := Nat.pow_le_pow_left (gap hab hh hnx) n
  rw [mul_pow, mul_pow] at hgap
  have hbound : 25^n * x^n ≤ (8*n*24^n)*x^n := by
    calc
      _ ≤ 25^n * (8*n*((min a b)^2)^n) := Nat.mul_le_mul_left _ hsize
      _ = 8*n*(25^n*((min a b)^2)^n) := by ring
      _ ≤ 8*n*(24^n*x^n) := Nat.mul_le_mul_left _ hgap
      _ = _ := by ring
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_right (exponential n h) (pow_pos (by omega : 0 < x) n)).not_ge hbound

/-- Test the square residue classes modulo five small integers. -/
private def passes (y : ℕ) : Bool :=
  Nat.testBit 1904012832374999573601999487507 (y % 105) &&
  Nat.testBit 161248945018775643494610436627 (y % 99) &&
  Nat.testBit 526807005835216593886842679 (y % 89) &&
  Nat.testBit 340831 (y % 23) &&
  Nat.testBit 1550432784880709368503235994227 (y % 101)

private lemma residue (z p mask : ℕ) (hp : 0 < p)
    (hc : ∀ b : Fin p, Nat.testBit mask (b.val^2 % p) = true) :
    Nat.testBit mask (z^2 % p) = true := by
  rw [Nat.pow_mod]
  exact hc ⟨z % p, Nat.mod_lt _ hp⟩

private lemma square_passes (z : ℕ) : passes (z^2) = true := by
  simp only [passes, Bool.and_eq_true]
  repeat' first | constructor | exact residue z _ _ (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma finite_test : ∀ i : Fin 150, ∀ j : Fin 6,
    passes ((302+2*i.val)^((3+2*j.val)^2) + (3+2*j.val)^2) = false := by
  decide +kernel

private lemma small {x z t : ℕ} (hl : 300 < x) (hh : x ≤ 600) (hx : Even x)
    (ht : 1 < t^2) (ho : ¬ 2 ∣ t^2) (hb : t^2 < 225)
    (he : x^(t^2)+t^2 = z^2) : False := by
  have hodd : ¬ 2 ∣ t := fun h => ho (dvd_pow h (by decide))
  have hlt : t < 15 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hge : 1 < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  rw [even_iff_two_dvd] at hx
  let i : Fin 150 := ⟨(x-302)/2, by omega⟩
  let j : Fin 6 := ⟨(t-3)/2, by omega⟩
  have hi : 302+2*i.val = x := by dsimp [i]; omega
  have hj : 3+2*j.val = t := by dsimp [j]; omega
  have hm := finite_test i j
  rw [hi, hj, he, square_passes] at hm
  contradiction

end SquareExponent

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro x z n t hl hh _ _ hn ho hx _ hnx _ _ ht _ _ _ he
  have hb := SquareExponent.cutoff hl hh hn hnx ht he
  subst n
  exact SquareExponent.small hl hh hx hn ho hb he
