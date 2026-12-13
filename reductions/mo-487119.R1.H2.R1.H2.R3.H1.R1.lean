import OMAReductions.R_mo_487119_R1_H2_R1_H2_R3
import Mathlib

/-
# A bounded two-prime covering problem for MO 487119
Credit: @Aranduil. Source: https://mathoverflow.net/questions/487119
Uses the scalar trajectory obstruction and certificate_sound from @Ha-Yo-Han's
parent reduction. The support decomposition and the exponent cap adapt the
corresponding lemmas for 7 there.

* If the orbit avoids a second prime, it has consecutive blocks of length
  (p+1)/2. In block b the difference W(j)-(2j+1) is b(p-1). For ANY odd
  r coprime to p-1 with 1<r≤p/2, one of the first r blocks forces a gcd
  divisible by r. Therefore q must divide an entry of one of those blocks,
  and in particular q < (2r-1)p.
* The case p<37 is closed for arbitrary positive exponents. The certificates
  jump to the next odd multiple of p or q and check whole intervals at once.
* For larger p, forget the exponents altogether. The orbit V for p*q agrees
  with every orbit for p^a*q^b as long as V<p². A residue covering property
  of that short prefix suffices. H1 and H2 are conjectural sufficient conditions.
-/

namespace OMA.R_mo_487119_R1_H2_R1_H2_R3_H1_R1
open OMA.S_mo_487119 OMA.R_mo_487119_R1_H2_R1_H2_R3
noncomputable section

variable {n p r a : ℕ}

lemma congruence {c d : ℕ} (hr : 1 < r) (cop : d.Coprime r) :
    ∃ j < r, r ∣ c + j*d := by
  obtain ⟨t,_,ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hr
  let m := r-c%r
  have h : d*t ≡ 1 [MOD r] := ht.trans (Nat.mod_eq_of_lt hr).symm
  have e : (m*t%r)*d ≡ m [MOD r] := by
    calc
      _ ≡ m*t*d [MOD r] := (Nat.mod_modEq _ _).mul_right _
      _ = m*(d*t) := by ring
      _ ≡ m*1 [MOD r] := h.mul_left _
      _ = _ := by simp
  have f : c + m ≡ 0 [MOD r] := by
    calc
      _ ≡ c%r + m [MOD r] := (Nat.mod_modEq _ _).symm.add_right _
      _ = r := Nat.add_sub_of_le (Nat.mod_lt c (by omega)).le
      _ ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  exact ⟨m*t%r,Nat.mod_lt _ (by omega),Nat.modEq_zero_iff_dvd.mp ((e.add_left _).trans f)⟩

lemma end_gcd (dvd : p ∣ n) (low : p ≤ n.minFac)
    (b : ℕ) (hb : 2*b+1 < p) : Nat.gcd ((2*b+1)*p) n = p := by
  have cop := Nat.coprime_of_lt_minFac (by omega : 2*b+1 ≠ 0) (hb.trans_le low)
  rw [cop.symm.gcd_mul_left_cancel,Nat.gcd_eq_left dvd]

lemma little_divisor {d : ℕ} (low : p ≤ n.minFac) (dvd : d ∣ n)
    (hd : 1 < d) (sm : d < p*p) : d.Prime := by
  obtain ⟨q,hq,hg⟩ := Nat.exists_prime_and_dvd hd.ne'
  obtain ⟨k,rfl⟩ := hg
  by_cases h : k = 1
  · simpa [h] using hq
  have a := low.trans (Nat.minFac_le_of_dvd hq.two_le (dvd_trans (dvd_mul_right q k) dvd))
  have b := low.trans (Nat.minFac_le_of_dvd (show 2 ≤ k from Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨by rintro rfl; simp at hd,h⟩) (dvd_trans (dvd_mul_left k q) dvd))
  exact (not_lt.mpr (Nat.mul_le_mul a b) sm).elim

lemma first_large (low : p ≤ n.minFac) (pa : p = 2*a+1) (b u : ℕ)
    (hb : b < a) (hu : u < a) :
    let w := 2*b*p + (2*u+1)
    Nat.gcd w n = 1 ∨ (Nat.gcd w n).Prime ∧ p < Nat.gcd w n := by
  let w := 2*b*p + (2*u+1)
  by_cases h : Nat.gcd w n = 1
  · exact Or.inl h
  have pos : 0 < w := by unfold w; omega
  have small : w < p*p := by
    unfold w
    nlinarith only [Nat.mul_le_mul_right p (show 2*b+1 ≤ p by omega),
      show 2*u+1 < p by omega]
  have p₀ : 1 < Nat.gcd w n := by have := Nat.gcd_pos_of_pos_left n pos; omega
  have prime := little_divisor low (Nat.gcd_dvd_right w n) p₀
    ((Nat.le_of_dvd pos (Nat.gcd_dvd_left w n)).trans_lt small)
  refine Or.inr ⟨prime,?_⟩
  refine lt_of_le_of_ne (low.trans (Nat.minFac_le_of_dvd p₀ (Nat.gcd_dvd_right w n))) ?_
  intro e
  have m : p ∣ w := e.symm ▸ Nat.gcd_dvd_left w n
  have y := (Nat.dvd_add_right (dvd_mul_left p (2*b))).mp m
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*u+1) (by omega : 2*u+1 < p)) y

set_option maxHeartbeats 1000000 in
lemma must_hit (W : ℕ → ℕ) (init : W 0 = 1)
    (step : ∀ j, W (j+1) = W j + 1 + Nat.gcd (W j) n)
    (fin : finalB n = n) (dvd : p ∣ n) (low : p ≤ n.minFac)
    (pa : p = 2*a+1) (big : p*p ≤ n)
    (odd : Odd r) (hr : 1 < r) (ra : r ≤ a) (cop : (p-1).Coprime r) :
    ∃ b < r, ∃ u < a, ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ n ∧
      W (b*(a+1)+u) = 2*b*p+(2*u+1) ∧ Nat.gcd (W (b*(a+1)+u)) n = q := by
  by_contra fail
  have fill (b : ℕ) (hb : b < r) (start : W (b*(a+1)) = 2*b*p+1) :
      ∀ u ≤ a, W (b*(a+1)+u) = 2*b*p+(2*u+1) := by
    intro u hu
    induction u with
    | zero => simpa using start
    | succ u ih =>
      have hu' : u < a := hu
      have e := ih hu'.le
      have good : Nat.gcd (2*b*p+(2*u+1)) n = 1 := by
        rcases first_large low pa b u (hb.trans_le ra) hu' with yes|⟨prime,gt⟩
        · exact yes
        exact (fail ⟨b,hb,u,hu',_,prime,gt,Nat.gcd_dvd_right _ _,e,by rw [e]⟩).elim
      rw [← add_assoc,step,e,good]
      omega
  have origins : ∀ b < r, W (b*(a+1)) = 2*b*p+1 := by
    intro b hb
    induction b with
    | zero => simp [init]
    | succ b ih =>
      have h : b < r := by omega
      have last := fill b h (ih h) a le_rfl
      have z : W (b*(a+1)+a) = (2*b+1)*p := by
        rw [last,← pa,add_mul,one_mul]
      rw [Nat.succ_mul,← add_assoc,step,z,end_gcd dvd low b (by omega)]
      ring
  obtain ⟨b,hb,db⟩ := congruence (c := 2*n-1) hr cop
  obtain ⟨u,hu,du⟩ := congruence (c := 2*(b*(a+1))+1) hr (Nat.coprime_two_left.mpr odd)
  let j := b*(a+1)+u
  have small : j < n-1 := by
    have bd := Nat.mul_le_mul_right (a+1) (hb.trans_le ra).le
    unfold j
    rw [pa] at big
    have t : j + 1 < n := by unfold j; nlinarith
    unfold j at t
    omega
  have d : r ∣ 2*j+1 := by
    rw [show 2*j+1 = 2*(b*(a+1))+1 + u*2 by unfold j; ring]
    exact du
  have e : 2*n-1+W j = (2*n-1+b*(p-1))+(2*j+1) := by
    have hd : p-1=2*a := by omega
    unfold j
    rw [fill b hb (origins b hb) u (hu.trans_le ra).le,hd,pa]
    ring
  have g := walk_coprime W init step (by omega) fin small
  have dv := Nat.dvd_gcd (show r ∣ 2*n-1+W j by rw [e]; exact dvd_add db d) d
  rw [g.gcd_eq_one] at dv
  exact (ne_of_gt hr) (Nat.dvd_one.mp dv)

variable {q : ℕ}

lemma near_constraints (hp : p.Prime) (op : Odd p) (lt : p < q)
    (dp : p ∣ n) (hq : q.Prime) (dq : q ∣ n) (pos : 0 < n)
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q)
    (fin : finalB n = n) : (∀ r : ℕ, Odd r → 1 < r → 2*r+1 ≤ p → (p-1).Coprime r →
      q < (2*r-1)*p ∧ ∃ b < r, ∃ u < p/2, q ∣ 2*b*p+(2*u+1)) := by
  intro r od hr le cop
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w n)
  have sw (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) n := rfl
  have pm := (Nat.coprime_primes hp hq).mpr lt.ne
  have size := Nat.le_of_dvd pos (pm.mul_dvd_of_dvd_of_dvd dp dq)
  have big := (Nat.mul_le_mul_left p lt.le).trans size
  have low : p ≤ n.minFac := by
    have ns : n ≠ 1 := by have := Nat.le_of_dvd pos dp; omega
    rcases support _ (Nat.minFac_prime ns) (Nat.minFac_dvd n) with e|e <;> omega
  have po := Nat.odd_iff.mp op
  obtain ⟨b,hb,u,hu,s,ps,gt,sd,eq,gcd⟩ :=
    must_hit (p := p) (a := p/2) W rfl sw fin dp low (by omega) big od hr (by omega) cop
  have se : s = q := (support s ps sd).resolve_left gt.ne'
  have div : q ∣ 2*b*p+(2*u+1) := by rw [← se,← gcd,← eq]; exact Nat.gcd_dvd_left _ _
  refine ⟨(Nat.le_of_dvd (by omega) div).trans_lt ?_,b,hb,u,hu,div⟩
  have e := Nat.mul_le_mul_right p (show 2*b+1 ≤ 2*r-1 by omega)
  rw [add_mul,one_mul] at e
  omega

lemma small_ranges (hp : p.Prime) (ns : p ≠ 7) (small : p < 37) (op : Odd p)
    (tiny : p = 3 ∨ p = 5 → q < 64)
    (near : (∀ r : ℕ, Odd r → 1 < r → 2*r+1 ≤ p → (p-1).Coprime r →
      q < (2*r-1)*p ∧ ∃ b < r, ∃ u < p/2, q ∣ 2*b*p+(2*u+1))) :
    (p = 3 ∧ q < 64 ∨
      p = 5 ∧ q < 64 ∨
      p = 11 ∧ q < 55 ∨
      p = 13 ∧ q < 117 ∨
      p = 17 ∧ q < 85 ∨
      p = 19 ∧ q < 171 ∨
      p = 23 ∧ q < 115 ∨
      p = 29 ∧ q < 145 ∨
      p = 31 ∧ q < 403) := by
  have cases : p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    have := Nat.odd_iff.mp op
    have hh : ∀ t : Fin 37, t.val.Prime → t.val % 2 = 1 → t.val ≠ 7 →
        t.val = 3 ∨ t.val = 5 ∨ t.val = 11 ∨ t.val = 13 ∨ t.val = 17 ∨ t.val = 19 ∨
        t.val = 23 ∨ t.val = 29 ∨ t.val = 31 := by decide +kernel
    exact hh ⟨p,small⟩ hp this ns
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := tiny (Or.inl rfl); omega
  · have := tiny (Or.inr rfl); omega
  · have := (near 3 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 5 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 3 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 5 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 3 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 3 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega
  · have := (near 7 (Nat.odd_iff.mpr (by decide)) (by decide) (by decide) (by decide)).1; omega

/-- The squarefree orbit determines the common initial segment for every choice
of positive exponents. It suffices to see every residue modulo one auxiliary
integer at indices j with 2j+1 divisible by it. -/
lemma coverage_suffices (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (dp : p ∣ n) (dq : q ∣ n) (hn : 0 < n)
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q)
    (V : ℕ → ℕ) (orig : V 0 = 1)
    (go : ∀ j, V (j+1) = V j + 1 + Nat.gcd (V j) (p*q))
    (coverage : ∃ r : ℕ, 1 < r ∧ ∀ c < r, ∃ j, V j < p*p ∧ r ∣ 2*j+1 ∧ V j % r = c) : finalB n ≠ n := by
  obtain ⟨r,hr,cover⟩ := coverage
  let c := r-(2*n-1)%r
  have hc : 2*n-1+c ≡ 0 [MOD r] := by
    calc
      _ ≡ (2*n-1)%r+c [MOD r] := (Nat.mod_modEq _ _).symm.add_right c
      _ = r := Nat.add_sub_of_le (Nat.mod_lt _ (by omega)).le
      _ ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  obtain ⟨j,early,time,cong⟩ := cover (c%r) (Nat.mod_lt _ (by omega))
  have h := ((show V j ≡ c [MOD r] from cong).add_left (2*n-1)).trans hc
  have ds := ((Nat.coprime_primes hp hq).mpr lt.ne).mul_dvd_of_dvd_of_dvd dp dq
  have size := (Nat.mul_le_mul_left p lt.le).trans (Nat.le_of_dvd hn ds)
  have low : p ≤ n.minFac := by
    have ns : n ≠ 1 := by have := Nat.le_of_dvd hn dp; have := hp.one_lt; omega
    rcases support _ (Nat.minFac_prime ns) (Nat.minFac_dvd n) with e|e <;> omega
  have stable (w : ℕ) (pos : 0 < w) (hw : w < p*p) : Nat.gcd w n = Nat.gcd w (p*q) := by
    apply Nat.dvd_antisymm
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      by_cases one : Nat.gcd w n = 1
      · rw [one]; exact one_dvd _
      have gt : 1 < Nat.gcd w n := by have := Nat.gcd_pos_of_pos_left n pos;omega
      have pr := little_divisor low (Nat.gcd_dvd_right w n) gt
        ((Nat.le_of_dvd pos (Nat.gcd_dvd_left w n)).trans_lt hw)
      rcases support _ pr (Nat.gcd_dvd_right _ _) with ep|eq
      · rw [ep]; exact dvd_mul_right _ _
      · rw [eq]; exact dvd_mul_left _ _
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans ds)
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w n)
  have sw (i : ℕ) : W (i+1) = W i + 1 + Nat.gcd (W i) n := rfl
  have common (i : ℕ) (hi : V i < p*p) : W i = V i ∧ i+1 ≤ V i := by
    induction i with
    | zero => rw [orig]; exact ⟨rfl,le_rfl⟩
    | succ i ih =>
      rw [go] at hi ⊢
      obtain ⟨e,sm⟩ := ih (by omega)
      rw [sw,e,stable (V i) (by omega) (by omega)]
      exact ⟨rfl,by omega⟩
  obtain ⟨e,sm⟩ := common j early
  intro fin
  have gcd := (walk_coprime (j := j) W rfl sw hn fin (by omega)).gcd_eq_one
  rw [e] at gcd
  have dv := Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp h) time
  rw [gcd] at dv
  exact hr.ne' (Nat.dvd_one.mp dv)

variable {gap : ℕ → ℕ → ℕ}

lemma gap_rules (rule : ∀ p w, gap p w = (p - (w*(p/2+1))%p)%p)
    (odd : Odd p) (w : ℕ) :
    p ∣ w+2*gap p w ∧ ∀ i, i < gap p w → ¬ p ∣ w+2*i := by
  have ho := Nat.odd_iff.mp odd
  have pos : 0 < p := by omega
  let t := p/2+1
  have unit : 2*t ≡ 1 [MOD p] := by
    rw [show 2*t = p+1 by unfold t; omega]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)).add_right 1 |>.trans (by rw [zero_add])
  have h : w*t + gap p w ≡ 0 [MOD p] := by
    rw [rule]
    calc
      _ ≡ w*t%p + (p - (w*t)%p) [MOD p] := (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
      _ = p := Nat.add_sub_of_le (Nat.mod_lt _ pos).le
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  constructor
  · apply Nat.modEq_zero_iff_dvd.mp
    calc
      _ ≡ w*(2*t)+2*gap p w [MOD p] := by simpa using (unit.symm.mul_left w).add_right (2*gap p w)
      _ = 2*(w*t + gap p w) := by ring
      _ ≡ 0 [MOD p] := by simpa using h.mul_left 2
  intro i hi div
  have g : w*t+i ≡ 0 [MOD p] := by
    calc
      _ ≡ w*t+2*t*i [MOD p] := by simpa using (unit.symm.mul_right i).add_left (w*t)
      _ = (w+2*i)*t := by ring
      _ ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left div _)
  have e : i ≡ gap p w [MOD p] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (g.trans h.symm)
  have sm : gap p w < p := by rw [rule]; exact Nat.mod_lt _ pos
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt sm, Nat.mod_eq_of_lt (hi.trans sm)] at e
  exact hi.ne e

lemma sharpen_cap {d : ℕ} (hp : p.Prime) (a k : ℕ) (hd : d < p^(k+1)) (hpos : 0 < d) :
    Nat.gcd d (p^a) = Nat.gcd d (p^(min a k)) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p^a))
    have hbd := Nat.le_of_dvd hpos (Nat.gcd_dvd_left d (p^a))
    rw [hb] at hbd ⊢
    have hbk : b ≤ k := by
      by_contra! hn
      exact not_le.mpr hd ((Nat.pow_le_pow_right hp.pos hn).trans hbd)
    exact Nat.pow_dvd_pow p (le_min hba hbk)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.pow_dvd_pow p (min_le_left ..)))

variable {certifies : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}

set_option maxHeartbeats 1200000 in
lemma packed_sound (rule : (∀ p w, gap p w = (p - (w*(p/2+1))%p)%p))
    (zero : (∀ p q seed bound j w, certifies p q seed bound 0 j w = false))
    (step : (∀ p q seed bound fuel j w, certifies p q seed bound (fuel+1) j w =
        let k := min (gap p w) (gap q w)
        let i := gap p (2*j+1)
        let l := gap q (2*j+1)
        if i ≤ k ∧ j+i+1 < seed ∧ (w+2*i)%p = 1 then true
        else if l ≤ k ∧ j+l+1 < seed ∧ (w+2*l)%q = 1 then true
        else w+2*k < bound && certifies p q seed bound fuel (j+k+1) (w+2*k+1+Nat.gcd (w+2*k) seed)))
    {seed bound fuel : ℕ} (pos : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (dp : p ∣ n) (dq : q ∣ n) (ds : seed ∣ n)
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q)
    (stable : ∀ d, 0 < d → d < bound → Nat.gcd d n = Nat.gcd d seed)
    (cert : certifies p q seed bound fuel 0 1 = true) : finalB n ≠ n := by
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w n)
  have sw (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) n := rfl
  have run (f j w : ℕ) (h : 0 < w) (eq : W j = w)
      (hc : certifies p q seed bound f j w = true) : finalB n ≠ n := by
    induction f generalizing j w with
    | zero => simp [zero] at hc
    | succ f ih =>
      let k := min (gap p w) (gap q w)
      have block (i : ℕ) (hi : i ≤ k) : W (j+i) = w+2*i := by
        induction i with
        | zero => simpa using eq
        | succ i prev =>
          have lt : i < k := hi
          have cop : (w+2*i).Coprime n := Nat.coprime_of_dvd (by
            intro s hs sd sn
            rcases support s hs sn with rfl|rfl
            · exact (gap_rules rule op w).2 i (lt_of_lt_of_le lt (min_le_left _ _)) sd
            · exact (gap_rules rule oq w).2 i (lt_of_lt_of_le lt (min_le_right _ _)) sd)
          rw [← add_assoc,sw,prev lt.le,cop.gcd_eq_one]
          omega
      have win (r : ℕ) (pr : r.Prime) (od : Odd r) (dr : r ∣ n)
          (hit : let u := gap r (2*j+1)
                 u ≤ k ∧ j+u+1 < seed ∧ (w+2*u)%r = 1) : finalB n ≠ n := by
        let u := gap r (2*j+1)
        obtain ⟨inb,early,good⟩ := hit
        have dv := (gap_rules rule od (2*j+1)).1
        have le := Nat.le_of_dvd pos ds
        apply walk_obstruction (j := j+u) W rfl sw pos (by unfold u; omega) pr.one_lt dr
        · rw [show 2*(j+u)+1 = 2*j+1+2*u by ring]
          exact dv
        rw [block u inb]
        exact good.trans (Nat.mod_eq_of_lt pr.one_lt).symm
      rw [step] at hc
      dsimp only at hc
      split at hc
      · exact win p hp op dp (by assumption)
      split at hc
      · exact win q hq oq dq (by assumption)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ih (j+k+1) (w+2*k+1+Nat.gcd (w+2*k) seed) (by omega) ?_ hc.2
      rw [sw,block k le_rfl,stable _ (by omega) hc.1]
  exact run fuel 0 1 (by decide) rfl cert

/-- The same support decomposition as in the parent, with an arbitrary first prime. -/
lemma powers_of_support (hn : n ≠ 0) (dp : p ∣ n) (dq : q ∣ n)
    (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = p^a * q^b := by
  have aux (m : ℕ) (pos : 0 < m) (div : m ∣ n) : ∃ a b : ℕ, m = p^a * q^b := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases one : m = 1
      · exact ⟨0,0, by simp [one]⟩
      have hr := Nat.minFac_prime one
      obtain ⟨t,ht⟩ := Nat.minFac_dvd m
      have pt : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
      have smaller : t < m := by nlinarith [hr.two_le]
      obtain ⟨a,b,e⟩ := ih t smaller pt ((show t ∣ m from ⟨_, by simpa [mul_comm] using ht⟩).trans div)
      rcases support _ hr ((Nat.minFac_dvd m).trans div) with g|g
      · exact ⟨a+1,b, by rw [ht,g,e,pow_succ]; ring⟩
      · exact ⟨a,b+1, by rw [ht,g,e,pow_succ]; ring⟩
  obtain ⟨a,b,e⟩ := aux n (by omega) dvd_rfl
  refine ⟨a,b,?_,?_,e⟩
  · by_contra! h
    rw [e,show a=0 by omega,pow_zero,one_mul] at dp
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dp))
  · by_contra! h
    rw [e,show b=0 by omega,pow_zero,mul_one] at dq
    exact lt.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow dq))

lemma pure_certificates :
    ∃ test : ℕ → ℕ → ℕ → ℕ → ℕ → Bool,
      (∀ seed bound j d, test seed bound 0 j d = false) ∧
      (∀ seed bound fuel j d, test seed bound (fuel+1) j d =
        if Nat.gcd seed (Nat.gcd (2*j+1) (d-1)) > 1 then true
        else d < bound && test seed bound fuel (j+1) (d+1+Nat.gcd d seed)) ∧
      (∀ p : Fin 6, p.val = 3 ∨ p.val = 5 →
        ∀ a : Fin 4, 0 < a.val → test (p.val^a.val) 64 13 0 1 = true) := by
  let test (seed bound : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ => false) (fun _ next j d =>
      if Nat.gcd seed (Nat.gcd (2*j+1) (d-1)) > 1 then true
      else d < bound && next (j+1) (d+1+Nat.gcd d seed))
  refine ⟨test,by intros; rfl,by intros; rfl,?_⟩
  dsimp only [test]
  decide +kernel

lemma pure_small (hp : p.Prime) (hq : q.Prime) (small : p = 3 ∨ p = 5)
    (big : 64 ≤ q) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    finalB (p^a*q^b) ≠ p^a*q^b := by
  obtain ⟨test,z,s,c⟩ := pure_certificates
  have cop := (Nat.coprime_primes hp hq).mpr (by omega)
  have e := c ⟨p,by omega⟩ small ⟨min a 3,by omega⟩ (by change 0 < min a 3;omega)
  have sz : 64 ≤ p^a*q^b := by
    have g : 1 ≤ p^a := Nat.one_le_pow _ _ hp.pos
    simpa using Nat.mul_le_mul g (big.trans (Nat.le_pow hb))
  apply certificate_sound test z s ((Nat.pow_dvd_pow p (min_le_left a 3)).trans
    (dvd_mul_right (p^a) (q^b))) (bound := 64) _ (by omega) e
  intro d pos lt
  have cdq : d.Coprime q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt pos (lt.trans_le big))).symm
  have hd : d < p^(3+1) := lt.trans_le (by
    exact le_trans (by norm_num : 64 ≤ 3^(3+1)) (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.Coprime.gcd_mul d ((cop.pow_left a).pow_right b),
      (cdq.pow_right b).gcd_eq_one, mul_one, sharpen_cap hp a 3 hd pos]

lemma special : finalB 1247 ≠ 1247 := by
  intro h
  let W : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w 1247)
  have s (j : ℕ) : W (j+1) = W j + 1 + Nat.gcd (W j) 1247 := rfl
  have e := walk_coprime (j := 1) W rfl s (by decide) h (by decide)
  exact (by decide : ¬ Nat.Coprime 2496 3) e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma packed_certificates :
    ∃ (gap : ℕ → ℕ → ℕ) (certifies : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      (∀ p w, gap p w = (p - (w*(p/2+1))%p)%p) ∧
      (∀ p q seed bound j w, certifies p q seed bound 0 j w = false) ∧
      (∀ p q seed bound fuel j w, certifies p q seed bound (fuel+1) j w =
        let k := min (gap p w) (gap q w)
        let i := gap p (2*j+1)
        let l := gap q (2*j+1)
        if i ≤ k ∧ j+i+1 < seed ∧ (w+2*i)%p = 1 then true
        else if l ≤ k ∧ j+l+1 < seed ∧ (w+2*l)%q = 1 then true
        else w+2*k < bound && certifies p q seed bound fuel (j+k+1) (w+2*k+1+Nat.gcd (w+2*k) seed)) ∧
      (∀ q : Fin 64, q.val.Prime → 3 < q.val → q.val % 3 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 3^a.val*q.val^b.val
          certifies 3 q.val seed (3^3) 3 0 1 = true) ∧
      (∀ q : Fin 64, q.val.Prime → 5 < q.val → q.val % 5 ≠ 1 →
        ∀ a b : Fin 4, 0 < a.val → 0 < b.val →
          let seed := 5^a.val*q.val^b.val
          certifies 5 q.val seed (5^4) 8 0 1 = true) ∧
      (∀ q : Fin 55, q.val.Prime → 11 < q.val → q.val % 11 ≠ 1 →
        ∀ a b : Fin 4, 0 < a.val → 0 < b.val →
          let seed := 11^a.val*q.val^b.val
          certifies 11 q.val seed (11^4) 34 0 1 = true) ∧
      (∀ q : Fin 117, q.val.Prime → 13 < q.val → q.val % 13 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 13^a.val*q.val^b.val
          certifies 13 q.val seed (13^3) 25 0 1 = true) ∧
      (∀ q : Fin 85, q.val.Prime → 17 < q.val → q.val % 17 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 17^a.val*q.val^b.val
          certifies 17 q.val seed (17^3) 26 0 1 = true) ∧
      (∀ q : Fin 171, q.val.Prime → 19 < q.val → q.val % 19 ≠ 1 →
        ∀ a b : Fin 4, 0 < a.val → 0 < b.val →
          let seed := 19^a.val*q.val^b.val
          certifies 19 q.val seed (19^4) 117 0 1 = true) ∧
      (∀ q : Fin 115, q.val.Prime → 23 < q.val → q.val % 23 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 23^a.val*q.val^b.val
          certifies 23 q.val seed (23^3) 69 0 1 = true) ∧
      (∀ q : Fin 145, q.val.Prime → 29 < q.val → q.val % 29 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 29^a.val*q.val^b.val
          seed ≠ 1247 → certifies 29 q.val seed (29^3) 113 0 1 = true) ∧
      (∀ q : Fin 403, q.val.Prime → 31 < q.val → q.val % 31 ≠ 1 →
        ∀ a b : Fin 3, 0 < a.val → 0 < b.val →
          let seed := 31^a.val*q.val^b.val
          certifies 31 q.val seed (31^3) 157 0 1 = true) := by
  let gap (p w : ℕ) : ℕ := (p - (w*(p/2+1))%p)%p
  let certifies (p q seed bound : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ => false) (fun _ next j w =>
      let k := min (gap p w) (gap q w)
      let i := gap p (2*j+1)
      let l := gap q (2*j+1)
      if i ≤ k ∧ j+i+1 < seed ∧ (w+2*i)%p = 1 then true
      else if l ≤ k ∧ j+l+1 < seed ∧ (w+2*l)%q = 1 then true
      else w+2*k < bound && next (j+k+1) (w+2*k+1+Nat.gcd (w+2*k) seed))
  refine ⟨gap,certifies, by intros; rfl, by intros; rfl, by intros; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [certifies, gap]; decide +kernel

lemma use_packed (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (lt : p < q) (dp : p ∣ n) (dq : q ∣ n) (hn : 0 < n)
    (diff : q % p ≠ 1)
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (e : n = p^a*q^b)
    (ranges : (p = 3 ∧ q < 64 ∨
      p = 5 ∧ q < 64 ∨
      p = 11 ∧ q < 55 ∨
      p = 13 ∧ q < 117 ∨
      p = 17 ∧ q < 85 ∨
      p = 19 ∧ q < 171 ∨
      p = 23 ∧ q < 115 ∨
      p = 29 ∧ q < 145 ∨
      p = 31 ∧ q < 403)) : finalB n ≠ n := by
  by_cases sp : n = 1247
  · rw [sp]; exact special
  obtain ⟨gap,certifies,rule,z,s,c3,c5,c11,c13,c17,c19,c23,c29,c31⟩ := packed_certificates
  have some_cert : ∃ k fuel, certifies p q (p^(min a k)*q^(min b k)) (p^(k+1)) fuel 0 1 = true := by
    rcases ranges with ⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩|⟨rfl,hqsmall⟩
    · refine ⟨2,3,c3 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega)⟩
    · refine ⟨3,8,c5 ⟨q,hqsmall⟩ hq lt diff ⟨min a 3,by omega⟩ ⟨min b 3,by omega⟩
        (by change 0 < min a 3; omega) (by change 0 < min b 3; omega)⟩
    · refine ⟨3,34,c11 ⟨q,hqsmall⟩ hq lt diff ⟨min a 3,by omega⟩ ⟨min b 3,by omega⟩
        (by change 0 < min a 3; omega) (by change 0 < min b 3; omega)⟩
    · refine ⟨2,25,c13 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega)⟩
    · refine ⟨2,26,c17 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega)⟩
    · refine ⟨3,117,c19 ⟨q,hqsmall⟩ hq lt diff ⟨min a 3,by omega⟩ ⟨min b 3,by omega⟩
        (by change 0 < min a 3; omega) (by change 0 < min b 3; omega)⟩
    · refine ⟨2,69,c23 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega)⟩
    · refine ⟨2,113,c29 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega) ?_⟩
      change 29^(min a 2)*q^(min b 2) ≠ 1247
      intro eq
      by_cases aa : 2 ≤ a
      · rw [min_eq_right aa] at eq
        have h : q ≤ q^(min b 2) := Nat.le_pow (by omega)
        norm_num at eq
        omega
      by_cases bb : 2 ≤ b
      · rw [show min a 2 = 1 by omega,min_eq_right bb,pow_one] at eq
        nlinarith
      exact sp (e.trans (by simpa [min_eq_left (by omega : a ≤ 2), min_eq_left (by omega : b ≤ 2)] using eq))
    · refine ⟨2,157,c31 ⟨q,hqsmall⟩ hq lt diff ⟨min a 2,by omega⟩ ⟨min b 2,by omega⟩
        (by change 0 < min a 2; omega) (by change 0 < min b 2; omega)⟩
  obtain ⟨k,fuel,c⟩ := some_cert
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  have ds : p^(min a k)*q^(min b k) ∣ n := by
    rw [e]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (min_le_left ..)) (Nat.pow_dvd_pow _ (min_le_left ..))
  apply packed_sound rule z s hn hp hq op oq dp dq ds support _ c
  intro d pos hd
  rw [e, Nat.Coprime.gcd_mul d ((cop.pow_left _).pow_right _),
        Nat.Coprime.gcd_mul d ((cop.pow_left _).pow_right _),
        sharpen_cap hp a k hd pos, sharpen_cap hq b k (hd.trans_le (Nat.pow_le_pow_left lt.le _)) pos]

theorem lower_bound (hn : n % 2 = 1) (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (np : p ≠ 7) (dp : p ∣ n) (dq : q ∣ n) (diff : ¬ q ≡ 1 [MOD p])
    (support : ∀ s, s.Prime → s ∣ n → s = p ∨ s = q)
    (fin : finalB n = n) : 37 ≤ p := by
  have op := hp.odd_of_ne_two (by rintro rfl; omega)
  have oq := hq.odd_of_ne_two (by have := hp.two_le;omega)
  have d : q % p ≠ 1 := by
    intro e
    exact diff (e.trans (Nat.mod_eq_of_lt hp.one_lt).symm)
  have g := near_constraints hp op lt dp hq dq (by omega) support fin
  obtain ⟨a,b,ha,hb,e⟩ := powers_of_support (by omega) dp dq hp hq lt support
  by_contra! small
  have tiny : p = 3 ∨ p = 5 → q < 64 := by
    intro h
    by_contra! big
    rw [e] at fin
    exact pure_small hp hq h big ha hb fin
  exact use_packed hp hq op oq lt dp dq (by omega) d support ha hb e
    (small_ranges hp np small op tiny g) fin

/-- Cover all residues along a bounded prefix of the squarefree orbit for close primes. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 37 ≤ p → p < q → q < 2*p → ¬ q ≡ 1 [MOD p] →
    (∀ r : ℕ, Odd r → 1 < r → 2*r+1 ≤ p → (p-1).Coprime r →
      q < (2*r-1)*p ∧ ∃ b < r, ∃ u < p/2, q ∣ 2*b*p+(2*u+1)) →
    ∀ V : ℕ → ℕ, V 0 = 1 → (∀ j, V (j+1) = V j + 1 + Nat.gcd (V j) (p*q)) →
    ∃ r : ℕ, 1 < r ∧ ∀ c < r, ∃ j, V j < p*p ∧ r ∣ 2*j+1 ∧ V j % r = c

/-- The same covering problem when there is at least one full p-block before q. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 37 ≤ p → p < q → 2*p ≤ q → ¬ q ≡ 1 [MOD p] →
    (∀ r : ℕ, Odd r → 1 < r → 2*r+1 ≤ p → (p-1).Coprime r →
      q < (2*r-1)*p ∧ ∃ b < r, ∃ u < p/2, q ∣ 2*b*p+(2*u+1)) →
    ∀ V : ℕ → ℕ, V 0 = 1 → (∀ j, V (j+1) = V j + 1 + Nat.gcd (V j) (p*q)) →
    ∃ r : ℕ, 1 < r ∧ ∀ c < r, ∃ j, V j < p*p ∧ r ∣ 2*j+1 ∧ V j % r = c

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1_H2_R3.H1 := by
  intro close far n p q hn hp hq lt np dp dq diff support fin
  have op := hp.odd_of_ne_two (by rintro rfl; omega)
  have large := lower_bound hn hp hq lt np dp dq diff support fin
  have near := near_constraints hp op lt dp hq dq (by omega) support fin
  let V : ℕ → ℕ := Nat.rec 1 (fun _ w => w+1+Nat.gcd w (p*q))
  have step (j : ℕ) : V (j+1) = V j + 1 + Nat.gcd (V j) (p*q) := rfl
  refine coverage_suffices hp hq lt dp dq (by omega) support V rfl step ?_ fin
  rcases lt_or_ge q (2*p) with h|h
  · exact close p q hp hq large lt h diff near V rfl step
  · exact far p q hp hq large lt h diff near V rfl step

end
end OMA.R_mo_487119_R1_H2_R1_H2_R3_H1_R1


