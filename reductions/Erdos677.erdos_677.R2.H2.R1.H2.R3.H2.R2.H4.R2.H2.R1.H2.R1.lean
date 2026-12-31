import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H4.R2.H2.R1.H2
-- Credit: @KoukiHama

/-
# One Farey certificate per band for the folded seventh power

H1 is a one-sided small-value bound on the upper part of the original
interval. Its scale comes from the intermediate lemma
SmallValue.mul_absLogHeight₁_lt in lsernau/abc-lean, commit 6b1a33c1a329,
src/New/Corollaries/Subspace/RothRidout.lean. For the primitive p/q use
height log p, J = (7/4) log p, level 12 log 2, margin 9 and polynomial
a^2 X^7 - b^2. Here q^28 >= D^4 p^11 is the small-value inequality.
We keep H1 explicit. No external theorem is imported.

H2 needs only one adjacent pair straddling (b/a)^(2/7) per band.
One may find it by mediants from successive integer bounds, stopping when
the denominator sum exceeds U. The determinant and two integer seventh
power comparisons certify the bracket. Only the lower endpoint needs the
shifted square test. The strict lower and weak upper cutoffs leave no gaps.

The key inequality D U < q^6 forces any candidate p/q to be at least
the lower endpoint. The upper comparison is strict for p/q. Writing
q as the sum of two cross differences times the opposite denominators
then forces equality with the lower endpoint. The 16368985355851351505425
bands per ratio still have enormous endpoints. Neither H1 nor the H2
certificates are claimed here.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H2_R1

def H1 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let K : Nat := 7*2^13850679916489605120000
  let L : Nat := 14*2^332041393326771929088000
  ∀ a b, (a,b) ∈ ratios → ∀ p q : Nat, Nat.gcd q p = 1 → q < p →
    2^K ≤ q → q < 2^L → a^2*p^7 < b^2*q^7 →
    q^28 < (b^2*q^7-a^2*p^7)^4*p^11

def H2 : Prop :=
  let ratios : List (Nat × Nat) :=
    [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]
  let K : Nat := 7*2^13850679916489605120000
  let E : Nat → Nat := fun i => 359423750*1798^i/1000^i
  ∀ a b, (a,b) ∈ ratios → ∀ i : Nat, i < (13*1259152719680873192725) →
    let U := 2^(E (i+1))
    ∃ r s u v : Nat, 0 < s ∧ 0 < v ∧ s ≤ U ∧ v ≤ U ∧ U < s+v ∧
      r*v+1 = u*s ∧ a^2*r^7 < b^2*s^7 ∧ b^2*v^7 ≤ a^2*u^7 ∧
      (2^(E i) < s → s < 2^K → s < r →
        let D := b^2*s^7-a^2*r^7
        let T := 42*(b^2*s^5-a^2*r^5)
        let g := Nat.sqrt (T/D)+1
        s^4339159 < D^1033800 → D^577500 < s^2426541 →
        g ∣ 900*(b^2*s^2-a^2*r^2) → D*(g-1)^2 < T → T < D*g^2 →
        s*(D*g^2-T) < 3*D*g → (Nat.sqrt (g*s+4))^2 = g*s+4 →
        (Nat.sqrt (g*r+4))^2 ≠ g*r+4)

theorem jump {d a e f : Nat} (hd : 0 < d)
    (big : 10000 ≤ e) (lo : e = a / d) (hi : f = a*1798 / (d*1000)) :
    f*100000 ≤ e*179819 := by
  have x := (Nat.div_lt_iff_lt_mul hd).mp (show a/d < e+1 by omega)
  have y := (Nat.le_div_iff_mul_le (Nat.mul_pos hd (by decide : 0 < 1000))).mp
    (show f ≤ a*1798/(d*1000) from Nat.le_of_eq hi)
  have z : (f*1000)*d < ((e+1)*1798)*d := by
    calc
      _ = f*(d*1000) := by ring
      _ ≤ a*1798 := y
      _ < ((e+1)*d)*1798 := Nat.mul_lt_mul_of_pos_right x (by decide)
      _ = _ := by ring
  have := Nat.lt_of_mul_lt_mul_right z
  omega

theorem interval {E : Nat → Nat} (he : ∀ i, E i = 359423750*1798^i/1000^i) (i : Nat) :
    E (i+1)*100000 ≤ E i*179819 := by
  have d := Nat.pow_pos (by decide : 0 < 1000) (n:=i)
  have low : 10000 ≤ E i := by
    rw [he]
    exact (Nat.le_div_iff_mul_le d).mpr
      (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i))
  refine jump d low (he i) ?_
  rw [he,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]

theorem end_band {E : Nat → Nat} {C m : Nat} (he : ∀ i, E i = 359423750*1798^i/1000^i)
    (edge : C ≤ 25+11*m) : 7*2^C ≤ E (13*m) := by
  have z : 2^(11*m)*1000^(13*m) ≤ 1798^(13*m) := by
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have a := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_right (by decide : 0 < 2) edge)
  rw [Nat.pow_add,←Nat.mul_assoc] at a
  rw [he]
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  calc
    _ ≤ (7*2^25*2^(11*m))*1000^(13*m) := Nat.mul_le_mul_right _ a
    _ ≤ 359423750*1798^(13*m) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (by decide) z

theorem cover {q : Nat} {E : Nat → Nat} (lb : 2^(E 0) < q)
    (k : Nat) (ub : q ≤ 2^(E k)) : ∃ i, i < k ∧ 2^(E i) < q ∧ q ≤ 2^(E (i+1)) := by
  induction k with
  | zero => exact False.elim (Nat.not_le_of_lt lb ub)
  | succ k ih =>
    by_cases upper : q ≤ 2^(E k)
    · obtain ⟨i,il,l,h⟩ := ih upper
      exact ⟨i,Nat.lt_succ_of_lt il,l,h⟩
    · exact ⟨k,Nat.lt_succ_self _,Nat.lt_of_not_ge upper,ub⟩

theorem nearby {q D S : Nat} (hq : 0 < q)
    (rare : D^577500 < q^2426541) (band : S^100000 ≤ q^179819) :
    D*S < q^6 := by
  have x : D^100000 < q^420181 := by
    apply Nat.lt_of_not_ge
    intro e
    have hi := Nat.pow_lt_pow_left rare (by decide : 100000 ≠ 0)
    have lo := Nat.pow_le_pow_left e 577500
    rw [←Nat.pow_mul,←Nat.pow_mul] at lo hi
    rw [Nat.mul_comm 577500 100000] at hi
    exact Nat.not_lt_of_le (Nat.pow_le_pow_right hq (by decide))
      (Nat.lt_of_le_of_lt lo hi)
  apply Nat.lt_of_not_ge
  intro contra
  have y := Nat.pow_le_pow_left contra 100000
  rw [Nat.mul_pow,←Nat.pow_mul] at y
  have u := (Nat.mul_le_mul_left (D^100000) band).trans_lt
    (Nat.mul_lt_mul_of_pos_right x (Nat.pow_pos hq))
  rw [← Nat.pow_add] at u
  exact Nat.not_lt_of_le y u

theorem no_lower {A B p q r s U : Nat} (ha : 0 < A) (hq : 0 < q) (hp : q < p)
    (above : A*p^7 < B*q^7) (small : (B*q^7-A*p^7)*U < q^6)
    (hs : 0 < s) (su : s ≤ U) (low : A*r^7 < B*s^7) :
    r*q ≤ p*s := by
  apply Nat.le_of_not_gt
  intro bad
  have d : q^6*s^6 ≤ A*(p*s)^6 := by
    rw [Nat.mul_pow]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.le 6)).trans
      (Nat.le_mul_of_pos_left _ ha)
  have a : (p*s+1)*(p*s)^6 ≤ (r*q)^7 := by
    rw [show (r*q)^7 = r*q*(r*q)^6 by ring]
    exact Nat.mul_le_mul bad (Nat.pow_le_pow_left bad.le _)
  have h : A*(p*s)^7 + q^6*s^6 < B*q^7*s^7 := by
    calc
      _ ≤ A*(p*s)^7 + A*(p*s)^6 := Nat.add_le_add_left d _
      _ = A*((p*s+1)*(p*s)^6) := by ring
      _ ≤ A*(r*q)^7 := Nat.mul_le_mul_left _ a
      _ = A*r^7*q^7 := by ring
      _ < B*s^7*q^7 := Nat.mul_lt_mul_of_pos_right low
        (Nat.pow_pos hq)
      _ = B*q^7*s^7 := by ring
  have t := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ su) small
  have w : B*q^7*s^7 < A*(p*s)^7 + q^6*s^6 := by
    calc
      _ = (A*p^7+(B*q^7-A*p^7))*s^7 := by rw [Nat.add_sub_of_le above.le]
      _ = A*(p*s)^7 + (B*q^7-A*p^7)*s*s^6 := by ring
      _ < _ := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right t (Nat.pow_pos hs)) _
  exact Nat.lt_asymm h w

theorem below_upper {A B p q u v : Nat} (above : A*p^7 < B*q^7)
    (hv : 0 < v) (up : B*v^7 ≤ A*u^7) : p*v < u*q := by
  apply Nat.lt_of_not_ge
  intro bad
  have h : A*(p*v)^7 < A*(p*v)^7 := by
    calc
      _ = A*p^7*v^7 := by ring
      _ < B*q^7*v^7 := Nat.mul_lt_mul_of_pos_right above (Nat.pow_pos hv)
      _ = B*v^7*q^7 := by ring
      _ ≤ A*u^7*q^7 := Nat.mul_le_mul_right _ up
      _ = A*(u*q)^7 := by ring
      _ ≤ A*(p*v)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)
  exact Nat.lt_irrefl _ h

theorem endpoint {p q r s u v : Nat} (cop : Nat.gcd q p = 1)
    (det : r*v+1 = u*s) (wide : q < s+v) (lo : r*q ≤ p*s) (hi : p*v < u*q) :
    q = s ∧ p = r := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hi.le
  have ep : 0 < e := by omega
  have eq : q = d*v+e*s := by
    apply Nat.add_left_cancel (n := r*q*v+p*v*s)
    calc
      _ = (r*v+1)*q+p*v*s := by ring
      _ = p*s*v+u*q*s := by rw [det]; ring
      _ = _ := by rw [hd,he]; ring
  have dp : d = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have w := Nat.add_le_add (Nat.le_mul_of_pos_left v pos) (Nat.le_mul_of_pos_left s ep)
    omega
  have eqp : p = e*r := by
    apply Nat.add_left_cancel (n := r*q*u+p*v*r)
    calc
      _ = r*q*u+(r*v+1)*p := by ring
      _ = p*s*u+u*q*r := by rw [det]; ring
      _ = _ := by rw [hd,he,dp]; ring
  rw [dp,Nat.zero_mul,Nat.zero_add] at eq
  have dvd : e ∣ Nat.gcd q p := Nat.dvd_gcd ⟨s,eq⟩ ⟨r,eqp⟩
  rw [cop] at dvd
  have unit := Nat.eq_one_of_dvd_one dvd
  rw [unit,Nat.one_mul] at eq eqp
  exact ⟨eq,eqp⟩

theorem four {a b p q : ℕ} (ha : 0 < a) (hb : b ≤ 3600)
    (lt : a*p^7 < b*q^7) : p < 4*q := by
  apply Nat.lt_of_not_ge
  intro bad
  have t : b*q^7 ≤ a*p^7 := by
    calc
      _ ≤ 4^7*q^7 := Nat.mul_le_mul_right _ (le_trans hb (by decide))
      _ = (4*q)^7 := (Nat.mul_pow _ _ _).symm
      _ ≤ p^7 := Nat.pow_le_pow_left bad 7
      _ ≤ a*p^7 := Nat.le_mul_of_pos_left _ ha
  exact Nat.not_le_of_lt lt t

theorem gap_power {p q D : ℕ} (qbig : 2^132 ≤ q) (upper : p ≤ 4*q)
    (rare : D^577500 < q^2426541) :
    D^4*p^11 ≤ q^28 := by
  have qp : 0 < q := lt_of_lt_of_le (by decide : 0 < 2^132) qbig
  -- Keep the extra 1/6 power that is needed for the factor 4^11.
  have tight : D^24 ≤ q^101 := by
    apply Nat.le_of_not_gt
    intro bad
    have t := Nat.pow_lt_pow_left bad (by decide : 577500 ≠ 0)
    have u := Nat.pow_lt_pow_left rare (by decide : 24 ≠ 0)
    rw [←Nat.pow_mul,←Nat.pow_mul] at t u
    rw [Nat.mul_comm 577500 24] at u
    exact Nat.not_lt_of_le (Nat.pow_le_pow_right qp (by decide)) (t.trans u)
  have high : 4^66 ≤ q := le_trans (by decide : 4^66 ≤ 2^132) qbig
  apply Nat.le_of_not_gt
  intro bad
  have t := Nat.pow_lt_pow_left bad (by decide : 6 ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at t
  have u := Nat.pow_le_pow_left upper 66
  rw [Nat.mul_pow] at u
  have k : p^66 ≤ q^67 := by
    rw [show 67=1+66 by decide,Nat.pow_add,Nat.pow_one]
    exact u.trans (Nat.mul_le_mul_right _ high)
  have ub : D^24*p^66 ≤ q^101*q^67 := Nat.mul_le_mul tight k
  rw [← Nat.pow_add] at ub
  exact Nat.not_lt_of_le ub t

theorem located {A B p q : Nat} (ha : 0 < A) (hq : 0 < q)
    (cop : Nat.gcd q p = 1) (lt : q < p)
    (above : A*p^7 < B*q^7) (rare : (B*q^7-A*p^7)^577500 < q^2426541)
    {l h r s u v : Nat} (left : 2^l < q) (right : q ≤ 2^h) (edge : h*100000 ≤ l*179819)
    (hs : 0 < s) (hv : 0 < v) (su : s ≤ 2^h) (wide : 2^h < s+v)
    (det : r*v+1 = u*s) (low : A*r^7 < B*s^7) (up : B*v^7 ≤ A*u^7) :
    q = s ∧ p = r := by
  have band : (2^h)^100000 ≤ q^179819 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_left left.le 179819)
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) edge
  exact endpoint cop det (Nat.lt_of_le_of_lt right wide)
    (no_lower ha hq lt above (nearby hq rare band) hs su low)
    (below_upper above hv up)

theorem down {a b q : Nat} (hle : a ≤ b) (lt : 2^b < q) : 2^a < q :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hle) lt

theorem up {a b q : Nat} (hle : a ≤ b) (lt : q < 2^a) : q ≤ 2^b :=
  Nat.le_trans lt.le (Nat.pow_le_pow_right (by decide : 0 < 2) hle)

theorem choose_band {q C m : Nat} {E : Nat → Nat}
    (he : ∀ i, E i = 359423750*1798^i/1000^i)
    (edge : C ≤ 25+11*m) (big : 2^359423750 < q) (cap : q < 2^(7*2^C)) :
    ∃ i, i < 13*m ∧ 2^(E i) < q ∧ q ≤ 2^(E (i+1)) := by
  have last := end_band (C:=C) (m:=m) he edge
  have z : E 0 ≤ 359423750 := Nat.le_of_eq (he 0)
  have first := down z big
  exact cover first (13*m) (up last cap)

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1.H2 := by
  intro far cert a b hr q big upper
  let p := Nat.nthRoot 7 (b^2*q^7/a^2)
  dsimp only
  intro cop qp hd better rare div low high tight sq
  have coeffs : ∀ t ∈ ([(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
     (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)] : List (Nat × Nat)),
      0 < t.1^2 ∧ t.2^2 ≤ 3600 := by decide
  have ha : 0 < a^2 := (coeffs (a,b) hr).1
  have hb : b^2 ≤ 3600 := (coeffs (a,b) hr).2
  have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) big
  have above : a^2*p^7 < b^2*q^7 := Nat.lt_of_sub_pos hd
  have size := (down (by decide : 132 ≤ 359423750) big).le
  have small := gap_power size (four ha hb above).le rare
  have cap : q < 2^(7*2^13850679916489605120000) :=
    Nat.lt_of_not_ge (fun h => Nat.not_lt_of_le small (far a b hr p q cop qp h upper above))
  let E : Nat → Nat := fun i => 359423750*1798^i/1000^i
  have he : ∀ i, E i = 359423750*1798^i/1000^i := fun i => rfl
  obtain ⟨i,hi,lower,higher⟩ := choose_band (C:=13850679916489605120000)
    (m:=1259152719680873192725) he (by decide) big cap
  obtain ⟨r,s,u,v,hs,hv,su,_,wide,det,below,hupp,test⟩ := cert a b hr i hi
  have e := located ha hq cop qp above rare lower higher (interval he i) hs hv su wide det below hupp
  rw [←e.1,←e.2] at test
  exact test lower cap qp better rare div low high tight sq

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R2_H2_R1_H2_R1
