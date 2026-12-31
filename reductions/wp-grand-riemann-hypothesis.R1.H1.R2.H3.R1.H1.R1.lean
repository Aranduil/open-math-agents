import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1

-- Reduction of wp-grand-riemann-hypothesis.R1.H1.R2.H3.R1.H1
-- Credit: @kimihiro64
/-!
H1 compares the two integral windows before cancellation of the
large-prime contribution. H2 normalizes integer multiplicities.
H3 restricts to the forward pairing and its finite prime power range.
H4 includes the lower endpoint Q with its exact ramification weight
and controls the forward pairs by integer window counts.
Adapted from GaussianModel/AbcAndZeta/Zeta/HeightLowerBound/Main.lean,
CastelnuovoSeveri.lean and ExplicitFormula/Defs.lean in
constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451.
-/

namespace OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical

def H1 : Prop :=
  forall (L : Type) [Field L] [NumberField L] [IsGalois Rat L],
  IsSquare (-1 : L) ->
  Exists fun q : Real => 2 <= q /\ Exists fun Q : Nat => Q.Prime /\ (2 * q) ^ 2 <= Q /\
    let d : Real := Fintype.card (AlgEquiv Rat L L)
    let k := 17 / 16 * (q - 1)
    Exists fun C : Real => 0 <= C /\ Exists fun W0 : Nat =>
    forall (g : AlgEquiv Rat L L) (u : Real), Real.log (2*q) <= u ->
      let R := Real.exp u
      forall w : Nat, W0 <= w -> Q <= 2^w -> 2*q*R <= 2^w ->
      forall a b : Nat, 1 < a -> 1 < b ->
        let x : Real := a
        let y : Real := b
        let count (m : Nat) (y : Real) := ((Finset.range m).filter fun (i : Nat) =>
          let l := 1 + (i:Real)/((m-1:Nat):Real)/8
          l < y /\ y <= q*l).card
        let U (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
          (fun x => (count b (y*x) : Real) * count a x)
        let A (v : HeightOneSpectrum (RingOfIntegers L)) :=
          let p := ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
          if Q < p /\ p <= 2^w then Real.log (Ideal.absNorm v.asIdeal) *
            (Finset.range w).sum (fun j =>
              let n := p^(j+1)
              if forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x^n)
              then U (n / R) else 0)
          else 0
        let h := 2*(x+y)*((w:Real)+1)^2
        let z := (h+1)*Real.log Q + (x+y)/d*Real.log q
        let ok (t : Real) := (w:Real)^2 <= z/t /\ Real.exp (z/t) <= t
        ok x -> ok y ->
        let E (v : HeightOneSpectrum (RingOfIntegers L)) :=
            if Q = ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
            then Real.log (Ideal.absNorm v.asIdeal) *
              (v.under (RingOfIntegers Rat)).asIdeal.ramificationIdxIn (RingOfIntegers L)
            else 0
        let B := k*((h-x)*x+(h-y)*R*y)
        (tsum fun v => A v + E v*B)/d <=
        z*k*(x+R*y) + C*(x^2*Real.log (z/x)+R*y^2*Real.log (z/y)) +
          2*d*(x^2+y^2)

def H2 : Prop :=
  forall (r c R X Y A : Real), 0 < r -> R = r^2 ->
    (Exists fun N : Nat => forall b : Nat, N <= b ->
      let x := (Nat.ceil (r * b) : Real)
      let y := (b : Real)
      ((x-1)^2+R*(y-1)^2)*X + (x-1)*(y-1)*Y <=
        c*(x+R*y)*(x+y)+A*(x^2+R*y^2)) ->
    2*X + Y/r <= c*(1+r)*(1+1/r) + 2*A

def H3 : Prop :=
  forall (L : Type) [Field L] [NumberField L],
    let F (g : AlgEquiv Rat L L) (n : Nat) :=
      tsum fun v : HeightOneSpectrum (RingOfIntegers L) =>
        if (Exists fun j : Nat => 0 < j /\
          ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal) ^ j = n) /\
          (forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x ^ n))
        then Real.log (Ideal.absNorm v.asIdeal) else 0
    forall (q : Real) (Q : Nat), 2 <= q -> (2*q)^2 <= Q ->
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let S (b : Nat -> Real) (u : Real) := tsum fun n : Nat =>
        (compl (Nat.smoothNumbers (Q + 1))).indicator b n * W (n / Real.exp u)
      forall g : AlgEquiv Rat L L,
        (forall u : Real, u <= 0 -> S (F g) u = 0) /\
        forall (u : Real) (w : Nat), 2*q*Real.exp u <= 2^w ->
        let R := Real.exp u
        let A (v : HeightOneSpectrum (RingOfIntegers L)) :=
          let p := ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
          if Q < p /\ p <= 2^w then Real.log (Ideal.absNorm v.asIdeal) *
            (Finset.range w).sum (fun j =>
              let n := p^(j+1)
              if forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x^n)
              then W (n / R) else 0)
          else 0
        S (F g) u = tsum A

def H4 : Prop :=
  forall (L : Type) [Field L] [NumberField L] [IsGalois Rat L]
      (g : AlgEquiv Rat L L) (q R : Real) (Q w a b : Nat) (B : Real), Q.Prime -> 2 <= q -> 1 < a -> 1 < b ->
      let t (x : Real) := 8 * volume.real
        {l : Real | 1 < l /\ l <= 9 / 8 /\ l < x /\ x <= q * l}
      let W (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => t (y * x) * t x)
      let count (m : Nat) (y : Real) := ((Finset.range m).filter fun (i : Nat) =>
        let l := 1 + (i:Real)/((m-1:Nat):Real)/8
        l < y /\ y <= q*l).card
      let U (y : Real) := integral (volume.restrict (Set.Ioi (0 : Real)))
        (fun x => (count b (y*x) : Real) * count a x)
      let A (W : Real -> Real) (v : HeightOneSpectrum (RingOfIntegers L)) :=
        let p := ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
        if Q < p /\ p <= 2^w then Real.log (Ideal.absNorm v.asIdeal) *
          (Finset.range w).sum (fun j =>
            let n := p^(j+1)
            if forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x^n)
            then W (n / R) else 0)
        else 0
      let E (v : HeightOneSpectrum (RingOfIntegers L)) :=
          if Q = ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
          then Real.log (Ideal.absNorm v.asIdeal) *
            (v.under (RingOfIntegers Rat)).asIdeal.ramificationIdxIn (RingOfIntegers L)
          else 0
      let d : Real := Fintype.card (AlgEquiv Rat L L)
      ((a:Real)-1)*((b:Real)-1)*tsum (A W) + d*Real.log Q*B <=
        tsum fun v => A U v + E v * B

open Real

theorem select_width (q u : Real) (Q W0 : Nat)
    (hq : 2 <= q) (hu : log (2*q) <= u) :
    Exists fun w : Nat => W0 <= w /\ Q <= 2^w /\ 2*q*exp u <= 2^w /\
      (w : Real) + 1 <= (2 * (max W0 Q : Nat) + 8 : Real) * u := by
  let B := max W0 Q
  have pos : 0 < 2 * q := by linarith
  have le : log 2 <= u := (log_le_log two_pos (by linarith : (2 : Real) <= 2 * q)).trans hu
  have half : 1 <= 2 * u := by linarith [log_two_gt_d9]
  have up : 0 < u := by linarith
  let w := B + Nat.ceil (4 * u)
  have bw : B <= w := Nat.le_add_right _ _
  refine Exists.intro w (And.intro ((le_max_left W0 Q).trans bw)
    (And.intro (((le_max_right W0 Q).trans bw).trans w.lt_two_pow_self.le) (And.intro ?_ ?_)))
  . have l : 4 * u <= (w : Real) :=
      (Nat.le_ceil (4 * u)).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    apply le_pow_of_log_le two_pos
    rw [log_mul pos.ne' (exp_pos u).ne', log_exp]
    have lt : 1 <= 2 * log 2 := by linarith [log_two_gt_d9]
    nlinarith [show (0 : Real) <= w from Nat.cast_nonneg _]
  . have c := Nat.ceil_lt_add_one (by linarith : 0 <= 4 * u)
    change (w : Real) + 1 <= (2 * (B : Real) + 8) * u
    rw [show (w : Real) = B + (Nat.ceil (4 * u) : Real) from Nat.cast_add _ _]
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg B : (0 : Real) <= B)]

theorem bound_level (x y w d P l : Real)
    (hx : 1 <= x) (hy : 1 <= y) (hw : 0 <= w) (hd : 1 <= d)
    (hp : 1 <= P) (hl : 0 <= l) (hle : l <= P) :
    let h := 2 * (x+y) * (w+1)^2
    let z := (h+1)*P + (x+y)/d*l
    h <= z /\ z <= 2*h*P := by
  intro h z
  have hm : 1 <= x + y := by linarith
  have dh : 0 < d := by linarith
  have big : 2 * (x+y) <= h := by
    unfold h
    exact le_mul_of_one_le_right (by linarith) (by nlinarith)
  have base : 0 <= h := by linarith
  have pr : 0 <= P := by linarith
  have val : 0 <= (x+y)/d := by positivity
  have rat := div_le_self (by linarith : 0 <= x + y) hd
  unfold z
  constructor
  . linarith only [mul_le_mul_of_nonneg_left hp base, mul_nonneg val hl, hp]
  . have loss := mul_le_mul rat hle hl (by linarith : 0 <= x+y)
    have rest := mul_le_mul_of_nonneg_right (show 1 + (x+y) <= h by linarith) pr
    linarith only [loss, rest]

theorem log_cost (P u B w r : Real)
    (hp : 1 <= P) (hu : 1 <= 2*u) (hw : 0 <= w) (hr : 1 <= r)
    (rlog : log r = u/2) (width : w+1 <= (2*B+8)*u) :
    log (4*P*(w+1)^2*(r+2)) <= (24*P+4*B+17)*u := by
  have pos : 0 < P := by linarith
  have rp : 0 < r := by linarith
  have wp : 0 < w+1 := by linarith
  have h : 4*P*(w+1)^2*(r+2) <= (12*P)*(w+1)^2*r := by
    have l := mul_le_mul_of_nonneg_left (show r+2 <= 3*r by linarith)
      (show 0 <= 4*P*(w+1)^2 by positivity)
    linarith only [l]
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) rp.ne', log_mul (by positivity) (by positivity), log_pow, rlog]
  norm_num
  linarith [mul_le_mul_of_nonneg_left hu pos.le, log_le_self (by positivity : 0 <= 12 * P),
    log_le_self wp.le]

theorem window (w M t z r P : Real)
    (hw : 0 <= w) (ht : 0 < t) (htm : t <= M) (hm : M <= (r+2)*t)
    (hp : 0 < P) (hz : 2*M*(w+1)^2 <= z)
    (hz' : z <= 2*(2*M*(w+1)^2)*P) :
    w^2 <= z/t /\ z/t <= 4*P*(w+1)^2*(r+2) := by
  have mp : 0 < M := ht.trans_le htm
  constructor
  . field_simp
    have s := mul_le_mul_of_nonneg_right htm (sq_nonneg w)
    have h := mul_le_mul_of_nonneg_left (by nlinarith : w^2 <= 2*(w+1)^2) mp.le
    linarith only [s,h,hz]
  . field_simp
    have s := mul_le_mul_of_nonneg_right hm (show 0 <= 4*(w+1)^2*P by positivity)
    linarith only [s,hz']

theorem cancel_cost (B x y k h z d C P l R A : Real)
    (hd : 0 < d) (hx : 1 <= x) (hy : 1 <= y) (hk : 0 <= k)
    (hp : 0 <= P) (hc : 0 <= C) (hr : 1 <= R)
    (hz : z = (h+1)*P + (x+y)/d*l)
    (lx : log (z/x) <= A) (ly : log (z/y) <= A)
    (raw : B/d + P*k*((h-x)*x+(h-y)*R*y) <=
      z*k*(x+R*y)+C*(x^2*log (z/x)+R*y^2*log (z/y))+2*d*(x^2+y^2)) :
    B <= k*l*(x+R*y)*(x+y) + d*(C*A+2*(k*P+d))*(x^2+R*y^2) := by
  let M := x^2+R*y^2
  have rp : 0 <= R := by linarith
  have arith : z*k*(x+R*y)-P*k*((h-x)*x+(h-y)*R*y) =
      (x+y)/d*l*k*(x+R*y)+P*k*((x+1)*x+(y+1)*R*y) := by
    rw [hz]
    ring
  have removed : (x+1)*x+(y+1)*R*y <= 2*M := by
    have b := mul_le_mul_of_nonneg_left (by nlinarith : y+1 <= 2*y)
      (show 0 <= R*y by positivity)
    unfold M
    nlinarith only [b, mul_nonneg (sub_nonneg.mpr hx) (show 0 <= x by linarith)]
  have cost : x^2*log (z/x)+R*y^2*log (z/y) <= A*M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left lx (sq_nonneg x),
      mul_le_mul_of_nonneg_left ly (show 0 <= R*y^2 by positivity)]
  have extra : x^2+y^2 <= M := by
    unfold M
    linarith only [le_mul_of_one_le_left (sq_nonneg y) hr]
  have scaled : B/d <= (x+y)/d*l*k*(x+R*y) + (C*A+2*(k*P+d))*M := by
    linarith only [raw, arith, mul_le_mul_of_nonneg_left removed (mul_nonneg hp hk),
      mul_le_mul_of_nonneg_left cost hc, mul_le_mul_of_nonneg_left extra hd.le]
  calc
    B = d * (B/d) := by field_simp
    _ <= d*((x+y)/d*l*k*(x+R*y)+(C*A+2*(k*P+d))*M) :=
      mul_le_mul_of_nonneg_left scaled hd.le
    _ = _ := by unfold M; field_simp

set_option maxHeartbeats 700000 in
theorem pass_to_reals (limit : H2) (u d k C P l r X Y : Real)
    (w B : Nat) (hd : 1 <= d) (hk : 0 <= k) (hc : 0 <= C)
    (hp : 1 <= P) (hl : 0 <= l) (hle : l <= P)
    (hu : 1 <= 2*u) (hr : 1 <= r) (rlog : log r = u/2)
    (hw : (w : Real) + 1 <= (2 * (B : Real) + 8) * u)
    (raw : forall a b : Nat, 1 < a -> 1 < b ->
      let x : Real := a
      let y : Real := b
      let h := 2*(x+y)*((w:Real)+1)^2
      let z := (h+1)*P + (x+y)/d*l
      let ok (t : Real) := (w:Real)^2 <= z/t /\ exp (z/t) <= t
      ok x -> ok y ->
      (((x-1)^2+r^2*(y-1)^2)*X + (x-1)*(y-1)*Y)/d +
        P*k*((h-x)*x+(h-y)*r^2*y) <=
        z*k*(x+r^2*y) + C*(x^2*log (z/x)+r^2*y^2*log (z/y)) + 2*d*(x^2+y^2)) :
    2*X+Y/r <= k*l*(1+r)*(1+1/r) +
      d*(C*(24*P+4*(B:Real)+17)+4*(k*P+d))*(3*u+2*log 2) := by
  let K := 24*P+4*(B:Real)+17
  let A := d*(C*(K*u)+2*(k*P+d))
  have up : 0 < u := by linarith
  have rp : 0 < r := by linarith
  have dp : 0 < d := by linarith
  have pp : 0 < P := by linarith
  have rr : 1 <= r^2 := by nlinarith
  refine le_trans (limit r (k*l) (r^2) X Y A rp rfl ?_) ?_
  . let T := 4*P*((w:Real)+1)^2*(r+2)
    have ht : log T <= K*u := log_cost P u B w r hp hu (Nat.cast_nonneg _) hr rlog hw
    have cutoff := exists_nat_gt (max 1 (exp T))
    refine Exists.intro cutoff.choose ?_
    intro b hb
    let a := Nat.ceil (r * b)
    let x : Real := a
    let y : Real := b
    have gt : max 1 (exp T) < y :=
      cutoff.choose_spec.trans_le (Nat.cast_le.mpr hb)
    have y1 : 1 < y := (le_max_left _ _).trans_lt gt
    have yp : 0 < y := one_pos.trans y1
    have low : r*y <= x := Nat.le_ceil _
    have high : x < r*y+1 := Nat.ceil_lt_add_one (mul_nonneg rp.le yp.le)
    have le : y <= x := (le_mul_of_one_le_left yp.le hr).trans low
    have x1 := y1.trans_le le
    have xp := yp.trans_le le
    have am : 1 < a := by exact_mod_cast (show (1 : Real) < a from x1)
    have bm : 1 < b := by exact_mod_cast (show (1 : Real) < b from y1)
    let h := 2*(x+y)*((w:Real)+1)^2
    let z := (h+1)*P + (x+y)/d*l
    have level : h <= z /\ z <= 2*h*P :=
      bound_level x y w d P l x1.le y1.le (Nat.cast_nonneg _) hd hp hl hle
    have spread : x+y <= (r+2)*y := by linarith only [high,y1]
    have each (t : Real) (lo : y <= t) (hi : t <= x+y) :
        ((w:Real)^2 <= z/t /\ exp (z/t) <= t) /\ log (z/t) <= K*u := by
      have pt := yp.trans_le lo
      have range := window w (x+y) t z r P (Nat.cast_nonneg _) pt hi
        (spread.trans (mul_le_mul_of_nonneg_left lo (by positivity))) pp level.1 level.2
      have zpos : 0 < z := lt_of_lt_of_le (by unfold h; positivity) level.1
      exact And.intro (And.intro range.1
        ((exp_le_exp.mpr range.2).trans ((le_max_right (1 : Real) (exp T)).trans (gt.le.trans lo))))
        ((log_le_log (div_pos zpos pt) range.2).trans ht)
    have sx := each x le (le_add_of_nonneg_right yp.le)
    have sy := each y le_rfl (le_add_of_nonneg_left xp.le)
    exact cancel_cost _ x y k h z d C P l (r^2) (K*u) dp x1.le y1.le hk pp.le hc rr
      rfl sx.2 sy.2 (raw a b am bm sx.1 sy.1)
  . have growth : 2*A <= d*(C*K+4*(k*P+d))*(2*u) := by
      unfold A
      linarith only [mul_le_mul_of_nonneg_left hu (show 0 <= d*(k*P+d) by positivity)]
    have Kp : 0 <= K := by unfold K; positivity
    have final := growth.trans (mul_le_mul_of_nonneg_left
      (show 2*u <= 3*u+2*log 2 by linarith [log_two_gt_d9])
      (by positivity : 0 <= d*(C*K+4*(k*P+d))))
    exact add_le_add le_rfl final

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1.H1 := by
  intro inputs limit cut compare L _ _ _ square F
  have have_q := inputs L square
  let q := have_q.choose
  have hq : 2 <= q := have_q.choose_spec.1
  have have_Q := have_q.choose_spec.2
  let Q := have_Q.choose
  have pq : Q.Prime := have_Q.choose_spec.1
  have hQ : (2*q)^2 <= Q := have_Q.choose_spec.2.1
  have data := have_Q.choose_spec.2.2
  let C := data.choose
  have hc : 0 <= C := data.choose_spec.1
  let W0 := data.choose_spec.2.choose
  let B := max W0 Q
  let d : Real := Fintype.card (AlgEquiv Rat L L)
  have hd : 1 <= d := by
    unfold d
    exact_mod_cast (show 1 <= Fintype.card (AlgEquiv Rat L L) from Fintype.card_pos)
  let k := 17 / 16 * (q - 1)
  have hk : 0 <= k := by unfold k; linarith
  have qpos : 0 < q := by linarith
  have qQ : q <= Q := by nlinarith
  let P := log Q
  have one : 1 <= P := (le_log_iff_exp_le (qpos.trans_le qQ)).mpr
    (exp_one_lt_three.le.trans (by nlinarith))
  have hl : 0 <= log q := log_nonneg (by linarith)
  have hle : log q <= P := log_le_log qpos qQ
  let C' := d*(C*(24*P+4*(B:Real)+17)+4*(k*P+d))
  have dp : 0 < d := by linarith
  have pp : 0 < P := by linarith
  refine Exists.intro q (And.intro (by linarith : 1 < q) (Exists.intro Q (And.intro hQ ?_)))
  intro t W S c
  refine Exists.intro C' (And.intro (by unfold C'; positivity) ?_)
  intro g u hu r
  have hu2 : log 2 <= u := (log_le_log two_pos (by linarith : (2:Real) <= 2*q)).trans hu
  have half : 1 <= 2*u := by linarith [log_two_gt_d9]
  have hr : 1 <= r := one_le_exp (by linarith : 0 <= u/2)
  have rp : 0 < r := by linarith
  have scale : exp u = r^2 := by
    unfold r
    rw [sq, <- exp_add]
    congr 1
    ring
  have sel := select_width q u Q W0 hq hu
  let w := sel.choose
  have raw := data.choose_spec.2.choose_spec g u hu w sel.choose_spec.1
    sel.choose_spec.2.1 sel.choose_spec.2.2.1
  let X := S (F 1) 0
  let Y := S (F g) u + r^2*S (F (Inv.inv g)) (-u)
  have x0 : X = 0 := (cut L q Q hq hQ 1).1 0 le_rfl
  have rev : S (F (Inv.inv g)) (-u) = 0 :=
    (cut L q Q hq hQ (Inv.inv g)).1 (-u) (by linarith)
  let R := exp u
  let A (v : HeightOneSpectrum (RingOfIntegers L)) :=
    let p := ringChar (HasQuotient.Quotient (RingOfIntegers L) v.asIdeal)
    if Q < p /\ p <= 2^w then Real.log (Ideal.absNorm v.asIdeal) *
      (Finset.range w).sum (fun j =>
        let n := p^(j+1)
        if forall x : RingOfIntegers L, Membership.mem v.asIdeal (SMul.smul g x - x^n)
        then W (n / R) else 0)
    else 0
  have forward : S (F g) u = tsum A := (cut L q Q hq hQ g).2 u w sel.choose_spec.2.2.1
  have h := pass_to_reals limit u d k C P (log q) r X Y w B hd hk hc one hl hle half hr
    (log_exp _) sel.choose_spec.2.2.2 (by
      unfold Y
      rw [x0, rev, forward, <- scale]
      simp only [mul_zero, add_zero, zero_add]
      intro a b ha hb ox oy
      let x : Real := a
      let y : Real := b
      let H := 2*(x+y)*((w:Real)+1)^2
      let T := (H-x)*x+(H-y)*R*y
      have cmp := compare L g q R Q w a b (k*T) pq hq ha hb
      let M := (x-1)*(y-1)*tsum A
      have eq : M/d + P*k*T = (M+d*P*(k*T))/d := by field_simp
      exact le_trans (le_trans eq.le (div_le_div_of_nonneg_right cmp dp.le))
        (raw a b ha hb ox oy))
  have lhs : S (F g) u / r + 2*S (F 1) 0 + r*S (F (Inv.inv g)) (-u) = 2*X + Y/r := by
    unfold X Y
    field_simp
    ring
  rw [lhs]
  exact h

end OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2_H3_R1_H1_R1
