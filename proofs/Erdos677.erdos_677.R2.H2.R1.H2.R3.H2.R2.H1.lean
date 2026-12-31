import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2

-- Step Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos677.erdos_677.R2.H2.R1.H2.R3.H2.R2
-- Credit: @KoukiHama

/-!
# Finite search for the length-seven center equation

For X at least 64 we enclose the scaled seventh root of b/a between t
and h = t+1 and put D = hX-SY. A putative equality satisfies
0 < D and 16 X D ≤ K S, with a separately checked constant for each ratio.

The two columns (q,p),(r,s) have residuals R,-T. In our coordinates
X = u q + v r, Y = u p + v s and D = u R - v T. We preserve
q T + r R = S. Set A = R/T rounded down. If v ≥ A u we advance
two Euclidean divisions. Otherwise put w = A u - v. For v positive
the strip implies 16 v w ≤ K (A+2). The two ends of the interval
v+w = A u can therefore be tested with a short symmetric loop.
For v zero we use 16 u² q R ≤ K S instead. All cutoffs are checked:
running out of fuel returns false. The small centers are checked directly.
All arithmetic checks use the Lean kernel.
-/

namespace SevenCone

private def f (x : Nat) : Nat :=
  let z := x*x
  x*(z-1)*(z-4)*(z-9)

private def ok (a b x y : Nat) : Bool :=
  Nat.ble x 63 || !(Nat.beq (a*f y) (b*f x))

private theorem ok_false {a b x y : Nat} (hx : 64 ≤ x) (eq : a*f y = b*f x) :
    ok a b x y ≠ true := by
  unfold ok
  have h : Nat.beq (a*f y) (b*f x) = true := by rw [Nat.beq_eq];exact eq
  intro e
  simp only [h,Bool.not_true, Bool.or_false,Nat.ble_eq] at e
  omega

private def vert (a b q p lim : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i =>
    if Nat.ble (i*i) lim then ok a b (i*q) (i*p) && vert a b q p lim n (i+1) else true

private theorem vert_ok {a b q p lim n i u : Nat} (run : vert a b q p lim n i = true)
    (hi : i ≤ u) (hu : u*u ≤ lim) : ok a b (u*q) (u*p) = true := by
  induction n generalizing i with
  | zero => simp [vert] at run
  | succ n ih =>
    have h : Nat.ble (i*i) lim = true := by
      rw [Nat.ble_eq]
      exact Nat.le_trans (Nat.mul_le_mul hi hi) hu
    rw [vert, if_pos h, Bool.and_eq_true] at run
    by_cases h' : i = u
    · exact h' ▸ run.1
    · exact ih run.2 (by omega)

private def edges (a b q p r s K A u : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, i =>
    let j := A*u-i
    if Nat.ble (j+1) i then true else
    if Nat.ble (K*(A+2)+1) (16*i*j) then true else
    ok a b (u*q+i*r) (u*p+i*s) && ok a b (u*q+j*r) (u*p+j*s) &&
      edges a b q p r s K A u n (i+1)

end SevenCone


namespace SevenCone

private theorem edges_ok {a b q p r s K A u n i v w : Nat}
    (run : edges a b q p r s K A u n i = true)
    (iv : i ≤ v) (iw : i ≤ w) (sum : v+w = A*u) (cut : 16*v*w ≤ K*(A+2)) :
    ok a b (u*q+v*r) (u*p+v*s) = true := by
  induction n generalizing i with
  | zero => simp [edges] at run
  | succ n ih =>
    have h₁ : ¬ Nat.ble (A*u-i+1) i = true := by rw [Nat.ble_eq]; omega
    have h₂ : ¬ Nat.ble (K*(A+2)+1) (16*i*(A*u-i)) = true := by
      rw [Nat.ble_eq]
      have h : i*(A*u-i) ≤ v*w := by
        have e : A*u-i = w + (v-i) := by omega
        have t := Nat.mul_le_mul_right (v-i) iw
        calc
          _ = i*w + i*(v-i) := by rw [e,Nat.mul_add]
          _ ≤ i*w + w*(v-i) := Nat.add_le_add_left t _
          _ = v*w := by rw [Nat.mul_comm w (v-i),← Nat.add_mul,Nat.add_sub_of_le iv]
      rw [Nat.mul_assoc] at cut ⊢
      have h' := Nat.mul_le_mul_left 16 h
      omega
    simp only [edges, if_neg h₁, if_neg h₂, Bool.and_eq_true] at run
    by_cases h : i=v
    · exact h ▸ run.1.1
    by_cases h' : i=w
    · have e : A*u-i = v := by omega
      rw [e] at run
      exact run.1.2
    exact ih run.2 (by omega) (by omega)

private def layers (a b q p r s K A : Nat) : Nat → Bool
  | 0 => true
  | u+1 => edges a b q p r s K A (u+1) 16 1 && layers a b q p r s K A u

private theorem layers_ok {a b q p r s K A n u v w : Nat} (run : layers a b q p r s K A n = true)
    (lo : 0 < u) (hi : u ≤ n) (hv : 0 < v) (hw : 0 < w) (sum : v+w = A*u)
    (cut : 16*v*w ≤ K*(A+2)) : ok a b (u*q+v*r) (u*p+v*s) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [layers,Bool.and_eq_true] at run
    by_cases h : u=n+1
    · subst u;exact edges_ok run.1 hv hw sum cut
    · exact ih run.2 (by omega)

end SevenCone

namespace SevenCone

private theorem layer_bound {K A u v w : Nat} (ha : 0 < A)
    (hv : 0 < v) (hw : 0 < w) (sum : v+w=A*u) (cut : 16*v*w ≤ K*(A+2)) :
    u ≤ (K*(A+2)+16)/(16*A) := by
  have e : v+w ≤ v*w+1 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 16) ha)).mpr
  rw [Nat.mul_comm u, Nat.mul_assoc, ← sum]
  rw [Nat.mul_assoc] at cut
  omega

private theorem discarded {a b K S X Y D q p r s R T A u v : Nat}
    (hq : 0 < q) (hqr : q ≤ r) (hr : 0 < R) (ht : 0 < T)
    (inv : q*T+r*R=S) (hu : 0 < u) (tx : u*q+v*r=X) (ty : u*p+v*s=Y)
    (res : D+v*T=u*R) (bd : 16*X*D ≤ K*S)
    (lo : A*T ≤ R) (hi : R ≤ (A+1)*T) (hv : v < A*u)
    (vz : vert a b q p (K*S/(16*q*R)) 256 1 = true)
    (es : layers a b q p r s K A ((K*(A+2)+16)/(16*A)) = true) :
    ok a b X Y = true := by
  rw [← tx,← ty]
  by_cases h : v=0
  · subst v
    simp only [Nat.zero_mul, Nat.add_zero] at tx ty res ⊢
    apply vert_ok vz hu
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) hq) hr)).mpr
    rw [← tx,res] at bd
    exact Nat.le_trans (Nat.le_of_eq (by grind)) bd
  have hv' : 0 < v := by omega
  have ha : 0 < A := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.zero_mul] at hv;omega)
  let w := A*u-v
  have hw : 0 < w := by unfold w;omega
  have sum : v+w=A*u := Nat.add_sub_of_le (Nat.le_of_lt hv)
  have wd : w*T ≤ D := by
    have e : v*T+w*T ≤ u*R := by
      calc
        _ = u*(A*T) := by rw [← Nat.add_mul,sum];grind
        _ ≤ _ := Nat.mul_le_mul_left u lo
    omega
  have sv : S ≤ (A+2)*(r*T) := by
    calc
      _ = q*T+r*R := inv.symm
      _ ≤ r*T+r*((A+1)*T) := Nat.add_le_add (Nat.mul_le_mul_right T hqr) (Nat.mul_le_mul_left r hi)
      _ = _ := by grind
  have cut : 16*v*w ≤ K*(A+2) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.lt_of_lt_of_le hq hqr) ht)
    calc
      _ = 16*(v*r)*(w*T) := by grind
      _ ≤ 16*X*D := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) wd
      _ ≤ K*S := bd
      _ ≤ K*((A+2)*(r*T)) := Nat.mul_le_mul_left K sv
      _ = _ := by rw [Nat.mul_assoc]
  exact layers_ok es hu (layer_bound ha hv' hw sum cut) hv' hw sum cut

end SevenCone

namespace SevenCone

-- Two Euclidean divisions change the lower and the upper boundary vector.
private def walk (a b K S L : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, q, p, r, s, R, T =>
    if Nat.ble L q then true else
    let A := R/T
    let x := R%T
    let B := T/x
    let e := q+A*r
    let f' := p+A*s
    Nat.ble 1 x && Nat.ble 1 (T%x) &&
    (Nat.beq A 0 || (vert a b q p (K*S/(16*q*R)) 256 1 &&
       layers a b q p r s K A ((K*(A+2)+16)/(16*A)))) &&
    walk a b K S L n e f' (r+B*e) (s+B*f') x (T%x)

private theorem update_coords {u v A B j k : Nat}
    (ej : v=A*u+j) (ek : u=B*j+k) (q r : Nat) :
    k*(q+A*r)+j*(r+B*(q+A*r)) = u*q+v*r := by
  subst v
  subst u
  grind

private theorem lower_coords {D R T u v A B x y : Nat}
    (res : D+v*T=u*R) (hd : 0 < D) (h₁ : R=A*T+x) (h₂ : T=B*x+y)
    (h : A*u ≤ v) :
    ∃ j k : Nat, v=A*u+j ∧ u=B*j+k ∧ 0 < k ∧ D+j*y=k*x := by
  let j := v-A*u
  have ej : v=A*u+j := (Nat.add_sub_of_le h).symm
  have e₁ : D+j*T=u*x := by
    apply Nat.add_left_cancel (n:=A*u*T)
    calc
      _ = D+v*T := by rw [ej]; grind
      _ = u*R := res
      _ = _ := by rw [h₁]; grind
  have e₂ : D+j*y+(B*j)*x=u*x := by
    rw [← e₁, h₂]
    grind
  have lt : B*j < u := Nat.lt_of_mul_lt_mul_right (by
    show (B*j)*x < u*x
    omega)
  let k := u-B*j
  have ek : u=B*j+k := (Nat.add_sub_of_le (Nat.le_of_lt lt)).symm
  refine ⟨j,k,ej,ek,by unfold k;omega,?_⟩
  have e₃ : u*x=B*j*x+k*x := by rw [ek,Nat.add_mul]
  omega

private theorem walk_ok {a b K S L X Y D n q p r s R T u v : Nat}
    (hx : X < L) (hd : 0 < D) (bd : 16*X*D ≤ K*S)
    (run : walk a b K S L n q p r s R T = true)
    (hq : 0 < q) (hqr : q ≤ r) (hr : 0 < R) (ht : 0 < T)
    (inv : q*T+r*R=S) (hu : 0 < u) (tx : u*q+v*r=X) (ty : u*p+v*s=Y)
    (res : D+v*T=u*R) :
    ok a b X Y = true := by
  induction n generalizing q p r s R T u v with
  | zero => simp [walk] at run
  | succ n ih =>
    have ql : ¬ Nat.ble L q = true := by
      rw [Nat.ble_eq]
      have qx := Nat.mul_le_mul_right q hu
      rw [Nat.one_mul] at qx
      omega
    rw [walk,if_neg ql] at run
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
      Nat.ble_eq] at run
    let A := R/T
    let x := R%T
    let B := T/x
    let y := T%x
    have e₁ : R=A*T+x := by
      rw [Nat.mul_comm A T];exact (Nat.div_add_mod R T).symm
    have e₂ : T=B*x+y := by
      rw [Nat.mul_comm B x];exact (Nat.div_add_mod T x).symm
    have xlt : x < T := Nat.mod_lt R ht
    rcases run with ⟨⟨⟨h₁,h₂⟩, tests⟩,tail⟩
    have xp : 0 < x := h₁
    have yp : 0 < y := h₂
    by_cases h : v < A*u
    · have pos : A ≠ 0 := by intro z;rw [z,Nat.zero_mul] at h;omega
      have t := tests.resolve_left pos
      have hi : R ≤ (A+1)*T := by rw [Nat.succ_mul]; omega
      exact discarded hq hqr hr ht inv hu tx ty res bd (by omega : A*T ≤ R) hi h t.1 t.2
    obtain ⟨j,k,ej,ek,hk,er⟩ := lower_coords res hd e₁ e₂ (Nat.le_of_not_gt h)
    have bp : 1 ≤ B := (Nat.le_div_iff_mul_le xp).mpr (by rw [Nat.one_mul];omega)
    have pr : q+A*r ≤ r+B*(q+A*r) := by
      have hb := Nat.mul_le_mul_right (q+A*r) bp
      rw [Nat.one_mul] at hb
      omega
    have ev : (q+A*r)*y+(r+B*(q+A*r))*x=S := by
      calc
        _ = (q+A*r)*(B*x+y)+r*x := by grind
        _ = (q+A*r)*T+r*x := by rw [← e₂]
        _ = q*T+r*(A*T+x) := by grind
        _ = S := by rw [← e₁,inv]
    exact ih tail (by omega) pr xp yp ev hk
      ((update_coords ej ek q r).trans tx) ((update_coords ej ek p s).trans ty) er

end SevenCone

namespace SevenCone

private def tinyRow (a b X : Nat) : Nat → Bool
  | 0 => true
  | n+1 => !(Nat.beq (a*f (X+7+n)) (b*f X)) && tinyRow a b X n

private def tiny (a b : Nat) : Nat → Bool
  | 0 => true
  | n+1 => tinyRow a b (n+1) (n+1-7) && tiny a b n

private theorem row_ok {a b X Y n : Nat} (run : tinyRow a b X n = true)
    (gap : X+7 ≤ Y) (lt : Y < X+7+n) : a*f Y ≠ b*f X := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tinyRow,Bool.and_eq_true] at run
    by_cases h : Y = X+7+n
    · intro he
      have ne := run.1
      rw [h] at he
      have hb : Nat.beq (a*f (X+7+n)) (b*f X) = true := by rw [Nat.beq_eq]; exact he
      rw [hb] at ne
      contradiction
    · exact ih run.2 (by omega)

private theorem tiny_ok {a b X Y n : Nat} (run : tiny a b n = true)
    (gap : X+7 ≤ Y) (lt : Y < 2*X) (le : X ≤ n) : a*f Y ≠ b*f X := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tiny, Bool.and_eq_true] at run
    by_cases h : X=n+1
    · subst X; exact row_ok run.1 gap (by omega)
    · exact ih run.2 (by omega)

-- No convergence assumption is needed. We test both inequalities for the proposed root.
private def iter7 (J z : Nat) : Nat → Nat
  | 0 => z
  | n+1 =>
    let t := iter7 J z n
    (6*t+J/t^6)/7

private def scale (L : Nat) := 1024*L*L

private def trial (a b K L : Nat) : Bool :=
  let S := scale L
  let t := iter7 (b*S^7/a) (2*S) 24
  let h := t+1
  Nat.ble 1 a && Nat.ble b 60 && Nat.ble 1 K && Nat.ble S t && Nat.ble (h+1) (2*S) &&
  Nat.ble (a*t^7) (b*S^7) && Nat.ble (b*S^7+1) (a*h^7) &&
  Nat.ble (512*1407*h*h) (700*(32*K-1)*S*h+512*1398*S*S) &&
  tiny a b 63 && walk a b K S L 1600 1 1 1 2 (h-S) (2*S-h)

end SevenCone

namespace SevenCone

private theorem upper_loss {Y : Nat} (hy : 64 ≤ Y) :
    f Y + 14*Y^5 ≤ Y^7 + 49*Y^3 := by
  have h : 4096 ≤ Y*Y := Nat.mul_le_mul hy hy
  have e₁ := Nat.sub_add_cancel (show 1 ≤ Y*Y by omega)
  have e₄ := Nat.sub_add_cancel (show 4 ≤ Y*Y by omega)
  have e₉ := Nat.sub_add_cancel (show 9 ≤ Y*Y by omega)
  have id : f Y + 14*Y^5 + 36*Y = Y^7+49*Y^3 := by
    unfold f
    grind
  omega

private theorem ratio_close {X Y a b : Nat} (hx : 64 ≤ X) (hy : X ≤ Y)
    (loss : X^7 ≤ f X+14*X^5) (lt : f Y ≤ Y^7) (eq : a*f Y=b*f X) :
    200*(b*X^7) ≤ 201*(a*Y^7) := by
  have h := Nat.mul_le_mul_left b loss
  rw [Nat.mul_add,← eq] at h
  have e := Nat.mul_le_mul_left a lt
  have z : 201*(b*(14*X^5)) ≤ b*X^7 := by
    have r : 2814 ≤ X*X := Nat.le_trans (by decide : 2814 ≤ 4096) (Nat.mul_le_mul hx hx)
    calc
      _ = b*X^5*2814 := by grind
      _ ≤ b*X^5*(X*X) := Nat.mul_le_mul_left _ r
      _ = _ := by grind
  omega

private theorem defect {X Y a b : Nat} (hx : 64 ≤ X) (hy : X ≤ Y)
    (loss : X^7 ≤ f X+14*X^5) (lt : f Y ≤ Y^7) (eq : a*f Y=b*f X) :
    100*X^2*(b*X^7)+1398*a*X^2*Y^5 ≤ 100*X^2*(a*Y^7)+1407*a*Y^7 := by
  have h := Nat.mul_le_mul_left b loss
  rw [Nat.mul_add,← eq] at h
  have hi : b*X^7+14*a*Y^5 ≤ a*Y^7+49*a*Y^3 + 14*b*X^5 := by
    have e := Nat.mul_le_mul_left a (upper_loss (Nat.le_trans hx hy))
    rw [Nat.mul_add,Nat.mul_add] at e
    have e₁ : a*(14*Y^5)=14*a*Y^5 := by grind
    have e₂ : a*(49*Y^3)=49*a*Y^3 := by grind
    have e₃ : b*(14*X^5)=14*b*X^5 := by grind
    omega
  have t := Nat.mul_le_mul_left 7 (ratio_close hx hy loss lt eq)
  have z : 100*X^2*(49*a*Y^3) ≤ 2*a*X^2*Y^5 := by
    have r : 4900 ≤ 2*(Y*Y) := by
      have hY := Nat.le_trans hx hy
      have m : 4096 ≤ Y*Y := Nat.mul_le_mul hY hY
      omega
    calc
      _ = a*X^2*Y^3*4900 := by grind
      _ ≤ a*X^2*Y^3*(2*(Y*Y)) := Nat.mul_le_mul_left _ r
      _ = _ := by grind
  have hh := Nat.mul_le_mul_left (100*X^2) hi
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at hh
  have i₁ : 100*X^2*(14*a*Y^5)=1400*(a*X^2*Y^5) := by grind
  have i₂ : 100*X^2*(14*b*X^5)=1400*(b*X^7) := by grind
  have i₃ : 2*a*X^2*Y^5=2*(a*X^2*Y^5) := by grind
  have i₄ : 1398*a*X^2*Y^5=1398*(a*X^2*Y^5) := by grind
  have i₅ : 1407*a*Y^7=1407*(a*Y^7) := by grind
  omega

end SevenCone

namespace SevenCone

private theorem tangent (w d : Nat) :
    w^7 + 7*d*w^6 ≤ (w+d)^7 := by
  have e : (w+d)^7 = w^7 + 7*d*w^6 +
      (21*d^2*w^5 + 35*d^3*w^4 + 35*d^4*w^3 + 21*d^5*w^2 + 7*d^6*w + d^7) := by grind
  exact e.symm ▸ Nat.le_add_right _ _

private theorem scaled_defect {a b S t X Y d : Nat} (ha : 0 < a) (hs : 0 < S) (hy : 0 < Y)
    (df : 100*X^2*(b*X^7)+1398*a*X^2*Y^5 ≤ 100*X^2*(a*Y^7)+1407*a*Y^7)
    (root : a*t^7 ≤ b*S^7) (ed : S*Y+d=t*X) :
    700*X^2*d*Y + 1398*S*X^2 ≤ 1407*S*Y^2 := by
  have e : a*((S*Y)^7 + 7*d*(S*Y)^6) ≤ b*X^7*S^7 := by
    calc
      _ ≤ a*(S*Y+d)^7 := Nat.mul_le_mul_left a (tangent _ _)
      _ = (a*t^7)*X^7 := by rw [ed,Nat.mul_pow,Nat.mul_assoc]
      _ ≤ b*S^7*X^7 := Nat.mul_le_mul_right (X^7) root
      _ = _ := by grind
  let z := a*S^6*Y^5
  have zp : 0 < z := Nat.mul_pos (Nat.mul_pos ha (Nat.pow_pos hs)) (Nat.pow_pos hy)
  apply Nat.le_of_mul_le_mul_left _ zp
  apply Nat.le_of_add_le_add_left (a:=100*X^2*(a*Y^7)*S^7)
  calc
    _ = 100*X^2*(a*((S*Y)^7+7*d*(S*Y)^6))+1398*a*X^2*Y^5*S^7 := by
      unfold z
      rw [Nat.mul_pow,Nat.mul_pow]
      grind
    _ ≤ 100*X^2*(b*X^7*S^7)+1398*a*X^2*Y^5*S^7 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _
    _ = (100*X^2*(b*X^7)+1398*a*X^2*Y^5)*S^7 := by grind
    _ ≤ (100*X^2*(a*Y^7)+1407*a*Y^7)*S^7 := Nat.mul_le_mul_right _ df
    _ = _ := by unfold z;grind

end SevenCone

namespace SevenCone

private theorem cutoff_apply {S h X Y K : Nat}
    (hh : 0 < h) (hi : S*Y ≤ h*X)
    (c : 512*1407*h*h ≤ 700*(32*K-1)*S*h+512*1398*S*S) :
    512*(1407*S*Y^2) ≤ 700*(32*K-1)*S*X*Y+512*(1398*S*X^2) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hh hh)
  calc
    _ = 512*1407*h*h*(S*Y*Y) := by grind
    _ ≤ (700*(32*K-1)*S*h+512*1398*S*S)*(S*Y*Y) := Nat.mul_le_mul_right _ c
    _ = 700*(32*K-1)*S*Y*h*(S*Y)+(512*1398*S)*(S*Y*(S*Y)) := by grind
    _ ≤ 700*(32*K-1)*S*Y*h*(h*X)+(512*1398*S)*(h*X*(h*X)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi))
    _ = _ := by grind

private theorem strip_bound {S t X Y K : Nat}
    (hx : 0 < X) (hy : 0 < Y) (big : 512*X*X ≤ S) (hk : 1 ≤ K)
    (hi : S*Y < (t+1)*X)
    (cut : 512*1407*(t+1)*(t+1) ≤ 700*(32*K-1)*S*(t+1)+512*1398*S*S)
    (low : ∀ d : Nat, S*Y+d=t*X → 700*X^2*d*Y + 1398*S*X^2 ≤ 1407*S*Y^2) :
    16*X*((t+1)*X-S*Y) ≤ K*S := by
  have ks := Nat.mul_le_mul_right S hk
  rw [Nat.one_mul] at ks
  have small : 16*X*X ≤ S :=
    Nat.le_trans (Nat.mul_le_mul_right X (Nat.mul_le_mul_right X
        (by decide : 16 ≤ 512))) big
  by_cases h : t*X ≤ S*Y
  · have h' : (t+1)*X-S*Y ≤ X := by rw [Nat.succ_mul];omega
    exact Nat.le_trans (Nat.mul_le_mul_left (16*X) h') (Nat.le_trans small ks)
  let d := t*X-S*Y
  have ed : S*Y+d=t*X := Nat.add_sub_of_le (Nat.le_of_not_gt (by omega))
  have main := low d ed
  have cut' := cutoff_apply (Nat.succ_pos t) (Nat.le_of_lt hi) cut
  have bound : 512*X*d ≤ (32*K-1)*S := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos
      (by decide : 0 < 700) hx) hy)
    have e₁ : 700*X*Y*(512*X*d)=512*(700*X^2*d*Y) := by grind
    have e₂ : 700*X*Y*((32*K-1)*S)=700*(32*K-1)*S*X*Y := by grind
    rw [e₁,e₂]
    omega
  have e : (32*K-1)*S + S = 32*(K*S) := by
    have hh : (32*K-1).succ=32*K := by omega
    rw [← Nat.succ_mul,hh,Nat.mul_assoc]
  have e' : (t+1)*X-S*Y = d+X := by rw [Nat.succ_mul];omega
  rw [e',Nat.mul_add]
  have m : 512*X*d=32*(16*X*d) := by grind
  have m' : 512*X*X=32*(16*X*X) := by grind
  omega

end SevenCone

namespace SevenCone

private theorem below {a b S t X Y : Nat}
    (hx : 0 < X) (hs : 0 < S) (lt : a*Y^7 < b*X^7) (root : b*S^7 < a*(t+1)^7) :
    S*Y < (t+1)*X := by
  have p : a*(S*Y)^7 < a*((t+1)*X)^7 := by
    calc
      _ = a*Y^7*S^7 := by rw [Nat.mul_pow];grind
      _ < b*X^7*S^7 := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hs)
      _ = b*S^7*X^7 := by grind
      _ < a*(t+1)^7*X^7 := Nat.mul_lt_mul_of_pos_right root (Nat.pow_pos hx)
      _ = _ := by rw [Nat.mul_pow];grind
  exact Nat.lt_of_not_ge (fun g => Nat.not_le_of_gt p
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g _)))

private theorem started {a b K S L X Y h : Nat} (run : walk a b K S L 1600 1 1 1 2 (h-S) (2*S-h) = true)
    (hs : S < h) (hh : h < 2*S) (hx : X < L) (xy : X < Y) (hy : Y < 2*X)
    (hi : S*Y < h*X) (bd : 16*X*(h*X-S*Y) ≤ K*S) :
    ok a b X Y = true := by
  let u := 2*X-Y
  let v := Y-X
  have ex : u+v=X := by unfold u v;omega
  have ey : u+2*v=Y := by unfold u v;omega
  have eu : 0 < u := by unfold u;omega
  have er : h-S+S=h := by omega
  have et : 2*S-h+h=2*S := by omega
  have ed : h*X-S*Y+S*Y=h*X := Nat.sub_add_cancel (Nat.le_of_lt hi)
  have row : h*X-S*Y+v*(2*S-h)=u*(h-S) := by
    have p : h*X+v*(2*S-h)=S*Y+u*(h-S) := by
      calc
        _ = h*(u+v)+v*(2*S-h) := by rw [ex]
        _ = h*u+v*(2*S-h+h) := by grind
        _ = (h-S+S)*u+v*(2*S) := by rw [er,et]
        _ = S*(u+2*v)+u*(h-S) := by grind
        _ = _ := by rw [ey]
    omega
  have inv : 1*(2*S-h)+1*(h-S)=S := by rw [Nat.one_mul,Nat.one_mul];omega
  exact walk_ok hx (Nat.sub_pos_of_lt hi) bd run (by decide) (by decide) (by omega) (by omega)
    inv eu (by rw [Nat.mul_one,Nat.mul_one];exact ex)
    (by rw [Nat.mul_one,Nat.mul_comm v];exact ey) row

private theorem trial_ok {a b K L X Y : Nat}
    (check : trial a b K L = true)
    (gap : X+7 ≤ Y) (lt : Y < 2*X) (le : X < L)
    (loss : X^7 ≤ f X + 14*X^5) (ltY : f Y ≤ Y^7)
    (ratio : 0 < a → b ≤ 60 → a*f Y=b*f X → a*Y^7 < b*X^7) :
    a*f Y ≠ b*f X := by
  have hx : 0 < X := by omega
  have hy : 0 < Y := by omega
  have hL : 0 < L := by omega
  let S := scale L
  let t := iter7 (b*S^7/a) (2*S) 24
  have hs : 0 < S := Nat.mul_pos (Nat.mul_pos (by decide) hL) hL
  have big : 512*X*X ≤ S :=
    Nat.mul_le_mul (Nat.mul_le_mul (by decide : 512 ≤ 1024) (Nat.le_of_lt le)) (Nat.le_of_lt le)
  simp only [trial,Bool.and_eq_true,Nat.ble_eq] at check
  rcases check with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hk⟩,hst⟩,ht⟩,root⟩,root'⟩,cut⟩,sm⟩,wc⟩
  by_cases small : X ≤ 63
  · exact tiny_ok sm gap lt small
  have hx' : 64 ≤ X := by omega
  intro eq
  have hi := below (t:=t) hx hs (ratio ha hb eq) root'
  have df := defect hx' (by omega : X ≤ Y) loss ltY eq
  have bd := strip_bound hx hy big hk hi cut (fun _ ed => scaled_defect ha hs hy df root ed)
  have verdict := started wc (Nat.lt_succ_of_le hst) ht le (by omega) lt hi bd
  exact ok_false hx' eq verdict

end SevenCone

namespace SevenCone

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_60 : trial 1 60 40 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_5_6 : trial 5 6 2 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_3_4 : trial 3 4 3 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_30 : trial 1 30 33 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_4_5 : trial 4 5 3 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_2_3 : trial 2 3 4 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_20 : trial 1 20 29 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_3_5 : trial 3 5 5 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_2 : trial 1 2 7 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_15 : trial 1 15 26 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_2_5 : trial 2 5 9 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_5_12 : trial 5 12 9 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_12 : trial 1 12 24 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_3 : trial 1 3 11 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_3_10 : trial 3 10 12 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_10 : trial 1 10 22 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_4_15 : trial 4 15 13 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_4 : trial 1 4 14 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_2_15 : trial 2 15 19 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_5 : trial 1 5 16 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_1_6 : trial 1 6 17 (2^4800) = true := by decide +kernel

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 12000 in
private theorem ratio_3_20 : trial 3 20 18 (2^4800) = true := by decide +kernel

private def entries : List (Nat × Nat) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(1,10),(1,12),(1,15),(1,20),(1,30),(1,60),
   (2,3),(2,5),(2,15),(3,4),(3,5),(3,10),(3,20),(4,5),(4,15),(5,6),(5,12)]

set_option maxHeartbeats 1500000 in
private theorem table {a b : Nat}
    (h : (a,b) ∈ entries) : ∃ K : Nat, trial a b K (2^4800) = true := by
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩
  · exact ⟨7,ratio_1_2⟩
  · exact ⟨11,ratio_1_3⟩
  · exact ⟨14,ratio_1_4⟩
  · exact ⟨16,ratio_1_5⟩
  · exact ⟨17,ratio_1_6⟩
  · exact ⟨22,ratio_1_10⟩
  · exact ⟨24,ratio_1_12⟩
  · exact ⟨26,ratio_1_15⟩
  · exact ⟨29,ratio_1_20⟩
  · exact ⟨33,ratio_1_30⟩
  · exact ⟨40,ratio_1_60⟩
  · exact ⟨4,ratio_2_3⟩
  · exact ⟨9,ratio_2_5⟩
  · exact ⟨19,ratio_2_15⟩
  · exact ⟨3,ratio_3_4⟩
  · exact ⟨5,ratio_3_5⟩
  · exact ⟨12,ratio_3_10⟩
  · exact ⟨18,ratio_3_20⟩
  · exact ⟨3,ratio_4_5⟩
  · exact ⟨13,ratio_4_15⟩
  · exact ⟨2,ratio_5_6⟩
  · exact ⟨9,ratio_5_12⟩

end SevenCone


open OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2
open SevenCone

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2.H1
  dsimp only
  intro a b h X Y hx gap lt le
  obtain ⟨K,t⟩ := SevenCone.table h
  have hy : 4 ≤ Y := by omega
  have xy : X < Y := by omega
  have ans : a*SevenCone.f Y ≠ b*SevenCone.f X := by
    apply SevenCone.trial_ok t gap lt le
    · simpa only [SevenCone.f,Nat.pow_two] using (block_loss hx).2
    · simpa only [SevenCone.f,Nat.pow_two] using (block_loss hy).1
    · intro ha hb eq
      apply (ratio_power hx xy ha hb (by simpa only [SevenCone.f,Nat.pow_two] using eq)).1
  simpa only [SevenCone.f,Nat.pow_two] using ans
