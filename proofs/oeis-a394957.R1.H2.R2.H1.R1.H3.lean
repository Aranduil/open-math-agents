import OMAReductions.R_oeis_a394957_R1_H2_R2_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Source: https://oeis.org/A394957 (Felix Huber)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264524 (@neurofoo)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a394957.R1.H2.R2.H1.R1.H2.lean (via LTS Wiki)

/-!
The three sextic shapes in H3 are quintic in x. For each shape:
1. A degree-10 u-adic polynomial multiplier (with u = c*y + c0) yields u^10 | g(x, u)
   where deg(g) = 9, verified by exact polynomial arithmetic and interval monomial
   bounds inside a tight rational bracket around the unique positive asymptotic root.
2. On 1001 <= y <= B_i, a verified strip-covering certificate (adapted from the H2
   Horner / cross-multiplied monotonicity / residue-class framework) excludes all
   integer roots.
-/

namespace OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H3

structure Params where
  d1 : ℤ
  d0 : ℤ
  a2 : ℤ
  a1 : ℤ
  a0 : ℤ
  b3 : ℤ
  b2 : ℤ
  b1 : ℤ
  b0 : ℤ
  c4 : ℤ
  c3 : ℤ
  c2 : ℤ
  c1 : ℤ
  c0 : ℤ
  e5 : ℤ
  e4 : ℤ
  e3 : ℤ
  e2 : ℤ
  e1 : ℤ
  e0 : ℤ
  g6 : ℤ
  g5 : ℤ
  g4 : ℤ
  g3 : ℤ
  g2 : ℤ
  g1 : ℤ
  g0 : ℤ

structure Row where
  U : ℤ
  V : ℤ
  p : ℤ
  q : ℤ
  L : ℤ
  R : ℤ
  inv : ℤ
  mul : ℤ
  H : ℕ

def D (s : Params) (u : ℤ) := s.d1*u + s.d0
def A (s : Params) (u : ℤ) := s.a2*u^2 + s.a1*u + s.a0
def B (s : Params) (u : ℤ) := s.b3*u^3 + s.b2*u^2 + s.b1*u + s.b0
def C (s : Params) (u : ℤ) := s.c4*u^4 + s.c3*u^3 + s.c2*u^2 + s.c1*u + s.c0
def E (s : Params) (u : ℤ) := s.e5*u^5 + s.e4*u^4 + s.e3*u^3 + s.e2*u^2 + s.e1*u + s.e0
def G (s : Params) (u : ℤ) := s.g6*u^6 + s.g5*u^5 + s.g4*u^4 + s.g3*u^3 + s.g2*u^2 + s.g1*u + s.g0

def F (s : Params) (u x q : ℤ) :=
  -(D s u)*x^5 + A s u*x^4*q + B s u*x^3*q^2 + C s u*x^2*q^3 + E s u*x*q^4 + G s u*q^5

def coeff (s : Params) (p q w : ℤ) : List ℤ := [
  -s.d1*p^5 + s.a2*p^4*q + s.b3*p^3*q^2 + s.c4*p^2*q^3 + s.e5*p*q^4 + s.g6*q^5,
  -5*s.d1*p^4*w - s.d0*p^5 + 4*s.a2*p^3*w*q + s.a1*p^4*q + 3*s.b3*p^2*w*q^2 + s.b2*p^3*q^2 + 2*s.c4*p*w*q^3 + s.c3*p^2*q^3 + s.e5*w*q^4 + s.e4*p*q^4 + s.g5*q^5,
  -10*s.d1*p^3*w^2 - 5*s.d0*p^4*w + 6*s.a2*p^2*w^2*q + 4*s.a1*p^3*w*q + s.a0*p^4*q + 3*s.b3*p*w^2*q^2 + 3*s.b2*p^2*w*q^2 + s.b1*p^3*q^2 + s.c4*w^2*q^3 + 2*s.c3*p*w*q^3 + s.c2*p^2*q^3 + s.e4*w*q^4 + s.e3*p*q^4 + s.g4*q^5,
  -10*s.d1*p^2*w^3 - 10*s.d0*p^3*w^2 + 4*s.a2*p*w^3*q + 6*s.a1*p^2*w^2*q + 4*s.a0*p^3*w*q + s.b3*w^3*q^2 + 3*s.b2*p*w^2*q^2 + 3*s.b1*p^2*w*q^2 + s.b0*p^3*q^2 + s.c3*w^2*q^3 + 2*s.c2*p*w*q^3 + s.c1*p^2*q^3 + s.e3*w*q^4 + s.e2*p*q^4 + s.g3*q^5,
  -5*s.d1*p*w^4 - 10*s.d0*p^2*w^3 + s.a2*w^4*q + 4*s.a1*p*w^3*q + 6*s.a0*p^2*w^2*q + s.b2*w^3*q^2 + 3*s.b1*p*w^2*q^2 + 3*s.b0*p^2*w*q^2 + s.c2*w^2*q^3 + 2*s.c1*p*w*q^3 + s.c0*p^2*q^3 + s.e2*w*q^4 + s.e1*p*q^4 + s.g2*q^5,
  -s.d1*w^5 - 5*s.d0*p*w^4 + s.a1*w^4*q + 4*s.a0*p*w^3*q + s.b1*w^3*q^2 + 3*s.b0*p*w^2*q^2 + s.c1*w^2*q^3 + 2*s.c0*p*w*q^3 + s.e1*w*q^4 + s.e0*p*q^4 + s.g1*q^5,
  -s.d0*w^5 + s.a0*w^4*q + s.b0*w^3*q^2 + s.c0*w^2*q^3 + s.e0*w*q^4 + s.g0*q^5]

def shift (U : ℤ) : List ℤ → List ℤ
  | [a, b, c, d, e, f, g] =>
    [a,
     6*a*U + b,
     (15*a*U + 5*b)*U + c,
     ((20*a*U + 10*b)*U + 4*c)*U + d,
     (((15*a*U + 10*b)*U + 6*c)*U + 3*d)*U + e,
     ((((6*a*U + 5*b)*U + 4*c)*U + 3*d)*U + 2*e)*U + f,
     (((((a*U + b)*U + c)*U + d)*U + e)*U + f)*U + g]
  | _ => []

def lower (r : Row) (sg : ℤ) (cs : List ℤ) : ℤ :=
  (shift r.U cs).foldl (fun v c => sg*c + min 0 (v*(r.V-r.U))) 0

def test (s : Params) (r : Row) : Bool :=
  (List.range (r.R-r.L-1).toNat).all fun j =>
    let w := r.L+1+(j : ℤ)
    let start := r.U + (r.inv*w-r.U) % r.q
    (List.range r.H).all fun k =>
      let u := start + r.q*(k : ℤ)
      decide (F s u (r.p*u+w) r.q ≠ 0)

def verify (s : Params) (r : Row) : Bool :=
  decide (r.q ≤ r.p ∧ r.p ≤ 18*r.q ∧ 0 < r.q ∧ r.L ≤ r.R ∧
          r.q*r.U ≤ r.p*r.U+r.L ∧ r.p*r.U+r.R ≤ 19*r.q*r.U ∧
          r.p*r.inv+1 = r.q*r.mul ∧ r.V ≤ r.U + r.q*(r.H : ℤ) ∧
          0 < lower r 1 (coeff s r.p r.q r.L) ∧
          0 < lower r (-1) (coeff s r.p r.q r.R)) && test s r

def cover (s : Params) (bound lo : ℤ) : List Row → Bool
  | [] => decide (bound < lo)
  | r :: rs => decide (lo = r.U) && verify s r && cover s bound r.V rs

private lemma horner (r : Row) (sg u : ℤ) (hu : 0 ≤ u) (hi : u < r.V-r.U)
    (cs : List ℤ) (v w : ℤ) (vw : v ≤ w) :
    cs.foldl (fun x c => sg*c + min 0 (x*(r.V-r.U))) v ≤
    cs.foldl (fun x c => sg*c + x*u) w := by
  induction cs generalizing v w with
  | nil => exact vw
  | cons c cs ih =>
    simp only [List.foldl_cons]
    apply ih
    apply add_le_add_right
    apply le_trans _ (mul_le_mul_of_nonneg_right vw hu)
    rcases le_total 0 v with hv | hv
    · exact le_trans (min_le_left _ _) (mul_nonneg hv hu)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hi.le hv)

set_option maxHeartbeats 3200000 in
private lemma shift_eq (U u sg a b c d e f g : ℤ) :
    (shift U [a, b, c, d, e, f, g]).foldl (fun v c => sg*c + v*(u-U)) 0 =
    [a, b, c, d, e, f, g].foldl (fun v c => sg*c + v*u) 0 := by
  simp only [shift, List.foldl_nil, List.foldl_cons]
  ring

set_option maxHeartbeats 8000000 in
private lemma coeff_eval (s : Params) (u p q w : ℤ) :
    (coeff s p q w).foldl (fun x c => c + x*u) 0 = F s u (p*u+w) q := by
  simp only [coeff, List.foldl_cons, List.foldl_nil, F, D, A, B, C, E, G]
  ring

private lemma foldl_mul (sg u : ℤ) (cs : List ℤ) (acc : ℤ) :
    cs.foldl (fun x c => sg*c + x*u) (sg*acc) =
    sg * cs.foldl (fun x c => c + x*u) acc := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have h : sg*c + sg*acc*u = sg*(c + acc*u) := by ring
    rw [h]
    exact ih (c + acc*u)

private lemma lineSign (s : Params) (r : Row) (sg u w : ℤ)
    (lo : r.U ≤ u) (hi : u < r.V)
    (bound : 0 < lower r sg (coeff s r.p r.q w)) :
    0 < sg * F s u (r.p*u+w) r.q := by
  have b := lt_of_lt_of_le bound (horner r sg (u-r.U) (by omega) (by omega)
    (shift r.U (coeff s r.p r.q w)) 0 0 le_rfl)
  have changeBase :
      (shift r.U (coeff s r.p r.q w)).foldl (fun v c => sg*c + v*(u-r.U)) 0 =
      (coeff s r.p r.q w).foldl (fun v c => sg*c + v*u) 0 := by
    unfold coeff
    exact shift_eq _ _ _ _ _ _ _ _ _ _
  rw [changeBase] at b
  have hm := foldl_mul sg u (coeff s r.p r.q w) 0
  rw [mul_zero] at hm
  rw [hm, coeff_eval] at b
  exact b

private lemma bc_nonneg (u x q z b c : ℤ)
    (hx : 0 ≤ x) (hq : 0 < q) (hz : 0 ≤ z) (hzhi : z ≤ 19*q*u)
    (hc : 0 ≤ c) (hbc : 0 ≤ c + 19*u*b) :
    0 ≤ b*x*z + c*(q*x+z) := by
  rcases le_total 0 b with hb | hb
  · positivity
  · have h1 : b*(19*q*u) ≤ b*z := mul_le_mul_of_nonpos_left hzhi hb
    have h2 : 0 ≤ b*z + c*q := by nlinarith [mul_nonneg hq.le hbc]
    have h3 : 0 ≤ x*(b*z + c*q) := mul_nonneg hx h2
    have h4 : 0 ≤ c*z := mul_nonneg hc hz
    linarith

private lemma locate (s : Params) (u x q z : ℤ) (hu : 0 < u) (hx : u ≤ x)
    (hq : 0 < q) (hz : q*u ≤ z) (hzhi : z ≤ 19*q*u)
    (hd : 0 ≤ D s u) (hc : 0 ≤ C s u) (hbc : 0 ≤ C s u + 19*u*B s u)
    (he : 0 ≤ E s u) (hg : 0 ≤ G s u)
    (root : F s u x 1 = 0) :
    (0 < F s u z q → z < q*x) ∧ (F s u z q < 0 → q*x < z) := by
  have x0 := lt_of_lt_of_le hu hx
  have z0 := lt_of_lt_of_le (mul_pos hq hu) hz
  let k := D s u*x^4*z^4 +
    q*x^2*z^2*(B s u*x*z + C s u*(q*x+z)) +
    q*E s u*x*z*((q*x)^2 + q*x*z + z^2) +
    q*G s u*((q*x)^3 + (q*x)^2*z + q*x*z^2 + z^3)
  have hbc0 := bc_nonneg u x q z (B s u) (C s u) x0.le hq z0.le hzhi hc hbc
  have hk : 0 ≤ k := by
    dsimp only [k]
    positivity
  have id : x^4 * F s u z q - q*z^4 * F s u x 1 = (q*x - z)*k := by
    unfold F k
    ring
  rw [root, mul_zero, sub_zero] at id
  constructor
  · intro h
    have pos := mul_pos (pow_pos x0 4) h
    rw [id] at pos
    by_contra! hle
    exact (not_le_of_gt pos) (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hk)
  · intro h
    have neg := mul_neg_of_pos_of_neg (pow_pos x0 4) h
    rw [id] at neg
    by_contra! hle
    exact (not_le_of_gt neg) (mul_nonneg (sub_nonneg.mpr hle) hk)

private lemma search (s : Params) (r : Row) (u x : ℤ)
    (lo : r.U ≤ u) (hi : u < r.V) (hq : 0 < r.q)
    (bez : r.p*r.inv+1 = r.q*r.mul) (hV : r.V ≤ r.U + r.q*(r.H : ℤ))
    (hL : r.p*u+r.L < r.q*x) (hR : r.q*x < r.p*u+r.R)
    (check : test s r = true) (root : F s u x 1 = 0) : False := by
  let w := r.q*x - r.p*u
  have wL : r.L < w := by unfold w; omega
  have wR : w < r.R := by unfold w; omega
  have hz : r.inv*w - r.U = u - r.U + r.q*(r.inv*x - r.mul*u) := by
    unfold w
    linear_combination -u * bez
  let k := (u - r.U) / r.q
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) hq.le
  have hk' : k < (r.H : ℤ) := by
    apply Int.ediv_lt_of_lt_mul hq
    rw [mul_comm]
    omega
  let j := (w - r.L - 1).toNat
  have hj : j < (r.R - r.L - 1).toNat := by unfold j; omega
  have jw : r.L + 1 + (j : ℤ) = w := by unfold j; omega
  have spec : r.U + (r.inv*w - r.U) % r.q + r.q*(k.toNat : ℤ) = u := by
    rw [Int.toNat_of_nonneg hk, hz, Int.add_mul_emod_self_left, add_assoc]
    exact (congrArg (r.U + ·) (Int.emod_add_mul_ediv (u - r.U) r.q)).trans (by omega)
  unfold test at check
  have out := List.all_eq_true.mp check j (List.mem_range.mpr hj)
  have no := of_decide_eq_true (List.all_eq_true.mp out k.toNat
    (List.mem_range.mpr ((Int.toNat_lt hk).mpr hk')))
  change F s (r.U + (r.inv*(r.L + 1 + (j : ℤ)) - r.U) % r.q + r.q*(k.toNat : ℤ))
    (r.p*(r.U + (r.inv*(r.L + 1 + (j : ℤ)) - r.U) % r.q + r.q*(k.toNat : ℤ)) + (r.L + 1 + (j : ℤ)))
    r.q ≠ 0 at no
  rw [jw, spec, show r.p*u + w = r.q*x by unfold w; omega] at no
  apply no
  calc
    _ = r.q^5 * F s u x 1 := by unfold F; ring
    _ = 0 := by rw [root, mul_zero]

private lemma cert_row (s : Params) (r : Row) (u x : ℤ)
    (hu : 0 < u) (hx : u ≤ x)
    (hd : 0 ≤ D s u) (hc : 0 ≤ C s u) (hbc : 0 ≤ C s u + 19*u*B s u)
    (he : 0 ≤ E s u) (hg : 0 ≤ G s u)
    (lo : r.U ≤ u) (hi : u < r.V) (check : verify s r = true)
    (root : F s u x 1 = 0) : False := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨hp, hp18, hq, hLR, hl, hr, bez, hV, pos, neg⟩, ht⟩ := check
  have pm : r.q*u - r.q*r.U ≤ r.p*u - r.p*r.U := by
    simpa only [mul_sub] using mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr lo)
  have pmhi : r.p*u - r.p*r.U ≤ 19*r.q*u - 19*r.q*r.U := by
    have h19 : r.p ≤ 19*r.q := by omega
    simpa only [mul_sub] using mul_le_mul_of_nonneg_right h19 (sub_nonneg.mpr lo)
  have left := lineSign s r 1 u r.L lo hi pos
  have right := lineSign s r (-1) u r.R lo hi neg
  rw [one_mul] at left
  rw [neg_one_mul, neg_pos] at right
  exact search s r u x lo hi hq bez hV
    ((locate s u x r.q _ hu hx hq (by omega) (by omega) hd hc hbc he hg root).1 left)
    ((locate s u x r.q _ hu hx hq (by omega) (by omega) hd hc hbc he hg root).2 right)
    ht root

private lemma sound (s : Params) (bound lo : ℤ) (rs : List Row)
    (cert : cover s bound lo rs = true) (u x : ℤ) (hl : lo ≤ u) (hu : u ≤ bound)
    (h0 : 0 < u) (hx : u ≤ x)
    (hd : 0 ≤ D s u) (hc : 0 ≤ C s u) (hbc : 0 ≤ C s u + 19*u*B s u)
    (he : 0 ≤ E s u) (hg : 0 ≤ G s u) (root : F s u x 1 = 0) :
    False := by
  induction rs generalizing lo with
  | nil =>
    simp only [cover, decide_eq_true_eq] at cert
    omega
  | cons r rs ih =>
    simp only [cover, Bool.and_eq_true, decide_eq_true_eq] at cert
    rcases cert with ⟨⟨rfl, hr⟩, tail⟩
    rcases lt_or_ge u r.V with hi | hi
    · exact cert_row s r u x h0 hx hd hc hbc he hg hl hi hr root
    · exact ih _ tail hi

private lemma poly6_pos (y M c6 c5 c4 c3 c2 c1 c0 : ℤ) (hM : 0 < M) (hy : M ≤ y)
    (h6 : 0 < c6)
    (h5 : 0 < c6*M + c5)
    (h4 : 0 < (c6*M + c5)*M + c4)
    (h3 : 0 < ((c6*M + c5)*M + c4)*M + c3)
    (h2 : 0 < (((c6*M + c5)*M + c4)*M + c3)*M + c2)
    (h1 : 0 < ((((c6*M + c5)*M + c4)*M + c3)*M + c2)*M + c1)
    (h0 : 0 < (((((c6*M + c5)*M + c4)*M + c3)*M + c2)*M + c1)*M + c0) :
    0 < c6*y^6 + c5*y^5 + c4*y^4 + c3*y^3 + c2*y^2 + c1*y + c0 := by
  have hy0 : 0 < y := lt_of_lt_of_le hM hy
  have s5 : c6*M + c5 ≤ c6*y + c5 := by nlinarith
  have s4 : (c6*M + c5)*M + c4 ≤ (c6*y + c5)*y + c4 := by nlinarith
  have s3 : ((c6*M + c5)*M + c4)*M + c3 ≤ ((c6*y + c5)*y + c4)*y + c3 := by nlinarith
  have s2 : (((c6*M + c5)*M + c4)*M + c3)*M + c2 ≤ (((c6*y + c5)*y + c4)*y + c3)*y + c2 := by nlinarith
  have s1 : ((((c6*M + c5)*M + c4)*M + c3)*M + c2)*M + c1 ≤ ((((c6*y + c5)*y + c4)*y + c3)*y + c2)*y + c1 := by nlinarith
  have s0 : (((((c6*M + c5)*M + c4)*M + c3)*M + c2)*M + c1)*M + c0 ≤ (((((c6*y + c5)*y + c4)*y + c3)*y + c2)*y + c1)*y + c0 := by nlinarith
  have eq : (((((c6*y + c5)*y + c4)*y + c3)*y + c2)*y + c1)*y + c0 =
      c6*y^6 + c5*y^5 + c4*y^4 + c3*y^3 + c2*y^2 + c1*y + c0 := by ring
  linarith

-- Fast kernel-checked univariate polynomial arithmetic for degree-10 u-adic cutoffs
def evalPoly (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c + x * evalPoly x cs

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | t => a :: t

private lemma evalPoly_add (x : ℤ) (p q : List ℤ) :
    evalPoly x (polyAdd p q) = evalPoly x p + evalPoly x q := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q =>
      simp only [polyAdd, evalPoly, ih]
      ring

private lemma evalPoly_scale (x c : ℤ) (p : List ℤ) :
    evalPoly x (polyScale c p) = c * evalPoly x p := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a p ih =>
    simp only [polyScale, evalPoly, ih]
    ring

private lemma evalPoly_mul (x : ℤ) (p q : List ℤ) :
    evalPoly x (polyMul p q) = evalPoly x p * evalPoly x q := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, ih]
    ring

private lemma evalPoly_trim (x : ℤ) (p : List ℤ) :
    evalPoly x (polyTrim p) = evalPoly x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      simp only [evalPoly] at ih
      by_cases ha : a = 0
      · subst ha; simp [evalPoly, ← ih]
      · simp [ha, evalPoly, ← ih]
    | cons b t =>
      rw [h] at ih
      change a + x * evalPoly x (b :: t) = a + x * evalPoly x p
      rw [ih]

private lemma evalPoly_of_trim_eq (x : ℤ) (p q : List ℤ) (h : polyTrim p = polyTrim q) :
    evalPoly x p = evalPoly x q := by
  rw [← evalPoly_trim x p, ← evalPoly_trim x q, h]

private lemma poly_mul_mod_u10 (u
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
    f0 f1 f2 f3 f4 f5 f6
    g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : ℤ)
    (hf : f0 + f1*u + f2*u^2 + f3*u^3 + f4*u^4 + f5*u^5 + f6*u^6 = 0)
    (h0 : q0*f0 = g0)
    (h1 : q0*f1 + q1*f0 = g1)
    (h2 : q0*f2 + q1*f1 + q2*f0 = g2)
    (h3 : q0*f3 + q1*f2 + q2*f1 + q3*f0 = g3)
    (h4 : q0*f4 + q1*f3 + q2*f2 + q3*f1 + q4*f0 = g4)
    (h5 : q0*f5 + q1*f4 + q2*f3 + q3*f2 + q4*f1 + q5*f0 = g5)
    (h6 : q0*f6 + q1*f5 + q2*f4 + q3*f3 + q4*f2 + q5*f1 + q6*f0 = g6)
    (h7 : q1*f6 + q2*f5 + q3*f4 + q4*f3 + q5*f2 + q6*f1 + q7*f0 = g7)
    (h8 : q2*f6 + q3*f5 + q4*f4 + q5*f3 + q6*f2 + q7*f1 + q8*f0 = g8)
    (h9 : q3*f6 + q4*f5 + q5*f4 + q6*f3 + q7*f2 + q8*f1 + q9*f0 = g9) :
    u^10 ∣ (g0 + g1*u + g2*u^2 + g3*u^3 + g4*u^4 + g5*u^5 + g6*u^6 + g7*u^7 + g8*u^8 + g9*u^9) := by
  refine ⟨-(q4*f6 + q5*f5 + q6*f4 + q7*f3 + q8*f2 + q9*f1
           + (q5*f6 + q6*f5 + q7*f4 + q8*f3 + q9*f2)*u
           + (q6*f6 + q7*f5 + q8*f4 + q9*f3)*u^2
           + (q7*f6 + q8*f5 + q9*f4)*u^3
           + (q8*f6 + q9*f5)*u^4
           + (q9*f6)*u^5), ?_⟩
  linear_combination
    (q0 + q1*u + q2*u^2 + q3*u^3 + q4*u^4 + q5*u^5 + q6*u^6 + q7*u^7 + q8*u^8 + q9*u^9) * hf
    - h0 - u*h1 - u^2*h2 - u^3*h3 - u^4*h4 - u^5*h5 - u^6*h6 - u^7*h7 - u^8*h8 - u^9*h9

private lemma mon_lo (x u a d : ℤ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hlo : a*u ≤ d*x) (i j : ℕ) (hij : i + j = 9) :
    a^i * d^(9 - i) * u^9 ≤ d^9 * (x^i * u^j) := by
  have hi9 : i ≤ 9 := by omega
  have hpow : (a*u)^i ≤ (d*x)^i := pow_le_pow_left₀ (mul_nonneg ha hu) hlo i
  have h1 : d^(9 - i) * u^j * (a*u)^i ≤ d^(9 - i) * u^j * (d*x)^i :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hd _) (pow_nonneg hu _))
  calc
    a^i * d^(9 - i) * u^9 = a^i * d^(9 - i) * u^(j + i) := by rw [show j + i = 9 by omega]
    _ = d^(9 - i) * u^j * (a*u)^i := by rw [mul_pow, pow_add]; ring
    _ ≤ d^(9 - i) * u^j * (d*x)^i := h1
    _ = d^((9 - i) + i) * (x^i * u^j) := by rw [mul_pow, pow_add]; ring
    _ = d^9 * (x^i * u^j) := by rw [Nat.sub_add_cancel hi9]

private lemma mon_hi (x u b d : ℤ) (hx : 0 ≤ x) (hu : 1 ≤ u) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hhi : d*x ≤ b*u) (i j k : ℕ) (hik : i + j ≤ k) (hi9 : i ≤ 9) :
    d^9 * (x^i * u^j) ≤ b^i * d^(9 - i) * u^k := by
  have hu0 : 0 ≤ u := by omega
  have hpow : (d*x)^i ≤ (b*u)^i := pow_le_pow_left₀ (mul_nonneg hd hx) hhi i
  have h1 : d^(9 - i) * u^j * (d*x)^i ≤ d^(9 - i) * u^j * (b*u)^i :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg (pow_nonneg hd _) (pow_nonneg hu0 _))
  have h2 : u^(i + j) ≤ u^k := pow_le_pow_right₀ hu hik
  calc
    d^9 * (x^i * u^j) = d^((9 - i) + i) * (x^i * u^j) := by rw [Nat.sub_add_cancel hi9]
    _ = d^(9 - i) * u^j * (d*x)^i := by rw [mul_pow, pow_add]; ring
    _ ≤ d^(9 - i) * u^j * (b*u)^i := h1
    _ = b^i * d^(9 - i) * u^(i + j) := by rw [mul_pow, pow_add]; ring
    _ ≤ b^i * d^(9 - i) * u^k :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (pow_nonneg hb _) (pow_nonneg hd _))

structure Bounds where
  ok : Bool
  loTop : ℤ
  hiTop : ℤ
  negLo : ℤ
  posHi : ℤ

def addBounds (x y : Bounds) : Bounds :=
  ⟨x.ok && y.ok, x.loTop + y.loTop, x.hiTop + y.hiTop, x.negLo + y.negLo, x.posHi + y.posHi⟩

def termBound (a b d : ℤ) (i j : ℕ) (c : ℤ) : Bounds :=
  if c == 0 then ⟨true, 0, 0, 0, 0⟩
  else if i + j == 9 then
    let loM := a^i * d^(9 - i)
    let hiM := b^i * d^(9 - i)
    if 0 ≤ c then ⟨true, c * loM, c * hiM, 0, 0⟩
    else ⟨true, c * hiM, c * loM, 0, 0⟩
  else if i + j < 9 then
    let hiM := b^i * d^(9 - i)
    if 0 ≤ c then ⟨true, 0, 0, 0, c * hiM⟩
    else ⟨true, 0, 0, (-c) * hiM, 0⟩
  else ⟨false, 0, 0, 0, 0⟩

def rowBounds (a b d : ℤ) (j : ℕ) : ℕ → List ℤ → Bounds
  | _, [] => ⟨true, 0, 0, 0, 0⟩
  | i, c :: cs => addBounds (termBound a b d i j c) (rowBounds a b d j (i + 1) cs)

def evalRow (x u : ℤ) (j : ℕ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, c :: cs => c * (x^i * u^j) + evalRow x u j (i + 1) cs

private lemma evalRow_eq (x u : ℤ) (j i : ℕ) (cs : List ℤ) :
    evalRow x u j i cs = (x^i * u^j) * evalPoly x cs := by
  induction cs generalizing i with
  | nil => simp [evalRow, evalPoly]
  | cons c cs ih =>
    simp only [evalRow, evalPoly, ih, pow_succ]
    ring

private lemma termBound_spec (x u a b d : ℤ) (hx : 0 ≤ x) (hu1 : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hlo : a*u ≤ d*x) (hhi : d*x ≤ b*u)
    (i j : ℕ) (c : ℤ) (hok : (termBound a b d i j c).ok = true) :
    (termBound a b d i j c).loTop * u^9 - (termBound a b d i j c).negLo * u^8 ≤
      d^9 * (c * (x^i * u^j)) ∧
    d^9 * (c * (x^i * u^j)) ≤
      (termBound a b d i j c).hiTop * u^9 + (termBound a b d i j c).posHi * u^8 := by
  have hu0 : 0 ≤ u := by omega
  have hterm : d^9 * (c * (x^i * u^j)) = c * (d^9 * (x^i * u^j)) := by ring
  rw [hterm]
  unfold termBound at hok ⊢
  by_cases hc0 : c = 0
  · subst hc0; simp
  · simp only [beq_iff_eq, hc0, ↓reduceIte] at hok ⊢
    by_cases h9 : i + j = 9
    · simp only [h9, ↓reduceIte] at hok ⊢
      have hL := mon_lo x u a d hu0 ha hd hlo i j h9
      have hH := mon_hi x u b d hx hu1 hb hd hhi i j 9 (by omega) (by omega)
      by_cases hcp : 0 ≤ c
      · simp only [hcp, ↓reduceIte]
        constructor
        · have := mul_le_mul_of_nonneg_left hL hcp; linarith
        · have := mul_le_mul_of_nonneg_left hH hcp; linarith
      · simp only [hcp, ↓reduceIte]
        have hcn : c ≤ 0 := by omega
        constructor
        · have := mul_le_mul_of_nonpos_left hH hcn; linarith
        · have := mul_le_mul_of_nonpos_left hL hcn; linarith
    · simp only [h9, ↓reduceIte] at hok ⊢
      by_cases hlt : i + j < 9
      · simp only [hlt, ↓reduceIte] at hok ⊢
        have hH := mon_hi x u b d hx hu1 hb hd hhi i j 8 (by omega) (by omega)
        have hP : 0 ≤ d^9 * (x^i * u^j) := by positivity
        by_cases hcp : 0 ≤ c
        · simp only [hcp, ↓reduceIte]
          constructor
          · have := mul_nonneg hcp hP; linarith
          · have := mul_le_mul_of_nonneg_left hH hcp; linarith
        · simp only [hcp, ↓reduceIte]
          have hcn : c ≤ 0 := by omega
          constructor
          · have := mul_le_mul_of_nonpos_left hH hcn; linarith
          · have := mul_nonpos_of_nonpos_of_nonneg hcn hP; linarith
      · simp only [hlt, ↓reduceIte] at hok
        cases hok

private lemma rowBounds_spec (x u a b d : ℤ) (hx : 0 ≤ x) (hu1 : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hlo : a*u ≤ d*x) (hhi : d*x ≤ b*u)
    (j i : ℕ) (cs : List ℤ) (hok : (rowBounds a b d j i cs).ok = true) :
    (rowBounds a b d j i cs).loTop * u^9 - (rowBounds a b d j i cs).negLo * u^8 ≤
      d^9 * evalRow x u j i cs ∧
    d^9 * evalRow x u j i cs ≤
      (rowBounds a b d j i cs).hiTop * u^9 + (rowBounds a b d j i cs).posHi * u^8 := by
  induction cs generalizing i with
  | nil => simp [rowBounds, evalRow]
  | cons c cs ih =>
    simp only [rowBounds, addBounds, Bool.and_eq_true] at hok ⊢
    rcases hok with ⟨h1, h2⟩
    have ht := termBound_spec x u a b d hx hu1 ha hb hd hlo hhi i j c h1
    have hr := ih (i + 1) h2
    simp only [evalRow, mul_add]
    constructor <;> linarith

def checkRunge10 (a b d u_cut : ℤ)
    (f0 f1 f2 f3 f4 f5 f6
     q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
     g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : List ℤ) : Bool :=
  let eqs :=
    decide (polyTrim (polyMul q0 f0) = polyTrim g0) &&
    decide (polyTrim (polyAdd (polyMul q0 f1) (polyMul q1 f0)) = polyTrim g1) &&
    decide (polyTrim (polyAdd (polyAdd (polyMul q0 f2) (polyMul q1 f1)) (polyMul q2 f0)) = polyTrim g2) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyMul q0 f3) (polyMul q1 f2)) (polyMul q2 f1)) (polyMul q3 f0)) = polyTrim g3) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q0 f4) (polyMul q1 f3)) (polyMul q2 f2)) (polyMul q3 f1)) (polyMul q4 f0)) = polyTrim g4) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q0 f5) (polyMul q1 f4)) (polyMul q2 f3)) (polyMul q3 f2)) (polyMul q4 f1)) (polyMul q5 f0)) = polyTrim g5) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q0 f6) (polyMul q1 f5)) (polyMul q2 f4)) (polyMul q3 f3)) (polyMul q4 f2)) (polyMul q5 f1)) (polyMul q6 f0)) = polyTrim g6) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q1 f6) (polyMul q2 f5)) (polyMul q3 f4)) (polyMul q4 f3)) (polyMul q5 f2)) (polyMul q6 f1)) (polyMul q7 f0)) = polyTrim g7) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q2 f6) (polyMul q3 f5)) (polyMul q4 f4)) (polyMul q5 f3)) (polyMul q6 f2)) (polyMul q7 f1)) (polyMul q8 f0)) = polyTrim g8) &&
    decide (polyTrim (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyMul q3 f6) (polyMul q4 f5)) (polyMul q5 f4)) (polyMul q6 f3)) (polyMul q7 f2)) (polyMul q8 f1)) (polyMul q9 f0)) = polyTrim g9)
  let bd :=
    addBounds (rowBounds a b d 0 0 g0)
    (addBounds (rowBounds a b d 1 0 g1)
    (addBounds (rowBounds a b d 2 0 g2)
    (addBounds (rowBounds a b d 3 0 g3)
    (addBounds (rowBounds a b d 4 0 g4)
    (addBounds (rowBounds a b d 5 0 g5)
    (addBounds (rowBounds a b d 6 0 g6)
    (addBounds (rowBounds a b d 7 0 g7)
    (addBounds (rowBounds a b d 8 0 g8)
               (rowBounds a b d 9 0 g9)))))))))
  eqs && bd.ok &&
    decide (0 ≤ a ∧ 0 ≤ b ∧ 0 < d ∧ 0 < u_cut ∧
            0 ≤ bd.negLo ∧ 0 ≤ bd.posHi ∧ 0 < bd.loTop ∧
            bd.negLo < bd.loTop * u_cut ∧
            bd.hiTop * u_cut + bd.posHi < d^9 * u_cut^2)

private lemma runge10_contradiction (x u a b d u_cut : ℤ)
    (f0 f1 f2 f3 f4 f5 f6
     q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
     g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 : List ℤ)
    (hx : 0 ≤ x) (hu : u_cut < u) (hlo : a*u ≤ d*x) (hhi : d*x ≤ b*u)
    (hf : evalPoly x f0 + evalPoly x f1*u + evalPoly x f2*u^2 + evalPoly x f3*u^3 +
          evalPoly x f4*u^4 + evalPoly x f5*u^5 + evalPoly x f6*u^6 = 0)
    (hcheck : checkRunge10 a b d u_cut
      f0 f1 f2 f3 f4 f5 f6 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 = true) :
    False := by
  unfold checkRunge10 at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, hbdok⟩,
    ⟨ha, hb, hd, huc0, hnl, hph, hlt, hpos_ineq, hhi_ineq⟩⟩
  have hu1 : 1 ≤ u := by omega
  have h0 : evalPoly x q0 * evalPoly x f0 = evalPoly x g0 := by
    simpa only [evalPoly_mul] using evalPoly_of_trim_eq x _ _ e0
  have h1 : evalPoly x q0 * evalPoly x f1 + evalPoly x q1 * evalPoly x f0 = evalPoly x g1 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e1
  have h2 : evalPoly x q0 * evalPoly x f2 + evalPoly x q1 * evalPoly x f1 + evalPoly x q2 * evalPoly x f0 = evalPoly x g2 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e2
  have h3 : evalPoly x q0 * evalPoly x f3 + evalPoly x q1 * evalPoly x f2 + evalPoly x q2 * evalPoly x f1 + evalPoly x q3 * evalPoly x f0 = evalPoly x g3 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e3
  have h4 : evalPoly x q0 * evalPoly x f4 + evalPoly x q1 * evalPoly x f3 + evalPoly x q2 * evalPoly x f2 + evalPoly x q3 * evalPoly x f1 + evalPoly x q4 * evalPoly x f0 = evalPoly x g4 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e4
  have h5 : evalPoly x q0 * evalPoly x f5 + evalPoly x q1 * evalPoly x f4 + evalPoly x q2 * evalPoly x f3 + evalPoly x q3 * evalPoly x f2 + evalPoly x q4 * evalPoly x f1 + evalPoly x q5 * evalPoly x f0 = evalPoly x g5 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e5
  have h6 : evalPoly x q0 * evalPoly x f6 + evalPoly x q1 * evalPoly x f5 + evalPoly x q2 * evalPoly x f4 + evalPoly x q3 * evalPoly x f3 + evalPoly x q4 * evalPoly x f2 + evalPoly x q5 * evalPoly x f1 + evalPoly x q6 * evalPoly x f0 = evalPoly x g6 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e6
  have h7 : evalPoly x q1 * evalPoly x f6 + evalPoly x q2 * evalPoly x f5 + evalPoly x q3 * evalPoly x f4 + evalPoly x q4 * evalPoly x f3 + evalPoly x q5 * evalPoly x f2 + evalPoly x q6 * evalPoly x f1 + evalPoly x q7 * evalPoly x f0 = evalPoly x g7 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e7
  have h8 : evalPoly x q2 * evalPoly x f6 + evalPoly x q3 * evalPoly x f5 + evalPoly x q4 * evalPoly x f4 + evalPoly x q5 * evalPoly x f3 + evalPoly x q6 * evalPoly x f2 + evalPoly x q7 * evalPoly x f1 + evalPoly x q8 * evalPoly x f0 = evalPoly x g8 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e8
  have h9 : evalPoly x q3 * evalPoly x f6 + evalPoly x q4 * evalPoly x f5 + evalPoly x q5 * evalPoly x f4 + evalPoly x q6 * evalPoly x f3 + evalPoly x q7 * evalPoly x f2 + evalPoly x q8 * evalPoly x f1 + evalPoly x q9 * evalPoly x f0 = evalPoly x g9 := by
    simpa only [evalPoly_add, evalPoly_mul] using evalPoly_of_trim_eq x _ _ e9
  let Gval := evalPoly x g0 + evalPoly x g1*u + evalPoly x g2*u^2 + evalPoly x g3*u^3 +
    evalPoly x g4*u^4 + evalPoly x g5*u^5 + evalPoly x g6*u^6 + evalPoly x g7*u^7 +
    evalPoly x g8*u^8 + evalPoly x g9*u^9
  have hdvd : u^10 ∣ Gval :=
    poly_mul_mod_u10 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hf h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [addBounds, Bool.and_eq_true] at hbdok
  rcases hbdok with ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9⟩
  have r0 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 0 0 g0 ok0
  have r1 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 1 0 g1 ok1
  have r2 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 2 0 g2 ok2
  have r3 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 3 0 g3 ok3
  have r4 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 4 0 g4 ok4
  have r5 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 5 0 g5 ok5
  have r6 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 6 0 g6 ok6
  have r7 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 7 0 g7 ok7
  have r8 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 8 0 g8 ok8
  have r9 := rowBounds_spec x u a b d hx hu1 ha hb hd.le hlo hhi 9 0 g9 ok9
  have hGeq : d^9 * Gval =
      d^9 * evalRow x u 0 0 g0 + d^9 * evalRow x u 1 0 g1 + d^9 * evalRow x u 2 0 g2 +
      d^9 * evalRow x u 3 0 g3 + d^9 * evalRow x u 4 0 g4 + d^9 * evalRow x u 5 0 g5 +
      d^9 * evalRow x u 6 0 g6 + d^9 * evalRow x u 7 0 g7 + d^9 * evalRow x u 8 0 g8 +
      d^9 * evalRow x u 9 0 g9 := by
    simp only [evalRow_eq, Gval]
    ring
  simp only [addBounds] at hnl hph hlt hpos_ineq hhi_ineq
  have hG_lo :
      ((rowBounds a b d 0 0 g0).loTop + (rowBounds a b d 1 0 g1).loTop + (rowBounds a b d 2 0 g2).loTop +
       (rowBounds a b d 3 0 g3).loTop + (rowBounds a b d 4 0 g4).loTop + (rowBounds a b d 5 0 g5).loTop +
       (rowBounds a b d 6 0 g6).loTop + (rowBounds a b d 7 0 g7).loTop + (rowBounds a b d 8 0 g8).loTop +
       (rowBounds a b d 9 0 g9).loTop) * u^9 -
      ((rowBounds a b d 0 0 g0).negLo + (rowBounds a b d 1 0 g1).negLo + (rowBounds a b d 2 0 g2).negLo +
       (rowBounds a b d 3 0 g3).negLo + (rowBounds a b d 4 0 g4).negLo + (rowBounds a b d 5 0 g5).negLo +
       (rowBounds a b d 6 0 g6).negLo + (rowBounds a b d 7 0 g7).negLo + (rowBounds a b d 8 0 g8).negLo +
       (rowBounds a b d 9 0 g9).negLo) * u^8 ≤ d^9 * Gval := by
    linarith [hGeq, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1]
  have hG_hi :
      d^9 * Gval ≤
      ((rowBounds a b d 0 0 g0).hiTop + (rowBounds a b d 1 0 g1).hiTop + (rowBounds a b d 2 0 g2).hiTop +
       (rowBounds a b d 3 0 g3).hiTop + (rowBounds a b d 4 0 g4).hiTop + (rowBounds a b d 5 0 g5).hiTop +
       (rowBounds a b d 6 0 g6).hiTop + (rowBounds a b d 7 0 g7).hiTop + (rowBounds a b d 8 0 g8).hiTop +
       (rowBounds a b d 9 0 g9).hiTop) * u^9 +
      ((rowBounds a b d 0 0 g0).posHi + (rowBounds a b d 1 0 g1).posHi + (rowBounds a b d 2 0 g2).posHi +
       (rowBounds a b d 3 0 g3).posHi + (rowBounds a b d 4 0 g4).posHi + (rowBounds a b d 5 0 g5).posHi +
       (rowBounds a b d 6 0 g6).posHi + (rowBounds a b d 7 0 g7).posHi + (rowBounds a b d 8 0 g8).posHi +
       (rowBounds a b d 9 0 g9).posHi) * u^8 := by
    linarith [hGeq, r0.2, r1.2, r2.2, r3.2, r4.2, r5.2, r6.2, r7.2, r8.2, r9.2]
  have hu8p : 0 < u^8 := by positivity
  have hu9p : 0 < u^9 := by positivity
  have hd9p : 0 < d^9 := by positivity
  have h8u : u_cut * u^8 < u^9 := by
    have h := mul_lt_mul_of_pos_right hu hu8p
    rwa [← pow_succ'] at h
  have h9u : u_cut * u^9 < u^10 := by
    have h := mul_lt_mul_of_pos_right hu hu9p
    rwa [← pow_succ'] at h
  have hdG_pos : 0 < d^9 * Gval := by
    have step1 := mul_lt_mul_of_pos_right hpos_ineq hu8p
    have step2 := mul_lt_mul_of_pos_left h8u hlt
    linarith
  have hdG_hi : d^9 * Gval < d^9 * u^10 := by
    have step1 := mul_le_mul_of_nonneg_left h8u.le hph
    have step2 := mul_lt_mul_of_pos_right hhi_ineq hu9p
    have step3 := mul_lt_mul_of_pos_left h9u (mul_pos hd9p huc0)
    have hprod : u_cut * (d^9 * Gval) < u_cut * (d^9 * u^10) := by
      have hmul := mul_le_mul_of_nonneg_left hG_hi huc0.le
      linarith
    exact lt_of_mul_lt_mul_left hprod huc0.le
  have hG_pos : 0 < Gval := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hd9p.le hle
    linarith
  have hG_small : Gval < u^10 := lt_of_mul_lt_mul_left hdG_hi hd9p.le
  exact (not_lt_of_ge (Int.le_of_dvd hG_pos hdvd)) hG_small


-- Case 1: 114 intervals, cutoff y <= 1659644654532093800151998206096135
private def params1 : Params := ⟨2, 17, 5, 30, -50, 0, -10, -260, -1300, 10, 220, 1560, 3440, -760, 2, 75, 980, 5380, 10800, 1632, 1, 38, 570, 4240, 15944, 26592, 11520⟩
private def rows1_0 : List Row := [
  ⟨1001, 1851, 1655, 539, 184, 188, 156, 479, 2⟩,
  ⟨1851, 3424, 1655, 539, 183, 185, 156, 479, 3⟩,
  ⟨3424, 6334, 2134, 695, 230, 232, 156, 479, 5⟩,
  ⟨6334, 11717, 18509, 6028, 1963, 1973, 3787, 11628, 1⟩,
  ⟨11717, 21676, 6881, 2241, 731, 732, 1546, 4747, 5⟩,
  ⟨21676, 40100, 18509, 6028, 1956, 1959, 3787, 11628, 4⟩,
  ⟨40100, 74185, 18509, 6028, 1956, 1958, 3787, 11628, 6⟩,
  ⟨74185, 137242, 67155, 21871, 7089, 7091, 15843, 48646, 3⟩,
  ⟨137242, 253897, 213093, 69400, 22479, 22482, 15843, 48646, 2⟩,
  ⟨253897, 469709, 310385, 101086, 32736, 32738, 15843, 48646, 3⟩,
  ⟨469709, 868961, 407677, 132772, 42988, 42990, 15843, 48646, 4⟩,
  ⟨868961, 1607577, 864000, 281387, 91099, 91101, 148615, 456323, 3⟩,
  ⟨1607577, 2974017, 1320323, 430002, 139207, 139209, 148615, 456323, 4⟩,
  ⟨2974017, 5501931, 3096969, 1008619, 326520, 326522, 578617, 1776646, 3⟩,
  ⟨5501931, 10178572, 8426907, 2744470, 888453, 888456, 578617, 1776646, 2⟩,
  ⟨10178572, 18830358, 13756845, 4480321, 1450381, 1450383, 578617, 1776646, 2⟩,
  ⟨18830358, 34836162, 19086783, 6216172, 2012301, 2012305, 578617, 1776646, 3⟩,
  ⟨34836162, 64446899, 19086783, 6216172, 2012300, 2012302, 578617, 1776646, 5⟩,
  ⟨64446899, 119226763, 19086783, 6216172, 2012300, 2012301, 578617, 1776646, 9⟩,
  ⟨119226763, 220569511, 230818042, 75172681, 24334889, 24334895, 68956509, 211731259, 2⟩,
  ⟨220569511, 408053595, 673367343, 219301871, 70992357, 70992367, 144129190, 442549301, 1⟩,
  ⟨408053595, 754899150, 230818042, 75172681, 24334886, 24334888, 68956509, 211731259, 5⟩,
  ⟨754899150, 1396563427, 673367343, 219301871, 70992352, 70992354, 144129190, 442549301, 3⟩,
  ⟨1396563427, 2583642339, 1115916644, 363431061, 117649815, 117649817, 144129190, 442549301, 4⟩,
  ⟨2583642339, 4779738327, 2674382589, 870991312, 281957090, 281957091, 507560251, 1558465945, 3⟩,
  ⟨4779738327, 8842515904, 5791314479, 1886111814, 610571635, 610571637, 507560251, 1558465945, 3⟩,
  ⟨8842515904, 16358654422, 8908246369, 2901232316, 939186177, 939186179, 507560251, 1558465945, 3⟩,
  ⟨16358654422, 30263510680, 12025178259, 3916352818, 1267800712, 1267800715, 507560251, 1558465945, 4⟩,
  ⟨30263510680, 55987494758, 12025178259, 3916352818, 1267800711, 1267800713, 507560251, 1558465945, 7⟩,
  ⟨55987494758, 103576865302, 12025178259, 3916352818, 1267800710, 1267800712, 507560251, 1558465945, 13⟩,
  ⟨103576865302, 191617200808, 12025178259, 3916352818, 1267800710, 1267800711, 507560251, 1558465945, 23⟩,
  ⟨191617200808, 306587521292, 12025178259, 3916352818, 1267800710, 1267800711, 507560251, 1558465945, 30⟩,
  ⟨306587521292, 567186914390, 1685083422205, 548796954771, 177656406647, 177656406665, 544880601953, 1673058243946, 1⟩,
  ⟨567186914390, 1049295791621, 1685083422205, 548796954771, 177656406638, 177656406648, 544880601953, 1673058243946, 1⟩,
  ⟨1049295791621, 1941197214498, 1685083422205, 548796954771, 177656406634, 177656406639, 544880601953, 1673058243946, 2⟩,
  ⟨1941197214498, 3591214846821, 1685083422205, 548796954771, 177656406634, 177656406636, 544880601953, 1673058243946, 4⟩,
  ⟨3591214846821, 6643747466618, 6704258154043, 2183438760630, 706822224389, 706822224392, 544880601953, 1673058243946, 2⟩,
  ⟨6643747466618, 12290932813243, 18415665861665, 5997602974301, 1941542465806, 1941542465810, 544880601953, 1673058243946, 1⟩,
  ⟨12290932813243, 22738225704499, 35146248301125, 11446408993831, 3705428524962, 3705428524967, 544880601953, 1673058243946, 1⟩,
  ⟨22738225704499, 42065717553323, 46857656008747, 15260573207502, 4940148766363, 4940148766368, 544880601953, 1673058243946, 2⟩
]
private lemma cert1_0 : cover params1 42065717553322 1001 rows1_0 = true := by decide +kernel
private def rows1_1 : List Row := [
  ⟨42065717553323, 77821577473647, 48530714252693, 15805453809455, 5116537372276, 5116537372278, 544880601953, 1673058243946, 3⟩,
  ⟨77821577473647, 143969918326246, 102080603237224, 33245549424769, 10762240562286, 10762240562289, 16895215013361, 51876830740585, 2⟩,
  ⟨143969918326246, 266344348903555, 153957433977809, 50140764438130, 16231555146381, 16231555146383, 16895215013361, 51876830740585, 3⟩,
  ⟨266344348903555, 492737045471576, 205834264718394, 67035979451491, 21700869730475, 21700869730477, 16895215013361, 51876830740585, 4⟩,
  ⟨492737045471576, 911563534122415, 721256455636352, 234898368381195, 76041238359609, 76041238359611, 83931194464852, 257711095458979, 2⟩,
  ⟨911563534122415, 1686392538126467, 1494389742013289, 486691951775751, 157551791303304, 157551791303306, 83931194464852, 257711095458979, 2⟩,
  ⟨1686392538126467, 3119826195533964, 2267523028390226, 738485535170307, 239062344246996, 239062344247000, 83931194464852, 257711095458979, 2⟩,
  ⟨3119826195533964, 5771678461737834, 3556078505685121, 1158141507494567, 374913265819807, 374913265819810, 83931194464852, 257711095458979, 3⟩,
  ⟨5771678461737834, 10677605154214994, 3813789601144100, 1242072701959419, 402083450134366, 402083450134368, 83931194464852, 257711095458979, 4⟩,
  ⟨10677605154214994, 19753569535297740, 15512869500035379, 5052222002302528, 1635503984852018, 1635503984852023, 3810149300343109, 11699079898891279, 2⟩,
  ⟨19753569535297740, 36544103640300824, 15512869500035379, 5052222002302528, 1635503984852017, 1635503984852019, 3810149300343109, 11699079898891279, 4⟩,
  ⟨36544103640300824, 67606591734556528, 15512869500035379, 5052222002302528, 1635503984852017, 1635503984852019, 3810149300343109, 11699079898891279, 7⟩,
  ⟨67606591734556528, 125072194708929584, 42724818898962037, 13914593304948165, 4504428504421676, 4504428504421678, 8862371302645637, 27211949398926658, 5⟩,
  ⟨125072194708929584, 231383560211519744, 42724818898962037, 13914593304948165, 4504428504421676, 4504428504421677, 8862371302645637, 27211949398926658, 8⟩,
  ⟨231383560211519744, 428059586391311552, 326285681691660917, 106264524437282792, 34399924050521379, 34399924050521383, 92349931132334627, 283560862792698880, 2⟩,
  ⟨428059586391311552, 791910234823926400, 609846544484359797, 198614455569617419, 64295419596621079, 64295419596621082, 92349931132334627, 283560862792698880, 2⟩,
  ⟨791910234823926400, 1465033934424263936, 2311211721240553077, 752714042363625181, 243668392873219273, 243668392873219278, 92349931132334627, 283560862792698880, 1⟩,
  ⟨1465033934424263936, 2710312778684888576, 4296137760789445237, 1399163560289967570, 452936861695917158, 452936861695917162, 92349931132334627, 283560862792698880, 1⟩,
  ⟨2710312778684888576, 5014078640567044096, 7982428977094530677, 2599712665010317721, 841578303795213220, 841578303795213224, 92349931132334627, 283560862792698880, 1⟩,
  ⟨5014078640567044096, 9276045485049032704, 10250915879436121717, 3338512114068994737, 1080742268164010788, 1080742268164010792, 92349931132334627, 283560862792698880, 2⟩,
  ⟨9276045485049032704, 17160684147340711936, 11101598467814218357, 3615561907465998618, 1170428754802309871, 1170428754802309874, 92349931132334627, 283560862792698880, 3⟩,
  ⟨17160684147340711936, 31747265672580317184, 22486757798421135594, 7323473746064331863, 2370753005150719434, 2370753005150719436, 3707911838598333245, 11385159330606917237, 2⟩,
  ⟨31747265672580317184, 58732441494273589248, 33871917129028052831, 11031385584662665108, 3571077255499128995, 3571077255499128997, 3707911838598333245, 11385159330606917237, 3⟩,
  ⟨58732441494273589248, 108655016764406153216, 56642235790241887305, 18447209261859331598, 5971725756195948114, 5971725756195948116, 3707911838598333245, 11385159330606917237, 3⟩,
  ⟨108655016764406153216, 201011781014151397376, 68027395120848804542, 22155121100457664843, 7172050006544357671, 7172050006544357672, 3707911838598333245, 11385159330606917237, 5⟩,
  ⟨201011781014151397376, 371871794876180070400, 147439949572304526321, 48018154039513662931, 15544424263437124895, 15544424263437124897, 25863032939055998088, 79412554451455721779, 4⟩,
  ⟨371871794876180070400, 687962820520933195776, 147439949572304526321, 48018154039513662931, 15544424263437124895, 15544424263437124897, 25863032939055998088, 79412554451455721779, 7⟩,
  ⟨687962820520933195776, 1272731217963726405632, 374292453596064774421, 121899341018083323950, 39461222783767017006, 39461222783767017008, 73881186978569661019, 226852504023760248100, 5⟩,
  ⟨1272731217963726405632, 2354552753232893968384, 374292453596064774421, 121899341018083323950, 39461222783767017006, 39461222783767017007, 73881186978569661019, 226852504023760248100, 9⟩,
  ⟨2354552753232893968384, 4355922593480853946368, 7565261626372751210199, 2463849853300722477088, 797596829932233107308, 797596829932233107319, 1170975256141319576569, 3595484586388343217889, 1⟩,
  ⟨4355922593480853946368, 8058456797939579748352, 3969777039984407992310, 1292874597159402900519, 418529026358000062156, 418529026358000062158, 1170975256141319576569, 3595484586388343217889, 3⟩,
  ⟨8058456797939579748352, 14908145076188223635456, 11535038666357159202509, 3756724450460125377607, 1216125856290233169456, 1216125856290233169459, 2463849853300722477088, 7565261626372751210199, 2⟩,
  ⟨14908145076188223635456, 27580068390948216766464, 19100300292729910412708, 6220574303760847854695, 2013722686222466276755, 2013722686222466276757, 2463849853300722477088, 7565261626372751210199, 3⟩,
  ⟨27580068390948216766464, 51023126523254203744256, 56926608424593666463703, 18539823570264460240135, 6001706835883631813240, 6001706835883631813243, 2463849853300722477088, 7565261626372751210199, 2⟩,
  ⟨51023126523254203744256, 94392784068020273152000, 94752916556457422514698, 30859072836768072625575, 9989690985544797349717, 9989690985544797349720, 2463849853300722477088, 7565261626372751210199, 2⟩,
  ⟨94392784068020273152000, 174626650525837522108416, 109883439809202924935096, 35786772543369517579751, 11584884645409263564304, 11584884645409263564306, 2463849853300722477088, 7565261626372751210199, 3⟩,
  ⟨174626650525837522108416, 323059303472799414222848, 117448701435575676145295, 38250622396670240056839, 12382481475341496671594, 12382481475341496671597, 2463849853300722477088, 7565261626372751210199, 4⟩,
  ⟨323059303472799414222848, 597659711424678969999360, 117448701435575676145295, 38250622396670240056839, 12382481475341496671594, 12382481475341496671595, 2463849853300722477088, 7565261626372751210199, 8⟩,
  ⟨597659711424678969999360, 1105670466135656111276032, 1064603574546553836517854, 346719451423332882988639, 112239930108005703151624, 112239930108005703151629, 308468829026662642931800, 947154873110978160372559, 2⟩,
  ⟨1105670466135656111276032, 2045490362350963886391296, 1064603574546553836517854, 346719451423332882988639, 112239930108005703151622, 112239930108005703151625, 308468829026662642931800, 947154873110978160372559, 3⟩
]
private lemma cert1_1 : cover params1 2045490362350963886391295 42065717553323 rows1_1 = true := by decide +kernel
private def rows1_2 : List Row := [
  ⟨2045490362350963886391296, 3784157170349283364306944, 2011758447657531996890413, 655188280449995525920439, 212097378740669909631646, 212097378740669909631649, 308468829026662642931800, 947154873110978160372559, 3⟩,
  ⟨3784157170349283364306944, 7000690765146175056117760, 2011758447657531996890413, 655188280449995525920439, 212097378740669909631646, 212097378740669909631648, 308468829026662642931800, 947154873110978160372559, 5⟩,
  ⟨7000690765146175056117760, 12951277915520424927559680, 4970671768426042154153385, 1618845389926653694772678, 524052206114004025743311, 524052206114004025743313, 963657109476658168852239, 2958913320768510157262972, 4⟩,
  ⟨12951277915520424927559680, 23959864143712786652856320, 7929585089194552311416357, 2582502499403311863624917, 836007033487338141854972, 836007033487338141854974, 963657109476658168852239, 2958913320768510157262972, 5⟩,
  ⟨23959864143712786652856320, 44325748665868655307784192, 18818083499157614780095686, 6128662108283281896102073, 1983968894348010399821602, 1983968894348010399821604, 3546159608879970032477156, 10888498409963062468679329, 4⟩,
  ⟨44325748665868655307784192, 82002635031857020050341888, 18818083499157614780095686, 6128662108283281896102073, 1983968894348010399821602, 1983968894348010399821603, 3546159608879970032477156, 10888498409963062468679329, 7⟩,
  ⟨82002635031857020050341888, 151704874808935496542060544, 67342748907435906808966387, 21932145933729815720783375, 7099868543904703457431428, 7099868543904703457431429, 15803483825446533824681302, 48524665408278292028870701, 4⟩,
  ⟨151704874808935496542060544, 280654018396530688359661568, 115867414315714198837837088, 37735629759176349545464677, 12215768193461396515041250, 12215768193461396515041252, 15803483825446533824681302, 48524665408278292028870701, 4⟩,
  ⟨280654018396530688359661568, 519209934033581830158942208, 280259494039706689704544877, 91274743343799232915610656, 29547436036479486087692321, 29547436036479486087692323, 53539113584622883370145979, 164392079723992490866707789, 3⟩,
  ⟨519209934033581830158942208, 960538377962126399537938432, 609043653487691671437960455, 198352970513044999655902614, 64210771722515665232994458, 64210771722515665232994460, 53539113584622883370145979, 164392079723992490866707789, 3⟩,
  ⟨960538377962126399537938432, 1776995999229933791041552384, 937827812935676653171376033, 305431197682290766396194572, 98874107408551844378296591, 98874107408551844378296593, 53539113584622883370145979, 164392079723992490866707789, 3⟩,
  ⟨1776995999229933791041552384, 3287442598575377829536464896, 1266611972383661634904791611, 412509424851536533136486530, 133537443094588023523598718, 133537443094588023523598720, 53539113584622883370145979, 164392079723992490866707789, 4⟩,
  ⟨3287442598575377829536464896, 6081768807364449012130250752, 1266611972383661634904791611, 412509424851536533136486530, 133537443094588023523598718, 133537443094588023523598719, 53539113584622883370145979, 164392079723992490866707789, 7⟩,
  ⟨6081768807364449012130250752, 11251272293624230727416545280, 18225743852543240361267205921, 5935749288675380114021249357, 1921519206853286598048335205, 1921519206853286598048335218, 3819663050833074564968670728, 11728291910900939695876540077, 1⟩,
  ⟨11251272293624230727416545280, 20814853743204825746208980992, 6497451941642300665390665844, 2116086237842305549052578629, 685018883315958207190644640, 685018883315958207190644643, 1703576812990769015916092099, 5230839969258639030485874233, 5⟩,
  ⟨20814853743204825746208980992, 38507479424928930709119172608, 6497451941642300665390665844, 2116086237842305549052578629, 685018883315958207190644640, 685018883315958207190644641, 1703576812990769015916092099, 5230839969258639030485874233, 9⟩,
  ⟨38507479424928930709119172608, 71238836936118526429819305984, 70205359385681645684392532673, 22864439191413824506441878389, 7401670273380952255573492307, 7401670273380952255573492312, 20748352953571518957389299760, 63707907444039345019001866829, 2⟩,
  ⟨71238836936118526429819305984, 131791848331819273455361064960, 70205359385681645684392532673, 22864439191413824506441878389, 7401670273380952255573492306, 7401670273380952255573492308, 20748352953571518957389299760, 63707907444039345019001866829, 3⟩,
  ⟨131791848331819273455361064960, 243814919413865669086557503488, 197621174273760335722396266331, 64361145098556862421220477909, 20834973053510940352339187632, 20834973053510940352339187634, 20748352953571518957389299760, 63707907444039345019001866829, 2⟩,
  ⟨243814919413865669086557503488, 451057600915651517716847656960, 707284433826075095874411200963, 230347968727129014080334875989, 74568184174030892739401968921, 74568184174030892739401968925, 20748352953571518957389299760, 63707907444039345019001866829, 1⟩,
  ⟨451057600915651517716847656960, 834456561693955413329284431872, 1344363508266468546064429869253, 437831498262844203654227873589, 141734698074680833223230445522, 141734698074680833223230445526, 20748352953571518957389299760, 63707907444039345019001866829, 1⟩,
  ⟨834456561693955413329284431872, 1543744639133817634286041300992, 1790318860374743961197442937056, 583069968937844836355952971909, 188751257805135791561910379138, 188751257805135791561910379141, 20748352953571518957389299760, 63707907444039345019001866829, 2⟩,
  ⟨1543744639133817634286041300992, 2855927582397562778240413597696, 2363690027371098066368459738517, 769805145519988506972456669749, 249201120315720737997356008061, 249201120315720737997356008065, 20748352953571518957389299760, 63707907444039345019001866829, 2⟩,
  ⟨2855927582397562778240413597696, 5283466027435491111597267484672, 4791087962186235477755921343863, 1560358643993548532902302639258, 505118892021506470043094863776, 505118892021506470043094863779, 790553498473560025929845969509, 2427397934815137411387461605346, 2⟩,
  ⟨5283466027435491111597267484672, 9774412150755658500159949504512, 7218485897001372889143382949209, 2350912142467108558832148608767, 761036663727292202088833719490, 761036663727292202088833719492, 790553498473560025929845969509, 2427397934815137411387461605346, 2⟩,
  ⟨9774412150755658500159949504512, 18082662478897969857850771505152, 19355475571077059946080690975939, 6303679634834908688481378456312, 2040625522256220862317527998055, 2040625522256220862317527998057, 790553498473560025929845969509, 2427397934815137411387461605346, 2⟩,
  ⟨18082662478897969857850771505152, 33452925585961244462203908653056, 38774659049598159237180383818707, 12628107622623388895920146212384, 4087967695902506718683438843748, 4087967695902506718683438843751, 790553498473560025929845969509, 2427397934815137411387461605346, 2⟩,
  ⟨33452925585961244462203908653056, 61887912334028308560116709326848, 50911648723673846294117691845437, 16580875114991189025569376059929, 5367556554431435378912133122297, 5367556554431435378912133122302, 790553498473560025929845969509, 2427397934815137411387461605346, 2⟩,
  ⟨61887912334028308560116709326848, 114492637817952385247734719840256, 50911648723673846294117691845437, 16580875114991189025569376059929, 5367556554431435378912133122297, 5367556554431435378912133122298, 790553498473560025929845969509, 2427397934815137411387461605346, 4⟩,
  ⟨114492637817952385247734719840256, 211811379963211905502549827911680, 157589742040651813705127998747003, 51323732341920687128567820118805, 16614505206705877600827877078303, 16614505206705877600827877078305, 17371428613464749051499222029438, 53339046658488983705505153450783, 2⟩,
  ⟨211811379963211905502549827911680, 391851052931942070215713455341568, 370945928674607748527148612550135, 120809446795779683334564708236557, 39108402511254762044659364990307, 39108402511254762044659364990310, 17371428613464749051499222029438, 53339046658488983705505153450783, 2⟩,
  ⟨391851052931942070215713455341568, 724924447924092862324987209449472, 477624021991585715938158919451701, 155552304022709181437563152295433, 50355351163529204266575108946306, 50355351163529204266575108946308, 17371428613464749051499222029438, 53339046658488983705505153450783, 3⟩,
  ⟨724924447924092862324987209449472, 1341110228659571816918504548859904, 584302115308563683349169226353267, 190295161249638679540561596354309, 61602299815803646488490852902299, 61602299815803646488490852902302, 17371428613464749051499222029438, 53339046658488983705505153450783, 4⟩,
  ⟨1341110228659571816918504548859904, 1659644654532093800151998206096136, 584302115308563683349169226353267, 190295161249638679540561596354309, 61602299815803646488490852902299, 61602299815803646488490852902300, 17371428613464749051499222029438, 53339046658488983705505153450783, 2⟩
]
private lemma cert1_2 : cover params1 1659644654532093800151998206096135 2045490362350963886391296 rows1_2 = true := by decide +kernel

private lemma signs1 (u : ℤ) (hu : 1001 ≤ u) :
    0 ≤ D params1 u ∧ 0 ≤ C params1 u ∧ 0 ≤ C params1 u + 19*u*B params1 u ∧
    0 ≤ E params1 u ∧ 0 ≤ G params1 u := by
  simp only [D, B, C, E, G, params1]
  have hu2 : 1000000 ≤ u^2 := by nlinarith
  have hu3 : 1000000000 ≤ u^3 := by nlinarith
  have hu4 : 1000000000000 ≤ u^4 := by nlinarith
  refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h0 : 0 ≤ u^6 := by positivity
  nlinarith

private lemma exclude1 (x u : ℤ) (hu : 1000 < u) (hx : u ≤ x) (hi : u ≤ 1659644654532093800151998206096135)
    (root : F params1 u x 1 = 0) : False := by
  have ⟨hd, hc, hbc, he, hg⟩ := signs1 u (by omega)
  rcases le_or_gt u 42065717553322 with h | h
  · exact sound params1 42065717553322 1001 rows1_0 cert1_0 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 2045490362350963886391295 with h | h
  · exact sound params1 2045490362350963886391295 42065717553323 rows1_1 cert1_1 u x (by omega) h (by omega) hx hd hc hbc he hg root
  exact sound params1 1659644654532093800151998206096135 2045490362350963886391296 rows1_2 cert1_2 u x (by omega) (by omega) (by omega) hx hd hc hbc he hg root
private def cf1_0 : List ℤ := [3645, -34680, -12600, 12000, 3600]
private def cf1_1 : List ℤ := [-1674, -9020, 1280, -2880, -1760, -64]
private def cf1_2 : List ℤ := [-2361, 9920, 4560, -160, 80]
private def cf1_3 : List ℤ := [260, -1000, -960]
private def cf1_4 : List ℤ := [155, -40, 40]
private def cf1_5 : List ℤ := [-26, 4]
private def cf1_6 : List ℤ := [1]
private def cq1_0 : List ℤ := [6588872734996454912264561090, -219054455169330498147025773161, 380068995548176941071409340059, -353345065577500703888545521470, 348976477688095458984375000000, -79229903397940097808837890625]
private def cq1_1 : List ℤ := [373371559219252408550138776691, -1222301696387362121810755607971, 205358517226745485228164901149, -705856070631220869506835937500, -288299153994147938232421875000, -27835487782437752380371093750, -1408531615963379516601562500]
private def cq1_2 : List ℤ := [-1256069974334297586296498383491, 28639429257477610459951429781, -999879119216407790332031250000, -40633240660444820478515625000, -142226920649764362656250000000, -14520914951496852337646484375, -1100000032620197167968750000, -25040562061571191406250000]
private def cq1_3 : List ℤ := [233679211439920674451971731418, -398241345892564888464550781250, 424677124726066339860058593750, 9370094243055132745898437500, -51382555006680973086328125000, -7769205837177547181835937500, -685171474220273080078125000, -30313723539700757812500000, -445165547761265625000000]
private def cq1_4 : List ℤ := [-777957634678972704773913281250, 2075093578019869360576171875, 197842356292261990949367187500, 19702171869438288749203125000, -16617509184775757068125000000, -3719875710713660065986328125, -395170412817932362968750000, -24394353687201128906250000, -730166950114335000000000, -7914054182422500000000]
private def cq1_5 : List ℤ := [-170046737388257883641232075000, -24954196374111518561892487500, 69535401147604433763390093750, 13703960334671326858169812500, -4752098230969353487417875000, -1606619258470439844329531250, -211900751178148354632187500, -16494281273798068770000000, -732976153660710900000000, -16380857947073400000000, -140694296576400000000]
private def cq1_6 : List ℤ := [-47920802474793023241964521750, -19621444592272045330423551375, 21889648969467075702956187000, 7070599328486712854371785000, -1089022896058307685260760000, -634537508713491518713141875, -105448355624363430636900000, -10018397441537221754700000, -583969797926758497600000, -19812342858904332000000, -351661690921536000000, -2501231939136000000]
private def cq1_7 : List ℤ := [-14061426922954405682982089100, -10142959964903768345055560550, 6202940111608695370779820950, 3130545382083242114438868300, -118338795493560960022225800, -229686249612193902150535800, -48850023750613152381795600, -5602147650820343037960000, -404230063830547690512000, -18353958341662970496000, -498751777293131520000, -7326366745789440000, -44466345584640000]
private def cq1_8 : List ℤ := [-3985180998038421127462464810, -4438415758148290920331834065, 1506800054773568679843182580, 1252307682081876393302283480, 66248443056261484450810560, -75295683269712321889804665, -21145414667319366375678240, -2918573830493499703501920, -253170358947775127032320, -14407855238415884931840, -529020884585509048320, -11933399235221606400, -149350579509657600, -790512810393600]
private def cq1_9 : List ℤ := [-1049904059255896968306241472, -1765228636098695811351548176, 259344399257647196981567062, 462111472790180597049901444, 63508589216248301814026568, -21523748729159170527452078, -8564889578066926304752468, -1426901159659195987118720, -146517120877038063931648, -10066207290024468387328, -466805657079686657024, -14291652820617723904, -274876118176235520, -2994749139451904, -14053561073664]
private def cg1_0 : List ℤ := [24016441119062078155204325173050, -1026955595541886722103243921773045, 8899140197584531294049607388004535, -11629582921687244646430524864095670, 6132223271307824161272891016828200, -4166917509863599805568046243477725, -4521302971986011649998099586552600, 3913972278992188206205093544583000, 305556478901862478637695312500000, -285227652232584352111816406250000]
private def cg1_1 : List ℤ := [1349909560395790963642124965774035, -17096549831171817231929522163458461, 39781542424023133686542248839664439, 7050692974076105482421808246715100, 11225992649700969724140536532203400, 12677653688896452126533644816781980, -1614136764757918298788407058676536, -6110000312091605039840296486226576, -1717557704155067505366172149125920]
private def cg1_2 : List ℤ := [-5218955375108869864011525548738919, 42925768191337687788532832319456180, 19307695785698676675141588591404975, 19388005766942708789944351549867850, 16726004118243781315905675635535040, -1265166332553211044099470691286054, 730857006445876178354786054152824, -40833825148209089528039711016136]
private def cg1_3 : List ℤ := [2074604718328569159528086389098493, 8252381146950022178018868875485327, 1626337456446651876965289419064641, 3678013552283658448470259857837880, -13428203389847154719107693226056880, 3288922759313644958526097271356044, 2667516734987050651270482316210936]
private def cg1_4 : List ℤ := [-163155488281076039953044816219121, 12292785178980975625124061628665839, 11534107461338914507034999532399165, -29965518227835791094746329068802410, -8946278309317203886533559019881800, 2166104037363859590295987819509803]
private def cg1_5 : List ℤ := [-138112807876295547401402286349293, 17143158932090007366064172312694021, -969755237136601688532969751045663, -518701286108110735865946110000484, 2364251925665234003789572899348520]
private def cg1_6 : List ℤ := [1803109566129975366783835125897199, -4805756646669702427675552334140206, -2670814086516761470430443248863859, 810212088034234910467060532139366]
private def cg1_7 : List ℤ := [297428352830877366420625085707247, -11744268882265367624030318771711, 357035043876941513729081861610743]
private def cg1_8 : List ℤ := [-49973455993798096130735092721409, 43109530023191804396084170331528]
private def cg1_9 : List ℤ := [17687246434290977326688598055518]
private lemma rungeCert1 :
    checkRunge10 1535 1536 1000 3319289309064187600303996412192287
      cf1_0 cf1_1 cf1_2 cf1_3 cf1_4 cf1_5 cf1_6
      cq1_0 cq1_1 cq1_2 cq1_3 cq1_4 cq1_5 cq1_6 cq1_7 cq1_8 cq1_9
      cg1_0 cg1_1 cg1_2 cg1_3 cg1_4 cg1_5 cg1_6 cg1_7 cg1_8 cg1_9 = true := by
  decide +kernel

private lemma cutoff1 (x y : ℤ) (_hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (root : F params1 y x 1 = 0) :
    y ≤ 1659644654532093800151998206096135 := by
  by_contra! hlarge
  let u : ℤ := 2*y + 17
  have hu : 3319289309064187600303996412192287 < u := by dsimp only [u]; omega
  have ⟨hd, hc, hbc, he, hg_s⟩ := signs1 y (by omega)
  have hF_lo : 0 < F params1 y (1535*u) 1000 := by
    have heq : F params1 y (1535*u) 1000 =
        124236388600000*y^6 + (-6343277074731400000)*y^5 + (-264990303606667250000)*y^4 + (-4417388598627770500000)*y^3 + (-36738359258348599437500)*y^2 + (-152438936785933059962500)*y + (-252448705088682455259375) := by
      simp only [F, D, A, B, C, E, G, params1, u]; ring
    rw [heq]
    exact poly6_pos y 1000000 (124236388600000) (-6343277074731400000) (-264990303606667250000) (-4417388598627770500000) (-36738359258348599437500) (-152438936785933059962500) (-252448705088682455259375)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hF_hi : F params1 y (1536*u) 1000 < 0 := by
    have heq : -F params1 y (1536*u) 1000 =
        369305476235264*y^6 + (6383251253510078464)*y^5 + (266143138802573967360)*y^4 + (4433753237794342830080)*y^3 + (36862753116545591541760)*y^2 + (152926591308788986281984)*y + (253225911004992733446144) := by
      simp only [F, D, A, B, C, E, G, params1, u]; ring
    have hpos : 0 < -F params1 y (1536*u) 1000 := by
      rw [heq]
      exact poly6_pos y 1000000 (369305476235264) (6383251253510078464) (266143138802573967360) (4433753237794342830080) (36862753116545591541760) (152926591308788986281984) (253225911004992733446144)
        (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hlo : 1535*u ≤ 1000*x := by
    have h := (locate params1 y x 1000 (1535*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).1 hF_lo
    omega
  have hhi : 1000*x ≤ 1536*u := by
    have h := (locate params1 y x 1000 (1536*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).2 hF_hi
    omega
  have hf : evalPoly x cf1_0 + evalPoly x cf1_1*u + evalPoly x cf1_2*u^2 +
      evalPoly x cf1_3*u^3 + evalPoly x cf1_4*u^4 + evalPoly x cf1_5*u^5 +
      evalPoly x cf1_6*u^6 = 0 := by
    simp only [cf1_0, cf1_1, cf1_2, cf1_3, cf1_4, cf1_5, cf1_6, evalPoly, u]
    simp only [F, D, A, B, C, E, G, params1] at root
    linear_combination (64 : ℤ) * root
  exact runge10_contradiction x u 1535 1536 1000 3319289309064187600303996412192287
    cf1_0 cf1_1 cf1_2 cf1_3 cf1_4 cf1_5 cf1_6
    cq1_0 cq1_1 cq1_2 cq1_3 cq1_4 cq1_5 cq1_6 cq1_7 cq1_8 cq1_9
    cg1_0 cg1_1 cg1_2 cg1_3 cg1_4 cg1_5 cg1_6 cg1_7 cg1_8 cg1_9
    (by omega) hu hlo hhi hf rungeCert1

-- Case 2: 161 intervals, cutoff y <= 482439485855385021022893391690812062333186556
private def params2 : Params := ⟨3, 31, 13, 105, 8, 2, 58, 172, -1172, 18, 434, 3596, 11044, 6688, 1, 69, 1268, 9332, 27360, 20544, 1, 37, 556, 4316, 17920, 35904, 23040⟩
private def rows2_0 : List Row := [
  ⟨1001, 1851, 204, 43, -119, -117, 4, 19, 20⟩,
  ⟨1851, 3424, 204, 43, -119, -118, 4, 19, 37⟩,
  ⟨3424, 6334, 4303, 907, -2583, -2572, 864, 4099, 4⟩,
  ⟨6334, 11717, 4303, 907, -2587, -2582, 864, 4099, 6⟩,
  ⟨11717, 21676, 12705, 2678, -7654, -7648, 1771, 8402, 4⟩,
  ⟨21676, 40100, 29509, 6220, -17797, -17792, 1771, 8402, 3⟩,
  ⟨40100, 74185, 46313, 9762, -27943, -27936, 1771, 8402, 4⟩,
  ⟨74185, 137242, 130333, 27472, -78695, -78686, 1771, 8402, 3⟩,
  ⟨137242, 253897, 247961, 52266, -149774, -149765, 1771, 8402, 3⟩,
  ⟨253897, 469709, 382393, 80602, -231052, -231039, 1771, 8402, 3⟩,
  ⟨469709, 868961, 382393, 80602, -231057, -231051, 1771, 8402, 5⟩,
  ⟨868961, 1607577, 773188, 162975, -467205, -467199, 82373, 390795, 5⟩,
  ⟨1607577, 2974017, 773188, 162975, -467205, -467202, 82373, 390795, 9⟩,
  ⟨2974017, 5501931, 1163983, 245348, -703362, -703360, 82373, 390795, 11⟩,
  ⟨5501931, 10178572, 3882744, 818417, -2346256, -2346249, 573069, 2718761, 6⟩,
  ⟨10178572, 18830358, 3882744, 818417, -2346258, -2346255, 573069, 2718761, 11⟩,
  ⟨18830358, 34836162, 3882744, 818417, -2346258, -2346256, 573069, 2718761, 20⟩,
  ⟨34836162, 64446899, 26015225, 5483571, -15720478, -15720470, 4665154, 22132481, 6⟩,
  ⟨64446899, 119226763, 26015225, 5483571, -15720480, -15720477, 4665154, 22132481, 10⟩,
  ⟨119226763, 220569511, 26015225, 5483571, -15720481, -15720479, 4665154, 22132481, 19⟩,
  ⟨220569511, 408053595, 230254281, 48533722, -139138099, -139138091, 43050151, 204239056, 4⟩,
  ⟨408053595, 754899150, 230254281, 48533722, -139138099, -139138097, 43050151, 204239056, 8⟩,
  ⟨754899150, 1396563427, 638732393, 134634024, -385973359, -385973354, 43050151, 204239056, 5⟩,
  ⟨1396563427, 2583642339, 638732393, 134634024, -385973359, -385973355, 43050151, 204239056, 9⟩,
  ⟨2583642339, 4779738327, 842971449, 177684175, -509391001, -509390998, 43050151, 204239056, 13⟩,
  ⟨4779738327, 8842515904, 842971449, 177684175, -509391002, -509391000, 43050151, 204239056, 23⟩,
  ⟨8842515904, 14148025446, 842971449, 177684175, -509391002, -509391001, 43050151, 204239056, 30⟩,
  ⟨14148025446, 26173847075, 21278525281, 4485154526, -12858192753, -12858192739, 4307470351, 20435553832, 3⟩,
  ⟨26173847075, 48421617088, 21278525281, 4485154526, -12858192759, -12858192752, 4307470351, 20435553832, 5⟩,
  ⟨48421617088, 89579991612, 21278525281, 4485154526, -12858192760, -12858192758, 4307470351, 20435553832, 10⟩,
  ⟨89579991612, 165722984482, 62992604394, 13277779403, -38065187292, -38065187289, 8792624877, 41714079113, 6⟩,
  ⟨165722984482, 306587521291, 104706683507, 22070404280, -63272181830, -63272181827, 8792624877, 41714079113, 7⟩,
  ⟨306587521291, 567186914388, 146420762620, 30863029157, -88479176373, -88479176370, 8792624877, 41714079113, 9⟩,
  ⟨567186914388, 1049295791617, 334555604353, 70518683191, -202165347295, -202165347292, 39655654034, 188134841733, 7⟩,
  ⟨1049295791617, 1941197214491, 710825287819, 149829991259, -429537689154, -429537689149, 39655654034, 188134841733, 6⟩,
  ⟨1941197214491, 3591214846808, 710825287819, 149829991259, -429537689155, -429537689152, 39655654034, 188134841733, 12⟩,
  ⟨3591214846808, 6643747466594, 3930396122561, 828461264363, -2375060787661, -2375060787656, 339315636552, 1609785417371, 4⟩,
  ⟨6643747466594, 12290932813198, 10369537792045, 2185723810571, -6266106984693, -6266106984685, 339315636552, 1609785417371, 3⟩,
  ⟨12290932813198, 22738225704416, 11979323209416, 2525039447123, -7238868533953, -7238868533946, 339315636552, 1609785417371, 5⟩,
  ⟨22738225704416, 42065717553169, 20028250296271, 4221617629883, -12102676280267, -12102676280264, 339315636552, 1609785417371, 5⟩
]
private lemma cert2_0 : cover params2 42065717553168 1001 rows2_0 = true := by decide +kernel
private def rows2_1 : List Row := [
  ⟨42065717553169, 77821577473362, 21638035713642, 4560933266435, -13075437829535, -13075437829532, 339315636552, 1609785417371, 8⟩,
  ⟨77821577473362, 143969918325719, 68133677975668, 14361431072409, -41171836587154, -41171836587150, 4900248902987, 23247821131013, 5⟩,
  ⟨143969918325719, 266344348902580, 91381499106681, 19261679975396, -55220035965968, -55220035965966, 4900248902987, 23247821131013, 7⟩,
  ⟨266344348902580, 492737045469773, 114629320237694, 24161928878383, -69268235344788, -69268235344786, 4900248902987, 23247821131013, 10⟩,
  ⟨492737045469773, 911563534119080, 367135781844095, 77386035538136, -221852905413196, -221852905413191, 53224106659753, 252506461606401, 6⟩,
  ⟨911563534119080, 1686392538120298, 367135781844095, 77386035538136, -221852905413196, -221852905413193, 53224106659753, 252506461606401, 11⟩,
  ⟨1686392538120298, 3119826195522551, 1606420268745087, 338606319933914, -970728056376425, -970728056376422, 130610142197889, 619642243450496, 5⟩,
  ⟨3119826195522551, 5771678461716720, 2845704755646079, 599826604329692, -1719603207339663, -1719603207339659, 130610142197889, 619642243450496, 5⟩,
  ⟨5771678461716720, 9234685538746752, 4704631485997567, 991657030923359, -2842915933784532, -2842915933784529, 130610142197889, 619642243450496, 4⟩,
  ⟨9234685538746752, 17084168246681492, 5324273729448063, 1122267173121248, -3217353509266159, -3217353509266157, 130610142197889, 619642243450496, 7⟩,
  ⟨17084168246681492, 31605711256360760, 11268189702346622, 2375144488440385, -6809144594013950, -6809144594013946, 1252877315319137, 5943915972898559, 7⟩,
  ⟨31605711256360760, 50569138010177216, 29099937621042299, 6133776434397796, -17584517848257336, -17584517848257333, 1252877315319137, 5943915972898559, 4⟩,
  ⟨50569138010177216, 93552905318827856, 40987769566839417, 8639531065036070, -24768100017752938, -24768100017752933, 1252877315319137, 5943915972898559, 5⟩,
  ⟨93552905318827856, 173072874839831552, 87919455106577393, 18531939445391277, -53127991120253683, -53127991120253679, 9892408380355207, 46931685539737976, 5⟩,
  ⟨173072874839831552, 320184818453688384, 181782826186053345, 38316756206101691, -109847773325255178, -109847773325255173, 9892408380355207, 46931685539737976, 4⟩,
  ⟨320184818453688384, 512295709525901440, 604167996043695129, 127348431629298554, -365086793247761934, -365086793247761928, 9892408380355207, 46931685539737976, 2⟩,
  ⟨512295709525901440, 819673135241442304, 885758109282122985, 186702881911429796, -535246139862766450, -535246139862766446, 9892408380355207, 46931685539737976, 2⟩,
  ⟨819673135241442304, 1516395300196668416, 1355074964679502745, 285626965714981866, -818845050887774005, -818845050887773989, 9892408380355207, 46931685539737976, 3⟩,
  ⟨1516395300196668416, 2805331305363836928, 1355074964679502745, 285626965714981866, -818845050887774013, -818845050887774004, 9892408380355207, 46931685539737976, 5⟩,
  ⟨2805331305363836928, 5189862914923098112, 1355074964679502745, 285626965714981866, -818845050887774015, -818845050887774012, 9892408380355207, 46931685539737976, 9⟩,
  ⟨5189862914923098112, 9601246392607731712, 5467231544257748956, 1152400271240282671, -3303740094653596834, -3303740094653596826, 866773305525300805, 4112156579578246211, 4⟩,
  ⟨9601246392607731712, 17762305826324303872, 5467231544257748956, 1152400271240282671, -3303740094653596835, -3303740094653596832, 866773305525300805, 4112156579578246211, 8⟩,
  ⟨17762305826324303872, 32860265778699964416, 9579388123835995167, 2019173576765583476, -5788635138419419662, -5788635138419419658, 866773305525300805, 4112156579578246211, 8⟩,
  ⟨32860265778699964416, 60791491690594934784, 13691544703414241378, 2885946882290884281, -8273530182185242494, -8273530182185242492, 866773305525300805, 4112156579578246211, 10⟩,
  ⟨60791491690594934784, 112464259627600642048, 31495245986406728967, 6638667070107069367, -19031955408136307830, -19031955408136307827, 3752720187816185086, 17803701282992487589, 8⟩,
  ⟨112464259627600642048, 208058880311061184512, 80794193255805945523, 17030054328030323820, -48822336042223681004, -48822336042223681001, 10391387257923254453, 49298947269399216556, 6⟩,
  ⟨208058880311061184512, 384908928575463227392, 179392087794604378635, 37812828843876832726, -108403097310398427364, -108403097310398427359, 10391387257923254453, 49298947269399216556, 5⟩,
  ⟨384908928575463227392, 712081517864607023104, 228691035064003595191, 48204216101800087179, -138193477944485800552, -138193477944485800547, 10391387257923254453, 49298947269399216556, 7⟩,
  ⟨712081517864607023104, 1317350808049523097600, 228691035064003595191, 48204216101800087179, -138193477944485800553, -138193477944485800551, 10391387257923254453, 49298947269399216556, 13⟩,
  ⟨1317350808049523097600, 2437098994891617730560, 964063087525413597320, 203208251665123603169, -582564292412030575416, -582564292412030575410, 155004035563323515990, 735372052461410002129, 6⟩,
  ⟨2437098994891617730560, 4508633140549493194752, 964063087525413597320, 203208251665123603169, -582564292412030575416, -582564292412030575414, 155004035563323515990, 735372052461410002129, 11⟩,
  ⟨4508633140549493194752, 8340971310016562724864, 2663498227512237196769, 561420538893570722328, -1609499399291605925709, -1609499399291605925705, 358212287228447119159, 1699435139986823599449, 7⟩,
  ⟨8340971310016562724864, 15430796923530641408000, 7026431595011297992987, 1481053365015588563815, -4245933905462787201717, -4245933905462787201714, 919632826122017841487, 4362933367499060796218, 5⟩,
  ⟨15430796923530641408000, 28546974308531689226240, 15752298330009419585423, 3320319017259624246789, -9518802917805149753741, -9518802917805149753736, 919632826122017841487, 4362933367499060796218, 4⟩,
  ⟨28546974308531689226240, 45675158893650702761984, 55018698637500966751385, 11597014452357784820172, -33246713473345781237880, -33246713473345781237874, 919632826122017841487, 4362933367499060796218, 2⟩,
  ⟨45675158893650702761984, 73080254229841126096896, 89922165577493453121129, 18954077061333927552068, -54338189522715231446020, -54338189522715231446014, 919632826122017841487, 4362933367499060796218, 2⟩,
  ⟨73080254229841126096896, 135198470325206096281600, 133551499252484061083309, 28150405322554105966938, -80702534584427044206217, -80702534584427044206205, 919632826122017841487, 4362933367499060796218, 3⟩,
  ⟨135198470325206096281600, 250117170101631294898176, 146640299354981243471963, 30909303800920159491399, -88611838102940588034288, -88611838102940588034279, 919632826122017841487, 4362933367499060796218, 4⟩,
  ⟨250117170101631294898176, 462716764688017910661120, 146640299354981243471963, 30909303800920159491399, -88611838102940588034290, -88611838102940588034287, 919632826122017841487, 4362933367499060796218, 7⟩,
  ⟨462716764688017910661120, 856026014672833168277504, 297643532077461547740144, 62738240427962336824285, -179860110712052357344613, -179860110712052357344609, 31828936627042177332886, 151003232722480304268181, 7⟩
]
private lemma cert2_1 : cover params2 856026014672833168277503 42065717553169 rows2_1 = true := by decide +kernel
private def rows2_2 : List Row := [
  ⟨856026014672833168277504, 1583648127144741421711360, 746290296877403399748469, 157305417482966850981456, -450968494033216483999556, -450968494033216483999552, 94567177055004514157171, 448646764799941852008325, 5⟩,
  ⟨1583648127144741421711360, 2533837003431586274738176, 1643583826477287103765119, 346439771592975879295798, -993185260675544737309449, -993185260675544737309446, 94567177055004514157171, 448646764799941852008325, 3⟩,
  ⟨2533837003431586274738176, 4054139205490538146955264, 2540877356077170807781769, 535574125702984907610140, -1535402027317872990619349, -1535402027317872990619346, 94567177055004514157171, 448646764799941852008325, 3⟩,
  ⟨4054139205490538146955264, 7500157530157496404017152, 3438170885677054511798419, 724708479812993935924482, -2077618793960201243929253, -2077618793960201243929250, 94567177055004514157171, 448646764799941852008325, 5⟩,
  ⟨7500157530157496404017152, 13875291430791368562180096, 4335464415276938215815069, 913842833923002964238824, -2619835560602529497239166, -2619835560602529497239163, 94567177055004514157171, 448646764799941852008325, 7⟩,
  ⟨13875291430791368562180096, 25669289146964033558020096, 9119575595353818283638463, 1922252844901010442634819, -5510779504526223121133295, -5510779504526223121133292, 1008410010978007478395995, 4784111180076880067823394, 7⟩,
  ⟨25669289146964033558020096, 47488184921883465947807744, 13903686775430698351461857, 2930662855879017921030814, -8401723448449916745027430, -8401723448449916745027428, 1008410010978007478395995, 4784111180076880067823394, 8⟩,
  ⟨47488184921883465947807744, 87853142105484416727908352, 32591484730938276770747108, 6869735722736043320457623, -19694390840823527113949005, -19694390840823527113949001, 3939072866857025399426809, 18687797955507578419285251, 6⟩,
  ⟨87853142105484416727908352, 162528312895146195857440768, 83870767417384131960779467, 17678544312329112040342055, -50681449074020664596819593, -50681449074020664596819588, 10808808589593068719884432, 51279282686445855190032359, 5⟩,
  ⟨162528312895146195857440768, 300677378856020467490226176, 135150050103829987150811826, 28487352901922180760226487, -81668507307217802079690184, -81668507307217802079690181, 10808808589593068719884432, 51279282686445855190032359, 5⟩,
  ⟨300677378856020467490226176, 481083806169632775472152576, 288987898163167552720908903, 60913778670701386919879783, -174629682006809214528301968, -174629682006809214528301965, 10808808589593068719884432, 51279282686445855190032359, 3⟩,
  ⟨481083806169632775472152576, 890005041413820696471011328, 391546463536059263100973621, 82531395849887524359648647, -236603798473203489494043164, -236603798473203489494043161, 10808808589593068719884432, 51279282686445855190032359, 5⟩,
  ⟨890005041413820696471011328, 1646509326615568370934743040, 442825746222505118291005980, 93340204439480593079533079, -267590856706400626976913766, -267590856706400626976913764, 10808808589593068719884432, 51279282686445855190032359, 9⟩,
  ⟨1646509326615568370934743040, 3046042254238801692387704832, 936930775131456091772044319, 197489217468554254878950590, -566168771645998391436698140, -566168771645998391436698137, 104149013029073661799417511, 494105028908950973481038339, 8⟩,
  ⟨3046042254238801692387704832, 5635178170341783735648649216, 1925140832949358038734120997, 405787243526701578477785612, -1163324601525193920356266903, -1163324601525193920356266899, 104149013029073661799417511, 494105028908950973481038339, 7⟩,
  ⟨5635178170341783735648649216, 10425079615132301450266279936, 1925140832949358038734120997, 405787243526701578477785612, -1163324601525193920356266903, -1163324601525193920356266900, 104149013029073661799417511, 494105028908950973481038339, 12⟩,
  ⟨10425079615132301450266279936, 19286397287994757573041455104, 4344386694807667050949280333, 915723500082476818754988735, -2625227117989985605172318204, -2625227117989985605172318200, 509936256555775240277203123, 2419245861858309012215159336, 10⟩,
  ⟨19286397287994757573041455104, 35679834982790304368856924160, 4344386694807667050949280333, 915723500082476818754988735, -2625227117989985605172318206, -2625227117989985605172318203, 509936256555775240277203123, 2419245861858309012215159336, 18⟩,
  ⟨35679834982790304368856924160, 66007694718162063082385309696, 4344386694807667050949280333, 915723500082476818754988735, -2625227117989985605172318206, -2625227117989985605172318204, 509936256555775240277203123, 2419245861858309012215159336, 34⟩,
  ⟨66007694718162063082385309696, 122114235228599828137333751808, 89306979758011650031200765996, 18824406258205311615376977823, -53966444876264503788262415470, -53966444876264503788262415458, 17908682758122834796621989088, 84962593063203982980251485663, 3⟩,
  ⟨122114235228599828137333751808, 225911335172909694368597671936, 89306979758011650031200765996, 18824406258205311615376977823, -53966444876264503788262415475, -53966444876264503788262415469, 17908682758122834796621989088, 84962593063203982980251485663, 6⟩,
  ⟨225911335172909694368597671936, 417935970069882976803152199680, 89306979758011650031200765996, 18824406258205311615376977823, -53966444876264503788262415475, -53966444876264503788262415473, 17908682758122834796621989088, 84962593063203982980251485663, 11⟩,
  ⟨417935970069882976803152199680, 773181544629283507085831569408, 437846125400442916054105269314, 92290584290861604439374911645, -264581770145342547730967440997, -264581770145342547730967440992, 36733089016328146411998966911, 174269572821215633011452251659, 4⟩,
  ⟨773181544629283507085831569408, 1430385857564174579588155834368, 786385271042874182077009772632, 165756762323517897263372845467, -475197095414420591673672466529, -475197095414420591673672466525, 36733089016328146411998966911, 174269572821215633011452251659, 4⟩,
  ⟨1430385857564174579588155834368, 2646213836493723028533083635712, 1134924416685305448099914275950, 239222940356174190087370779289, -685812420683498635616377492069, -685812420683498635616377492065, 36733089016328146411998966911, 174269572821215633011452251659, 6⟩,
  ⟨2646213836493723028533083635712, 4895495597513387687228697739264, 1309193989506521081111366527609, 275956029372502336499369746200, -791120083318037657587730004845, -791120083318037657587730004842, 36733089016328146411998966911, 174269572821215633011452251659, 9⟩,
  ⟨4895495597513387687228697739264, 9056666855399767390258076844032, 4101851541340778876345551834486, 864601177133835155910108205511, -2478667912588651994734542527320, -2478667912588651994734542527314, 588645147761332819410738459311, 2792657551834257795234185306877, 5⟩,
  ⟨9056666855399767390258076844032, 16754833682489569897157423529984, 4101851541340778876345551834486, 864601177133835155910108205511, -2478667912588651994734542527321, -2478667912588651994734542527319, 588645147761332819410738459311, 2792657551834257795234185306877, 9⟩,
  ⟨16754833682489569897157423529984, 26807733891983314537611654070272, 10996360634515815547925288975849, 2317847502029003131230954870333, -6644883654447918326615897577128, -6644883654447918326615897577126, 1453246324895167975320846664822, 6894509093175036671579737141363, 5⟩,
  ⟨26807733891983314537611654070272, 49594307700169136623361168769024, 17890869727690852219505026117212, 3771093826924171106551801535155, -10811099396307184658497252626941, -10811099396307184658497252626938, 1453246324895167975320846664822, 6894509093175036671579737141363, 7⟩,
  ⟨49594307700169136623361168769024, 91749469245312912210777379700736, 24785378820865888891084763258575, 5224340151819339081872648199977, -14977315138166450990378607676756, -14977315138166450990378607676752, 1453246324895167975320846664822, 6894509093175036671579737141363, 9⟩,
  ⟨91749469245312912210777379700736, 169736518103828898398577258135552, 31679887914040925562664500399938, 6677586476714507057193494864799, -19143530880025717322259962726579, -19143530880025717322259962726577, 1453246324895167975320846664822, 6894509093175036671579737141363, 12⟩,
  ⟨169736518103828898398577258135552, 314012558492083474647446884188160, 133614060749338738922237738741115, 28163592231753196204094826124018, -80740339261962135620921205956157, -80740339261962135620921205956149, 21486005755038689146901331259219, 101934172835297813359573238341177, 6⟩,
  ⟨314012558492083474647446884188160, 580923233210354428097776735748096, 133614060749338738922237738741115, 28163592231753196204094826124018, -80740339261962135620921205956160, -80740339261962135620921205956156, 21486005755038689146901331259219, 101934172835297813359573238341177, 10⟩,
  ⟨580923233210354428097776735748096, 1074707981439155810875917123715072, 133614060749338738922237738741115, 28163592231753196204094826124018, -80740339261962135620921205956160, -80740339261962135620921205956159, 21486005755038689146901331259219, 101934172835297813359573238341177, 18⟩,
  ⟨1074707981439155810875917123715072, 1988209765662438271737724890251264, 1037232598080668985815237409528982, 218631151377311062575565114127345, -626779183215671367645109684922734, -626779183215671367645109684922725, 190467559145557866371470288003327, 903618537331330246892999670787867, 5⟩,
  ⟨1988209765662438271737724890251264, 3678188066475511206237317659361280, 1037232598080668985815237409528982, 218631151377311062575565114127345, -626779183215671367645109684922737, -626779183215671367645109684922733, 190467559145557866371470288003327, 903618537331330246892999670787867, 8⟩,
  ⟨3678188066475511206237317659361280, 6804647922979696596230166124953600, 1037232598080668985815237409528982, 218631151377311062575565114127345, -626779183215671367645109684922737, -626779183215671367645109684922735, 190467559145557866371470288003327, 903618537331330246892999670787867, 15⟩,
  ⟨6804647922979696596230166124953600, 12588598657512440432408064241434624, 4015316331573337204338711899374813, 846361013277491054098165630385362, -2426376393600723334959517533734810, -2426376393600723334959517533734805, 627729861900179991522600516258017, 2978083733492668218523474489845831, 7⟩,
  ⟨12588598657512440432408064241434624, 23288907516398013762325564700491776, 4015316331573337204338711899374813, 846361013277491054098165630385362, -2426376393600723334959517533734811, -2426376393600723334959517533734809, 627729861900179991522600516258017, 2978083733492668218523474489845831, 13⟩
]
private lemma cert2_2 : cover params2 23288907516398013762325564700491775 856026014672833168277504 rows2_2 = true := by decide +kernel
private def rows2_3 : List Row := [
  ⟨23288907516398013762325564700491776, 43084478905336323615627887324954624, 15024032728212679831539610187970270, 3166812901732653153817097407414103, -9078726391187221972192960450016527, -9078726391187221972192960450016520, 2320451888455162099718931777028741, 11008716396639342627200898288595457, 7⟩,
  ⟨43084478905336323615627887324954624, 79706285974872198227742989708427264, 15024032728212679831539610187970270, 3166812901732653153817097407414103, -9078726391187221972192960450016529, -9078726391187221972192960450016526, 2320451888455162099718931777028741, 11008716396639342627200898288595457, 12⟩,
  ⟨79706285974872198227742989708427264, 147456629053513566260155929117851648, 15024032728212679831539610187970270, 3166812901732653153817097407414103, -9078726391187221972192960450016530, -9078726391187221972192960450016528, 2320451888455162099718931777028741, 11008716396639342627200898288595457, 22⟩,
  ⟨147456629053513566260155929117851648, 272794763749000101270637283609935872, 161249043678766140942597000168298157, 33988580905781693637889905851169771, -97439613909458718359163047416447051, -97439613909458718359163047416447041, 30821768004049040484072808443755668, 146225010950553461111057389980327887, 4⟩,
  ⟨272794763749000101270637283609935872, 504670312935650239001562381065125888, 161249043678766140942597000168298157, 33988580905781693637889905851169771, -97439613909458718359163047416447056, -97439613909458718359163047416447050, 30821768004049040484072808443755668, 146225010950553461111057389980327887, 7⟩,
  ⟨504670312935650239001562381065125888, 933640078930953038075959588260151296, 161249043678766140942597000168298157, 33988580905781693637889905851169771, -97439613909458718359163047416447057, -97439613909458718359163047416447055, 30821768004049040484072808443755668, 146225010950553461111057389980327887, 13⟩,
  ⟨933640078930953038075959588260151296, 1727234146022263312286663604860616704, 2066189502367534472590681781811935501, 435517925971696710984934581250378817, -1248557528040588894724733695513778742, -1248557528040588894724733695513778721, 200764672532957508673522337699604523, 952470229344384165824042390821818672, 2⟩,
  ⟨1727234146022263312286663604860616704, 3195383170141187526179999661118455808, 1113719273023150306766639390990116829, 234753253438739202311412243550774294, -672998570975023806541948371465112901, -672998570975023806541948371465112898, 200764672532957508673522337699604523, 952470229344384165824042390821818672, 7⟩,
  ⟨3195383170141187526179999661118455808, 5911458864761196834888627819263295488, 2066189502367534472590681781811935501, 435517925971696710984934581250378817, -1248557528040588894724733695513778755, -1248557528040588894724733695513778751, 200764672532957508673522337699604523, 952470229344384165824042390821818672, 7⟩,
  ⟨5911458864761196834888627819263295488, 10936198899808213613277732142802010112, 5084849234079453111005405954445689674, 1071800524476350930643391500200362157, -3072674013146742877632252715076223374, -3072674013146742877632252715076223367, 636282598504654219658456918949983340, 3018659731711918638414724172633754173, 5⟩,
  ⟨10936198899808213613277732142802010112, 20231967964645195420682128607665979392, 5084849234079453111005405954445689674, 1071800524476350930643391500200362157, -3072674013146742877632252715076223374, -3072674013146742877632252715076223371, 636282598504654219658456918949983340, 3018659731711918638414724172633754173, 9⟩,
  ⟨20231967964645195420682128607665979392, 37429140734593612944971882785075625984, 29395376131453568359265796335684021215, 6196049893419366381548936757651398648, -17763045507905433459251567918992227381, -17763045507905433459251567918992227375, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 3⟩,
  ⟨37429140734593612944971882785075625984, 59886625175349788267741385047553343488, 69912920960410427106366446971081240450, 14736465508324392133058178853403126133, -42246997999169917761950426592185567409, -42246997999169917761950426592185567404, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 2⟩,
  ⟨59886625175349788267741385047553343488, 95818600280559657450493029780369178624, 183362046481489631598248268750193454308, 38649629230058464237284056721507963091, -110802064974710473809507230877126919512, -110802064974710473809507230877126919503, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 1⟩,
  ⟨95818600280559657450493029780369178624, 153309760448895459476575220240023027712, 442674333386813527579692432816735657412, 93308289165450629046943206134319018995, -267499360918803173346779926385564295789, -267499360918803173346779926385564295769, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 1⟩,
  ⟨153309760448895459476575220240023027712, 214633664628453620599846190561735213056, 8103508965791371749420130127079443847, 1708083122981005150301848419150345497, -4896790498252896860539771734638668010, -4896790498252896860539771734638668009, 636282598504654219658456918949983340, 3018659731711918638414724172633754173, 36⟩,
  ⟨214633664628453620599846190561735213056, 300487130479835038616639176420699930624, 701986620292137423561136596883277860516, 147966949100842793856602355547130074899, -424196656862895872884052621894001672104, -424196656862895872884052621894001672096, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 1⟩,
  ⟨300487130479835038616639176420699930624, 555901191387694866775500711926888923136, 928884871334295832544900240441502288232, 195793276544310938065054111283339748815, -561306790813976984979166230463884376421, -561306790813976984979166230463884376392, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 2⟩,
  ⟨555901191387694866775500711926888923136, 1028417204067235590426219601866216439808, 928884871334295832544900240441502288232, 195793276544310938065054111283339748815, -561306790813976984979166230463884376435, -561306790813976984979166230463884376420, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 3⟩,
  ⟨1028417204067235590426219601866216439808, 1902571827524386084073670186378335354880, 928884871334295832544900240441502288232, 195793276544310938065054111283339748815, -561306790813976984979166230463884376440, -561306790813976984979166230463884376434, 1708083122981005150301848419150345497, 8103508965791371749420130127079443847, 5⟩,
  ⟨1902571827524386084073670186378335354880, 3519757880920114557767744748457214083072, 1865873251634383036839220611010084020311, 393294636211602881280410070985829843127, -1127510372126206866818872232662407420902, -1127510372126206866818872232662407420897, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 5⟩,
  ⟨3519757880920114557767744748457214083072, 5631612609472183050643227674605707591680, 3739850012234557445427861352147247484469, 788297355546186767711121990390810031751, -2259917534750666630498284237059453509830, -2259917534750666630498284237059453509827, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 3⟩,
  ⟨5631612609472183050643227674605707591680, 10418483327523538945921426101677852721152, 5613826772834731854016502093284410948627, 1183300074880770654141833909795790220375, -3392324697375126394177696241456499598764, -3392324697375126394177696241456499598760, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 5⟩,
  ⟨10418483327523538945921426101677852721152, 19274194155918547110400929268835486269440, 9361780294035080671193783575558737876943, 1973305513549938427003257748605750597623, -5657139022624045921536520250250591776647, -5657139022624045921536520250250591776642, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 5⟩,
  ⟨19274194155918547110400929268835486269440, 35657259188449311549778809340031062245376, 10298768674335167875488103946127319609022, 2170806873217230370218613708308240691935, -6223342603936275803376226252449114821126, -6223342603936275803376226252449114821121, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 8⟩,
  ⟨35657259188449311549778809340031062245376, 65965929498631226850661125124909135036416, 10298768674335167875488103946127319609022, 2170806873217230370218613708308240691935, -6223342603936275803376226252449114821127, -6223342603936275803376226252449114821125, 197501359667291943215355959702490094312, 936988380300087204294320370568581732079, 14⟩,
  ⟨65965929498631226850661125124909135036416, 122036969572467767739441770097675220287488, 62729600426311094457222944047332499386211, 13222342598970674164527038209551934245922, -37906259204929884702097063516893211971261, -37906259204929884702097063516893211971251, 11051535725753443794308424501243693553987, 52430831751975926581734840101205179777189, 5⟩,
  ⟨122036969572467767739441770097675220287488, 225768393709065383857936454364545914241024, 62729600426311094457222944047332499386211, 13222342598970674164527038209551934245922, -37906259204929884702097063516893211971265, -37906259204929884702097063516893211971260, 11051535725753443794308424501243693553987, 52430831751975926581734840101205179777189, 8⟩,
  ⟨225768393709065383857936454364545914241024, 417671528361770942728650638123749825576960, 62729600426311094457222944047332499386211, 13222342598970674164527038209551934245922, -37906259204929884702097063516893211971266, -37906259204929884702097063516893211971264, 11051535725753443794308424501243693553987, 52430831751975926581734840101205179777189, 15⟩,
  ⟨417671528361770942728650638123749825576960, 772692327469276282733629908197070767915008, 62729600426311094457222944047332499386211, 13222342598970674164527038209551934245922, -37906259204929884702097063516893211971266, -37906259204929884702097063516893211971265, 11051535725753443794308424501243693553987, 52430831751975926581734840101205179777189, 27⟩,
  ⟨772692327469276282733629908197070767915008, 1429480805818161301011095977437995437391872, 867915637294020154525633112716527671797932, 182941989512372207933159921225418838750973, -524464286265082110025982662984055852776647, -524464286265082110025982662984055852776638, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 4⟩,
  ⟨1429480805818161301011095977437995437391872, 2644539490763598422344778049327544995414016, 867915637294020154525633112716527671797932, 182941989512372207933159921225418838750973, -524464286265082110025982662984055852776648, -524464286265082110025982662984055852776645, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 7⟩,
  ⟨2644539490763598422344778049327544995414016, 4892398057912657359874348230466520093818880, 2478287711029438274662453450054918016621374, 522381283339175275470425687257152647761075, -1497580340385386560673753861918381134387429, -1497580340385386560673753861918381134387426, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 5⟩,
  ⟨4892398057912657359874348230466520093818880, 9050936407138416425252554047708130898345984, 4088659784764856394799273787393308361444816, 861820577165978343007691453288886456771177, -2470696394505691011321525060852706415998218, -2470696394505691011321525060852706415998214, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 5⟩,
  ⟨9050936407138416425252554047708130898345984, 16744232353206070881893240702412152121589760, 6504217895367983575004504293400893878679979, 1370979517906182944313590102336487170286330, -3930370475686147687293181859254194338414418, -3930370475686147687293181859254194338414412, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 6⟩,
  ⟨16744232353206070881893240702412152121589760, 30976829853431231131502495299462481424941056, 6504217895367983575004504293400893878679979, 1370979517906182944313590102336487170286330, -3930370475686147687293181859254194338414419, -3930370475686147687293181859254194338414417, 169719646913401533768632883015866904505051, 805186036867709060068410168669195172411721, 11⟩,
  ⟨30976829853431231131502495299462481424941056, 57307135228847782049863757731374580272988160, 20317839722971659785081923048871876808451658, 4282658200631950366709403190025328415364041, -12277669454118595287203431177229745656048677, -12277669454118595287203431177229745656048670, 2911678682725767422395813087688841245077711, 13813621827603676210077418755470982929771679, 7⟩,
  ⟨57307135228847782049863757731374580272988160, 106018200173368401744008108944564073101524992, 20317839722971659785081923048871876808451658, 4282658200631950366709403190025328415364041, -12277669454118595287203431177229745656048679, -12277669454118595287203431177229745656048676, 2911678682725767422395813087688841245077711, 13813621827603676210077418755470982929771679, 12⟩,
  ⟨106018200173368401744008108944564073101524992, 196133670320731542236062970119139315318521856, 20317839722971659785081923048871876808451658, 4282658200631950366709403190025328415364041, -12277669454118595287203431177229745656048679, -12277669454118595287203431177229745656048677, 2911678682725767422395813087688841245077711, 13813621827603676210077418755470982929771679, 22⟩,
  ⟨196133670320731542236062970119139315318521856, 362847290093353374924461186143100571563851776, 176356339611376954490732803146445997397384943, 37172944287781370356071038607891468567990039, -106568654611381209897537698735813516566023724, -106568654611381209897537698735813516566023715, 32890286087149419989361635417866140152625998, 156038499888405294705650880097574120588933285, 5⟩
]
private lemma cert2_3 : cover params2 362847290093353374924461186143100571563851775 23288907516398013762325564700491776 rows2_3 = true := by decide +kernel
private def rows2_4 : List Row := [
  ⟨362847290093353374924461186143100571563851776, 482439485855385021022893391690812062333186557, 176356339611376954490732803146445997397384943, 37172944287781370356071038607891468567990039, -106568654611381209897537698735813516566023725, -106568654611381209897537698735813516566023722, 32890286087149419989361635417866140152625998, 156038499888405294705650880097574120588933285, 4⟩
]
private lemma cert2_4 : cover params2 482439485855385021022893391690812062333186556 362847290093353374924461186143100571563851776 rows2_4 = true := by decide +kernel

private lemma signs2 (u : ℤ) (hu : 1001 ≤ u) :
    0 ≤ D params2 u ∧ 0 ≤ C params2 u ∧ 0 ≤ C params2 u + 19*u*B params2 u ∧
    0 ≤ E params2 u ∧ 0 ≤ G params2 u := by
  simp only [D, B, C, E, G, params2]
  have hu2 : 1000000 ≤ u^2 := by nlinarith
  have hu3 : 1000000000 ≤ u^3 := by nlinarith
  have hu4 : 1000000000000 ≤ u^4 := by nlinarith
  refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h0 : 0 ≤ u^6 := by positivity
  nlinarith

private lemma exclude2 (x u : ℤ) (hu : 1000 < u) (hx : u ≤ x) (hi : u ≤ 482439485855385021022893391690812062333186556)
    (root : F params2 u x 1 = 0) : False := by
  have ⟨hd, hc, hbc, he, hg⟩ := signs2 u (by omega)
  rcases le_or_gt u 42065717553168 with h | h
  · exact sound params2 42065717553168 1001 rows2_0 cert2_0 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 856026014672833168277503 with h | h
  · exact sound params2 856026014672833168277503 42065717553169 rows2_1 cert2_1 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 23288907516398013762325564700491775 with h | h
  · exact sound params2 23288907516398013762325564700491775 856026014672833168277504 rows2_2 cert2_2 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 362847290093353374924461186143100571563851775 with h | h
  · exact sound params2 362847290093353374924461186143100571563851775 23288907516398013762325564700491776 rows2_3 cert2_3 u x (by omega) h (by omega) hx hd hc hbc he hg root
  exact sound params2 482439485855385021022893391690812062333186556 362847290093353374924461186143100571563851776 rows2_4 cert2_4 u x (by omega) (by omega) (by omega) hx hd hc hbc he hg root
private def cf2_0 : List ℤ := [604240, 2980320, 2116800, 756000, 226800]
private def cf2_1 : List ℤ := [-825219, -1662465, -896994, -93798, -39771, -729]
private def cf2_2 : List ℤ := [251913, 258900, 135594, -324, 1053]
private def cf2_3 : List ℤ := [-33074, -13938, -8370, 54]
private def cf2_4 : List ℤ := [2214, 156, 162]
private def cf2_5 : List ℤ := [-75, 3]
private def cf2_6 : List ℤ := [1]
private def cq2_0 : List ℤ := [-2793695296826486444174504544571754327092, 4772419887647227968256783281678916385032, -7728427693343607555025886259915842334554, 8540007841304437038160708834515064695494, -4409733149409483685888000000000000000000, 54394896542941839360000000000000000000]
private def cq2_1 : List ℤ := [253325810486962505201503389418253659647, -4237279998721470455449907167203452584463, 6383927070251717394294822607002581872784, -4584148706003220929576960000000000000000, 2195855861160383501434880000000000000000, -5218411085138987581440000000000000000, 174840738888027340800000000000000000]
private def cq2_2 : List ℤ := [-564400030727504649183321139130418186316, -6913606708555296311182453621257242977659, 11223178572144825838242037760000000000000, -4235027692980979049528360960000000000000, 369564532707043626057728000000000000000, 5917495929741883455897600000000000000, 12012814593260612812800000000000000, 561988089282945024000000000000000]
private def cq2_3 : List ℤ := [-13570767565140986654914971138848723781429, 11995691847439473646238629068800000000000, 447860299425014366847539609600000000000, -640150358951502012722271027200000000000, 35886200768823156166863257600000000000, 2189003315326386028474368000000000000, 20093724333446724624384000000000000, 131139943035279704064000000000000, 1806390286980894720000000000000]
private def cq2_4 : List ℤ := [-2021340188628028040254886182912000000000, 1432514315855979840669725001728000000000, 58905232951200018348637693952000000000, -82005823767741242772284887040000000000, 1932606173428993294391183360000000000, 445154378865213477175296000000000000, 10281714551942971785984000000000000, 83270511073867744972800000000000, 718930503434182072320000000000, 5806254493867161600000000000]
private def cq2_5 : List ℤ := [-217575825264914894359876313605734400000, 165903663673089701484697819261952000000, 11982828672338474836758292625408000000, -9964946105106394180314615962624000000, -132018804600359821159629859840000000, 68162071796649509768306703360000000, 3019678561711271996570280960000000, 46078135192862739950054400000000, 376675759858828619750400000000, 3266806375921571481600000000, 18662960873144448000000000]
private def cq2_6 : List ℤ := [-24264045352344764639987068519432192000, 18970672843962232176948736402084352000, 2171767825223884004146345483005440000, -1172240912397348039534243088555520000, -63776190292745113529790367759360000, 8489146588192238586163101696000000, 663012769795213059696950784000000, 16861372136161551126393753600000, 206400350287393238212992000000, 1718558407039900273344000000, 13573172266362047808000000, 59988088520821440000000]
private def cq2_7 : List ℤ := [-2707298521152747786931939936882892800, 2160306442565256460571936077534688000, 350905627117150975650863029038156800, -133817181050252242459907905680281600, -13564012531169506948506569699449600, 839122640750454358798820649638400, 120796586913244671786900332160000, 4668600016576784550965609088000, 86228773189471200779289792000, 929459014585606586239200000, 7662101820659105460480000, 53504664001913255040000, 192818855959783200000]
private def cq2_8 : List ℤ := [-299507249646919984436061920419755520, 246200899969741040577936940757126480, 52620897579262961565006181115537360, -14780099496876087561776790974662400, -2327756953487242745264588011334800, 50585025230821749624468206380560, 19148094426748500505023273430560, 1069567979042053857183662033280, 28134290842037893599927049440, 421291984812606225343655280, 4178776303215898606832400, 33126968029530674275200, 203725524505242625200, 619774894156446000]
private def cq2_9 : List ℤ := [-32775056491062686500296454738239904, 28170257855796632762494033419242915, 7518948023332016940576309208727114, -1568362830112741798612054785527333, -359572624500858444726731446059007, -3480665778329886123093114032436, 2689024748166283455612506450061, 213448196985929504197393974102, 7623333136005598574018412426, 154980880868317302440877339, 2002477397770549111438548, 18608895479528530742655, 139023851696733102885, 756873552411894726, 1992133588360005]
private def cg2_0 : List ℤ := [-1688062446154436169028002626012036834602070080, -5442418974125953051762680654156422419627093760, 3639819085804538524277623616412269948819315680, -9882748511225199021046489217023316602358497120, 9402222611868562117194713128932469465190497280, 207633765262891072268819136689890378624132800, -4468970405429310436236698324855524131683383200, -1281741365543624060719231236331983327061960800, -959004936499606869403238400000000000000000000, 12336762535939209166848000000000000000000000]
private def cg2_1 : List ℤ := [2458480026880498541118196873789044125353636428, -1099213002542670244821234070392316585667496308, -7285193893984425858238462197185246420663339506, 9260334364504314641017459604252613285258098512, -5930489359514151246070370949940576623230874838, 865655025751828046258158258390129712850389052, 5982926148677107358219401154639110565882323794, 640678479332219879965618720025980011057397992, 658496792269806862211210795259638517836984874]
private def cg2_2 : List ℤ := [-1253850509880478800413741353957210099460544529, -2305084848613025093786130002910441889830605322, -14559149078895509512047894760189439034966868849, 13573671625044031652413754550965559182612871394, 6521776106273900876560284848718891116993658821, -870204105340309824829689716949751961827011894, -2233042652159189771151645599600282629668044355, -674668569540019270160396938189760519060904354]
private def cg2_3 : List ℤ := [-7578032221459427719043957187180201555620260237, -27674162590633187752161038226164529844508625510, 10791314219065487662463490028595001913384859769, 6880560696596573470116529862129871532566241452, 2717525540788345456835777624105086901176796653, 4141439750702834006589110100889379266236728202, -344045685693297427689570921506265937663688361]
private def cg2_4 : List ℤ := [9820737199577602685764510286781795887998288877, 5762187818739339454351668188078329441096942290, -7323151945104573081735182351629749392915206958, -7055068799111167263941734668079163751597129388, 1001446052692977904420804094644515396805319761, -273478386364492484468180746743652777317012822]
private def cg2_5 : List ℤ := [-1862635100068039265379591487556855433535917935, 1365287433643294489760481692887361982941043248, 546527647133346924904509709110030716743269244, 707377911723047271401715703082056789720433348, -56526821434649606177724991058108430605160833]
private def cg2_6 : List ℤ := [103252718898093524574999437544815175843198505, -221170034454029868056192924149216742303806222, -17651352932163560074043360118971606086444009, -17619684616984377444948209599958370039464078]
private def cg2_7 : List ℤ := [427823650811056986392521620758438162925541, 9131275684746944520419726457124488629894090, 635510160462492848566799585323514588508309]
private def cg2_8 : List ℤ := [-321189704500544620760849202452175534156741, -74373226174206310189296695941475923557146]
private def cg2_9 : List ℤ := [4177285981960077650385305244011609766091]
private lemma rungeCert2 :
    checkRunge10 1581 1582 1000 1447318457566155063068680175072436186999559699
      cf2_0 cf2_1 cf2_2 cf2_3 cf2_4 cf2_5 cf2_6
      cq2_0 cq2_1 cq2_2 cq2_3 cq2_4 cq2_5 cq2_6 cq2_7 cq2_8 cq2_9
      cg2_0 cg2_1 cg2_2 cg2_3 cg2_4 cg2_5 cg2_6 cg2_7 cg2_8 cg2_9 = true := by
  decide +kernel

private lemma cutoff2 (x y : ℤ) (_hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (root : F params2 y x 1 = 0) :
    y ≤ 482439485855385021022893391690812062333186556 := by
  by_contra! hlarge
  let u : ℤ := 3*y + 31
  have hu : 1447318457566155063068680175072436186999559699 < u := by dsimp only [u]; omega
  have ⟨hd, hc, hbc, he, hg_s⟩ := signs2 y (by omega)
  have hF_lo : 0 < F params2 y (1581*u) 1000 := by
    have heq : F params2 y (1581*u) 1000 =
        2106643683817171*y^6 + (-90039899763133632398)*y^5 + (-4503720715363350976115)*y^4 + (-89923152102329745203140)*y^3 + (-896031852590774243176835)*y^2 + (-4455244566331384922547918)*y + (-8841288773781358620259581) := by
      simp only [F, D, A, B, C, E, G, params2, u]; ring
    rw [heq]
    exact poly6_pos y 1000000 (2106643683817171) (-90039899763133632398) (-4503720715363350976115) (-89923152102329745203140) (-896031852590774243176835) (-4455244566331384922547918) (-8841288773781358620259581)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hF_hi : F params2 y (1582*u) 1000 < 0 := by
    have heq : -F params2 y (1582*u) 1000 =
        3114036568408928*y^6 + (90582920348258585536)*y^5 + (4523048364883819419680)*y^4 + (90257295243247587364480)*y^3 + (899106321967213689314720)*y^2 + (4469782856025794502986176)*y + (8869172738201744920980192) := by
      simp only [F, D, A, B, C, E, G, params2, u]; ring
    have hpos : 0 < -F params2 y (1582*u) 1000 := by
      rw [heq]
      exact poly6_pos y 1000000 (3114036568408928) (90582920348258585536) (4523048364883819419680) (90257295243247587364480) (899106321967213689314720) (4469782856025794502986176) (8869172738201744920980192)
        (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hlo : 1581*u ≤ 1000*x := by
    have h := (locate params2 y x 1000 (1581*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).1 hF_lo
    omega
  have hhi : 1000*x ≤ 1582*u := by
    have h := (locate params2 y x 1000 (1582*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).2 hF_hi
    omega
  have hf : evalPoly x cf2_0 + evalPoly x cf2_1*u + evalPoly x cf2_2*u^2 +
      evalPoly x cf2_3*u^3 + evalPoly x cf2_4*u^4 + evalPoly x cf2_5*u^5 +
      evalPoly x cf2_6*u^6 = 0 := by
    simp only [cf2_0, cf2_1, cf2_2, cf2_3, cf2_4, cf2_5, cf2_6, evalPoly, u]
    simp only [F, D, A, B, C, E, G, params2] at root
    linear_combination (729 : ℤ) * root
  exact runge10_contradiction x u 1581 1582 1000 1447318457566155063068680175072436186999559699
    cf2_0 cf2_1 cf2_2 cf2_3 cf2_4 cf2_5 cf2_6
    cq2_0 cq2_1 cq2_2 cq2_3 cq2_4 cq2_5 cq2_6 cq2_7 cq2_8 cq2_9
    cg2_0 cg2_1 cg2_2 cg2_3 cg2_4 cg2_5 cg2_6 cg2_7 cg2_8 cg2_9
    (by omega) hu hlo hhi hf rungeCert2

-- Case 3: 166 intervals, cutoff y <= 2564584558935181615756290400188761433
private def params3 : Params := ⟨1, 13, 7, 69, 74, 0, 22, 194, 4, 8, 182, 1470, 4816, 4264, 1, 39, 526, 3116, 7920, 5472, 1, 37, 536, 3824, 13800, 22752, 11520⟩
private def rows3_0 : List Row := [
  ⟨1001, 1851, 315, 44, -714, -709, 25, 179, 20⟩,
  ⟨1851, 2961, 315, 44, -713, -711, 25, 179, 26⟩,
  ⟨2961, 4737, 1754, 245, -4035, -4027, 201, 1439, 8⟩,
  ⟨4737, 7579, 1754, 245, -4037, -4034, 201, 1439, 12⟩,
  ⟨7579, 14021, 4947, 691, -11424, -11415, 446, 3193, 10⟩,
  ⟨14021, 22433, 4947, 691, -11424, -11419, 446, 3193, 13⟩,
  ⟨22433, 41501, 8140, 1137, -18825, -18822, 446, 3193, 17⟩,
  ⟨41501, 76776, 19473, 2720, -45071, -45065, 1583, 11333, 13⟩,
  ⟨76776, 142035, 50279, 7023, -116405, -116397, 4303, 30806, 10⟩,
  ⟨142035, 262764, 81085, 11326, -187752, -187745, 4303, 30806, 11⟩,
  ⟨262764, 420422, 192976, 26955, -446861, -446855, 15629, 111891, 6⟩,
  ⟨420422, 588590, 416758, 58213, -965090, -965084, 15629, 111891, 3⟩,
  ⟨588590, 824026, 640540, 89471, -1483325, -1483321, 15629, 111891, 3⟩,
  ⟨824026, 1153636, 1199995, 167616, -2778926, -2778921, 15629, 111891, 2⟩,
  ⟨1153636, 1442045, 1647559, 230132, -3815413, -3815410, 15629, 111891, 2⟩,
  ⟨1442045, 2307272, 2095123, 292648, -4851904, -4851889, 15629, 111891, 3⟩,
  ⟨2307272, 3230180, 6682654, 933437, -15476058, -15476025, 15629, 111891, 1⟩,
  ⟨3230180, 5168288, 4668616, 652115, -10811776, -10811751, 15629, 111891, 3⟩,
  ⟨5168288, 8269260, 7242109, 1011582, -16771734, -16771722, 15629, 111891, 4⟩,
  ⟨8269260, 11576964, 7913455, 1105356, -18326541, -18326526, 15629, 111891, 3⟩,
  ⟨11576964, 16207749, 7913455, 1105356, -18326551, -18326540, 15629, 111891, 5⟩,
  ⟨16207749, 22690848, 7913455, 1105356, -18326558, -18326550, 15629, 111891, 6⟩,
  ⟨22690848, 36305356, 7913455, 1105356, -18326564, -18326557, 15629, 111891, 13⟩,
  ⟨36305356, 58088569, 7913455, 1105356, -18326568, -18326563, 15629, 111891, 20⟩,
  ⟨58088569, 92941710, 7913455, 1105356, -18326570, -18326567, 15629, 111891, 32⟩,
  ⟨92941710, 130118393, 7913455, 1105356, -18326571, -18326569, 15629, 111891, 34⟩,
  ⟨130118393, 162647991, 7913455, 1105356, -18326572, -18326570, 15629, 111891, 30⟩,
  ⟨162647991, 203309988, 7913455, 1105356, -18326572, -18326571, 15629, 111891, 37⟩,
  ⟨203309988, 231773386, 7913455, 1105356, -18326572, -18326571, 15629, 111891, 26⟩,
  ⟨231773386, 264221660, 324563546, 45335225, -751648804, -751648773, 44229869, 316650091, 1⟩,
  ⟨264221660, 301212692, 1274178146, 177977945, -2950837436, -2950837405, 176872589, 1266264691, 1⟩,
  ⟨301212692, 343382468, 1274178146, 177977945, -2950837461, -2950837435, 176872589, 1266264691, 1⟩,
  ⟨343382468, 429228085, 1266264691, 176872589, -2932510927, -2932510889, 175767233, 1258351236, 1⟩,
  ⟨429228085, 536535106, 1274178146, 177977945, -2950837528, -2950837498, 176872589, 1266264691, 1⟩,
  ⟨536535106, 751149148, 1274178146, 177977945, -2950837562, -2950837527, 176872589, 1266264691, 2⟩,
  ⟨751149148, 1051608807, 1274178146, 177977945, -2950837586, -2950837561, 176872589, 1266264691, 2⟩,
  ⟨1051608807, 1472252329, 1274178146, 177977945, -2950837603, -2950837585, 176872589, 1266264691, 3⟩,
  ⟨1472252329, 2355603726, 1274178146, 177977945, -2950837619, -2950837602, 176872589, 1266264691, 5⟩,
  ⟨2355603726, 3768965961, 1274178146, 177977945, -2950837629, -2950837618, 176872589, 1266264691, 8⟩,
  ⟨3768965961, 6030345537, 1274178146, 177977945, -2950837634, -2950837628, 176872589, 1266264691, 13⟩
]
private lemma cert3_0 : cover params3 6030345536 1001 rows3_0 = true := by decide +kernel
private def rows3_1 : List Row := [
  ⟨6030345537, 9648552859, 1274178146, 177977945, -2950837636, -2950837633, 176872589, 1266264691, 21⟩,
  ⟨9648552859, 15437684574, 1274178146, 177977945, -2950837637, -2950837635, 176872589, 1266264691, 33⟩,
  ⟨15437684574, 21612758403, 16556402443, 2312607929, -38342562787, -38342562773, 2134629984, 15282224297, 3⟩,
  ⟨21612758403, 34580413444, 16556402443, 2312607929, -38342562798, -38342562786, 2134629984, 15282224297, 6⟩,
  ⟨34580413444, 55328661510, 16556402443, 2312607929, -38342562801, -38342562797, 2134629984, 15282224297, 9⟩,
  ⟨55328661510, 102358023793, 31838626740, 4447237913, -73734287988, -73734287980, 2134629984, 15282224297, 11⟩,
  ⟨102358023793, 189362344017, 78959477777, 11029105810, -182860301180, -182860301169, 6581867897, 47120851037, 8⟩,
  ⟨189362344017, 350320336431, 126080328814, 17610973707, -291986314381, -291986314374, 6581867897, 47120851037, 10⟩,
  ⟨350320336431, 648092622397, 173201179851, 24192841604, -401112327592, -401112327586, 6581867897, 47120851037, 13⟩,
  ⟨648092622397, 1198971351434, 393523210739, 54967551105, -911350668409, -911350668401, 30774709501, 220322030888, 11⟩,
  ⟨1198971351434, 1918354162294, 393523210739, 54967551105, -911350668408, -911350668403, 30774709501, 220322030888, 14⟩,
  ⟨1918354162294, 3548955200243, 613845241627, 85742260606, -1421589009243, -1421589009239, 30774709501, 220322030888, 20⟩,
  ⟨3548955200243, 5678328320388, 2675702997396, 373743751925, -6196594377833, -6196594377821, 288001491319, 2061857755769, 6⟩,
  ⟨5678328320388, 10504907392717, 2675702997396, 373743751925, -6196594377838, -6196594377832, 288001491319, 2061857755769, 13⟩,
  ⟨10504907392717, 16807851828347, 7413263750561, 1035488995169, -17168194124288, -17168194124282, 661745243244, 4737560753165, 7⟩,
  ⟨16807851828347, 23530992559685, 12150824503726, 1697234238413, -28139793870745, -28139793870742, 661745243244, 4737560753165, 4⟩,
  ⟨23530992559685, 37649588095496, 16888385256891, 2358979481657, -39111393617205, -39111393617199, 661745243244, 4737560753165, 6⟩,
  ⟨37649588095496, 60239340952793, 31101067516386, 4344215211389, -72026192856595, -72026192856587, 661745243244, 4737560753165, 6⟩,
  ⟨60239340952793, 84335077333910, 87951796554366, 12285158130317, -203685389814235, -203685389814213, 661745243244, 4737560753165, 2⟩,
  ⟨84335077333910, 134936123734256, 64263992788541, 8976431914097, -148827391081876, -148827391081869, 661745243244, 4737560753165, 6⟩,
  ⟨134936123734256, 249631828908373, 83214235801201, 11623412887073, -192713790067786, -192713790067778, 661745243244, 4737560753165, 10⟩,
  ⟨249631828908373, 461818883480490, 171166032355567, 23908571017390, -396399179882064, -396399179882057, 12285158130317, 87951796554366, 9⟩,
  ⟨461818883480490, 738910213568784, 259117828909933, 36193729147707, -600084569696350, -600084569696346, 12285158130317, 87951796554366, 8⟩,
  ⟨738910213568784, 1182256341710054, 347069625464299, 48478887278024, -803769959510644, -803769959510640, 12285158130317, 87951796554366, 10⟩,
  ⟨1182256341710054, 1891610146736086, 782091047482964, 109242932686365, -1811225308835592, -1811225308835587, 60764045408341, 435021422018665, 7⟩,
  ⟨1891610146736086, 2648254205430520, 1217112469501629, 170006978094706, -2818680658160546, -2818680658160543, 60764045408341, 435021422018665, 5⟩,
  ⟨2648254205430520, 4237206728688832, 2087155313538959, 291535068911388, -4833591356810467, -4833591356810460, 60764045408341, 435021422018665, 6⟩,
  ⟨4237206728688832, 6779530765902132, 2522176735557624, 352299114319729, -5841046706135433, -5841046706135430, 60764045408341, 435021422018665, 8⟩,
  ⟨6779530765902132, 10847249225443412, 2957198157576289, 413063159728070, -6848502055460406, -6848502055460403, 60764045408341, 435021422018665, 10⟩,
  ⟨10847249225443412, 17355598760709460, 6349417737171243, 886890364864481, -14704459460245795, -14704459460245790, 473827205136411, 3392219579594954, 8⟩,
  ⟨17355598760709460, 27768958017135136, 9741637316766197, 1360717570000892, -22560416865031192, -22560416865031188, 473827205136411, 3392219579594954, 8⟩,
  ⟨27768958017135136, 44430332827416224, 13133856896361151, 1834544775137303, -30416374269816598, -30416374269816594, 473827205136411, 3392219579594954, 10⟩,
  ⟨44430332827416224, 82196115730720016, 29659933372317256, 4142916755411017, -68688705944418616, -68688705944418607, 2308371980273714, 16526076475956105, 10⟩,
  ⟨82196115730720016, 131513785169152032, 46186009848273361, 6451288735684731, -106961037619020643, -106961037619020637, 2308371980273714, 16526076475956105, 8⟩,
  ⟨131513785169152032, 210422056270643264, 46186009848273361, 6451288735684731, -106961037619020643, -106961037619020639, 2308371980273714, 16526076475956105, 13⟩,
  ⟨210422056270643264, 336675290033029248, 62712086324229466, 8759660715958445, -145233369293622687, -145233369293622682, 2308371980273714, 16526076475956105, 15⟩,
  ⟨336675290033029248, 622849286561104128, 62712086324229466, 8759660715958445, -145233369293622688, -145233369293622686, 2308371980273714, 16526076475956105, 33⟩,
  ⟨622849286561104128, 871989001185545728, 580934853394021299, 81145318423899719, -1345372655317206292, -1345372655317206278, 72385657707941274, 518222767069791833, 4⟩,
  ⟨871989001185545728, 1395182401896873216, 580934853394021299, 81145318423899719, -1345372655317206303, -1345372655317206291, 72385657707941274, 518222767069791833, 7⟩,
  ⟨1395182401896873216, 2232291843034997248, 580934853394021299, 81145318423899719, -1345372655317206309, -1345372655317206302, 72385657707941274, 518222767069791833, 11⟩
]
private lemma cert3_1 : cover params3 2232291843034997247 6030345537 rows3_1 = true := by decide +kernel
private def rows3_2 : List Row := [
  ⟨2232291843034997248, 4129739909614745088, 580934853394021299, 81145318423899719, -1345372655317206311, -1345372655317206308, 72385657707941274, 518222767069791833, 24⟩,
  ⟨4129739909614745088, 5781635873460642816, 580934853394021299, 81145318423899719, -1345372655317206311, -1345372655317206308, 72385657707941274, 518222767069791833, 21⟩,
  ⟨5781635873460642816, 9250617397537028096, 3422897034039898328, 478112249827439869, -7927002562609615232, -7927002562609615223, 396966931403540150, 2841962180645877029, 8⟩,
  ⟨9250617397537028096, 17113642185443502080, 3422897034039898328, 478112249827439869, -7927002562609615235, -7927002562609615231, 396966931403540150, 2841962180645877029, 17⟩,
  ⟨17113642185443502080, 27381827496709603328, 9687756248725673685, 1353191431058419888, -22435635032511639423, -22435635032511639415, 875079181230980019, 6264859214685775357, 8⟩,
  ⟨27381827496709603328, 50656380868912766976, 9687756248725673685, 1353191431058419888, -22435635032511639426, -22435635032511639422, 875079181230980019, 6264859214685775357, 18⟩,
  ⟨50656380868912766976, 70918933216477872128, 25640371712137122727, 3581462043347819795, -59379902534925303068, -59379902534925303060, 2228270612289399907, 15952615463411449042, 6⟩,
  ⟨70918933216477872128, 113470293146364608512, 25640371712137122727, 3581462043347819795, -59379902534925303074, -59379902534925303067, 2228270612289399907, 15952615463411449042, 12⟩,
  ⟨113470293146364608512, 181552469034183393280, 25640371712137122727, 3581462043347819795, -59379902534925303077, -59379902534925303073, 2228270612289399907, 15952615463411449042, 20⟩,
  ⟨181552469034183393280, 290483950454693429248, 25640371712137122727, 3581462043347819795, -59379902534925303079, -59379902534925303076, 2228270612289399907, 15952615463411449042, 31⟩,
  ⟨290483950454693429248, 406677530636570787840, 25640371712137122727, 3581462043347819795, -59379902534925303079, -59379902534925303077, 2228270612289399907, 15952615463411449042, 33⟩,
  ⟨406677530636570787840, 569348542891199037440, 528760049706153903582, 73857511479245795807, -1224542318200919725320, -1224542318200919725300, 70276049435897976012, 503119677994016780855, 3⟩,
  ⟨569348542891199037440, 910957668625918459904, 528760049706153903582, 73857511479245795807, -1224542318200919725336, -1224542318200919725319, 70276049435897976012, 503119677994016780855, 5⟩,
  ⟨910957668625918459904, 1457532269801469640704, 528760049706153903582, 73857511479245795807, -1224542318200919725345, -1224542318200919725335, 70276049435897976012, 503119677994016780855, 8⟩,
  ⟨1457532269801469640704, 2332051631682351529984, 528760049706153903582, 73857511479245795807, -1224542318200919725350, -1224542318200919725344, 70276049435897976012, 503119677994016780855, 12⟩,
  ⟨2332051631682351529984, 4314295518612350304256, 528760049706153903582, 73857511479245795807, -1224542318200919725351, -1224542318200919725348, 70276049435897976012, 503119677994016780855, 27⟩,
  ⟨4314295518612350304256, 6902872829779760906240, 2618159876818632395183, 365706095352881159240, -6063331688469673323728, -6063331688469673323717, 291848583873635363433, 2089399827112478491601, 8⟩,
  ⟨6902872829779760906240, 11044596527647617449984, 2618159876818632395183, 365706095352881159240, -6063331688469673323734, -6063331688469673323727, 291848583873635363433, 2089399827112478491601, 12⟩,
  ⟨11044596527647617449984, 20432503576148093960192, 2618159876818632395183, 365706095352881159240, -6063331688469673323737, -6063331688469673323733, 291848583873635363433, 2089399827112478491601, 26⟩,
  ⟨20432503576148093960192, 32692005721836951175168, 2618159876818632395183, 365706095352881159240, -6063331688469673323737, -6063331688469673323735, 291848583873635363433, 2089399827112478491601, 34⟩,
  ⟨32692005721836951175168, 52307209154939125235712, 25652838718480170048248, 3583203442049565796593, -59408774566495813512086, -59408774566495813512075, 3217497346696684637353, 23034678841661537653065, 6⟩,
  ⟨52307209154939125235712, 83691534647902597021696, 25652838718480170048248, 3583203442049565796593, -59408774566495813512088, -59408774566495813512085, 3217497346696684637353, 23034678841661537653065, 9⟩,
  ⟨83691534647902597021696, 133906455436644161945600, 48687517560141707701313, 6800700788746250433946, -112754217444521953700456, -112754217444521953700451, 3217497346696684637353, 23034678841661537653065, 8⟩,
  ⟨133906455436644161945600, 214250328698630659112960, 71722196401803245354378, 10018198135442935071299, -166099660322548093888830, -166099660322548093888827, 3217497346696684637353, 23034678841661537653065, 9⟩,
  ⟨214250328698630659112960, 396363108092466719358976, 94756875243464783007443, 13235695482139619708652, -219445103200574234077213, -219445103200574234077209, 3217497346696684637353, 23034678841661537653065, 14⟩,
  ⟨396363108092466719358976, 634180972947946724130816, 212548429328591103667951, 29688888310975924054657, -492235649279174608342821, -492235649279174608342817, 16453192828836304346005, 117791554085126320660508, 9⟩,
  ⟨634180972947946724130816, 1014689556716714865983488, 330339983413717424328459, 46142081139812228400662, -765026195357774982608438, -765026195357774982608435, 16453192828836304346005, 117791554085126320660508, 9⟩,
  ⟨1014689556716714865983488, 1877175679925922689974272, 448131537498843744988967, 62595273968648532746667, -1037816741436375356874065, -1037816741436375356874060, 16453192828836304346005, 117791554085126320660508, 14⟩,
  ⟨1877175679925922689974272, 3003481087881476518707200, 1014054629082813810638442, 141643740766133369839339, -2348424028951351088013774, -2348424028951351088013766, 79048466797484837092672, 565923091583970065649475, 8⟩,
  ⟨3003481087881476518707200, 4805569740610362429931520, 1014054629082813810638442, 141643740766133369839339, -2348424028951351088013775, -2348424028951351088013773, 79048466797484837092672, 565923091583970065649475, 13⟩,
  ⟨4805569740610362429931520, 6727797636854507401904128, 1014054629082813810638442, 141643740766133369839339, -2348424028951351088013775, -2348424028951351088013771, 79048466797484837092672, 565923091583970065649475, 14⟩,
  ⟨6727797636854507401904128, 10764476218967212702040064, 2594032349749597686926359, 362335948329751576771350, -6007455345417677907167289, -6007455345417677907167283, 220692207563618206932011, 1579977720666783876287917, 12⟩,
  ⟨10764476218967212702040064, 19914281005089345002012672, 2594032349749597686926359, 362335948329751576771350, -6007455345417677907167292, -6007455345417677907167288, 220692207563618206932011, 1579977720666783876287917, 26⟩,
  ⟨19914281005089345002012672, 31862849608142955439194112, 2594032349749597686926359, 362335948329751576771350, -6007455345417677907167291, -6007455345417677907167288, 220692207563618206932011, 1579977720666783876287917, 33⟩,
  ⟨31862849608142955439194112, 50980559373028732138684416, 19738204168913967684772430, 2757043845871879244331461, -45711218734390072169324617, -45711218734390072169324606, 2394707897542127667560111, 17144171819164369997846071, 7⟩,
  ⟨50980559373028732138684416, 94314034840103160469520384, 19738204168913967684772430, 2757043845871879244331461, -45711218734390072169324621, -45711218734390072169324616, 2394707897542127667560111, 17144171819164369997846071, 16⟩,
  ⟨94314034840103160469520384, 150902455744165063623180288, 76358784325906273052163361, 10665839435157765400554494, -176837419592142610770131220, -176837419592142610770131210, 7908795589285886156223033, 56620580156992305367390931, 6⟩,
  ⟨150902455744165063623180288, 211263438041831075328557056, 76358784325906273052163361, 10665839435157765400554494, -176837419592142610770131222, -176837419592142610770131219, 7908795589285886156223033, 56620580156992305367390931, 6⟩,
  ⟨211263438041831075328557056, 295768813258563477972189184, 132979364482898578419554292, 18574635024443651556777527, -307963620449895149370937832, -307963620449895149370937829, 7908795589285886156223033, 56620580156992305367390931, 5⟩,
  ⟨295768813258563477972189184, 473230101213701605987188736, 246220524796883189154336154, 34392226203015423869223593, -570216022165400226572551065, -570216022165400226572551059, 7908795589285886156223033, 56620580156992305367390931, 6⟩
]
private lemma cert3_2 : cover params3 473230101213701605987188735 2232291843034997248 rows3_2 = true := by decide +kernel
private def rows3_3 : List Row := [
  ⟨473230101213701605987188736, 757168161941922597067292672, 359461685110867799889118016, 50209817381587196181669659, -832468423880905303774164310, -832468423880905303774164304, 7908795589285886156223033, 56620580156992305367390931, 6⟩,
  ⟨757168161941922597067292672, 1211469059107076210283249664, 472702845424852410623899878, 66027408560158968494115725, -1094720825596410380975777570, -1094720825596410380975777561, 7908795589285886156223033, 56620580156992305367390931, 7⟩,
  ⟨1211469059107076210283249664, 2241217759348091030255697920, 472702845424852410623899878, 66027408560158968494115725, -1094720825596410380975777572, -1094720825596410380975777569, 7908795589285886156223033, 56620580156992305367390931, 16⟩,
  ⟨2241217759348091030255697920, 3585948414956945648409116672, 1002026271006697126615190687, 139963612709603823144454483, -2320567852050573300552361797, -2320567852050573300552361790, 73936204149444854650338758, 529323425581844715991290809, 10⟩,
  ⟨3585948414956945648409116672, 5737517463931112817552261120, 1002026271006697126615190687, 139963612709603823144454483, -2320567852050573300552361798, -2320567852050573300552361796, 73936204149444854650338758, 529323425581844715991290809, 16⟩,
  ⟨5737517463931112817552261120, 10614407308272560086861217792, 4537428509608633222452053557, 633790654987860147228156690, -10508118434656456121786031449, -10508118434656456121786031438, 493827042278256324083702207, 3535402238601936095836862870, 8⟩,
  ⟨10614407308272560086861217792, 16983051693236097018587250688, 8072830748210569318288916427, 1127617697266116471311858897, -18695669017262338943019701110, -18695669017262338943019701104, 493827042278256324083702207, 3535402238601936095836862870, 6⟩,
  ⟨16983051693236097018587250688, 27172882709177758748176809984, 15143635225414441509962642167, 2115271781822629119479263311, -35070770182474104585487040441, -35070770182474104585487040435, 493827042278256324083702207, 3535402238601936095836862870, 5⟩,
  ⟨27172882709177758748176809984, 38042035792848860488228929536, 22214439702618313701636367907, 3102925866379141767646667725, -51445871347685870227954379781, -51445871347685870227954379777, 493827042278256324083702207, 3535402238601936095836862870, 4⟩,
  ⟨38042035792848860488228929536, 53258850109988397646646083584, 29285244179822185893310093647, 4090579950935654415814072139, -67820972512897635870421719129, -67820972512897635870421719125, 493827042278256324083702207, 3535402238601936095836862870, 4⟩,
  ⟨53258850109988397646646083584, 74562390153983754946085912576, 32820646418424121989146956517, 4584406993213910739897774346, -76008523095503518691655388808, -76008523095503518691655388805, 493827042278256324083702207, 3535402238601936095836862870, 5⟩,
  ⟨74562390153983754946085912576, 104387346215577249887645859840, 39891450895627994180820682257, 5572061077770423388065178760, -92383624260715284334122728178, -92383624260715284334122728169, 493827042278256324083702207, 3535402238601936095836862870, 6⟩,
  ⟨104387346215577249887645859840, 167019753944923599820233375744, 39891450895627994180820682257, 5572061077770423388065178760, -92383624260715284334122728184, -92383624260715284334122728177, 493827042278256324083702207, 3535402238601936095836862870, 12⟩,
  ⟨167019753944923599820233375744, 308986544798108687814929416192, 39891450895627994180820682257, 5572061077770423388065178760, -92383624260715284334122728187, -92383624260715284334122728183, 493827042278256324083702207, 3535402238601936095836862870, 26⟩,
  ⟨308986544798108687814929416192, 494378471676973914577635901440, 39891450895627994180820682257, 5572061077770423388065178760, -92383624260715284334122728187, -92383624260715284334122728185, 493827042278256324083702207, 3535402238601936095836862870, 34⟩,
  ⟨494378471676973914577635901440, 791005554683158263324217442304, 442341362090509872084864367697, 61786498897752913592800668567, -1024407417450474010496583679810, -1024407417450474010496583679797, 56214437819982490204735489807, 402449911194881877904043685440, 5⟩,
  ⟨791005554683158263324217442304, 1463360276163842815297299939328, 442341362090509872084864367697, 61786498897752913592800668567, -1024407417450474010496583679814, -1024407417450474010496583679809, 56214437819982490204735489807, 402449911194881877904043685440, 11⟩,
  ⟨1463360276163842815297299939328, 2048704386629379885121224572928, 844791273285391749988908053137, 118000936717735403797536158374, -1956431210640232736659044631455, -1956431210640232736659044631453, 56214437819982490204735489807, 402449911194881877904043685440, 5⟩,
  ⟨2048704386629379885121224572928, 3790103115264352843769260802048, 1247241184480273627892951738577, 174215374537717894002271648181, -2888455003829991462821505583102, -2888455003829991462821505583096, 56214437819982490204735489807, 402449911194881877904043685440, 10⟩,
  ⟨3790103115264352843769260802048, 6064164984422964324850835914752, 2052141006870037383701039109457, 286644250177682874411742627795, -4752502590209508915146427486408, -4752502590209508915146427486404, 56214437819982490204735489807, 402449911194881877904043685440, 8⟩,
  ⟨6064164984422964324850835914752, 9702663975076743144941318832128, 2454590918064919261605082794897, 342858687997665364616478117602, -5684526383399267641308888438067, -5684526383399267641308888438062, 56214437819982490204735489807, 402449911194881877904043685440, 11⟩,
  ⟨9702663975076743144941318832128, 15524262360122789932626035605504, 2857040829259801139509126480337, 399073125817647854821213607409, -6616550176589026367471349389737, -6616550176589026367471349389734, 56214437819982490204735489807, 402449911194881877904043685440, 15⟩,
  ⟨15524262360122789932626035605504, 24838819776196466594361433391104, 8973572398974285296431423126451, 1253433815272926054668376312034, -20781674322956837828576509120904, -20781674322956837828576509120893, 854360689455278199847162704625, 6116531569714484156922296646114, 8⟩,
  ⟨24838819776196466594361433391104, 39742111641914349253138069848064, 8973572398974285296431423126451, 1253433815272926054668376312034, -20781674322956837828576509120909, -20781674322956837828576509120903, 854360689455278199847162704625, 6116531569714484156922296646114, 12⟩,
  ⟨39742111641914349253138069848064, 73522906537541545442765485113344, 8973572398974285296431423126451, 1253433815272926054668376312034, -20781674322956837828576509120910, -20781674322956837828576509120908, 854360689455278199847162704625, 6116531569714484156922296646114, 27⟩,
  ⟨73522906537541545442765485113344, 117636650460066479914184179974144, 59957965963560195935510835404820, 8374963581092834527857420576829, -138855170084108838432564214456679, -138855170084108838432564214456667, 7121529765819908473189044264795, 50984393564585910639079412278369, 6⟩,
  ⟨117636650460066479914184179974144, 217627803351123004054199391485952, 59957965963560195935510835404820, 8374963581092834527857420576829, -138855170084108838432564214456683, -138855170084108838432564214456678, 7121529765819908473189044264795, 50984393564585910639079412278369, 12⟩,
  ⟨217627803351123004054199391485952, 402611436199577597131945595109376, 110942359528146106574590247683189, 15496493346912743001046464841624, -256928665845260839036551919792473, -256928665845260839036551919792468, 7121529765819908473189044264795, 50984393564585910639079412278369, 12⟩,
  ⟨402611436199577597131945595109376, 644178297919324184234150567346176, 161926753092732017213669659961558, 22618023112732651474235509106419, -375002161606412839640539625128278, -375002161606412839640539625128272, 7121529765819908473189044264795, 50984393564585910639079412278369, 11⟩,
  ⟨644178297919324184234150567346176, 1191729851150749733627419145797632, 161926753092732017213669659961558, 22618023112732651474235509106419, -375002161606412839640539625128280, -375002161606412839640539625128277, 7121529765819908473189044264795, 50984393564585910639079412278369, 25⟩,
  ⟨1191729851150749733627419145797632, 1906767761841199631449945863618560, 860618159028245996707427712086159, 120211645329483165844366589796890, -1993084303793216198806685830977242, -1993084303793216198806685830977229, 97593622216750514370131080690471, 698691405935513979493758052124601, 6⟩,
  ⟨1906767761841199631449945863618560, 3050828418945919410319913381789696, 860618159028245996707427712086159, 120211645329483165844366589796890, -1993084303793216198806685830977249, -1993084303793216198806685830977241, 97593622216750514370131080690471, 698691405935513979493758052124601, 10⟩,
  ⟨3050828418945919410319913381789696, 5644032575049950793799689295626240, 860618159028245996707427712086159, 120211645329483165844366589796890, -1993084303793216198806685830977250, -1993084303793216198806685830977247, 97593622216750514370131080690471, 698691405935513979493758052124601, 22⟩,
  ⟨5644032575049950793799689295626240, 9030452120079921270079502873001984, 4141164042048497966323468900469237, 578440203534683177747597439878031, -9590419357359668154392889529758008, -9590419357359668154392889529757999, 458228558205200011903230850081141, 3280545883020251969616041188383078, 6⟩,
  ⟨9030452120079921270079502873001984, 14448723392127875876801611967758336, 7421709925068749935939510088852315, 1036668761739883189650828289959172, -17187754410926120109979093228538776, -17187754410926120109979093228538769, 458228558205200011903230850081141, 3280545883020251969616041188383078, 6⟩,
  ⟨14448723392127875876801611967758336, 20228212748979025766353654912122880, 10702255808089001905555551277235393, 1494897319945083201554059140040313, -24785089464492572065565296927319549, -24785089464492572065565296927319545, 458228558205200011903230850081141, 3280545883020251969616041188383078, 4⟩,
  ⟨20228212748979025766353654912122880, 28319497848570633767052107663278080, 13982801691109253875171592465618471, 1953125878150283213457289990121454, -32382424518059024021151500626100323, -32382424518059024021151500626100321, 458228558205200011903230850081141, 3280545883020251969616041188383078, 5⟩,
  ⟨28319497848570633767052107663278080, 52391071019855679386575426818146304, 20543893457149757814403674842384627, 2869582994560683237263751690283736, -47577094625191927932323908023661880, -47577094625191927932323908023661872, 458228558205200011903230850081141, 3280545883020251969616041188383078, 9⟩,
  ⟨52391071019855679386575426818146304, 83825713631769098086567127134765056, 33666076989230765692867839595916939, 4702497227381483284876675090608300, -77966434839457735754668722818785026, -77966434839457735754668722818785016, 458228558205200011903230850081141, 3280545883020251969616041188383078, 7⟩,
  ⟨83825713631769098086567127134765056, 155077570218772843450532833110523904, 33666076989230765692867839595916939, 4702497227381483284876675090608300, -77966434839457735754668722818785028, -77966434839457735754668722818785025, 458228558205200011903230850081141, 3280545883020251969616041188383078, 16⟩
]
private lemma cert3_3 : cover params3 155077570218772843450532833110523903 473230101213701605987188736 rows3_3 = true := by decide +kernel
private def rows3_4 : List Row := [
  ⟨155077570218772843450532833110523904, 248124112350036579035643050912120832, 70612699861481783355351720380216956, 9863223012968166581656581031297741, -163530204732481923464923649336350868, -163530204732481923464923649336350861, 5160725785586683296779905940689441, 36946622872251017662483880784300017, 10⟩,
  ⟨248124112350036579035643050912120832, 396998579760058541214424140427034624, 70612699861481783355351720380216956, 9863223012968166581656581031297741, -163530204732481923464923649336350869, -163530204732481923464923649336350867, 5160725785586683296779905940689441, 36946622872251017662483880784300017, 16⟩,
  ⟨396998579760058541214424140427034624, 555798011664081928185403278662565888, 70612699861481783355351720380216956, 9863223012968166581656581031297741, -163530204732481923464923649336350869, -163530204732481923464923649336350866, 5160725785586683296779905940689441, 36946622872251017662483880784300017, 17⟩,
  ⟨555798011664081928185403278662565888, 889276818662531144126226281730670592, 248784722456696367728539041924950885, 34750394824491183041749649034582664, -576154384090469958105025874526618485, -576154384090469958105025874526618476, 24887171811523016460093068003284923, 178172022595214584373187321544733929, 10⟩,
  ⟨889276818662531144126226281730670592, 1422842909860049771572381014898507776, 248784722456696367728539041924950885, 34750394824491183041749649034582664, -576154384090469958105025874526618489, -576154384090469958105025874526618484, 24887171811523016460093068003284923, 178172022595214584373187321544733929, 16⟩,
  ⟨1422842909860049771572381014898507776, 2564584558935181615756290400188761434, 248784722456696367728539041924950885, 34750394824491183041749649034582664, -576154384090469958105025874526618491, -576154384090469958105025874526618488, 24887171811523016460093068003284923, 178172022595214584373187321544733929, 33⟩
]
private lemma cert3_4 : cover params3 2564584558935181615756290400188761433 155077570218772843450532833110523904 rows3_4 = true := by decide +kernel

private lemma signs3 (u : ℤ) (hu : 1001 ≤ u) :
    0 ≤ D params3 u ∧ 0 ≤ C params3 u ∧ 0 ≤ C params3 u + 19*u*B params3 u ∧
    0 ≤ E params3 u ∧ 0 ≤ G params3 u := by
  simp only [D, B, C, E, G, params3]
  have hu2 : 1000000 ≤ u^2 := by nlinarith
  have hu3 : 1000000000 ≤ u^3 := by nlinarith
  have hu4 : 1000000000000 ≤ u^4 := by nlinarith
  refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have h0 : 0 ≤ u^6 := by positivity
  nlinarith

private lemma exclude3 (x u : ℤ) (hu : 1000 < u) (hx : u ≤ x) (hi : u ≤ 2564584558935181615756290400188761433)
    (root : F params3 u x 1 = 0) : False := by
  have ⟨hd, hc, hbc, he, hg⟩ := signs3 u (by omega)
  rcases le_or_gt u 6030345536 with h | h
  · exact sound params3 6030345536 1001 rows3_0 cert3_0 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 2232291843034997247 with h | h
  · exact sound params3 2232291843034997247 6030345537 rows3_1 cert3_1 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 473230101213701605987188735 with h | h
  · exact sound params3 473230101213701605987188735 2232291843034997248 rows3_2 cert3_2 u x (by omega) h (by omega) hx hd hc hbc he hg root
  rcases le_or_gt u 155077570218772843450532833110523903 with h | h
  · exact sound params3 155077570218772843450532833110523903 473230101213701605987188736 rows3_3 cert3_3 u x (by omega) h (by omega) hx hd hc hbc he hg root
  exact sound params3 2564584558935181615756290400188761433 155077570218772843450532833110523904 rows3_4 cert3_4 u x (by omega) (by omega) (by omega) hx hd hc hbc he hg root
private def cf3_0 : List ℤ := [44280, 16080, 18720, 1200, 360]
private def cf3_1 : List ℤ := [-51621, -6341, -11434, -378, -113, -1]
private def cf3_2 : List ℤ := [23693, 178, 2484, 22, 7]
private def cf3_3 : List ℤ := [-5458, 188, -234]
private def cf3_4 : List ℤ := [666, -26, 8]
private def cf3_5 : List ℤ := [-41, 1]
private def cf3_6 : List ℤ := [1]
private def cq3_0 : List ℤ := [2814375912575340809207231000048, -2496843816251651703891485330501, 8762699946272033336729322909, 178856655431275438612702550376, -16700925514381000704000000000, -7511882194979389440000000000]
private def cq3_1 : List ℤ := [-16847305982432519008570689792736, 12087894417390630364959359511088, -467484962901028463579082726984, -368722981764840377548800000000, 24031755740200638873600000000, -2334733350640150118400000000, -20866339430498304000000000]
private def cq3_2 : List ℤ := [37613670612531184173116211169476, 1140994778756860159740021061316, -1746194459313835553587200000000, 19611821400119267328000000000, 6512751923480920719360000000, -496116981573785026560000000, -12841875670883696640000000, -57962053973606400000000]
private def cq3_3 : List ℤ := [-3709498531834791848080041188111, 143510625730415360360448000000, -173964227147170916327424000000, 8734256128558800580608000000, 1535193583207477235712000000, -87246438365972422656000000, -4878015508021690368000000, -53328835898118144000000, -161005705482240000000]
private def cq3_4 : List ℤ := [-65421665397579846177792000000, 26144110181961760973414400000, -17296119943359812243251200000, 1856893904635672217088000000, 357733765820650669056000000, -12691005761921853542400000, -1475593486303660646400000, -28650855917329920000000, -197182763701862400000, -447238070784000000]
private def cq3_5 : List ℤ := [-5620261794517108989250560000, 4208427447060967740334080000, -1615035694673472941721600000, 360895613935134383930880000, 82864633263368099904000000, -1212029338084538135040000, -389178390403951234560000, -11775979900344890880000, -136473615688619520000, -683971867031040000, -1242327974400000]
private def cq3_6 : List ℤ := [-265747008415537426785408000, 680759545536792242672256000, -111885863816925724790016000, 72610721851521993629760000, 19042366127893017015168000, 93300242632050460032000, -93166648039861861248000, -4105358756152157952000, -70397436148662528000, -578618674919424000, -2278371763584000, -3450911040000]
private def cq3_7 : List ℤ := [51585731381036828714832000, 119196483465619712153491200, 4969678980162015563414400, 15600475177930335032337600, 4352577183046381461566400, 100524774268980846547200, -20589896253554246476800, -1278730864514742768000, -30163561674153120000, -358323410542118400, -2276798092041600, -7380060206400, -9585864000]
private def cq3_8 : List ℤ := [24446052554391317033394480, 23462422217368391558812080, 5158951903505023326622320, 3549666734818444180636920, 994138647326042133578880, 39748739580173137725240, -4205458913162887553760, -366601944798084383760, -11358573183553272720, -181549441622242080, -1643978111068560, -8504469842280, -23420305440, -26627400]
private def cq3_9 : List ℤ := [7122108192213657883155090, 5166309433425959831217352, 1782577351914433686092152, 838576983529222460134715, 227847229628844814157079, 12637116754409791874233, -780120367166927198833, -98502269069258903042, -3887697365860927432, -79812607907492630, -960251044038954, -7011710719369, -30568728785, -73167899, -73965]
private def cg3_0 : List ℤ := [124620565408836091031696188682125440, -65305079509411657236262695953812440, 12923880871704746185934654624853000, -35302988227507580207974851743895120, 317498529577471452427530698318640, 1858671029893474181709412211549160, -215649832826292457037614383301560, -96275149352012213261027081864640, -15026591819152427581440000000000, -2704277590192580198400000000000]
private def cg3_1 : List ℤ := [-891279607885163609611596615475827888, 375390901581628483437983059758269513, -158507886796214191930153470284301880, 200421158888328634385942259007786265, -4922236563792171740439903159371608, -4104144428305650571000419882101341, -26864100794801352408414273914584, -75959659510977831687516117515397, 10006973568961108450795297449624]
private def cg3_2 : List ℤ := [2601889125338677448719560332459359600, 79533880141326109184514380036560239, 792022504840322242147344798901500471, -72462133648218880082708906998540778, -13774950593140789846354642121884282, 2022997105398571664024512700837979, -609331547824772720428156849993261, 47481077873075182788408800579616]
private def cg3_3 : List ℤ := [-2520435970051726724240134580646631708, -53145124525799881982608738621680974, -473955732621203863000582077226228474, -933303507428602880312219098091106, 10225651289649687613567117313728314, -615787636249603902655859771302200, 142977976509552637986883839849796]
private def cg3_4 : List ℤ := [1173598820600632166742340408384657855, -20930821349250267812982837296929019, 110036909359381134951635114069868050, 3639063050846329999376384802386564, -2049010454725476870010967389820421, 84856373950404750381520081020331]
private def cg3_5 : List ℤ := [-301391991517445321452814486270678075, 11338708725652386715100787765461335, -11764170284920848773603634314768990, -593842493320151646695809897138605, 129755899536881437443032654817727]
private def cg3_6 : List ℤ := [44719022274189639576662486391603078, -1761614439731192960893005510492633, 538353918104844427534796575619907, 32337989818555288945030004633920]
private def cg3_7 : List ℤ := [-3789620893748714735487985253775178, 111312988229623810360355046665494, -6250706090874039001715953090556]
private def cg3_8 : List ℤ := [168930890434542470383641677520427, -2331910219830303063093297669195]
private def cg3_9 : List ℤ := [-3044199428298517289010919774991]
private lemma rungeCert3 :
    checkRunge10 7159 7160 1000 2564584558935181615756290400188761446
      cf3_0 cf3_1 cf3_2 cf3_3 cf3_4 cf3_5 cf3_6
      cq3_0 cq3_1 cq3_2 cq3_3 cq3_4 cq3_5 cq3_6 cq3_7 cq3_8 cq3_9
      cg3_0 cg3_1 cg3_2 cg3_3 cg3_4 cg3_5 cg3_6 cg3_7 cg3_8 cg3_9 = true := by
  decide +kernel

private lemma cutoff3 (x y : ℤ) (_hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (root : F params3 y x 1 = 0) :
    y ≤ 2564584558935181615756290400188761433 := by
  by_contra! hlarge
  let u : ℤ := 1*y + 13
  have hu : 2564584558935181615756290400188761446 < u := by dsimp only [u]; omega
  have ⟨hd, hc, hbc, he, hg_s⟩ := signs3 y (by omega)
  have hF_lo : 0 < F params3 y (7159*u) 1000 := by
    have heq : F params3 y (7159*u) 1000 =
        524933141587201*y^6 + (-300923414581946791322)*y^5 + (-18625114003862381030465)*y^4 + (-460072193335251594638060)*y^3 + (-5667524525994261912053585)*y^2 + (-34801936381720308173159642)*y + (-85173502604955013289117391) := by
      simp only [F, D, A, B, C, E, G, params3, u]; ring
    rw [heq]
    exact poly6_pos y 1000000 (524933141587201) (-300923414581946791322) (-18625114003862381030465) (-460072193335251594638060) (-5667524525994261912053585) (-34801936381720308173159642) (-85173502604955013289117391)
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hF_hi : F params3 y (7160*u) 1000 < 0 := by
    have heq : -F params3 y (7160*u) 1000 =
        2221078937600000*y^6 + (301303474244812800000)*y^5 + (18642350653884416000000)*y^4 + (460446837091974144000000)*y^3 + (5671830885701679104000000)*y^2 + (34827276043990391500800000)*y + (85233798812739270758400000) := by
      simp only [F, D, A, B, C, E, G, params3, u]; ring
    have hpos : 0 < -F params3 y (7160*u) 1000 := by
      rw [heq]
      exact poly6_pos y 1000000 (2221078937600000) (301303474244812800000) (18642350653884416000000) (460446837091974144000000) (5671830885701679104000000) (34827276043990391500800000) (85233798812739270758400000)
        (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  have hlo : 7159*u ≤ 1000*x := by
    have h := (locate params3 y x 1000 (7159*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).1 hF_lo
    omega
  have hhi : 1000*x ≤ 7160*u := by
    have h := (locate params3 y x 1000 (7160*u) (by omega) (by omega) (by decide)
      (by dsimp only [u]; omega) (by dsimp only [u]; omega) hd hc hbc he hg_s root).2 hF_hi
    omega
  have hf : evalPoly x cf3_0 + evalPoly x cf3_1*u + evalPoly x cf3_2*u^2 +
      evalPoly x cf3_3*u^3 + evalPoly x cf3_4*u^4 + evalPoly x cf3_5*u^5 +
      evalPoly x cf3_6*u^6 = 0 := by
    simp only [cf3_0, cf3_1, cf3_2, cf3_3, cf3_4, cf3_5, cf3_6, evalPoly, u]
    simp only [F, D, A, B, C, E, G, params3] at root
    linear_combination (1 : ℤ) * root
  exact runge10_contradiction x u 7159 7160 1000 2564584558935181615756290400188761446
    cf3_0 cf3_1 cf3_2 cf3_3 cf3_4 cf3_5 cf3_6
    cq3_0 cq3_1 cq3_2 cq3_3 cq3_4 cq3_5 cq3_6 cq3_7 cq3_8 cq3_9
    cg3_0 cg3_1 cg3_2 cg3_3 cg3_4 cg3_5 cg3_6 cg3_7 cg3_8 cg3_9
    (by omega) hu hlo hhi hf rungeCert3

private lemma noRoot1 (x y : ℤ) (hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (eq : -2*x^5*y - 17*x^5 + 5*x^4*y^2 + 30*x^4*y - 50*x^4 - 10*x^3*y^2 - 260*x^3*y - 1300*x^3 + 10*x^2*y^4 + 220*x^2*y^3 + 1560*x^2*y^2 + 3440*x^2*y - 760*x^2 + 2*x*y^5 + 75*x*y^4 + 980*x*y^3 + 5380*x*y^2 + 10800*x*y + 1632*x + y^6 + 38*y^5 + 570*y^4 + 4240*y^3 + 15944*y^2 + 26592*y + 11520 = 0) : False := by
  have root : F params1 y x 1 = 0 := by
    simp only [F, D, A, B, C, E, G, params1]
    linear_combination eq
  have high := cutoff1 x y hy hx hb root
  exact exclude1 x y hy (by omega) high root

private lemma noRoot2 (x y : ℤ) (hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (eq : -3*x^5*y - 31*x^5 + 13*x^4*y^2 + 105*x^4*y + 8*x^4 + 2*x^3*y^3 + 58*x^3*y^2 + 172*x^3*y - 1172*x^3 + 18*x^2*y^4 + 434*x^2*y^3 + 3596*x^2*y^2 + 11044*x^2*y + 6688*x^2 + x*y^5 + 69*x*y^4 + 1268*x*y^3 + 9332*x*y^2 + 27360*x*y + 20544*x + y^6 + 37*y^5 + 556*y^4 + 4316*y^3 + 17920*y^2 + 35904*y + 23040 = 0) : False := by
  have root : F params2 y x 1 = 0 := by
    simp only [F, D, A, B, C, E, G, params2]
    linear_combination eq
  have high := cutoff2 x y hy hx hb root
  exact exclude2 x y hy (by omega) high root

private lemma noRoot3 (x y : ℤ) (hy : 1000 < y) (hx : 3*y+2 < x) (hb : x < 18*(y+6))
    (eq : -x^5*y - 13*x^5 + 7*x^4*y^2 + 69*x^4*y + 74*x^4 + 22*x^3*y^2 + 194*x^3*y + 4*x^3 + 8*x^2*y^4 + 182*x^2*y^3 + 1470*x^2*y^2 + 4816*x^2*y + 4264*x^2 + x*y^5 + 39*x*y^4 + 526*x*y^3 + 3116*x*y^2 + 7920*x*y + 5472*x + y^6 + 37*y^5 + 536*y^4 + 3824*y^3 + 13800*y^2 + 22752*y + 11520 = 0) : False := by
  have root : F params3 y x 1 = 0 := by
    simp only [F, D, A, B, C, E, G, params3]
    linear_combination eq
  have high := cutoff3 x y hy hx hb root
  exact exclude3 x y hy (by omega) high root

end OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H3

open OMA.P_oeis_a394957_R1_H2_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a394957_R1_H2_R2_H1_R1.H3 := by
  intro n t d a b ht hn hupper _ hd hd' ha hab hs x y eq
  have hy : 1000 < y := by unfold y; omega
  have hx : 3*y+2 < x := by unfold y x; omega
  have hb : x < 18*(y+6) := by unfold y x; omega
  exfalso
  have choices : (d = 5 ∧ a = 1 ∧ b = 1) ∨
      (d = 5 ∧ a = 1 ∧ b = 2) ∨
      (d = 5 ∧ a = 1 ∧ b = 3) ∨
      (d = 5 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 1) ∨
      (d = 6 ∧ a = 1 ∧ b = 2) ∨
      (d = 6 ∧ a = 1 ∧ b = 3) ∨
      (d = 6 ∧ a = 1 ∧ b = 4) ∨
      (d = 6 ∧ a = 2 ∧ b = 2) ∨
      (d = 6 ∧ a = 2 ∧ b = 3) := by omega
  rcases choices with ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact noRoot1 x y hy hx hb eq
  · exact noRoot2 x y hy hx hb eq
  · exact noRoot3 x y hy hx hb eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
  · exact (by decide : (1 : ℤ) ≠ 0) eq
