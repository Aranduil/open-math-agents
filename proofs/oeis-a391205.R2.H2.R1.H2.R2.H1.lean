import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R2

/-!
# A391205, four nonzero digits and initial digit one

The three gaps are unbounded. Cover their positive octant by translated
cones. On each cone a certificate selects a digit position affine in the
new nonnegative coordinates. Charge the coefficient of a monomial whose
position drops relative to this digit as a possible loss. Terms above
the digit have to vanish modulo the full moving decimal modulus.
Only one scalar loss needs to be compared with the unused low digits.

Credit to @YizhiJiao for the decimal digit method of R2 and @artifint-eu
for the four-digit reduction and shear certificates for the sibling H3
in PR #384573. The loss test here compares directly with the full power
at the vertex. All certificates are checked by kernel reduction.
-/

namespace SevenGap

structure Slope where
  x : ℕ
  y : ℕ
  z : ℕ

def dot (r t : Slope) := r.x*t.x + r.y*t.y + r.z*t.z
def before (u v : Slope) : Bool :=
  u.x ≤ v.x && u.y ≤ v.y && u.z ≤ v.z

structure Piece where
  c : ℕ
  v : Slope

def val (p : Piece) (t : Slope) := p.c * 10 ^ dot p.v t

structure Form where
  a : Piece
  b : Piece
  c : Piece
  d : ℕ

def atPoint (q : Form) (t : Slope) := val q.a t + val q.b t + val q.c t + q.d
def origin : Slope := ⟨0,0,0⟩
def initial (q : Form) := q.a.c + q.b.c + q.c.c + q.d

def mon (q : Form) (w i j l m : ℕ) : Piece :=
  ⟨w * q.a.c^i * q.b.c^j * q.c.c^l * q.d^m,
   ⟨i*q.a.v.x+j*q.b.v.x+l*q.c.v.x, i*q.a.v.y+j*q.b.v.y+l*q.c.v.y,
    i*q.a.v.z+j*q.b.v.z+l*q.c.v.z⟩⟩

def amount (t : Slope) : List Piece → ℕ
  | [] => 0
  | p :: ps => val p t + amount t ps

def loss (r : Slope) (u : ℕ) (p : Piece) : ℕ :=
  if before r p.v then
    if before p.v r || p.c % (10*u) == 0 then 0 else u
  else if before p.v r then p.c else u

def cost (r : Slope) (u : ℕ) : List Piece → ℕ
  | [] => 0
  | p :: ps => loss r u p + cost r u ps

def poly (q : Form) : ℕ → List Piece
  | 2 => [mon q 1 0 0 0 2,
          mon q 2 0 0 1 1,
          mon q 1 0 0 2 0,
          mon q 2 0 1 0 1,
          mon q 2 0 1 1 0,
          mon q 1 0 2 0 0,
          mon q 2 1 0 0 1,
          mon q 2 1 0 1 0,
          mon q 2 1 1 0 0,
          mon q 1 2 0 0 0]
  | 3 => [mon q 1 0 0 0 3,
          mon q 3 0 0 1 2,
          mon q 3 0 0 2 1,
          mon q 1 0 0 3 0,
          mon q 3 0 1 0 2,
          mon q 6 0 1 1 1,
          mon q 3 0 1 2 0,
          mon q 3 0 2 0 1,
          mon q 3 0 2 1 0,
          mon q 1 0 3 0 0,
          mon q 3 1 0 0 2,
          mon q 6 1 0 1 1,
          mon q 3 1 0 2 0,
          mon q 6 1 1 0 1,
          mon q 6 1 1 1 0,
          mon q 3 1 2 0 0,
          mon q 3 2 0 0 1,
          mon q 3 2 0 1 0,
          mon q 3 2 1 0 0,
          mon q 1 3 0 0 0]
  | 4 => [mon q 1 0 0 0 4,
          mon q 4 0 0 1 3,
          mon q 6 0 0 2 2,
          mon q 4 0 0 3 1,
          mon q 1 0 0 4 0,
          mon q 4 0 1 0 3,
          mon q 12 0 1 1 2,
          mon q 12 0 1 2 1,
          mon q 4 0 1 3 0,
          mon q 6 0 2 0 2,
          mon q 12 0 2 1 1,
          mon q 6 0 2 2 0,
          mon q 4 0 3 0 1,
          mon q 4 0 3 1 0,
          mon q 1 0 4 0 0,
          mon q 4 1 0 0 3,
          mon q 12 1 0 1 2,
          mon q 12 1 0 2 1,
          mon q 4 1 0 3 0,
          mon q 12 1 1 0 2,
          mon q 24 1 1 1 1,
          mon q 12 1 1 2 0,
          mon q 12 1 2 0 1,
          mon q 12 1 2 1 0,
          mon q 4 1 3 0 0,
          mon q 6 2 0 0 2,
          mon q 12 2 0 1 1,
          mon q 6 2 0 2 0,
          mon q 12 2 1 0 1,
          mon q 12 2 1 1 0,
          mon q 6 2 2 0 0,
          mon q 4 3 0 0 1,
          mon q 4 3 0 1 0,
          mon q 4 3 1 0 0,
          mon q 1 4 0 0 0]
  | 5 => [mon q 1 0 0 0 5,
          mon q 5 0 0 1 4,
          mon q 10 0 0 2 3,
          mon q 10 0 0 3 2,
          mon q 5 0 0 4 1,
          mon q 1 0 0 5 0,
          mon q 5 0 1 0 4,
          mon q 20 0 1 1 3,
          mon q 30 0 1 2 2,
          mon q 20 0 1 3 1,
          mon q 5 0 1 4 0,
          mon q 10 0 2 0 3,
          mon q 30 0 2 1 2,
          mon q 30 0 2 2 1,
          mon q 10 0 2 3 0,
          mon q 10 0 3 0 2,
          mon q 20 0 3 1 1,
          mon q 10 0 3 2 0,
          mon q 5 0 4 0 1,
          mon q 5 0 4 1 0,
          mon q 1 0 5 0 0,
          mon q 5 1 0 0 4,
          mon q 20 1 0 1 3,
          mon q 30 1 0 2 2,
          mon q 20 1 0 3 1,
          mon q 5 1 0 4 0,
          mon q 20 1 1 0 3,
          mon q 60 1 1 1 2,
          mon q 60 1 1 2 1,
          mon q 20 1 1 3 0,
          mon q 30 1 2 0 2,
          mon q 60 1 2 1 1,
          mon q 30 1 2 2 0,
          mon q 20 1 3 0 1,
          mon q 20 1 3 1 0,
          mon q 5 1 4 0 0,
          mon q 10 2 0 0 3,
          mon q 30 2 0 1 2,
          mon q 30 2 0 2 1,
          mon q 10 2 0 3 0,
          mon q 30 2 1 0 2,
          mon q 60 2 1 1 1,
          mon q 30 2 1 2 0,
          mon q 30 2 2 0 1,
          mon q 30 2 2 1 0,
          mon q 10 2 3 0 0,
          mon q 10 3 0 0 2,
          mon q 20 3 0 1 1,
          mon q 10 3 0 2 0,
          mon q 20 3 1 0 1,
          mon q 20 3 1 1 0,
          mon q 10 3 2 0 0,
          mon q 5 4 0 0 1,
          mon q 5 4 0 1 0,
          mon q 5 4 1 0 0,
          mon q 1 5 0 0 0]
  | 6 => [mon q 1 0 0 0 6,
          mon q 6 0 0 1 5,
          mon q 15 0 0 2 4,
          mon q 20 0 0 3 3,
          mon q 15 0 0 4 2,
          mon q 6 0 0 5 1,
          mon q 1 0 0 6 0,
          mon q 6 0 1 0 5,
          mon q 30 0 1 1 4,
          mon q 60 0 1 2 3,
          mon q 60 0 1 3 2,
          mon q 30 0 1 4 1,
          mon q 6 0 1 5 0,
          mon q 15 0 2 0 4,
          mon q 60 0 2 1 3,
          mon q 90 0 2 2 2,
          mon q 60 0 2 3 1,
          mon q 15 0 2 4 0,
          mon q 20 0 3 0 3,
          mon q 60 0 3 1 2,
          mon q 60 0 3 2 1,
          mon q 20 0 3 3 0,
          mon q 15 0 4 0 2,
          mon q 30 0 4 1 1,
          mon q 15 0 4 2 0,
          mon q 6 0 5 0 1,
          mon q 6 0 5 1 0,
          mon q 1 0 6 0 0,
          mon q 6 1 0 0 5,
          mon q 30 1 0 1 4,
          mon q 60 1 0 2 3,
          mon q 60 1 0 3 2,
          mon q 30 1 0 4 1,
          mon q 6 1 0 5 0,
          mon q 30 1 1 0 4,
          mon q 120 1 1 1 3,
          mon q 180 1 1 2 2,
          mon q 120 1 1 3 1,
          mon q 30 1 1 4 0,
          mon q 60 1 2 0 3,
          mon q 180 1 2 1 2,
          mon q 180 1 2 2 1,
          mon q 60 1 2 3 0,
          mon q 60 1 3 0 2,
          mon q 120 1 3 1 1,
          mon q 60 1 3 2 0,
          mon q 30 1 4 0 1,
          mon q 30 1 4 1 0,
          mon q 6 1 5 0 0,
          mon q 15 2 0 0 4,
          mon q 60 2 0 1 3,
          mon q 90 2 0 2 2,
          mon q 60 2 0 3 1,
          mon q 15 2 0 4 0,
          mon q 60 2 1 0 3,
          mon q 180 2 1 1 2,
          mon q 180 2 1 2 1,
          mon q 60 2 1 3 0,
          mon q 90 2 2 0 2,
          mon q 180 2 2 1 1,
          mon q 90 2 2 2 0,
          mon q 60 2 3 0 1,
          mon q 60 2 3 1 0,
          mon q 15 2 4 0 0,
          mon q 20 3 0 0 3,
          mon q 60 3 0 1 2,
          mon q 60 3 0 2 1,
          mon q 20 3 0 3 0,
          mon q 60 3 1 0 2,
          mon q 120 3 1 1 1,
          mon q 60 3 1 2 0,
          mon q 60 3 2 0 1,
          mon q 60 3 2 1 0,
          mon q 20 3 3 0 0,
          mon q 15 4 0 0 2,
          mon q 30 4 0 1 1,
          mon q 15 4 0 2 0,
          mon q 30 4 1 0 1,
          mon q 30 4 1 1 0,
          mon q 15 4 2 0 0,
          mon q 6 5 0 0 1,
          mon q 6 5 0 1 0,
          mon q 6 5 1 0 0,
          mon q 1 6 0 0 0]
  | 7 => [mon q 1 0 0 0 7,
          mon q 7 0 0 1 6,
          mon q 21 0 0 2 5,
          mon q 35 0 0 3 4,
          mon q 35 0 0 4 3,
          mon q 21 0 0 5 2,
          mon q 7 0 0 6 1,
          mon q 1 0 0 7 0,
          mon q 7 0 1 0 6,
          mon q 42 0 1 1 5,
          mon q 105 0 1 2 4,
          mon q 140 0 1 3 3,
          mon q 105 0 1 4 2,
          mon q 42 0 1 5 1,
          mon q 7 0 1 6 0,
          mon q 21 0 2 0 5,
          mon q 105 0 2 1 4,
          mon q 210 0 2 2 3,
          mon q 210 0 2 3 2,
          mon q 105 0 2 4 1,
          mon q 21 0 2 5 0,
          mon q 35 0 3 0 4,
          mon q 140 0 3 1 3,
          mon q 210 0 3 2 2,
          mon q 140 0 3 3 1,
          mon q 35 0 3 4 0,
          mon q 35 0 4 0 3,
          mon q 105 0 4 1 2,
          mon q 105 0 4 2 1,
          mon q 35 0 4 3 0,
          mon q 21 0 5 0 2,
          mon q 42 0 5 1 1,
          mon q 21 0 5 2 0,
          mon q 7 0 6 0 1,
          mon q 7 0 6 1 0,
          mon q 1 0 7 0 0,
          mon q 7 1 0 0 6,
          mon q 42 1 0 1 5,
          mon q 105 1 0 2 4,
          mon q 140 1 0 3 3,
          mon q 105 1 0 4 2,
          mon q 42 1 0 5 1,
          mon q 7 1 0 6 0,
          mon q 42 1 1 0 5,
          mon q 210 1 1 1 4,
          mon q 420 1 1 2 3,
          mon q 420 1 1 3 2,
          mon q 210 1 1 4 1,
          mon q 42 1 1 5 0,
          mon q 105 1 2 0 4,
          mon q 420 1 2 1 3,
          mon q 630 1 2 2 2,
          mon q 420 1 2 3 1,
          mon q 105 1 2 4 0,
          mon q 140 1 3 0 3,
          mon q 420 1 3 1 2,
          mon q 420 1 3 2 1,
          mon q 140 1 3 3 0,
          mon q 105 1 4 0 2,
          mon q 210 1 4 1 1,
          mon q 105 1 4 2 0,
          mon q 42 1 5 0 1,
          mon q 42 1 5 1 0,
          mon q 7 1 6 0 0,
          mon q 21 2 0 0 5,
          mon q 105 2 0 1 4,
          mon q 210 2 0 2 3,
          mon q 210 2 0 3 2,
          mon q 105 2 0 4 1,
          mon q 21 2 0 5 0,
          mon q 105 2 1 0 4,
          mon q 420 2 1 1 3,
          mon q 630 2 1 2 2,
          mon q 420 2 1 3 1,
          mon q 105 2 1 4 0,
          mon q 210 2 2 0 3,
          mon q 630 2 2 1 2,
          mon q 630 2 2 2 1,
          mon q 210 2 2 3 0,
          mon q 210 2 3 0 2,
          mon q 420 2 3 1 1,
          mon q 210 2 3 2 0,
          mon q 105 2 4 0 1,
          mon q 105 2 4 1 0,
          mon q 21 2 5 0 0,
          mon q 35 3 0 0 4,
          mon q 140 3 0 1 3,
          mon q 210 3 0 2 2,
          mon q 140 3 0 3 1,
          mon q 35 3 0 4 0,
          mon q 140 3 1 0 3,
          mon q 420 3 1 1 2,
          mon q 420 3 1 2 1,
          mon q 140 3 1 3 0,
          mon q 210 3 2 0 2,
          mon q 420 3 2 1 1,
          mon q 210 3 2 2 0,
          mon q 140 3 3 0 1,
          mon q 140 3 3 1 0,
          mon q 35 3 4 0 0,
          mon q 35 4 0 0 3,
          mon q 105 4 0 1 2,
          mon q 105 4 0 2 1,
          mon q 35 4 0 3 0,
          mon q 105 4 1 0 2,
          mon q 210 4 1 1 1,
          mon q 105 4 1 2 0,
          mon q 105 4 2 0 1,
          mon q 105 4 2 1 0,
          mon q 35 4 3 0 0,
          mon q 21 5 0 0 2,
          mon q 42 5 0 1 1,
          mon q 21 5 0 2 0,
          mon q 42 5 1 0 1,
          mon q 42 5 1 1 0,
          mon q 21 5 2 0 0,
          mon q 7 6 0 0 1,
          mon q 7 6 0 1 0,
          mon q 7 6 1 0 0,
          mon q 1 7 0 0 0]
  | _ => []

lemma mon_value (q : Form) (t : Slope) (w i j l m : ℕ) :
    val (mon q w i j l m) t =
      w * val q.a t ^ i * val q.b t ^ j * val q.c t ^ l * q.d^m := by
  have e : dot (mon q w i j l m).v t =
      dot q.a.v t*i + dot q.b.v t*j + dot q.c.v t*l := by
    simp only [mon,dot]
    ring
  unfold val
  rw [e, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  simp only [mon, mul_pow]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma amount_poly (q : Form) (t : Slope) (k : ℕ) (hl : 2 ≤ k) (hu : k ≤ 7) :
    amount t (poly q k) = (atPoint q t)^k := by
  interval_cases k <;> simp only [poly, amount, mon_value, atPoint] <;> ring

inductive Axis where
  | a | b | c
  deriving DecidableEq
open Axis

def coord (v : Slope) : Axis → ℕ
  | a => v.x
  | b => v.y
  | c => v.z

def put (v : Slope) (i : Axis) (m : ℕ) : Slope :=
  match i with
  | a => ⟨m, v.y, v.z⟩
  | b => ⟨v.x, m, v.z⟩
  | c => ⟨v.x, v.y, m⟩

def changeForm (f : Piece → Piece) (q : Form) : Form :=
  ⟨f q.a, f q.b, f q.c, q.d⟩

def pin (i : Axis) (p : Piece) : Piece := ⟨p.c, put p.v i 0⟩
def move (i : Axis) (p : Piece) : Piece := ⟨p.c * 10 ^ coord p.v i, p.v⟩
def mix (i j : Axis) (p : Piece) : Piece :=
  ⟨p.c, put p.v i (coord p.v i + coord p.v j)⟩

def result (n : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)
def band (q : Form) (k j : ℕ) (r : Slope) : Bool :=
  let w := (initial q)^k
  let u := 10^j
  2 ≤ k && k ≤ 7 && w/u%10 == 7 && cost r u (poly q k) ≤ w%u

inductive Cert where
  | face (i : Axis) (l h : Cert)
  | order (i j : Axis) (l h : Cert)
  | hit (k j : ℕ) (v : Slope)
  | point (k j : ℕ)

def fixed (q : Form) : Bool :=
  before q.a.v origin && before q.b.v origin && before q.c.v origin

def check : Cert → Form → Bool
  | .hit k j v, q => band q k j v
  | .point k j, q =>
    fixed q && 2 ≤ k && k ≤ 7 && (initial q)^k / 10^j % 10 == 7
  | .face i l h, q =>
    check l (changeForm (pin i) q) && check h (changeForm (move i) q)
  | .order i j l h, q =>
    decide (i ≠ j) && check l (changeForm (mix i j) q) &&
      check h (changeForm (mix j i) (changeForm (move i) q))

def seed (b c d : ℕ) : Form :=
  ⟨⟨1000,1,1,1⟩,⟨b*100,1,1,0⟩,⟨c*10,1,0,0⟩,d⟩

lemma dot_le {u v : Slope} (h : before u v = true) (t : Slope) : dot u t ≤ dot v t := by
  simp only [before, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1.1)
    (Nat.mul_le_mul_right _ h.1.2)) (Nat.mul_le_mul_right _ h.2)

lemma charge (r t : Slope) (u : ℕ) (p : Piece) (ok : loss r u p < u) :
    ∃ e, e ≤ loss r u p * 10 ^ dot r t ∧
      val p t + e ≡ p.c * 10 ^ dot r t [MOD 10*u*10 ^ dot r t] := by
  unfold loss at ok ⊢
  by_cases hr : before r p.v = true
  · rw [if_pos hr] at ok ⊢
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.add_zero]
    have he := dot_le hr t
    by_cases hs : before p.v r = true
    · rw [val, Nat.le_antisymm (dot_le hs t) he]
    · have hmod : p.c % (10*u) = 0 := by
        simp [hs] at ok
        split at ok <;> first | assumption | omega
      have hd := Nat.dvd_of_mod_eq_zero hmod
      exact (Nat.modEq_zero_iff_dvd.mpr
        (Nat.mul_dvd_mul hd (pow_dvd_pow 10 he))).trans
          (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul hd (dvd_refl _))).symm
  · rw [if_neg hr] at ok ⊢
    split at ok
    next hs =>
      rw [if_pos hs]
      have he : val p t ≤ p.c * 10 ^ dot r t :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 10) (dot_le hs t))
      refine ⟨p.c * 10 ^ dot r t - val p t, Nat.sub_le _ _, ?_⟩
      rw [Nat.add_sub_of_le he]
    next => omega

lemma total_charge (r t : Slope) (u : ℕ) (ps : List Piece) (ok : cost r u ps < u) :
    ∃ e, e ≤ cost r u ps * 10 ^ dot r t ∧
      amount t ps + e ≡ amount origin ps * 10 ^ dot r t [MOD 10*u*10 ^ dot r t] := by
  induction ps with
  | nil => exact ⟨0, Nat.zero_le _, by simp [amount, Nat.ModEq]⟩
  | cons p ps ih =>
    rw [cost] at ok ⊢
    obtain ⟨e,he,em⟩ := charge r t u p (by omega)
    obtain ⟨f,hf,fm⟩ := ih (by omega)
    refine ⟨e+f, by rw [add_mul]; exact Nat.add_le_add he hf, ?_⟩
    have hv : val p origin = p.c := by simp [val, dot, origin]
    rw [amount, amount, hv, add_mul, add_add_add_comm]
    exact em.add fm

lemma read_seven {n j : ℕ} (h : n / 10^j % 10 = 7) : 7 ∈ Nat.digits 10 n := by
  rw [← Nat.getD_digits n j (by decide : 2 ≤ 10)] at h
  by_cases hj : j < (Nat.digits 10 n).length
  · rw [List.getD_eq_getElem _ _ hj] at h
    exact h ▸ List.getElem_mem hj
  · simp [List.getD, List.getElem?_eq_none (by omega : (Nat.digits 10 n).length ≤ j)] at h

lemma carry {n w j l e : ℕ} (hw : w / 10^j % 10 = 7)
    (he : e ≤ w % (10^j) * 10^l)
    (hm : n + e ≡ w * 10^l [MOD 10*10^j*10^l]) : 7 ∈ Nat.digits 10 n := by
  have hz := Nat.mod_add_div (n+e) (10*10^j*10^l)
  change (n+e) % (10*10^j*10^l) = w * 10^l % (10*10^j*10^l) at hm
  rw [hm, Nat.mul_mod_mul_right, show 10*10^j = 10^j*10 by ring,
      Nat.mod_mul, hw] at hz
  have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt w (by positivity : 0 < 10^j))
    (by positivity : 0 < 10^l)
  apply read_seven (j := j+l)
  rw [pow_add, Nat.div_eq_of_lt_le (k := 10*((n+e)/(10^j*10*10^l)) + 7)]
  · omega
  · nlinarith only [hz,he]
  · nlinarith only [hz,hlt,Nat.zero_le e]

def All (q : Form) := ∀ t, result (atPoint q t)

lemma band_correct (q : Form) (k j : ℕ) (r : Slope) (h : band q k j r = true) : All q := by
  simp only [band, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk,hu⟩,hw⟩,hb⟩ := h
  intro t
  have le := hb.trans_lt (Nat.mod_lt _ (by positivity))
  obtain ⟨e, he, heq⟩ := total_charge r t _ _ le
  rw [amount_poly _ _ _ hk hu, amount_poly _ _ _ hk hu] at heq
  have hi : atPoint q origin = initial q := by simp [atPoint, val, origin, dot, initial]
  rw [hi] at heq
  exact ⟨k, by omega, hu, carry hw (he.trans (Nat.mul_le_mul_right _ hb)) heq⟩

lemma fixed_correct (q : Form) (h : fixed q = true) (t : Slope) : atPoint q t = initial q := by
  have aux (p : Piece) (hp : before p.v origin = true) : val p t = p.c := by
    have ht := dot_le hp t
    simp only [origin,dot,zero_mul,Nat.zero_add,nonpos_iff_eq_zero] at ht
    simp [val,dot,ht]
  simp only [fixed,Bool.and_eq_true] at h
  rw [atPoint,aux _ h.1.1,aux _ h.1.2,aux _ h.2]
  rfl

lemma change_ok (q : Form) (f : Piece → Piece) (s t : Slope)
    (hf : ∀ p, val (f p) s = val p t) : atPoint (changeForm f q) s = atPoint q t := by
  simp only [atPoint, changeForm, hf]

lemma pin_ok (q : Form) (i : Axis) (t : Slope) (h : coord t i = 0) :
    atPoint (changeForm (pin i) q) t = atPoint q t := by
  apply change_ok
  intro p
  cases i <;> simp only [coord] at h <;> simp [val, dot, pin, put, h]

lemma move_ok (q : Form) (i : Axis) (t : Slope) (h : 0 < coord t i) :
    atPoint (changeForm (move i) q) (put t i (coord t i-1)) = atPoint q t := by
  apply change_ok
  intro p
  have aux : coord p.v i + dot p.v (put t i (coord t i-1)) = dot p.v t := by
    have he : coord p.v i * (coord t i - 1) + coord p.v i = coord p.v i * coord t i := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ coord t i from h)]
    cases i <;> simp only [coord, dot, put] at he ⊢ <;> omega
  simp only [val, move, mul_assoc, ← pow_add, aux]

lemma mix_ok (q : Form) (i j : Axis) (t : Slope) (ne : i ≠ j) (h : coord t i ≤ coord t j) :
    atPoint (changeForm (mix i j) q) (put t j (coord t j - coord t i)) = atPoint q t := by
  apply change_ok
  intro p
  have aux := congrArg (fun n => coord p.v j * n) (Nat.sub_add_cancel h)
  cases i <;> cases j <;> first | contradiction | skip
  all_goals
    simp only [val, mix, put, coord, dot, add_mul, mul_add] at aux ⊢
    congr 2
    omega

lemma faces (q : Form) (i : Axis)
    (hl : All (changeForm (pin i) q)) (hr : All (changeForm (move i) q)) : All q := by
  intro t
  by_cases ht : coord t i = 0
  · rw [← pin_ok q i t ht]
    exact hl _
  · rw [← move_ok q i t (by omega)]
    exact hr _

lemma orders (q : Form) (i j : Axis) (ne : i ≠ j)
    (hl : All (changeForm (mix i j) q))
    (hr : All (changeForm (mix j i) (changeForm (move i) q))) : All q := by
  intro t
  by_cases ht : coord t i ≤ coord t j
  · rw [← mix_ok q i j t ne ht]
    exact hl _
  · have ht' : coord (put t i (coord t i-1)) j ≤ coord (put t i (coord t i-1)) i := by
      clear hl hr
      cases i <;> cases j <;> simp_all [coord,put] <;> omega
    rw [← move_ok q i t (by omega), ← mix_ok _ j i _ (Ne.symm ne) ht']
    exact hr _

theorem sound (tr : Cert) (q : Form) (h : check tr q = true) : All q := by
  induction tr generalizing q with
  | hit k j v => exact band_correct q k j v h
  | point k j =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hf,hl⟩,hu⟩,he⟩ := h
    intro t
    rw [fixed_correct _ hf]
    exact ⟨k,by omega,hu,read_seven he⟩
  | face i l r il ir =>
    simp only [check,Bool.and_eq_true] at h
    exact faces q i (il _ h.1) (ir _ h.2)
  | order i j l r il ir =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact orders q i j h.1.1 (il _ h.1.2) (ir _ h.2)

-- Little-endian encoding. A face takes three bits and an order split
-- takes seven. A terminal stores the power, position and optional slope.
def axis : ℕ → Axis
  | 0 => a
  | 1 => b
  | _ => c

def decode : ℕ → ℕ → Cert × ℕ
  | 0, n => (.point 0 0,n)
  | fuel+1, n =>
    let tag := n%8
    let d := n/8
    let k := d%8
    let w := d/8
    if tag < 3 then
      let left := decode fuel d
      let right := decode fuel left.2
      (.face (axis tag) left.1 right.1, right.2)
    else if tag == 3 then
      let left := decode fuel (d/16)
      let right := decode fuel left.2
      (.order (axis (d%4)) (axis (d/4%4)) left.1 right.1, right.2)
    else if tag == 4 then
      (.point k (w%512),w/512)
    else if tag == 5 then
      (.hit k (w/16777216%1024) ⟨w%256,w/256%256,w/65536%256⟩,w/17179869184)
    else
      (.hit k (w/512%128) ⟨w%8,w/8%8,w/64%8⟩,w/65536)

def passes (q : Form) (z : ℕ) := check (decode 48 z).1 q

theorem certified (q : Form) (z : ℕ) (ok : passes q z = true) : All q :=
  sound (decode 48 z).1 q ok

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v0 : All (seed 1 1 1) :=
  certified (seed 1 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v1 : All (seed 1 1 2) :=
  certified (seed 1 1 2) 0x21dffc5c6db25187f8600de41000f01dc403901e03b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v2 : All (seed 1 1 3) :=
  certified (seed 1 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v3 : All (seed 1 1 4) :=
  certified (seed 1 1 4) 0xa01f97ee3e4630d905fb8f86041e4a301f01dc4428c3fc3006f20800780d22041001e0400f88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v4 : All (seed 1 1 5) :=
  certified (seed 1 1 5) 0x300bc1003721c07c0771020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v5 : All (seed 1 1 6) :=
  certified (seed 1 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v6 : All (seed 1 1 8) :=
  certified (seed 1 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v7 : All (seed 1 1 9) :=
  certified (seed 1 1 9) 0x2003ca371f04004c4e8c360538500400f8b5036034888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v8 : All (seed 1 2 1) :=
  certified (seed 1 2 1) 0x43bff8b8db640803b1 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v9 : All (seed 1 2 2) :=
  certified (seed 1 2 2) 0x877ff16a36c4b8db61c05b8a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v10 : All (seed 1 2 3) :=
  certified (seed 1 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v11 : All (seed 1 2 4) :=
  certified (seed 1 2 4) 0x877ff171b6c81805e0200581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v12 : All (seed 1 2 5) :=
  certified (seed 1 2 5) 0x1403b0400dc50ee3e0c089902d46d87012602d811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v13 : All (seed 1 2 6) :=
  certified (seed 1 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v14 : All (seed 1 2 8) :=
  certified (seed 1 2 8) 0x1002e0400581801e022888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v15 : All (seed 1 2 9) :=
  certified (seed 1 2 9) 0x1001e04009803004c0c00f10400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v16 : All (seed 1 3 1) :=
  certified (seed 1 3 1) 0x43bff8e8db64006d815a001380a0601d818016022881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v17 : All (seed 1 3 2) :=
  certified (seed 1 3 2) 0xc03b27a36c680b724340d810e201804b22040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v18 : All (seed 1 3 3) :=
  certified (seed 1 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v19 : All (seed 1 3 4) :=
  certified (seed 1 3 4) 0x500ccbf0ff20036c883004c0200760800980aa20546e3e0c085903003c418016023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v20 : All (seed 1 3 5) :=
  certified (seed 1 3 5) 0x1003704003ca301f01944404042c01805e0200781 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v21 : All (seed 1 3 6) :=
  certified (seed 1 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v22 : All (seed 1 3 8) :=
  certified (seed 1 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v23 : All (seed 1 3 9) :=
  certified (seed 1 3 9) 0x4007946e3e0e085808a140c013100401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v24 : All (seed 1 4 1) :=
  certified (seed 1 4 1) 0x877ff1d1b6c3406f032c0029014080371 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v25 : All (seed 1 4 2) :=
  certified (seed 1 4 2) 0x1003b28c3fc4006f029c00490220800b00601f89402e02c881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v26 : All (seed 1 4 3) :=
  certified (seed 1 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v27 : All (seed 1 4 4) :=
  certified (seed 1 4 4) 0xa01d82803e0e00b818e22146e3e4630d80ce1410ee3e12107808e1401805e0400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v28 : All (seed 1 4 5) :=
  certified (seed 1 4 5) 0x500ec1003714387f83807604b8110a01989402e044881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v29 : All (seed 1 4 6) :=
  certified (seed 1 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v30 : All (seed 1 4 8) :=
  certified (seed 1 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v31 : All (seed 1 4 9) :=
  certified (seed 1 4 9) 0xc02b02003c0801f020c00f04007c10b110400b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v32 : All (seed 1 5 1) :=
  certified (seed 1 5 1) 0x21dffc746db1602dc06d014080371 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v33 : All (seed 1 5 2) :=
  certified (seed 1 5 2) 0x43bff89416e2746db1602dc02501160498a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v34 : All (seed 1 5 3) :=
  certified (seed 1 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v35 : All (seed 1 5 4) :=
  certified (seed 1 5 4) 0x2007606007821c3fc580b701ac088400bc3c09320400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v36 : All (seed 1 5 5) :=
  certified (seed 1 5 5) 0x300bc1803317805c0f91020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v37 : All (seed 1 5 6) :=
  certified (seed 1 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v38 : All (seed 1 5 8) :=
  certified (seed 1 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v39 : All (seed 1 5 9) :=
  certified (seed 1 5 9) 0x400782001e5180f80b2220c00b100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v40 : All (seed 1 6 1) :=
  certified (seed 1 6 1) 0x21dffc2104f05402c04911e2c07b8172050c9d1b6c2004f021c0025011002980ae001a80a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v41 : All (seed 1 6 2) :=
  certified (seed 1 6 2) 0xc02f0300ec4200265180f80ae220c00b10400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v42 : All (seed 1 6 3) :=
  certified (seed 1 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v43 : All (seed 1 6 4) :=
  certified (seed 1 6 4) 0x1803705004cbf01f02dc4403004c10e1fe1802b81920024800ce0442805e0e027904002c047100a00b81122033881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v44 : All (seed 1 6 5) :=
  certified (seed 1 6 5) 0x2006e0800794603e08c8880a01d90e03e0438810800f82003e01000b00600581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v45 : All (seed 1 6 6) :=
  certified (seed 1 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v46 : All (seed 1 6 8) :=
  certified (seed 1 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v47 : All (seed 1 6 9) :=
  certified (seed 1 6 9) 0x1001e0600d81802e20100160400988 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v48 : All (seed 1 8 1) :=
  certified (seed 1 8 1) 0x877ff05052c8180660400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v49 : All (seed 1 8 2) :=
  certified (seed 1 8 2) 0x10effe0e0a581001608180560200981 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v50 : All (seed 1 8 3) :=
  certified (seed 1 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v51 : All (seed 1 8 4) :=
  certified (seed 1 8 4) 0xa01f97ee3e120859051b8f838216401001e04989308014c087020400981 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v52 : All (seed 1 8 5) :=
  certified (seed 1 8 5) 0x2003e0600580400dc1403b22498930400dc829016034881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v53 : All (seed 1 8 6) :=
  certified (seed 1 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v54 : All (seed 1 8 8) :=
  certified (seed 1 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v55 : All (seed 1 8 9) :=
  certified (seed 1 8 9) 0x400782001e5180f80ea221000b021c4403002c0c00f10400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v56 : All (seed 1 9 1) :=
  certified (seed 1 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v57 : All (seed 1 9 2) :=
  certified (seed 1 9 2) 0x100370300ac42001e5180f82d6221000f01dc441801e02d888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v58 : All (seed 1 9 3) :=
  certified (seed 1 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v59 : All (seed 1 9 4) :=
  certified (seed 1 9 4) 0x60158931260a01780aa044200265180f80ae228701f01144418016043888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v60 : All (seed 1 9 5) :=
  certified (seed 1 9 5) 0x300bc1003712604c0551020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v61 : All (seed 1 9 6) :=
  certified (seed 1 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v62 : All (seed 1 9 8) :=
  certified (seed 1 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v63 : All (seed 1 9 9) :=
  certified (seed 1 9 9) 0x2003ca371f23186c0a70a24c0980d62202001e5180f80aa220c00b11a8098132201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v64 : All (seed 2 1 1) :=
  certified (seed 2 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v65 : All (seed 2 1 2) :=
  certified (seed 2 1 2) 0x5017c0800f016c3d84c01e02c07b048000015aa2c069907004c099100400784322c25f32f85c9b017149c09892803c440061300f6580e10d80eb03c228309807a5060f212187905007c658060198c40360338811692f82906621920f0138346803d08000340254108131070281802d1980788b183c9980b4346803d0bc005403501c8504c100a01e8561600012906c200002d20b0400003a44862642060f266098b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v66 : All (seed 2 1 3) :=
  certified (seed 2 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v67 : All (seed 2 1 4) :=
  certified (seed 2 1 4) 0xa01f8982362808d91e046c2c9086dc21b9085dc21490a2808b927086c1eb085dc21790a26089909003c44802621c00f10c005886004c48022e03b840ca10348518084c0970845c20770819420690a4818b8132103b840ca103485110c3c806007c1800f10a007884002c40300cc41001e0400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v68 : All (seed 2 1 5) :=
  certified (seed 2 1 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v69 : All (seed 2 1 6) :=
  certified (seed 2 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v70 : All (seed 2 1 8) :=
  certified (seed 2 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v71 : All (seed 2 1 9) :=
  certified (seed 2 1 9) 0x2003c2410f11084c0b70a12089909044c84021e41000b106005880608585861e05f850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v72ll : All ⟨⟨1000,2,1,2⟩,⟨200,1,1,1⟩,⟨20,1,0,0⟩,1⟩ :=
  certified ⟨⟨1000,2,1,2⟩,⟨200,1,1,1⟩,⟨20,1,0,0⟩,1⟩ 0x420c120cf42d000f0ad5058002811a848000c17694144c01f000011b4a32038782101a78480b606380a0d830484bd0c8003c3f509400004352818000909941300000bb4a0e8400833d320fb90c073c85817e2a05f8c022e048117041401b09044c0d70a10c5f202717f40f08000694890280619a8d63e0027e914464003ed20d0480805a019000807b414000108b41c00000c948b02ec51a100c785861e0998fc483025e89600281faa0a4003426d2a0798a0e23786016e01c80a164d9a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v72lr : All ⟨⟨10000,2,2,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,2,2,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,1⟩ 0xa8183033d0c0003033d07400002b5281600050a942809e0558083600140b289104c016000009d48b4340009057a148004004a0c8a2602b0000057a2190052404c816623008f105400102250a02d889103c11a (by decide +kernel)

theorem v72l : All ⟨⟨1000,2,1,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  orders ⟨⟨1000,2,1,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,1⟩ c b (by decide) v72ll v72lr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v72r : All ⟨⟨10000,1,1,2⟩,⟨2000,1,1,1⟩,⟨200,1,0,1⟩,1⟩ :=
  certified ⟨⟨10000,1,1,2⟩,⟨2000,1,1,1⟩,⟨200,1,0,1⟩,1⟩ 0x9e18062da88400062d6a05c100023d211838006ca4340c0300d4c842640602c0715f41700030975131ee3f85b0f6229873028000012ea32c4a6fe1683f81a0000097508407c0571032c6a6be080002419d42905f07013c890634c0b0000053a827000016d50dc1cc2408f226458748fc1423b20b0102803d0a0002802540e0004003a89b02622d80f1064201002507028000352168b00006a4204364cc0b (by decide +kernel)

theorem v72 : All (seed 2 2 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,1⟩ a c (by decide) v72l v72r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73l : All ⟨⟨1000,1,0,1⟩,⟨200,1,0,0⟩,⟨20,1,0,0⟩,2⟩ :=
  certified ⟨⟨1000,1,0,1⟩,⟨200,1,0,0⟩,⟨20,1,0,0⟩,2⟩ 0x400dc2080f01e4405710 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rl : All ⟨⟨10000,1,0,1⟩,⟨2000,1,0,0⟩,⟨20,1,0,0⟩,2⟩ :=
  certified ⟨⟨10000,1,0,1⟩,⟨2000,1,0,0⟩,⟨20,1,0,0⟩,2⟩ 0x1003b05005c09710 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrlllll : All ⟨⟨100000,6,1,1⟩,⟨20000,6,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  certified ⟨⟨100000,6,1,1⟩,⟨20000,6,1,0⟩,⟨20,1,0,0⟩,2⟩ 0x7c1ff050000013e8ba00002baa0e0000036d42a80000a5a827000009b504a0000132a0f000003b54250700076a118000045a898ba00002d6a098000026541e0700076a4c9a037c43e00020f9504c000013e8a800001da9624056b020a800002b5412800004ea825000009b50460000132a0e000003b54230700076a108000045a8988e0000256a090000026541c0700076a4c3c00000f9513006d898047c5401f12800f891006c49003e2ac213202401b00600f80ea580e55e8ee45c00e0003127513 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllllr : All ⟨⟨10000000000,5,6,1⟩,⟨2000000000,5,6,0⟩,⟨200,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000000000,5,6,1⟩,⟨2000000000,5,6,0⟩,⟨200,1,1,0⟩,2⟩ 0x503ef8d81762120000047a1a0000066a83400000cb508a0000216a10000003e54108000044a83e00000fd509800001fa87ec085a00000fd44d60205810d01e001daad03dc84f00000fb50440000112a261a0600066a4c870001e1b2a2205d89602fc5801f05e442a91086c4169108a4401003e04932c2a25f49f1ae2371615007a3781710cc67252a23f41d00120f7513 (by decide +kernel)

theorem v73rrllll : All ⟨⟨100000,5,1,1⟩,⟨20000,5,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  orders ⟨⟨100000,5,1,1⟩,⟨20000,5,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v73rrlllll v73rrllllr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrlllr : All ⟨⟨1000000000,4,5,1⟩,⟨200000000,4,5,0⟩,⟨200,1,1,0⟩,2⟩ :=
  certified ⟨⟨1000000000,4,5,1⟩,⟨200000000,4,5,0⟩,⟨200,1,1,0⟩,2⟩ 0x746bf2103fc23000007ba84e000011b507600001b2a4007b91e03cc82d000008d4856041a8000046a50b00da40830000009f4916041c848004fa2c0000085a8f81e644c4610000fd4990c800342e543809711605b88761a1817a9064a4601e805c20001e52330b7166208586056a6c6b323fb0d8ad02e2026000f0c751bb47c1a8400006a1d910e1c447402e25b81304dc4413 (by decide +kernel)

theorem v73rrlll : All ⟨⟨100000,4,1,1⟩,⟨20000,4,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  orders ⟨⟨100000,4,1,1⟩,⟨20000,4,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v73rrllll v73rrlllr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrl : All ⟨⟨100000000,3,4,4⟩,⟨20000000,3,4,3⟩,⟨200,1,1,1⟩,2⟩ :=
  certified ⟨⟨100000000,3,4,4⟩,⟨20000000,3,4,3⟩,⟨200,1,1,1⟩,2⟩ 0x1d8485046a6459320bc003025d48b0df05810000128524402300000975116c39817000009751 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrl : All ⟨⟨1000000000,4,4,5⟩,⟨20000000,3,4,4⟩,⟨200,1,1,1⟩,2⟩ :=
  certified ⟨⟨1000000000,4,4,5⟩,⟨20000000,3,4,4⟩,⟨200,1,1,1⟩,2⟩ 0x330b0a09d48c82e0578d312dc6d816000009b51 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrrl : All ⟨⟨10000000000,0,5,1⟩,⟨20000000,0,4,0⟩,⟨200,0,1,0⟩,2⟩ :=
  certified ⟨⟨10000000000,0,5,1⟩,⟨20000000,0,4,0⟩,⟨200,0,1,0⟩,2⟩ 0x4882e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrrrl : All ⟨⟨100000000000000,4,0,1⟩,⟨20000000000,3,0,0⟩,⟨2000,1,0,0⟩,2⟩ :=
  certified ⟨⟨100000000000000,4,0,1⟩,⟨20000000000,3,0,0⟩,⟨2000,1,0,0⟩,2⟩ 0x580e6 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrrrrl : All ⟨⟨10000000000000000000,4,5,0⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000000000000000000,4,5,0⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ 0xd000382e5 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrrrrrl : All ⟨⟨100000000000000000000,4,0,1⟩,⟨200000000000000,3,0,0⟩,⟨20000,1,0,0⟩,2⟩ :=
  certified ⟨⟨100000000000000000000,4,0,1⟩,⟨200000000000000,3,0,0⟩,⟨20000,1,0,0⟩,2⟩ 0x880df08c0000196a0d000002654880d7240069922037c9401be17481066000011e8e240833080008f5101a644d081a64680bb24586f8996007c1c9106e4418910 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrllrrrrrrr : All ⟨⟨10000000000000000000000000,4,5,1⟩,⟨2000000000000000000,3,4,0⟩,⟨200000,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000000000000000000000000,4,5,1⟩,⟨2000000000000000000,3,4,0⟩,⟨200000,1,1,0⟩,2⟩ 0x3a2cf9f01be8e07990f4000018ea1e8000032d42d800004ca9d81b64ec0d727206990a0000011aa14000002354280000046a84c000008f5098000011ea8800f891a222688db2224688a522205890d622d48891a22468891a22dd88812237388dd62294886ba21ad88672224688812233388cd6231d882a007c5b7116ec458b10c244120036285889b6215488b3620220400047a33000006da9401a644c40080008d438000008b51312800002ad46c01f08a4440b103c05991 (by decide +kernel)

theorem v73rrllrrrrrr : All ⟨⟨100000000000000000000,4,5,1⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ :=
  faces ⟨⟨100000000000000000000,4,5,1⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ b v73rrllrrrrrrl v73rrllrrrrrrr

theorem v73rrllrrrrr : All ⟨⟨10000000000000000000,4,5,1⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ :=
  faces ⟨⟨10000000000000000000,4,5,1⟩,⟨200000000000000,3,4,0⟩,⟨20000,1,1,0⟩,2⟩ c v73rrllrrrrrl v73rrllrrrrrr

theorem v73rrllrrrr : All ⟨⟨100000000000000,4,5,1⟩,⟨20000000000,3,4,0⟩,⟨2000,1,1,0⟩,2⟩ :=
  faces ⟨⟨100000000000000,4,5,1⟩,⟨20000000000,3,4,0⟩,⟨2000,1,1,0⟩,2⟩ b v73rrllrrrrl v73rrllrrrrr

theorem v73rrllrrr : All ⟨⟨10000000000,4,5,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ :=
  faces ⟨⟨10000000000,4,5,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ a v73rrllrrrl v73rrllrrrr

theorem v73rrllrr : All ⟨⟨1000000000,4,4,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ :=
  orders ⟨⟨1000000000,4,4,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ c b (by decide) v73rrllrrl v73rrllrrr

theorem v73rrllr : All ⟨⟨100000000,3,4,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ :=
  orders ⟨⟨100000000,3,4,1⟩,⟨20000000,3,4,0⟩,⟨200,1,1,0⟩,2⟩ c a (by decide) v73rrllrl v73rrllrr

theorem v73rrll : All ⟨⟨100000,3,1,1⟩,⟨20000,3,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  orders ⟨⟨100000,3,1,1⟩,⟨20000,3,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v73rrlll v73rrllr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrlrl : All ⟨⟨10000000,2,3,3⟩,⟨2000000,2,3,2⟩,⟨200,1,1,1⟩,2⟩ :=
  certified ⟨⟨10000000,2,3,3⟩,⟨2000000,2,3,2⟩,⟨200,1,1,1⟩,2⟩ 0xa38fe5904f8cb0360250000045a9f01ae0ac807d6045601302a04991310498600be44601305244082800120cea (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrlrr : All ⟨⟨100000000,3,3,1⟩,⟨2000000,2,3,0⟩,⟨200,1,1,0⟩,2⟩ :=
  certified ⟨⟨100000000,3,3,1⟩,⟨2000000,2,3,0⟩,⟨200,1,1,0⟩,2⟩ 0xa08fe0b400241e54b009f3502cc856000008750ac0000116a80069929025c86500000ab52a007c2b910cb443091139c44eb10e24425b116ec414803e2dd8877222b5888b22134885722233884962194884362235881e006c3eb10b2441db10d6c40a00260cb0db3803bc8ed02604d881ee4a00cf21a009816024c890024c188000066a82f00000cd503c0000112a28049815204620931e034c88012644c8a0c7c1c01b106247f04c10000d291ad8f81dc2cc35813014c0f812103b85302600c8600004a0b3 (by decide +kernel)

theorem v73rrlr : All ⟨⟨10000000,2,3,1⟩,⟨2000000,2,3,0⟩,⟨200,1,1,0⟩,2⟩ :=
  orders ⟨⟨10000000,2,3,1⟩,⟨2000000,2,3,0⟩,⟨200,1,1,0⟩,2⟩ c a (by decide) v73rrlrl v73rrlrr

theorem v73rrl : All ⟨⟨100000,2,1,1⟩,⟨20000,2,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  orders ⟨⟨100000,2,1,1⟩,⟨20000,2,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v73rrll v73rrlr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v73rrr : All ⟨⟨1000000,1,2,1⟩,⟨200000,1,2,0⟩,⟨200,1,1,0⟩,2⟩ :=
  certified ⟨⟨1000000,1,2,1⟩,⟨200000,1,2,0⟩,⟨200,1,1,0⟩,2⟩ 0x786be0ac08280250cc00300354404132094282002566040426013800402ca3430f024287821802f8f816648501307b440c91029c404002e04ab6be558498e402608b013026207f14804c096906c3180f102121301ec2b8d701e03600f005824000250598f4d7c6866f21a90f89083643c40f203905f22804c1371052441671049009829220eb88212204b881101bc893 (by decide +kernel)

theorem v73rr : All ⟨⟨100000,1,1,1⟩,⟨20000,1,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  orders ⟨⟨100000,1,1,1⟩,⟨20000,1,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v73rrl v73rrr

theorem v73r : All ⟨⟨10000,1,1,1⟩,⟨2000,1,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  faces ⟨⟨10000,1,1,1⟩,⟨2000,1,1,0⟩,⟨20,1,0,0⟩,2⟩ b v73rl v73rr

theorem v73 : All (seed 2 2 2) :=
  faces ⟨⟨1000,1,1,1⟩,⟨200,1,1,0⟩,⟨20,1,0,0⟩,2⟩ b v73l v73r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v74 : All (seed 2 2 3) :=
  certified (seed 2 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v75 : All (seed 2 2 4) :=
  certified (seed 2 2 4) 0x3807e0e00d8500360938812e20538880600b80d00fc3401b081c4078036134881ce209b883ae202000f01200d831036c8980de45006f20600b810a01981802e041805620400b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v76 : All (seed 2 2 5) :=
  certified (seed 2 2 5) 0x280760a08783822642c30f20100370b403c069101c05b91 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v77 : All (seed 2 2 6) :=
  certified (seed 2 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v78 : All (seed 2 2 8) :=
  certified (seed 2 2 8) 0x400b8100160800f808e201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v79 : All (seed 2 2 9) :=
  certified (seed 2 2 9) 0x400781002600c01304003c0b7110400f88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v80 : All (seed 2 3 1) :=
  certified (seed 2 3 1) 0x6493c1024f0b0d4c2430b00a0298a860804f04016c0c01f02ec40a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v81 : All (seed 2 3 2) :=
  certified (seed 2 3 2) 0x601d81805e2040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v82 : All (seed 2 3 3) :=
  certified (seed 2 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v83 : All (seed 2 3 4) :=
  certified (seed 2 3 4) 0x500cc1402f10600980e223c3006f20a00d810e20188500036a4c06f20c80580400ec8991a08f8d042608d8420e145021721608990b043c84821e45c30f20c00f885007c43802e033881ce220c00b10400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v84 : All (seed 2 3 5) :=
  certified (seed 2 3 5) 0x400dc1000f23806c089102dc40471100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v85 : All (seed 2 3 6) :=
  certified (seed 2 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v86 : All (seed 2 3 8) :=
  certified (seed 2 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v87 : All (seed 2 3 9) :=
  certified (seed 2 3 9) 0x1001e120878a041e06b8420e144420f02dc284021e42010b21c40781d6205b880ea220c01b100401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v88l : All ⟨⟨1000,1,1,2⟩,⟨200,1,1,1⟩,⟨40,1,0,1⟩,1⟩ :=
  certified ⟨⟨1000,1,1,2⟩,⟨200,1,1,1⟩,⟨40,1,0,1⟩,1⟩ 0x3a47e0a11d90ecc5c0a8400004a117111cf0b82a01632c0d4d7c6189f13023c8480ae443a09e2070004833a85a6fe1698f84a03e20560b1100f43a090000d48f0c4c0d70a084003002d40c80f107b1db17c44c09c12e0942800025045b0ee22986f10b0000c2a52c107814084c07708405800184ba8b38fe24c3d892827c4941262540981337098c602621d80f102586f0e03bc86e02605488196cd1a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v88r : All ⟨⟨10000,2,1,1⟩,⟨200,1,1,0⟩,⟨40,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,2,1,1⟩,⟨200,1,1,0⟩,⟨40,1,0,0⟩,1⟩ 0x2703020cd42503000c948380004152a07400082ed408013033ced8883a64070001043a89908483025e84000100d2a142379090184825e864003c1faa0a8004826505400002252822000d079414000900b40a02bc54b161b0609067ab8693150c3c0b881e044313030287809c000011a849c0137003a40137013405981ce02090004004a10e1a3c0c21f042c2a060c0cf430000c0cf45011e28c0966040098052000019e9120478a161378300962080130114214b (by decide +kernel)

theorem v88 : All (seed 2 4 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨200,1,1,0⟩,⟨40,1,0,0⟩,1⟩ c a (by decide) v88l v88r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v89 : All (seed 2 4 2) :=
  certified (seed 2 4 2) 0x1003b0a414c2100f0100298480ae42005b22c809816e203b881ce210c82002c0520de0e02580ae0054811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v90 : All (seed 2 4 3) :=
  certified (seed 2 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v91 : All (seed 2 4 4) :=
  certified (seed 2 4 4) 0xa01d82803e0a007881208786821e073840aa142010f216089813210448418e102a8509043c8280360328880808585861e402006e0400781 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v92 : All (seed 2 4 5) :=
  certified (seed 2 4 5) 0x280760801b8580de44520de0801b91 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v93 : All (seed 2 4 6) :=
  certified (seed 2 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v94 : All (seed 2 4 8) :=
  certified (seed 2 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v95 : All (seed 2 4 9) :=
  certified (seed 2 4 9) 0x300ac0800f03006c083003c1001b0114445201e055888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v96 : All (seed 2 5 1) :=
  certified (seed 2 5 1) 0xa1278608de060178a0a9278983016c2186f0501bc2808f012408280de50c84016c2900f019c40a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v97l : All ⟨⟨1000,2,1,1⟩,⟨200,2,1,0⟩,⟨50,1,0,0⟩,2⟩ :=
  certified ⟨⟨1000,2,1,1⟩,⟨200,2,1,0⟩,⟨50,1,0,0⟩,2⟩ 0x268c78702de43407f0600000176a3006991302bc8701264120000064a82f0d0008b4680de44c85418000b69201bc823040008d459000018b512033c82000000cb50200000112a86950f74dc06c1471062440c01a64480af22c07990901bc82800000c9418e050c8f443c2c10f26740b81ee204c881ce206b880ee228201304a440d7101e440971100800b00e410304b50a027882002c3900f101c8604096a378600097a2c05328fc0d81f620b38812e200f0000043a91c036074881ee20b388128c678881a641404f220800b02002c067110cc8e55e0c82f885413c41b00040894300be21404f104005812e10898eaa3c1905f10e827828096447781e04005806a1409cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v97r : All ⟨⟨10000,1,2,1⟩,⟨2000,1,2,0⟩,⟨500,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000,1,2,1⟩,⟨2000,1,2,0⟩,⟨500,1,1,0⟩,2⟩ 0x14040c037413010c047448c9e40c000501ba2804f150c1701090c740f01000c743819e451838120c05e83e120005e98017c885e001809295017c45009e286318141ed43308000cd42b00000c9515c03c08b133c81500070a7478c1e04384286cc1a06050974210a000e9489c1a0025a83e0000132a2807790c603c0d710205808304bb2c23090508742009050074240c0000948074241401d09438000252118580004a139110118004064a2408f107c0020025053840ae1089a306c20100dd2e3379030100800e94183c802e140006e88013c883e0a0810e8d0a3c8989de40a0380053a44b61e12c07813a2221b3 (by decide +kernel)

theorem v97 : All (seed 2 5 2) :=
  orders ⟨⟨1000,1,1,1⟩,⟨200,1,1,0⟩,⟨50,1,0,0⟩,2⟩ a b (by decide) v97l v97r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v98 : All (seed 2 5 3) :=
  certified (seed 2 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v99 : All (seed 2 5 4) :=
  certified (seed 2 5 4) 0x200760600780500fc14017022906f1161b78d81fe02280a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v100 : All (seed 2 5 5) :=
  certified (seed 2 5 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v101 : All (seed 2 5 6) :=
  certified (seed 2 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v102 : All (seed 2 5 8) :=
  certified (seed 2 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v103 : All (seed 2 5 9) :=
  certified (seed 2 5 9) 0x1001e0800782801e073888d403c0451100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v104 : All (seed 2 6 1) :=
  certified (seed 2 6 1) 0x4ce8f0c11bc82809622416f05012c47919e22c18f05012c45815e28100160600b88462d34f07412c42047642d36f06097c88cc1e06407882f9578a641e0e80b881c1e7909643c1500b10a80b882002c0590a0cd193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v105 : All (seed 2 6 2) :=
  certified (seed 2 6 2) 0xc02f0f41bc2404b02a40045022405b910800982001e22c80f01ac40b7110400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v106 : All (seed 2 6 3) :=
  certified (seed 2 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v107 : All (seed 2 6 4) :=
  certified (seed 2 6 4) 0xc01b82806621401306005c42802e20200760e02580ae044100360400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v108 : All (seed 2 6 5) :=
  certified (seed 2 6 5) 0x400dc1000f0c203c0c71019440471101403b0400dc820016044881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v109 : All (seed 2 6 6) :=
  certified (seed 2 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v110 : All (seed 2 6 8) :=
  certified (seed 2 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v111 : All (seed 2 6 9) :=
  certified (seed 2 6 9) 0x1001e0600d87a01e0b5881b222010016080058092201d888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v112ll : All ⟨⟨1000,2,3,1⟩,⟨200,2,3,0⟩,⟨80,1,1,0⟩,1⟩ :=
  certified ⟨⟨1000,2,3,1⟩,⟨200,2,3,0⟩,⟨80,1,1,0⟩,1⟩ 0x4837f18127c8c093e44037721d014004bd5207b92703cc8b011e4680af20a800002354680af21a03b9110027886015c4180b6231b5f0a61bc4110009067505416c380cf011c0893 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v112lr : All ⟨⟨10000,3,1,1⟩,⟨2000,3,1,0⟩,⟨80,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,3,1,1⟩,⟨2000,3,1,0⟩,⟨80,1,0,0⟩,1⟩ 0x3007f1b02dc9c0f324c07991d02dc88002604c01706dc41271056441691066440dd16e3740b844e2076817042441b710264e8b7132341130d043c8f862648c317218087902c05b8b015e47c0f321e00d80d005c1871031c40b9102d45b8b502e1248816a05c0f9102a4409a5e36c880f321e047919e03c0b710264380de23c07f22034c1c702090000022d44408f2c540f8216207b8824e20ab8823620ab881ae201801f02080130 (by decide +kernel)

theorem v112l : All ⟨⟨1000,2,1,1⟩,⟨200,2,1,0⟩,⟨80,1,0,0⟩,1⟩ :=
  orders ⟨⟨1000,2,1,1⟩,⟨200,2,1,0⟩,⟨80,1,0,0⟩,1⟩ b a (by decide) v112ll v112lr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v112r : All ⟨⟨10000,1,2,1⟩,⟨2000,1,2,0⟩,⟨800,1,1,0⟩,1⟩ :=
  certified ⟨⟨10000,1,2,1⟩,⟨2000,1,2,0⟩,⟨800,1,1,0⟩,1⟩ 0xc6d7c5686f0e01dc84b02604606be181ab91411fc30313042004f0e01bc0990221804b0801bc8400a6064811961d23f0e4c7c2900f110805880811d913 (by decide +kernel)

theorem v112 : All (seed 2 8 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨200,1,1,0⟩,⟨80,1,0,0⟩,1⟩ a b (by decide) v112l v112r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v113 : All (seed 2 8 2) :=
  certified (seed 2 8 2) 0x4f9598c422618807880c0300c02d23009893704c2900f1960682de41d0531221e79110dfc4441314144c880816444413202004f10a02988b01fc4007f09004c08b01bc4780fe1a00f81aa20a48810a00d802002c11c3229a98720be24434f1701bc4786260a38422233790320ec48b6a62f2098ce01e206b62601d20b01212d84009e05380a164144833d1c1a59120d6c260008807a108087c03841605488f12203c0951010027905002c08300ec0800f032e18b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v114 : All (seed 2 8 3) :=
  certified (seed 2 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v115 : All (seed 2 8 4) :=
  certified (seed 2 8 4) 0x2807e0e00b83003621800f122187900a0079d503e0838816e2054880ce221000f101c0330a012c8780de41c013039c40851031c4018026041001e3740d80aa2023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v116 : All (seed 2 8 5) :=
  certified (seed 2 8 5) 0x2003e0800f8300260278880600582901605c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v117 : All (seed 2 8 6) :=
  certified (seed 2 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v118 : All (seed 2 8 8) :=
  certified (seed 2 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v119 : All (seed 2 8 9) :=
  certified (seed 2 8 9) 0x400782001e10009827220ad881ce20738886002c0671046440451100c00b04006c087110400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v120 : All (seed 2 9 1) :=
  certified (seed 2 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v121 : All (seed 2 9 2) :=
  certified (seed 2 9 2) 0x400dc3906f1b036c878126442001e08009884002c41801e21410b00dc285861e05c850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v122 : All (seed 2 9 3) :=
  certified (seed 2 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v123 : All (seed 2 9 4) :=
  certified (seed 2 9 4) 0x300ac180370e403c0a7101e049910a0858280260748883007c45861e022850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v124 : All (seed 2 9 5) :=
  certified (seed 2 9 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v125 : All (seed 2 9 6) :=
  certified (seed 2 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v126 : All (seed 2 9 8) :=
  certified (seed 2 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v127 : All (seed 2 9 9) :=
  certified (seed 2 9 9) 0x1001e1408783001e21401f10c005884003c4a041e0338418e10328408e143820f01dc20470a1c18781d21402001e08009883006c42801e033880ae201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v128 : All (seed 3 1 1) :=
  certified (seed 3 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v129 : All (seed 3 1 2) :=
  certified (seed 3 1 2) 0x5017c0800f015c18004fd3607790f023c878126418013008005817e33c3c0cf223c07804e204c8608ec0c02f1074002816d0e0258a0c187818016225b0f14e03c0a7111300780aa22cc0b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v130 : All (seed 3 1 3) :=
  certified (seed 3 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v131 : All (seed 3 1 4) :=
  certified (seed 3 1 4) 0x1403f0a043c4420f230187824e142810f224187907004c087101dc4407043c3820f0364288861e0ad8506042c802003c0380660e00b814404c065100800980c016c0b9002640045020a02591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v132 : All (seed 3 1 5) :=
  certified (seed 3 1 5) 0xc02f0400dc49013029c40551020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v133 : All (seed 3 1 6) :=
  certified (seed 3 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v134 : All (seed 3 1 8) :=
  certified (seed 3 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v135 : All (seed 3 1 9) :=
  certified (seed 3 1 9) 0x2003c2c117190c3c86021e42c10f20e00f8920c3c82802e21c00f02e440d710324442803e034880ea2201003e0400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v136 : All (seed 3 2 1) :=
  certified (seed 3 2 1) 0x148dbc3c36f22303788812644740de12037912523782a000a06d4580a6064800ce0282a09e234c8f17174c1c117011c210f123c54517011c2105013c1405f20600980aa2061cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v137 : All (seed 3 2 2) :=
  certified (seed 3 2 2) 0x2d96f03a000a156a100b785831e0c02b8a221f7903007c1401b025c40451110c304761282984a03e05c880b223c1805728641d000a05b43809628d7c1e1a207914e03c0971105c08240251e3879101c5c81802e32c0b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v138 : All (seed 3 2 3) :=
  certified (seed 3 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v139 : All (seed 3 2 4) :=
  certified (seed 3 2 4) 0xe01f84807e1600d818e209b8810e01988700fc43803618009824e209b88a0404c127110e00f88f203c4c061e09b8412e10438500600b801002c0886de22037802a021c033031c00d700054049016e2898b6e0a0258a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v140 : All (seed 3 2 5) :=
  certified (seed 3 2 5) 0x1403b0400dc4302262628b900800f82003e01000b016807808e202a881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v141 : All (seed 3 2 6) :=
  certified (seed 3 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v142 : All (seed 3 2 8) :=
  certified (seed 3 2 8) 0x400b8100160400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v143 : All (seed 3 2 9) :=
  certified (seed 3 2 9) 0x400781002601010b05042c84101e03388092202a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v144 : All (seed 3 3 1) :=
  certified (seed 3 3 1) 0xc92782049e121ad82809e2a182013c3609b0701ac82704000fd4781de4440b3029c081002610ca3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v145 : All (seed 3 3 2) :=
  certified (seed 3 3 2) 0x601d82807e12025904003c075102040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v146 : All (seed 3 3 3) :=
  certified (seed 3 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v147 : All (seed 3 3 4) :=
  certified (seed 3 3 4) 0xa01983006e20c01300801d83809644482261408d826e142410f21008590d083c82001e21001710400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v148 : All (seed 3 3 5) :=
  certified (seed 3 3 5) 0x400dc1000f06005c077101d44401003c01805e0200781 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v149 : All (seed 3 3 6) :=
  certified (seed 3 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v150 : All (seed 3 3 8) :=
  certified (seed 3 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v151 : All (seed 3 3 9) :=
  certified (seed 3 3 9) 0x2003c2401709004c4680360d38822e20738830e20538887007c44802e083881ae20438886005c0c7110a00780ce224100f03e440771015440651100401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v152 : All (seed 3 4 1) :=
  certified (seed 3 4 1) 0x5b2de07400142ad42d36f06094c82049e52c5a69e0841b883a00140b687012c50b100b78c07de24067885012c50905bc1404b14080130267478486be44468f20810780200dc45c3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v153 : All (seed 3 4 2) :=
  certified (seed 3 4 2) 0x400ec140330f203c0a91021440951020800b00801b81802603c881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v154 : All (seed 3 4 3) :=
  certified (seed 3 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v155 : All (seed 3 4 4) :=
  certified (seed 3 4 4) 0x500ec1401f05006c40b044c5080f124407884003c48841e0538410a146030f025c20a50811c28a061e08c8410a1460517201c10f0a045c0850a22187810e146051720a00f812e203a8880601581801e02b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v156 : All (seed 3 4 5) :=
  certified (seed 3 4 5) 0xa01d82006e21001f04007c02001604280661040780ca203c881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v157 : All (seed 3 4 6) :=
  certified (seed 3 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v158 : All (seed 3 4 8) :=
  certified (seed 3 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v159 : All (seed 3 4 9) :=
  certified (seed 3 4 9) 0x300ac0800f02007c083003c1400f025c4045110400b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v160 : All (seed 3 5 1) :=
  certified (seed 3 5 1) 0x602d8180a621424f024021000e88202c41708070074a602604388822100000e81d44598b687c42813121c07886085c0650a6602a49e054102801d06405892d03c3f01b1064380002520c0005005a02b0a66098b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v161 : All (seed 3 5 2) :=
  certified (seed 3 5 2) 0x34c8f0721ac4948de2720783a01620280a0a00d419026203309624ca46de1e1b791181bc600b7222d85309012c81b050008946815e41806b21a057804a050c91c24c1c05300d408b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v162 : All (seed 3 5 3) :=
  certified (seed 3 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v163 : All (seed 3 5 4) :=
  certified (seed 3 5 4) 0x1003b03003c0300762a049909012c82002603a8810c42583006e034811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v164 : All (seed 3 5 5) :=
  certified (seed 3 5 5) 0x300bc2084b0600cc0570220400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v165 : All (seed 3 5 6) :=
  certified (seed 3 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v166 : All (seed 3 5 8) :=
  certified (seed 3 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v167 : All (seed 3 5 9) :=
  certified (seed 3 5 9) 0x2003c1000f05002c0951102084b02003c0490220400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v168 : All (seed 3 6 1) :=
  certified (seed 3 6 1) 0xd76de241b7917e1bc740b7225706f06403c04809644e4ede08c002812542d03f29a06c1eb1051c408301e04806f01a4088320ac658a097c270300067a740b323e06b90f01bc83700000cf509017c88300ac4300be16014004bd30067907004c07815e4380b3228077910c02d884013c4100160c40580722211c3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v169 : All (seed 3 6 2) :=
  certified (seed 3 6 2) 0xc02f08212c1c04f01240884042c1880b13028b80ea103e850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v170 : All (seed 3 6 3) :=
  certified (seed 3 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v171 : All (seed 3 6 4) :=
  certified (seed 3 6 4) 0xc01b8480662a03790f012c84802e06b8810a201801f02d44085004c1400b10a00780ca220410961202b808e044100360400f88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v172 : All (seed 3 6 5) :=
  certified (seed 3 6 5) 0x801b82001e0e009812e220280765340f8196202b880ea204310960e01f80f20034811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v173 : All (seed 3 6 6) :=
  certified (seed 3 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v174 : All (seed 3 6 8) :=
  certified (seed 3 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v175 : All (seed 3 6 9) :=
  certified (seed 3 6 9) 0x40078180360600b8804005831016022888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v176 : All (seed 3 8 1) :=
  certified (seed 3 8 1) 0x2264783606000cf4480de4600b3015400770221c86b12d23785a07e26c09811605c149101ec0b81322049c81e1d0078809c28240351ec0780aa203a8880cc25893291b78786de44606f1802dc89ec24c7c0b7204009807012c88d633c18057025c086e0de06015806a044cb3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v177 : All (seed 3 8 2) :=
  certified (seed 3 8 2) 0x148dbc3c36f2230378c016e44f61263e05b902002c03809644b48de2633789879e1c0578a34290530b404c067101280b80aa204530961202f80d20442704090ad4400a60a005802002c093123c580d31040058210435810026061cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v178 : All (seed 3 8 3) :=
  certified (seed 3 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v179 : All (seed 3 8 4) :=
  certified (seed 3 8 4) 0xa01f83802e1400f82ce20638810e20638885003c405003c1401b10800f88104258300760338110400781801601c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v180 : All (seed 3 8 5) :=
  certified (seed 3 8 5) 0x4007c1803b11042589d16dc2404b10a01d8a0600583101602b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v181 : All (seed 3 8 6) :=
  certified (seed 3 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v182 : All (seed 3 8 8) :=
  certified (seed 3 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v183 : All (seed 3 8 9) :=
  certified (seed 3 8 9) 0x1001e0800782801e04a8883004c403002c1001301d4443101603b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v184 : All (seed 3 9 1) :=
  certified (seed 3 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v185 : All (seed 3 9 2) :=
  certified (seed 3 9 2) 0x801b81807e21000f05006c42003621880b13028b80ea101a850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v186 : All (seed 3 9 3) :=
  certified (seed 3 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v187 : All (seed 3 9 4) :=
  certified (seed 3 9 4) 0xc02b0300bc42002608007884002c075110e40580922023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v188 : All (seed 3 9 5) :=
  certified (seed 3 9 5) 0xc02f08212c3c093220400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v189 : All (seed 3 9 6) :=
  certified (seed 3 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v190 : All (seed 3 9 8) :=
  certified (seed 3 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v191 : All (seed 3 9 9) :=
  certified (seed 3 9 9) 0x800f08003c24013061c443802e21801b10a00d884003c44101607c8880800787901e0428816e221000f10e405884003c0970811c20890a0a08580ea101a850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v192 : All (seed 4 1 1) :=
  certified (seed 4 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v193 : All (seed 4 1 2) :=
  certified (seed 4 1 2) 0x608ec3c35f1e024c4b0126281e000c06d5090c4c2430f212187904004c46362612187909604c0c911660280be04007809016c3808f22e067907005c067100400781040258a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v194 : All (seed 4 1 3) :=
  certified (seed 4 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v195 : All (seed 4 1 4) :=
  certified (seed 4 1 4) 0xa01f8682262e10990c043c8b842645020f23418790b004c0b71055c41171021c444002e04b8885006c408043c1c01710c00b889043c0670a1c187900400782cc3fc1000b01802b810a003b8008a043809322406d91 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v196 : All (seed 4 1 5) :=
  certified (seed 4 1 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v197 : All (seed 4 1 6) :=
  certified (seed 4 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v198 : All (seed 4 1 8) :=
  certified (seed 4 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v199 : All (seed 4 1 9) :=
  certified (seed 4 1 9) 0x2003c1410b03003c4c0c36401003e0400988 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v200l : All ⟨⟨1000,2,1,1⟩,⟨400,1,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  certified ⟨⟨1000,2,1,1⟩,⟨400,1,1,0⟩,⟨20,1,0,0⟩,1⟩ 0xa8183033d3425985042603406f025c0420096287091e080258a0b000381ed2430d803e000015a9078001c3ad3430b814e101a84234210609067ab869322144c0c882605841307a06b83ee00ac80252023c06f1162078224347858a2608a08fe40069888012c480c1e03284210830484bd0b4003c3f5424800888fa1d8000097a41500000994a07800202250c109802c00001b6942d090c097a11800503ca158007805a10911bc8b8d661c04988d034c50b214081fa8ce180025a90d018002ad217030004ba424000208950f063c83c0c0011b484000061529503cc51a884c6821721408790a044c0b70a01d11307043c85861e04c85046cd1b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v200r : All ⟨⟨10000,1,1,2⟩,⟨4000,1,1,1⟩,⟨200,1,0,1⟩,1⟩ :=
  certified ⟨⟨10000,1,1,2⟩,⟨4000,1,1,1⟩,⟨200,1,0,1⟩,1⟩ 0x24e3f8730f622987311c070103751c480140350158001045a8b05de43387820e6a190001084a83a000316b5116000a45ad4105c11842e081e090200b419080000b4940c3c843662537f0b41fc500ef21480f818e208b881963535f191ebc8620be2404b91202bc88f624c3807b062408380de4458748fc1423721ee07870a1e42100b0364440b (by decide +kernel)

theorem v200 : All (seed 4 2 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨400,1,1,0⟩,⟨20,1,0,0⟩,1⟩ a c (by decide) v200l v200r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v201l : All ⟨⟨1000,2,1,1⟩,⟨400,2,1,0⟩,⟨20,1,0,0⟩,2⟩ :=
  certified ⟨⟨1000,2,1,1⟩,⟨400,2,1,0⟩,⟨20,1,0,0⟩,2⟩ 0x606b60e029885013c4988f62e05d9001e645c0b323c07791502cc8f81ee49b8f71f03bc8991403f88a01cc1c00f02541db1807ec8b83e64501d322205d88c024c41003e01010b04002c40681204132a307cc8210002097505a12040129d044c8d041e43201310431130f083c8036140401282007c820216023850268d18c4d6c1d05310a82788620e0419287612001f290b81c0032d24a10f01f487807a00041d6842000011295410980e043c01003e08320c0205943b0f00069485e18000b6912c5c1002d0218b82005a02a110300940c4000e1deb5105c16082e06c31304383cf0b0c3c0770844d993 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v201r : All ⟨⟨10000,1,2,1⟩,⟨4000,1,2,0⟩,⟨200,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000,1,2,1⟩,⟨4000,1,2,0⟩,⟨200,1,1,0⟩,2⟩ 0x2023b1b0d7c9406f1360378a6024c49882e03c417044456f21002584009e42004f21002590a412c1402f22644043e0c00d882007c470a1e044850 (by decide +kernel)

theorem v201 : All (seed 4 2 2) :=
  orders ⟨⟨1000,1,1,1⟩,⟨400,1,1,0⟩,⟨20,1,0,0⟩,2⟩ a b (by decide) v201l v201r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v202 : All (seed 4 2 3) :=
  certified (seed 4 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v203 : All (seed 4 2 4) :=
  certified (seed 4 2 4) 0x1c03f07006c20017100c01701601f88802e0bc881ee20738824e208b88252202000b01200b82402dc8a00de418017026985318603c07a02e05180f04404990700bc85a02e08b8823224c3c00f01a00981101bc9581ee42c04f24006990a013c83001600c01708642006e20400b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v204 : All (seed 4 2 5) :=
  certified (seed 4 2 5) 0xa01d83021e12089812e1414017029c288b026054888161b782006e03480a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v205 : All (seed 4 2 6) :=
  certified (seed 4 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v206 : All (seed 4 2 8) :=
  certified (seed 4 2 8) 0x400b8100160400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v207 : All (seed 4 2 9) :=
  certified (seed 4 2 9) 0x400781002600c01314404c075104a440671122c0980aa2023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v208 : All (seed 4 3 1) :=
  certified (seed 4 3 1) 0x1924f08093c1821b0161a7888c1e081806630c1009e040258a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v209 : All (seed 4 3 2) :=
  certified (seed 4 3 2) 0x601d8180562040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v210 : All (seed 4 3 3) :=
  certified (seed 4 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v211 : All (seed 4 3 4) :=
  certified (seed 4 3 4) 0x500cc2003b1201bc83805e41800f01dc4083004c0ab1260e025909015c0590221010b02004c45861e014850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v212 : All (seed 4 3 5) :=
  certified (seed 4 3 5) 0x400dc1000f04003c0771100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v213 : All (seed 4 3 6) :=
  certified (seed 4 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v214 : All (seed 4 3 8) :=
  certified (seed 4 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v215 : All (seed 4 3 9) :=
  certified (seed 4 3 9) 0x1001e0c08583001e0b4888e0c3c802006c0180560400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v216ll : All ⟨⟨1000,2,1,3⟩,⟨400,2,1,2⟩,⟨40,1,0,1⟩,1⟩ :=
  certified ⟨⟨1000,2,1,3⟩,⟨400,2,1,2⟩,⟨40,1,0,1⟩,1⟩ 0xac326270498860120401a9ec04c4380c0000949ac04c46b01e284313210828340353540989fc04c099119609411e2d8078116c3d8960abc3c113025c20f9081808981f2103b8412e104c8421c1e785861e022842 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v216lr : All ⟨⟨10000,3,1,1⟩,⟨400,2,1,0⟩,⟨40,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,3,1,1⟩,⟨400,2,1,0⟩,⟨40,1,0,0⟩,1⟩ 0x220c98e0f66300ed8b819e2600ef1140378a344c1b7044000012e92a06788c0003c31e8b43c0930460000132a22807311800d8a802e0d388492209c8848e212b888b007c48803e0b3883d220f38890007c1371051c41b9111200988c004c0f7110e007888004c40e233c41002622c09882b0c989c12624a08f1090000423508c000022d2440931200498840000011a909c000023508c8096046c0c90879c20a7083e36f8680de2240731164c47f15023c47011e22d17c2bc4f00f02642d319033c47022e084840ee101c07312806981360287c2261d00788b044c0a70a31c0b81ce220801301a42813 (by decide +kernel)

theorem v216l : All ⟨⟨1000,2,1,1⟩,⟨400,2,1,0⟩,⟨40,1,0,0⟩,1⟩ :=
  orders ⟨⟨1000,2,1,1⟩,⟨400,2,1,0⟩,⟨40,1,0,0⟩,1⟩ c a (by decide) v216ll v216lr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v216r : All ⟨⟨10000,1,2,1⟩,⟨4000,1,2,0⟩,⟨400,1,1,0⟩,1⟩ :=
  certified ⟨⟨10000,1,2,1⟩,⟨4000,1,2,0⟩,⟨400,1,1,0⟩,1⟩ 0x90d7c243572060198896d7c3185f20034c069020601991661d23f0508dc85a63e12187903204c413 (by decide +kernel)

theorem v216 : All (seed 4 4 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨400,1,1,0⟩,⟨40,1,0,0⟩,1⟩ a b (by decide) v216l v216r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v217 : All (seed 4 4 2) :=
  certified (seed 4 4 2) 0x801d83007614025906003c069101544082002c0180561c809808e2022881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v218 : All (seed 4 4 3) :=
  certified (seed 4 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v219 : All (seed 4 4 4) :=
  certified (seed 4 4 4) 0x280760a00f83002e205802e1600d88e007c0e71059c4177103a4445002e21c01310c007889005c087103e4442802623830f201401307007c0c7102dc442003620c00f10458930f01bc0b9000d40830096044811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v220 : All (seed 4 4 5) :=
  certified (seed 4 4 5) 0xa01d8586de4458930500ec830096033811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v221 : All (seed 4 4 6) :=
  certified (seed 4 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v222 : All (seed 4 4 8) :=
  certified (seed 4 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v223 : All (seed 4 4 9) :=
  certified (seed 4 4 9) 0xc02b02003c0801f020c00f05007c08710114441802e065888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v224 : All (seed 4 5 1) :=
  certified (seed 4 5 1) 0x5093c5c47b14107c08083602430f00601d8a0a9278983016c2807f08005c0f9100e00781ce207488192202d87f11033c83401604c84013c0c017012440a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v225 : All (seed 4 5 2) :=
  certified (seed 4 5 2) 0x686b63a3d99171a3c87b0e61e0398a011645c0af21e03990c01bc86802e082881d2208b8834e210c86017c440cf222807f1101ec5001b06dc41e91065c4187105dc4167101c00f826e20938822e20540cf224407b1a02bc8f819e43401702200f824e20e48824a209b8834e208b8820e209b8811803b85002607b8822e204480f6260578112043c0cf221c06f028000012ea20800b0461823b231e4c3804b128207818a1058093143866f23746d8700ae04b800ae004c810400ec88b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v226 : All (seed 4 5 3) :=
  certified (seed 4 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v227 : All (seed 4 5 4) :=
  certified (seed 4 5 4) 0x200760600780b414c5809321402b82001600c01300c0259432100371161b782806603b80a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v228 : All (seed 4 5 5) :=
  certified (seed 4 5 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v229 : All (seed 4 5 6) :=
  certified (seed 4 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v230 : All (seed 4 5 8) :=
  certified (seed 4 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v231 : All (seed 4 5 9) :=
  certified (seed 4 5 9) 0x1001e0800782001628681b019c40471100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v232 : All (seed 4 6 1) :=
  certified (seed 4 6 1) 0xc02f8800f634057914022c8e019e42400f07500d81ee20838818a209d8813827c4181b069c405b026053881320800b00a02981001604404be1e1ad84042602c31f043005b2c03dc85809e43c06f20c009807007c10910424408200ec4626b620e0787b01e0538881c33790220ec498b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v233 : All (seed 4 6 2) :=
  certified (seed 4 6 2) 0x300bc0c033108009830026042880ca228a01b02e4407710154450503604e8815a201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v234 : All (seed 4 6 3) :=
  certified (seed 4 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v235 : All (seed 4 6 4) :=
  certified (seed 4 6 4) 0x600dc3105b06c080015a866000015aa14025914023c0b7021602b8292050c5009644280260c00f80ce221801f025c40851100c03310400d81801e02b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v236 : All (seed 4 6 5) :=
  certified (seed 4 6 5) 0x801b82001e1e80981722033888161b782807602c80a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v237 : All (seed 4 6 6) :=
  certified (seed 4 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v238 : All (seed 4 6 8) :=
  certified (seed 4 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v239 : All (seed 4 6 9) :=
  certified (seed 4 6 9) 0x1001e0600d90d03602b8812e220100160400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v240l : All ⟨⟨1000,1,1,2⟩,⟨400,1,1,1⟩,⟨80,1,0,1⟩,1⟩ :=
  certified ⟨⟨1000,1,1,2⟩,⟨400,1,1,1⟩,⟨80,1,0,1⟩,1⟩ 0x2b0c78a03262008782140b790861bc47b63e21009897c05c069110c0381002d1608790b083c998189af8cb11e16025915603c095101202d91148298380964380af2261c1714104c87881641c20b214205909406c05510114444b1291f8a382e14809881d98b88bc2e1a3059024001400ea96070cde41d03f0b607c05301e04c880f02dc88b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v240r : All ⟨⟨10000,2,1,1⟩,⟨400,1,1,0⟩,⟨80,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,2,1,1⟩,⟨400,1,1,0⟩,⟨80,1,0,0⟩,1⟩ 0x603261a0c790801bc47013e1c047909004c082004c05a061812f437041200d405082c042060012f52c03600801f022c8c31e2815787011628430de25c6b31d1c5c105081a20b818a10541d3210c4c0990821c202600000fb487043c11a22e4783849643849f074002201a82d42111623c1c04b210037906407c0c71032ca38de282b791411ec5051300e105820c82f88b61fc3408f2314098232206c88192204593 (by decide +kernel)

theorem v240 : All (seed 4 8 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨400,1,1,0⟩,⟨80,1,0,0⟩,1⟩ c a (by decide) v240l v240r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v241 : All (seed 4 8 2) :=
  certified (seed 4 8 2) 0x808ec784730f086c0b882e04004b1140278a2833790400bc44043e0a00f883003c488c1e01b8501a0c78e8f662404789406dc680ef12a06588c043c11a2c0eb8682260887b31f034c498c1604470f0168480ae12009811604788819e40a8000044a88c01ecae01b020401302b0c787b0e624e08f111044003b52702d312022c4a015e23c08b12c0678a1a0c786011624c0ef1120458a2308784a02e23e00f11b007885006c0b5083a4280802640995863c2d05712704788f61ec4d64261280b88e802c4b701e20a83261e03988f043c0c816605d8093027c0c5010a00d814a107b8421c1e7808026089a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v242 : All (seed 4 8 3) :=
  certified (seed 4 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v243 : All (seed 4 8 4) :=
  certified (seed 4 8 4) 0xa01f83802e0e009886002c48861e402801e12009816a207b8810a20738884006c40900fc3404f21c02790800bc82003e01001f00800582962041001e0800780f2201b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v244 : All (seed 4 8 5) :=
  certified (seed 4 8 5) 0x2003e1c1b78a016e28180160c40580ee202b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v245 : All (seed 4 8 6) :=
  certified (seed 4 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v246 : All (seed 4 8 8) :=
  certified (seed 4 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v247 : All (seed 4 8 9) :=
  certified (seed 4 8 9) 0x400782001e08005883003c403002c1001702dc443901605b88156201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v248 : All (seed 4 9 1) :=
  certified (seed 4 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v249 : All (seed 4 9 2) :=
  certified (seed 4 9 2) 0x100370e41bc5c0b722805b910a08582001e042840ce142c30f20600b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v250 : All (seed 4 9 3) :=
  certified (seed 4 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v251 : All (seed 4 9 4) :=
  certified (seed 4 9 4) 0x300ac1003710a0858200260428418e142c30f20400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v252 : All (seed 4 9 5) :=
  certified (seed 4 9 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v253 : All (seed 4 9 6) :=
  certified (seed 4 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v254 : All (seed 4 9 8) :=
  certified (seed 4 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v255 : All (seed 4 9 9) :=
  certified (seed 4 9 9) 0x2003c2010b07042c1370a0e085814a141801b019c447061e43900f015c40451101810b07003c079101dc441803621000f021c20a70825c282821601a850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v256 : All (seed 5 1 1) :=
  certified (seed 5 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v257 : All (seed 5 1 2) :=
  certified (seed 5 1 2) 0xaf6de322db90c4d7c2844b20a41d8a016e4658b097c230309807a2c30f202430f0e143c880a2e402007621405f02003c04b060013f48015e4440af218045907006c0a710214401001e051c3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v258 : All (seed 5 1 3) :=
  certified (seed 5 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v259 : All (seed 5 1 4) :=
  certified (seed 5 1 4) 0x1403f13046c618300007a22710dec42051091c42471091c42471091c42471091c42471091c4347112200d890007c48003e15b888f005c4780360d3884ae224c01f059c42491051441871061c41871089c44680360b3883ee222401f1af80f820e20a4881ca20cb8887004c5fe03e06b8812e2220017035c445821e04c8519145c806007c2801703dc40a51021c4077110a0098252221401b022c40671100800f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v260 : All (seed 5 1 5) :=
  certified (seed 5 1 5) 0x300bc1003729a07c0991019440771020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v261 : All (seed 5 1 6) :=
  certified (seed 5 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v262 : All (seed 5 1 8) :=
  certified (seed 5 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v263 : All (seed 5 1 9) :=
  certified (seed 5 1 9) 0x800f09043c4420f015c287041e44830f20c085935a07c0891021c4085101544428026032881322201003e0800b80b2201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v264 : All (seed 5 2 1) :=
  certified (seed 5 2 1) 0x1e6478584de1e207820802589191bc383cf1119bc1020f01630780b41904b0321000016809c40931f1b78a0b6e41d0500036ac40b7041c00e70019c086201e075880a403c0b816e410037009c08b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v265 : All (seed 5 2 2) :=
  certified (seed 5 2 2) 0x7991e2833785881e01821700e14791a0802589491bc342af1119bc2c50f01685b41e16187900c82586401e02a881263e36f1416dc840100006d5b016e0a48022e007b80152043508f0e02bca18a403c0b816e46c0ff012c08b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v266 : All (seed 5 2 3) :=
  certified (seed 5 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v267 : All (seed 5 2 4) :=
  certified (seed 5 2 4) 0xe01f8380361800d824e20c38816e2093882ae20438880600b813223ca80d7039c0077004a4088011e45008f021c08880de03b801f2046a06f1401bc90816e4640b722643009626069906012c8420963607f91320400b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v268 : All (seed 5 2 5) :=
  certified (seed 5 2 5) 0x500ec1003710a08783003603b8885042c80700ec1800b00800580400dc83006e023811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v269 : All (seed 5 2 6) :=
  certified (seed 5 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v270 : All (seed 5 2 8) :=
  certified (seed 5 2 8) 0x2005c0800b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v271 : All (seed 5 2 9) :=
  certified (seed 5 2 9) 0x800f02004c01802608005812e201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v272 : All (seed 5 3 1) :=
  certified (seed 5 3 1) 0xc92784049e05c042001d0cc004803542840b2050002001d40d8403803a0d8005004a999af84c344132660a8cb6080002802503c05b049c04a899e20207811033c0c7014681807e30c1009e0a02982809e40c01f027440a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v273 : All (seed 5 3 2) :=
  certified (seed 5 3 2) 0x300ec0800f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v274 : All (seed 5 3 3) :=
  certified (seed 5 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v275 : All (seed 5 3 4) :=
  certified (seed 5 3 4) 0x500cc0c01300c08789861e0638408e145c51722828b900c01b83805e04b8103004c02002e02b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v276 : All (seed 5 3 5) :=
  certified (seed 5 3 5) 0x1003704003c1c01302644401003c01805e0200781 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v277 : All (seed 5 3 6) :=
  certified (seed 5 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v278 : All (seed 5 3 8) :=
  certified (seed 5 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v279 : All (seed 5 3 9) :=
  certified (seed 5 3 9) 0x40078582262610790d043c85821e42010b21a00781ee207c8816e208b8814e2053880ea221c013025c4065110a00f80aa221400f029c40971100801b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v280 : All (seed 5 4 1) :=
  certified (seed 5 4 1) 0x7c6de282db91791bc25000903fae40ff12615787012e21804b1468908de2a0498a0641b88f323c14000404ea08013041824b22824787041e0438402004c10200dc61cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v281 : All (seed 5 4 2) :=
  certified (seed 5 4 2) 0x1003b02002c0280663700b814e200800b00802591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v282 : All (seed 5 4 3) :=
  certified (seed 5 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v283 : All (seed 5 4 4) :=
  certified (seed 5 4 4) 0xa01d82803e0a00d80ca220602261a08791a0c3c8c861e46030f21a087908005c087110c00980ce221401f01a4442001e0328880a00983003e06b880ee221801704644067112d00b808a201b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v284 : All (seed 5 4 5) :=
  certified (seed 5 4 5) 0xa01d82006e21001f04007c03802608c881b6204280660600581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v285 : All (seed 5 4 6) :=
  certified (seed 5 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v286 : All (seed 5 4 8) :=
  certified (seed 5 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v287 : All (seed 5 4 9) :=
  certified (seed 5 4 9) 0x60158180360400b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v288 : All (seed 5 5 1) :=
  certified (seed 5 5 1) 0xa1278988de1e03b89402cc421000a00b410e1082a49e260c05b03014c1c06f00dc08a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v289 : All (seed 5 5 2) :=
  certified (seed 5 5 2) 0x1e6478a896604005820601989491bc178005036a3805f025c00650019c05062141201a82002c87b01e032880ce2012888064198931f1b78a0b6e4470930801bc8b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v290 : All (seed 5 5 3) :=
  certified (seed 5 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v291 : All (seed 5 5 4) :=
  certified (seed 5 5 4) 0x1003b03003c03006e1a03790500bc8d402e05b880ce2023881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v292 : All (seed 5 5 5) :=
  certified (seed 5 5 5) 0xc02f0600cc6e017035c40771020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v293 : All (seed 5 5 6) :=
  certified (seed 5 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v294 : All (seed 5 5 8) :=
  certified (seed 5 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v295 : All (seed 5 5 9) :=
  certified (seed 5 5 9) 0x400782001e0a009814e220c00f100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v296 : All (seed 5 6 1) :=
  certified (seed 5 6 1) 0xc02f8581261604790f024c0c5021e049820e044e0931502bc85811e44cdf19e2606791320800b003c040021d058000032d41808b207020001dd0b400003f541808b226638cf0a023c89701e012881321825f02e001408e844002201682626787019622031704682704000ad48816643008f204005810e91f87b81e18c0b8826e0988301e23031305242820416402046e0a109804a10898b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v297 : All (seed 5 6 2) :=
  certified (seed 5 6 2) 0xc02f04004c1800f02a440a71025c442002e02c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v298 : All (seed 5 6 3) :=
  certified (seed 5 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v299 : All (seed 5 6 4) :=
  certified (seed 5 6 4) 0x1803705004c1400b019c4403004c04006e0e0098152201801700a00b80a01bc8580de016811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v300 : All (seed 5 6 5) :=
  certified (seed 5 6 5) 0x400dc1000f2d806c0b7105e440f71035c440500ec1401f029c406b1021803725036c099021a03790400bc84901e033880ce201b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v301 : All (seed 5 6 6) :=
  certified (seed 5 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v302 : All (seed 5 6 8) :=
  certified (seed 5 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v303 : All (seed 5 6 9) :=
  certified (seed 5 6 9) 0x400781803600800b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v304 : All (seed 5 8 1) :=
  certified (seed 5 8 1) 0x3e36f1416dc8bc8de36349906a001e0da9001bc42900060bb43809624020f02e42055084681905e23cc8f251bdc4408f104009820c125914123c5c6130040098206017810026061cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v305 : All (seed 5 8 2) :=
  certified (seed 5 8 2) 0x1e647845000a0bf4a811e21401b02dc2010016086215e25246f171a4c8320a0a00d4410b0000f40d220128886206c0a710094440fa1bc2005301dc00250224c7c6de282db905812001fa82a0000132a2004980d200128105e1e000da8d01bc84009e02a8004a044cb3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v306 : All (seed 5 8 3) :=
  certified (seed 5 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v307 : All (seed 5 8 4) :=
  certified (seed 5 8 4) 0x500fc1c01707004c077101d4442801e03b8880a0078280360428884007c0551100800f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v308 : All (seed 5 8 5) :=
  certified (seed 5 8 5) 0x800f82806e21403b1322db82006e28180160c40581b62023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v309 : All (seed 5 8 6) :=
  certified (seed 5 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v310 : All (seed 5 8 8) :=
  certified (seed 5 8 8) 0x2005c0800b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v311 : All (seed 5 8 9) :=
  certified (seed 5 8 9) 0x40078200260600f8806005818036054888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v312 : All (seed 5 9 1) :=
  certified (seed 5 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v313 : All (seed 5 9 2) :=
  certified (seed 5 9 2) 0x400dc1000f05003c0a710154441803601c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v314 : All (seed 5 9 3) :=
  certified (seed 5 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v315 : All (seed 5 9 4) :=
  certified (seed 5 9 4) 0x300ac1001304003c065111880780f22024888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v316 : All (seed 5 9 5) :=
  certified (seed 5 9 5) 0xc02f0400dc3d00f031c40771020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v317 : All (seed 5 9 6) :=
  certified (seed 5 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v318 : All (seed 5 9 8) :=
  certified (seed 5 9 8) 0x2005c0c0170 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v319 : All (seed 5 9 9) :=
  certified (seed 5 9 9) 0x1001e1000983802e228013035c40951029c4075110e007814e20328885002c075110800980ae2202001e0e00781562032880aa221c00f022c4077101544045110400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v320 : All (seed 6 1 1) :=
  certified (seed 6 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v321 : All (seed 6 1 2) :=
  certified (seed 6 1 2) 0x508bc1c23b0d01bc503a04120128d105c84863641001b11084c3803d1a20b904082c9980a02f81001e01805b0e02bc81001e042809e220578172040c01302e440a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v322 : All (seed 6 1 3) :=
  certified (seed 6 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v323 : All (seed 6 1 4) :=
  certified (seed 6 1 4) 0x2807e2008b87822643c11324c18990c005c45003622401711000d89d404c09910264451882604c841d21053850e083c809044c2401711000b886006c47042604b850e083c0990a01403b0500bc82802603b8814e2041001e0400f88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v324 : All (seed 6 1 5) :=
  certified (seed 6 1 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v325 : All (seed 6 1 6) :=
  certified (seed 6 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v326 : All (seed 6 1 8) :=
  certified (seed 6 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v327 : All (seed 6 1 9) :=
  certified (seed 6 1 9) 0x1001e1200d87002e09b8826e209b8888004c44802622c10f216087906004c42802621000f10800d81f22201003e0800780aa201c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v328 : All (seed 6 2 1) :=
  certified (seed 6 2 1) 0x5b2de08c001833542016f068000e27ea100b7907043cb471f216107905042c81801e2218b4d3c1083b12023f83041600c03b142db4f1ad43c5e80f0564448402608c88814d8984062e405869e222b790b0d3c899c1e1c28790b102c805085c01007632e18b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v329 : All (seed 6 2 2) :=
  certified (seed 6 2 2) 0xa117838476220498a0a10d87062e0e5840ea1410213202034f07017c0801f02178009066a3808f02a4050805bc178003096a8780fe2a05791502bc8680e642801f055c401003e04700fe2805791402bc8600de43001b04dc4177103dc4097100a00f810a0878302260438505042c82802e033880ce2211a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v330 : All (seed 6 2 3) :=
  certified (seed 6 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v331 : All (seed 6 2 4) :=
  certified (seed 6 2 4) 0x1c03f07006c20013021c4403005c0400762a40781aa2083881f2201800f01e037911001b83801e04b8803005c1181fe441805e20400b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v332 : All (seed 6 2 5) :=
  certified (seed 6 2 5) 0x280760e08982821e47461b016c280400dc2480f03a44028076054811 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v333 : All (seed 6 2 6) :=
  certified (seed 6 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v334 : All (seed 6 2 8) :=
  certified (seed 6 2 8) 0x1002e0400582002e01c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v335 : All (seed 6 2 9) :=
  certified (seed 6 2 9) 0x1001e04009803004c0c01b10400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v336 : All (seed 6 3 1) :=
  certified (seed 6 3 1) 0x402783049e1218782801623641709607c055116601843601924f13705c7461b049c28a0a2e0968505402c406483c2430f02e4281842e4098b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v337 : All (seed 6 3 2) :=
  certified (seed 6 3 2) 0x601d82805e28049905005c055102040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v338 : All (seed 6 3 3) :=
  certified (seed 6 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v339 : All (seed 6 3 4) :=
  certified (seed 6 3 4) 0x140330800dc3005f27500d81b2208c8814e20528816e206b880f22041802601003b05002c11910424408a046c2c10f21e107909042c8380360428884007c41801e20c01f11e18980ca102b850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v340 : All (seed 6 3 5) :=
  certified (seed 6 3 5) 0x400dc1000f05002c0471100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v341 : All (seed 6 3 6) :=
  certified (seed 6 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v342 : All (seed 6 3 8) :=
  certified (seed 6 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v343 : All (seed 6 3 9) :=
  certified (seed 6 3 9) 0x800f06042c4020f019c20b708114285841e40c013100401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v344 : All (seed 6 4 1) :=
  certified (seed 6 4 1) 0x6208121fa834000a132a040098058081e15a884002419e862000019e941405304003c08c4d6c2130f025307858a1e404a0a616c0b813806c13910114402a026013881262c2d0c0707f4d89265205b812e00438005202780b700a405001fe28804de160878272100801300c02588c024c533 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v345 : All (seed 6 4 2) :=
  certified (seed 6 4 2) 0x1003b0700bc24013041c40d710264402802602004b220800b00601f82002e033881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v346 : All (seed 6 4 3) :=
  certified (seed 6 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v347 : All (seed 6 4 4) :=
  certified (seed 6 4 4) 0x280760a00f8480360528822e206b8814a2204821e7638f91f104c0870a1a107905003c42802e20280260a00d885005c418036201805e0400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v348 : All (seed 6 4 5) :=
  certified (seed 6 4 5) 0x1403b0400dc1804b221001f06004c077100800f80d6202a881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v349 : All (seed 6 4 6) :=
  certified (seed 6 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v350 : All (seed 6 4 8) :=
  certified (seed 6 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v351 : All (seed 6 4 9) :=
  certified (seed 6 4 9) 0x300ac0800f02007c083003c3080f01ec408910114441803e02a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v352 : All (seed 6 5 1) :=
  certified (seed 6 5 1) 0x1424f1311dc2804f11e18f82b610438411104c1170831c2105493c4c180b60c02d8300a64d681f02ec41291019c40b7101944084012c0c013015440a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v353 : All (seed 6 5 2) :=
  certified (seed 6 5 2) 0x1816f13c2bc2a00f02004f8b819e4680ef22c069909007c01001610c920bcc0800b042c34f07013c49863e2c209921183c900c1e46c50f21a00f832e2234013059c41051031c4137110a00788121878480260628812e220800b10148009066a1404f0094050b0811784047614025887012c506084c4041f039c285081e40c00f0154440b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v354 : All (seed 6 5 3) :=
  certified (seed 6 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v355 : All (seed 6 5 4) :=
  certified (seed 6 5 4) 0x400ec0c00f00801d830096444209e1680b80ce203c88f06004c0b910060058430a02591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v356 : All (seed 6 5 5) :=
  certified (seed 6 5 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v357 : All (seed 6 5 6) :=
  certified (seed 6 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v358 : All (seed 6 5 8) :=
  certified (seed 6 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v359 : All (seed 6 5 9) :=
  certified (seed 6 5 9) 0x1001e0800783002603a8810a220c00b100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v360 : All (seed 6 6 1) :=
  certified (seed 6 6 1) 0x28296121ab82843601d800389fa1c06f10400582341c05f04002c01001e043a2964636d8500be05b8018e00128086012c509417c1d00f00a805805012c893 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v361 : All (seed 6 6 2) :=
  certified (seed 6 6 2) 0xc02f0300ec42821608009810a101a850b083c0350a0400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v362 : All (seed 6 6 3) :=
  certified (seed 6 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v363 : All (seed 6 6 4) :=
  certified (seed 6 6 4) 0x3006e1001b86009642400b029440971025440a51021c10b05004c0a9082142828026052840921414013019c20850a01d04f07013c2004f21e02b82b200e58108004c09b1029c406710364407510864100360a00b80aa202a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v364 : All (seed 6 6 5) :=
  certified (seed 6 6 5) 0x400dc1000f05002c0471101403b04003c055100a02591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v365 : All (seed 6 6 6) :=
  certified (seed 6 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v366 : All (seed 6 6 8) :=
  certified (seed 6 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v367 : All (seed 6 6 9) :=
  certified (seed 6 6 9) 0x1001e0600d81803e20100160400988 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v368 : All (seed 6 8 1) :=
  certified (seed 6 8 1) 0xd0301c1fd3e2498e812603a809e02dc4400962918db6280498052024c0b7142d35307413c4586a6114004c33d45c47315106c0580ae28706a62003b8a098082402542809818e208d8892105c0a50a090003402d440417045c280300cc6184e040a13285a000c176a0bc001c32d417800305da1c04f141c04b146a89950c2e44020f20a00788e083c0570a0a0058808085810016211cb (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v369 : All (seed 6 8 2) :=
  certified (seed 6 8 2) 0x2416f0e823c2808f0520000216a1e049816a050c85e000c25aa0400580b0d3c2806f0e022c8630ee2642f00120cd510903c3c50f2202078c8c26474713220207908004c43802e03288cb03431b09006c43001e2148009006a8100162058708bc1c21b07084c808084c3840f20800d881011d8780de21420f040c02b01004c08b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v370 : All (seed 6 8 3) :=
  certified (seed 6 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v371 : All (seed 6 8 4) :=
  certified (seed 6 8 4) 0x2807e0e00b83003e21800f01d44405003c1801310c00b886042c802003c03006e0a00980ca200c00b01003791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v372 : All (seed 6 8 5) :=
  certified (seed 6 8 5) 0x2003e0800f8380260328816e220180160c40580d22043888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v373 : All (seed 6 8 6) :=
  certified (seed 6 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v374 : All (seed 6 8 8) :=
  certified (seed 6 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v375 : All (seed 6 8 9) :=
  certified (seed 6 8 9) 0x400782001e0a00580d2221001302dc4403002c0c01f10400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v376 : All (seed 6 9 1) :=
  certified (seed 6 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v377 : All (seed 6 9 2) :=
  certified (seed 6 9 2) 0x400dc0c02b1080078280260358884007c097110800580ce2035888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v378 : All (seed 6 9 3) :=
  certified (seed 6 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v379 : All (seed 6 9 4) :=
  certified (seed 6 9 4) 0x60158cb12610025908013c81803604200260c00b8172221000f02e44418036024888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v380 : All (seed 6 9 5) :=
  certified (seed 6 9 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v381 : All (seed 6 9 6) :=
  certified (seed 6 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v382 : All (seed 6 9 8) :=
  certified (seed 6 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v383 : All (seed 6 9 9) :=
  certified (seed 6 9 9) 0x1001e140878a041e06b850b043c8402164a461b20c00b8232221001f106007880800782803604b8883002c41802605e888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v384 : All (seed 8 1 1) :=
  certified (seed 8 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v385 : All (seed 8 1 2) :=
  certified (seed 8 1 2) 0x269af84107621882f10e11d90508ac8684be1410f80b00c2601e94143c86862644040f22920b85b01e2cc0f0d7c5c60f04584731a183c04041e082807620c02f1861405f02003c0c41361ac07817033c83009642e830009fa108000044a82a00000a9505e0000196a2e06990e023c83801e04b8803003c2190c02b82809640c00f01a440a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v386 : All (seed 8 1 3) :=
  certified (seed 8 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v387 : All (seed 8 1 4) :=
  certified (seed 8 1 4) 0xa01f8982362808991e084c89021e46020f21e087918083c87021e42c01f11200f88d007c1271031c4127102dc443802622801b029c40f71049c443001623820f201801f07006c085110a009887004c0771035c40651101403304002c030096441001e0400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v388 : All (seed 8 1 5) :=
  certified (seed 8 1 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v389 : All (seed 8 1 6) :=
  certified (seed 8 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v390 : All (seed 8 1 8) :=
  certified (seed 8 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v391 : All (seed 8 1 9) :=
  certified (seed 8 1 9) 0x800f05042c8871f20e08781b21033840ca1401003e0400588 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v392l : All ⟨⟨1000,1,1,2⟩,⟨800,1,1,1⟩,⟨20,1,0,1⟩,1⟩ :=
  certified ⟨⟨1000,1,1,2⟩,⟨800,1,1,1⟩,⟨20,1,0,1⟩,1⟩ 0x94d7c1904b11f448641fd3032f81e0008009404a001601281b0004c6750d0003002d08d15197c0d0004004a01f000b009415137c4041304687b0be2500980c607c089617c1980f024c8c8383fa1a048001ba480000707f5580de2b38ffe440378a7a36d9110dbc8282960a02780d20299b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v392rll : All ⟨⟨10000,4,1,1⟩,⟨800,3,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,4,1,1⟩,⟨800,3,1,0⟩,⟨20,1,0,0⟩,1⟩ 0x2e2cf89813e2e059911c04d8881664419000a08950c027c1c00f01004b911605f85817622c0b712005f8900360a38828e20cc8828e20ac8838e206b8812a05f87003602c01b031c4085006c1c01b045c442802621801f04e44077110685bf12026c4801762e079912205f82500000994552044c0d3207400002a543c01f076441071041c41bb1041c40b71024c0bf0f006c1291006c00002a553e81f076440e71039c40c91029c401801e045a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v392rlr : All ⟨⟨10000000,3,4,1⟩,⟨80000,2,3,0⟩,⟨200,1,1,0⟩,1⟩ :=
  certified ⟨⟨10000000,3,4,1⟩,⟨80000,2,3,0⟩,⟨200,1,1,0⟩,1⟩ 0x3c47f0c01fc580cf222e8280097a4809324007794ba07c1371065c404803e053881ae204588ee1c0678a (by decide +kernel)

theorem v392rl : All ⟨⟨10000,3,1,1⟩,⟨800,2,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  orders ⟨⟨10000,3,1,1⟩,⟨800,2,1,0⟩,⟨20,1,0,0⟩,1⟩ a b (by decide) v392rll v392rlr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v392rr : All ⟨⟨1000000,2,3,1⟩,⟨8000,1,2,0⟩,⟨200,1,1,0⟩,1⟩ :=
  certified ⟨⟨1000000,2,3,1⟩,⟨8000,1,2,0⟩,⟨200,1,1,0⟩,1⟩ 0x121af8486ae41404f1 (by decide +kernel)

theorem v392r : All ⟨⟨10000,2,1,1⟩,⟨800,1,1,0⟩,⟨20,1,0,0⟩,1⟩ :=
  orders ⟨⟨10000,2,1,1⟩,⟨800,1,1,0⟩,⟨20,1,0,0⟩,1⟩ a b (by decide) v392rl v392rr

theorem v392 : All (seed 8 2 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨800,1,1,0⟩,⟨20,1,0,0⟩,1⟩ c a (by decide) v392l v392r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v393 : All (seed 8 2 2) :=
  certified (seed 8 2 2) 0x14c144833d1a1a5913223c43843601020b022da986b0a6214840002ca3805f214025911290d83c000e00f410a140224160cc8a6a618c30001fd2e02983d6047806f22c037911482588608ec82845612185815210898f11cc44800c097a780b313c0678a1c235907017c473051d00f422000900b516183c85802620801f12fb0986d01e21c40b2660703260ec000c2e53208983b2103c10f043418b212037882007c01803e08009883004c4232b0c989b0e61ec09812b4478846100601294a05c4cf026203a0be2148003877a8282960a08580761089a3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v394 : All (seed 8 2 3) :=
  certified (seed 8 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v395 : All (seed 8 2 4) :=
  certified (seed 8 2 4) 0x700fc1c01b0d006c1d7104dc41771045c4177102d44403005c0720a61c80982ee202804b21c029842000009d51601bc8780a60958109006c05002e0c48812e200c01708643007612025904004c0adc3fc2804b01dc0075021002590500bc0570220400b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v396 : All (seed 8 2 5) :=
  certified (seed 8 2 5) 0x280760a00b910e3e43500f021c40651101c14b05043c02006e03b80a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v397 : All (seed 8 2 6) :=
  certified (seed 8 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v398 : All (seed 8 2 8) :=
  certified (seed 8 2 8) 0x400b8100160400d88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v399 : All (seed 8 2 9) :=
  certified (seed 8 2 9) 0x400781002600c01304006c059110400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v400 : All (seed 8 3 1) :=
  certified (seed 8 3 1) 0x3249e0c1278606b60e0278a0810985062e02b850860804f0a61bc2c07301a408380de0b0000036d0848109022c81002610ca3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v401 : All (seed 8 3 2) :=
  certified (seed 8 3 2) 0x180760e01f86009641802b20e00d816e2052880aa201401f0214407b102040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v402 : All (seed 8 3 3) :=
  certified (seed 8 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v403 : All (seed 8 3 4) :=
  certified (seed 8 3 4) 0x500cc1803710600980500fc1402f20800780f62042821e4438f90b084c0d90a0400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v404 : All (seed 8 3 5) :=
  certified (seed 8 3 5) 0x1003704003c1000b100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v405 : All (seed 8 3 6) :=
  certified (seed 8 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v406 : All (seed 8 3 8) :=
  certified (seed 8 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v407 : All (seed 8 3 9) :=
  certified (seed 8 3 9) 0x400784802e1a00d81b2206b881ae20528812e222401b02544087110e0078152222001302d44075102a4442003e20c00f100401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v408l : All ⟨⟨1000,1,1,2⟩,⟨800,1,1,1⟩,⟨40,1,0,1⟩,1⟩ :=
  certified ⟨⟨1000,1,1,2⟩,⟨800,1,1,1⟩,⟨40,1,0,1⟩,1⟩ 0x3a87e22f0b83a01e201d030508741d00060975058000c15285e000019692820d821284788720e1601699104c1870a1010590c407c065110a8058846118281043a178001864a0e8000043a515832c4ad41e108058809c2c0c02d2980d891c03c580e3e462e1707402c44c01632c03e100406e95c12c41c080200749e016202308020074310c0000b497c02c650e3e4180ffe4644931b02dc5081b602a808a01bc4b01fe289b3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v408r : All ⟨⟨10000,2,1,1⟩,⟨800,1,1,0⟩,⟨40,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,2,1,1⟩,⟨800,1,1,0⟩,⟨40,1,0,0⟩,1⟩ 0x12018304bd0f0183003d5230b80ae10228500400982801620baade288378880de4424060c00940b41bc1c04b224d7af05c0e001d685012c82809e44a25de1e865883a0600132a2a04c0c910208818004ba41002604009806a2211a36614030482ca1a800703da8200800069489412c0e8000045a894b5bc138004834a3c06f1421000704ea2020b00bc00002b521c04b1446faf02800120ce8d143c05708467aaf13c22c42309000694f81e6446831e1a045885012c50b400261da9902cc43809621404f10a8000826d1a039899033c441000010b495044c0a9084dc2149086a38f81b1c7c11a668d993 (by decide +kernel)

theorem v408 : All (seed 8 4 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨800,1,1,0⟩,⟨40,1,0,0⟩,1⟩ c a (by decide) v408l v408r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v409 : All (seed 8 4 2) :=
  certified (seed 8 4 2) 0x1003b0500cc6901305a440791025440871020800b00801b81801e02c881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v410 : All (seed 8 4 3) :=
  certified (seed 8 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v411 : All (seed 8 4 4) :=
  certified (seed 8 4 4) 0xa01d82803e0a00d88100879a8e3e42010b21a089810e105b8504003c405042c8871f21410780ee140180560800980ca203b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v412 : All (seed 8 4 5) :=
  certified (seed 8 4 5) 0x500ec1403b0a01bc88500ec1804b22c07f91 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v413 : All (seed 8 4 6) :=
  certified (seed 8 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v414 : All (seed 8 4 8) :=
  certified (seed 8 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v415 : All (seed 8 4 9) :=
  certified (seed 8 4 9) 0x300ac0800f02007c083003c1400b01d44055110800b80aa201c888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v416 : All (seed 8 5 1) :=
  certified (seed 8 5 1) 0x3a49e0a1278b88ee5a30982ea10938428e101e0007007a03041e00c02b141824b04084c1430602d8180a623a0970f024c10b021603d87011e40d8000044a86811642401b039c40a7104244095100c4058172210ca3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v417ll : All ⟨⟨1000,2,2,1⟩,⟨800,2,1,0⟩,⟨50,1,0,0⟩,2⟩ :=
  certified ⟨⟨1000,2,2,1⟩,⟨800,2,1,0⟩,⟨50,1,0,0⟩,2⟩ 0x4f030b10d4210100089486012c43f030b00d44002621000b100800b05002c40a224181da9d0ebc7c0d3112c00300350e48422b98789061e044850158583c03d0cc002402d06b8502002c804412c1004b01d408932ed5783b00080ed508e001625e86012c514683c442132201078112141d0600006a089101144402002c0800b01542833275478c8d26100278970b4c580d71221078112108d0f61fc3180f041c407c03607b88108825889882c0800b02e42813 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v417lr : All ⟨⟨10000,2,1,2⟩,⟨8000,2,1,1⟩,⟨50,1,0,0⟩,2⟩ :=
  certified ⟨⟨10000,2,1,2⟩,⟨8000,2,1,1⟩,⟨50,1,0,0⟩,2⟩ 0x15463c6c2af2140a591881fc8c0af21602591f43cc150000055a8580de4118000054a89016e44009302540a193703f9701ae43004f21402590d01fc170000054a82f00000bb50b01bc89816640d800004ba880126043811b026c1f90029c0085028648a21e2c107908042c8c202606d8810e20a3880ea22cf017021c41591051c40651100800b0 (by decide +kernel)

theorem v417l : All ⟨⟨1000,2,1,1⟩,⟨800,2,1,0⟩,⟨50,1,0,0⟩,2⟩ :=
  orders ⟨⟨1000,2,1,1⟩,⟨800,2,1,0⟩,⟨50,1,0,0⟩,2⟩ b c (by decide) v417ll v417lr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v417r : All ⟨⟨10000,1,2,1⟩,⟨8000,1,2,0⟩,⟨500,1,1,0⟩,2⟩ :=
  certified ⟨⟨10000,1,2,1⟩,⟨8000,1,2,0⟩,⟨500,1,1,0⟩,2⟩ 0x229af848456418833116825828056446b6be1612f82806628686be11400382752420b821c1ab91b11fc6441302018780e014c5261a4c7050f02620580e014c50500cc4510d61040580ae2065c3 (by decide +kernel)

theorem v417 : All (seed 8 5 2) :=
  orders ⟨⟨1000,1,1,1⟩,⟨800,1,1,0⟩,⟨50,1,0,0⟩,2⟩ a b (by decide) v417l v417r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v418 : All (seed 8 5 3) :=
  certified (seed 8 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v419 : All (seed 8 5 4) :=
  certified (seed 8 5 4) 0x801d81801e02d0570e01bc0e9021202b8480964178000056a077020d400002b50748012a041401f01d4406d10864310962c07f91 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v420 : All (seed 8 5 5) :=
  certified (seed 8 5 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v421 : All (seed 8 5 6) :=
  certified (seed 8 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v422 : All (seed 8 5 8) :=
  certified (seed 8 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v423 : All (seed 8 5 9) :=
  certified (seed 8 5 9) 0x1001e0800783803e04b8812a20348888202c0771100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v424 : All (seed 8 6 1) :=
  certified (seed 8 6 1) 0xc02f89c1360840000225416010004ca180000054a8f81de44408b22805b907006c0981660a3810e023c07702864100160180570801dc81001604504be1c1a984041608580a60e400002b544007720c005811018d81a000a0095101c3c843636660310d622d3530b4c4c1820b201c2330a0c5c02841608190560640580fa20498b (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v425 : All (seed 8 6 2) :=
  certified (seed 8 6 2) 0x60178410960801d910800982801e03b8884005c43101601a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v426 : All (seed 8 6 3) :=
  certified (seed 8 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v427 : All (seed 8 6 4) :=
  certified (seed 8 6 4) 0x3006e1e82b86809642c05707003c03500000ad40ee042004b2862c053021c0885004c1400b10c005810a2032888104258e81fe44100360400f88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v428 : All (seed 8 6 5) :=
  certified (seed 8 6 5) 0x400dc1000f05002c0fb1101003704003c08b082c07f8a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v429 : All (seed 8 6 6) :=
  certified (seed 8 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v430 : All (seed 8 6 8) :=
  certified (seed 8 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v431 : All (seed 8 6 9) :=
  certified (seed 8 6 9) 0x40078180361040581b6220100160e4058156201b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v432l : All ⟨⟨1000,1,2,1⟩,⟨800,1,2,0⟩,⟨80,1,1,0⟩,1⟩ :=
  certified ⟨⟨1000,1,2,1⟩,⟨800,1,2,0⟩,⟨80,1,1,0⟩,1⟩ 0x748fc453130f0c2c85a02621080b101423304082c11491ec2121302520785861640886a62820980d0c2c05061e02c053039c0077014178104834a13000402ca8786be43434f210109804604120128b0c6c822000a00950e103c80b014c700b3216029906004c03803604388356204180560600780962065c3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v432r : All ⟨⟨10000,2,1,1⟩,⟨8000,2,1,0⟩,⟨80,1,0,0⟩,1⟩ :=
  certified ⟨⟨10000,2,1,1⟩,⟨8000,2,1,0⟩,⟨80,1,0,0⟩,1⟩ 0x330c030a947831643c2cf226e4983e000c0a9483001900f427210130004004a147084444930d022c50e125c440ef152c636be1823590e1ebc858c01fc4007f10004c169103dc4096a2dc580b72003bc8e01a64128000044a8b016e44c01f06dc41691092441391056440e710864580de22c0170b004c45002e224017110007880400980f0dfc2405f10c02d888014c75013049c4089102544010026045c3 (by decide +kernel)

theorem v432 : All (seed 8 8 1) :=
  orders ⟨⟨1000,1,1,1⟩,⟨800,1,1,0⟩,⟨80,1,0,0⟩,1⟩ b a (by decide) v432l v432r

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v433 : All (seed 8 8 2) :=
  certified (seed 8 8 2) 0x726e61012590b416c2d00f0194409065bc2905b11482988b05ac83029622057823602998e4d4c2d04f10e11583841608420960a015810e04458d05bc802d305a000013690b800002a523006f14742d31a034c48012628682de42005b10a00d8300362010016038353271a4c80093128209820a400241a54280530b015c886082c03042e02c86b04002c010026045c3 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v434 : All (seed 8 8 3) :=
  certified (seed 8 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v435 : All (seed 8 8 4) :=
  certified (seed 8 8 4) 0x1403f07005c2401f025c40b51031c442801e202801e0c005885003c0a70a0800f880801d8200360348810400781801e023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v436 : All (seed 8 8 5) :=
  certified (seed 8 8 5) 0x2003e0800f82806e28180160a00581522033888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v437 : All (seed 8 8 6) :=
  certified (seed 8 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v438 : All (seed 8 8 8) :=
  certified (seed 8 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v439 : All (seed 8 8 9) :=
  certified (seed 8 8 9) 0x1001e0800782003e20c013100c00b05004c07910194441803e043888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v440 : All (seed 8 9 1) :=
  certified (seed 8 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v441 : All (seed 8 9 2) :=
  certified (seed 8 9 2) 0x100370300fc4282160600d887202c077110e08780ca1022850 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v442 : All (seed 8 9 3) :=
  certified (seed 8 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v443 : All (seed 8 9 4) :=
  certified (seed 8 9 4) 0x300ac0c02f10800982001e214013056c4065110e405808a201a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v444 : All (seed 8 9 5) :=
  certified (seed 8 9 5) 0x300bc0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v445 : All (seed 8 9 6) :=
  certified (seed 8 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v446 : All (seed 8 9 8) :=
  certified (seed 8 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v447 : All (seed 8 9 9) :=
  certified (seed 8 9 9) 0x1001e1408783803622001b10a00d886004c4200162a471f01142838216042840ca1402001e0a00981b2220c01310800780aa2023888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v448 : All (seed 9 1 1) :=
  certified (seed 9 1 1) 0x807e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v449 : All (seed 9 1 2) :=
  certified (seed 9 1 2) 0x3d36f1c1b6c8c0db640803b1 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v450 : All (seed 9 1 3) :=
  certified (seed 9 1 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v451 : All (seed 9 1 4) :=
  certified (seed 9 1 4) 0x1e9b7910db60a015816e028f0db610027814e0281001e188078132202b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v452 : All (seed 9 1 5) :=
  certified (seed 9 1 5) 0xc02f0400dc3d00f029c40a71020c10b0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v453 : All (seed 9 1 6) :=
  certified (seed 9 1 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v454 : All (seed 9 1 8) :=
  certified (seed 9 1 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v455 : All (seed 9 1 9) :=
  certified (seed 9 1 9) 0x1001e2498783021641c10f208005810e2201003e0400988 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v456 : All (seed 9 2 1) :=
  certified (seed 9 2 1) 0xc4dbc706db0300bc06b0141c14b0300bc42821604b842 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v457 : All (seed 9 2 2) :=
  certified (seed 9 2 2) 0x1e9b78e0db64606db20c01b82001600c00f01203791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v458 : All (seed 9 2 3) :=
  certified (seed 9 2 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v459 : All (seed 9 2 4) :=
  certified (seed 9 2 4) 0x7a6de3836d9181b6c82006e0200581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v460 : All (seed 9 2 5) :=
  certified (seed 9 2 5) 0xf4dbc706db23036d90400dc1c03b015400b9021203791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v461 : All (seed 9 2 6) :=
  certified (seed 9 2 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v462 : All (seed 9 2 8) :=
  certified (seed 9 2 8) 0x400b8100160400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v463 : All (seed 9 2 9) :=
  certified (seed 9 2 9) 0x400781002600c01305003c06510124441802602a888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v464 : All (seed 9 3 1) :=
  certified (seed 9 3 1) 0x4936f211b6c8c0b6e41402f04002c01001e041805e0400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v465 : All (seed 9 3 2) :=
  certified (seed 9 3 2) 0x601d8180562040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v466 : All (seed 9 3 3) :=
  certified (seed 9 3 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v467 : All (seed 9 3 4) :=
  certified (seed 9 3 4) 0x1403303004c09261e0e085907044c80f41bc2004b022408c01b644280562ac0980ca200801300a02591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v468 : All (seed 9 3 5) :=
  certified (seed 9 3 5) 0x400dc1000f12403c085102e44401003c01805e0200781 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v469 : All (seed 9 3 6) :=
  certified (seed 9 3 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v470 : All (seed 9 3 8) :=
  certified (seed 9 3 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v471 : All (seed 9 3 9) :=
  certified (seed 9 3 9) 0x800f154c3c2010b20e085904003c402006c0180560400581 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v472 : All (seed 9 4 1) :=
  certified (seed 9 4 1) 0x1e9b781006e21c14b02004c01006e28c0db60a0258a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v473 : All (seed 9 4 2) :=
  certified (seed 9 4 2) 0x20076248378380964780db220800b006015818016022881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v474 : All (seed 9 4 3) :=
  certified (seed 9 4 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v475 : All (seed 9 4 4) :=
  certified (seed 9 4 4) 0xa01d82803e0c00b882498783021609c851e186c805042c8861b00dc2820216402805608007804004c045100a02591 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v476 : All (seed 9 4 5) :=
  certified (seed 9 4 5) 0xa01d82006e23d06f0600dc067023006d910a01985101e043880aa202a881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v477 : All (seed 9 4 6) :=
  certified (seed 9 4 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v478 : All (seed 9 4 8) :=
  certified (seed 9 4 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v479 : All (seed 9 4 9) :=
  certified (seed 9 4 9) 0x300ac0800f02007c083003c3d00f029c4047110400b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v480 : All (seed 9 5 1) :=
  certified (seed 9 5 1) 0x926de4236d91816dc82805e2480781f220448804005c0a9102080371 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v481 : All (seed 9 5 2) :=
  certified (seed 9 5 2) 0x124dbc846db2302db90300ec42006e1203791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v482 : All (seed 9 5 3) :=
  certified (seed 9 5 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v483 : All (seed 9 5 4) :=
  certified (seed 9 5 4) 0x801d81801e03d06f20036c045023006d910a01582003600c01701203791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v484 : All (seed 9 5 5) :=
  certified (seed 9 5 5) 0x300bc180331f805c0e71046440c71020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v485 : All (seed 9 5 6) :=
  certified (seed 9 5 6) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v486 : All (seed 9 5 8) :=
  certified (seed 9 5 8) 0x1002e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v487 : All (seed 9 5 9) :=
  certified (seed 9 5 9) 0x400782001e08005884006c0c71100400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v488 : All (seed 9 6 1) :=
  certified (seed 9 6 1) 0x249b7908db64786db20a01789201e06b880aa200800b020803b1 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v489 : All (seed 9 6 2) :=
  certified (seed 9 6 2) 0x300bc0c03310800983002e043888f403c0c710164441801e04b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v490 : All (seed 9 6 3) :=
  certified (seed 9 6 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v491 : All (seed 9 6 4) :=
  certified (seed 9 6 4) 0xc01b8280260c00580ee2201802603d06f0c01bc8f01b602b8110601981803e01a881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v492 : All (seed 9 6 5) :=
  certified (seed 9 6 5) 0x801b82821601403b04002c08600bc8c0db20a017904007c047100800f8132201b881 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v493 : All (seed 9 6 6) :=
  certified (seed 9 6 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v494 : All (seed 9 6 8) :=
  certified (seed 9 6 8) 0x2005c040130 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v495 : All (seed 9 6 9) :=
  certified (seed 9 6 9) 0x40078180360600b8804005818036022888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v496 : All (seed 9 8 1) :=
  certified (seed 9 8 1) 0x1e9b785a0a618c0780c606c049102e8698c01ee41000f08643829618037897036c51e1b6c1402f01e4006701120378a (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v497 : All (seed 9 8 2) :=
  certified (seed 9 8 2) 0x1e9b7838296180378a3c36d8480ae0438004a0281805e0200981 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v498 : All (seed 9 8 3) :=
  certified (seed 9 8 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v499 : All (seed 9 8 4) :=
  certified (seed 9 8 4) 0x4936f211b6c8f0db643d06f2003fc8200760138110a0158aa02603a8810a202b8804007c079101203791 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v500 : All (seed 9 8 5) :=
  certified (seed 9 8 5) 0x1001f04007c1801b01dc4404007c1401703a4442803603b8880600582001604b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v501 : All (seed 9 8 6) :=
  certified (seed 9 8 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v502 : All (seed 9 8 8) :=
  certified (seed 9 8 8) 0x2005c0400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v503 : All (seed 9 8 9) :=
  certified (seed 9 8 9) 0x1001e0800782001621401f015c40a71100c00b04003c0e9110800580aa202b888 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v504 : All (seed 9 9 1) :=
  certified (seed 9 9 1) 0x805e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v505 : All (seed 9 9 2) :=
  certified (seed 9 9 2) 0x400dc180370500ac82001e03b8810800789201e03b880f2220c01310600b88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v506 : All (seed 9 9 3) :=
  certified (seed 9 9 3) 0x1e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v507 : All (seed 9 9 4) :=
  certified (seed 9 9 4) 0x180560801b8924c3c8861b20800d885042c0790a0400788 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v508 : All (seed 9 9 5) :=
  certified (seed 9 9 5) 0x300bc1003710403c0db101d440c71020400f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v509 : All (seed 9 9 6) :=
  certified (seed 9 9 6) 0x802e (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v510 : All (seed 9 9 8) :=
  certified (seed 9 9 8) 0x2005c0401f0 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem v511 : All (seed 9 9 9) :=
  certified (seed 9 9 9) 0x2003c5530f27186c920c36414013031c442001e06388808007830016043880ca220c00f10c00781ba202a8808a204b888 (by decide +kernel)

def valid (d : ℕ) := 1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7

lemma eight (P : ℕ → Prop) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h8 : P 8) (h9 : P 9) : ∀ d, valid d → P d := by
  rintro d ⟨lo,hi,ne⟩
  interval_cases d <;> first | assumption | contradiction

lemma pair11 : ∀ d, valid d → All (seed 1 1 d) :=
  eight (fun d => All (seed 1 1 d)) v0 v1 v2 v3 v4 v5 v6 v7

lemma pair12 : ∀ d, valid d → All (seed 1 2 d) :=
  eight (fun d => All (seed 1 2 d)) v8 v9 v10 v11 v12 v13 v14 v15

lemma pair13 : ∀ d, valid d → All (seed 1 3 d) :=
  eight (fun d => All (seed 1 3 d)) v16 v17 v18 v19 v20 v21 v22 v23

lemma pair14 : ∀ d, valid d → All (seed 1 4 d) :=
  eight (fun d => All (seed 1 4 d)) v24 v25 v26 v27 v28 v29 v30 v31

lemma pair15 : ∀ d, valid d → All (seed 1 5 d) :=
  eight (fun d => All (seed 1 5 d)) v32 v33 v34 v35 v36 v37 v38 v39

lemma pair16 : ∀ d, valid d → All (seed 1 6 d) :=
  eight (fun d => All (seed 1 6 d)) v40 v41 v42 v43 v44 v45 v46 v47

lemma pair18 : ∀ d, valid d → All (seed 1 8 d) :=
  eight (fun d => All (seed 1 8 d)) v48 v49 v50 v51 v52 v53 v54 v55

lemma pair19 : ∀ d, valid d → All (seed 1 9 d) :=
  eight (fun d => All (seed 1 9 d)) v56 v57 v58 v59 v60 v61 v62 v63

lemma row1 : ∀ c, valid c → ∀ d, valid d → All (seed 1 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 1 c d))
    pair11 pair12 pair13 pair14 pair15 pair16 pair18 pair19

lemma pair21 : ∀ d, valid d → All (seed 2 1 d) :=
  eight (fun d => All (seed 2 1 d)) v64 v65 v66 v67 v68 v69 v70 v71

lemma pair22 : ∀ d, valid d → All (seed 2 2 d) :=
  eight (fun d => All (seed 2 2 d)) v72 v73 v74 v75 v76 v77 v78 v79

lemma pair23 : ∀ d, valid d → All (seed 2 3 d) :=
  eight (fun d => All (seed 2 3 d)) v80 v81 v82 v83 v84 v85 v86 v87

lemma pair24 : ∀ d, valid d → All (seed 2 4 d) :=
  eight (fun d => All (seed 2 4 d)) v88 v89 v90 v91 v92 v93 v94 v95

lemma pair25 : ∀ d, valid d → All (seed 2 5 d) :=
  eight (fun d => All (seed 2 5 d)) v96 v97 v98 v99 v100 v101 v102 v103

lemma pair26 : ∀ d, valid d → All (seed 2 6 d) :=
  eight (fun d => All (seed 2 6 d)) v104 v105 v106 v107 v108 v109 v110 v111

lemma pair28 : ∀ d, valid d → All (seed 2 8 d) :=
  eight (fun d => All (seed 2 8 d)) v112 v113 v114 v115 v116 v117 v118 v119

lemma pair29 : ∀ d, valid d → All (seed 2 9 d) :=
  eight (fun d => All (seed 2 9 d)) v120 v121 v122 v123 v124 v125 v126 v127

lemma row2 : ∀ c, valid c → ∀ d, valid d → All (seed 2 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 2 c d))
    pair21 pair22 pair23 pair24 pair25 pair26 pair28 pair29

lemma pair31 : ∀ d, valid d → All (seed 3 1 d) :=
  eight (fun d => All (seed 3 1 d)) v128 v129 v130 v131 v132 v133 v134 v135

lemma pair32 : ∀ d, valid d → All (seed 3 2 d) :=
  eight (fun d => All (seed 3 2 d)) v136 v137 v138 v139 v140 v141 v142 v143

lemma pair33 : ∀ d, valid d → All (seed 3 3 d) :=
  eight (fun d => All (seed 3 3 d)) v144 v145 v146 v147 v148 v149 v150 v151

lemma pair34 : ∀ d, valid d → All (seed 3 4 d) :=
  eight (fun d => All (seed 3 4 d)) v152 v153 v154 v155 v156 v157 v158 v159

lemma pair35 : ∀ d, valid d → All (seed 3 5 d) :=
  eight (fun d => All (seed 3 5 d)) v160 v161 v162 v163 v164 v165 v166 v167

lemma pair36 : ∀ d, valid d → All (seed 3 6 d) :=
  eight (fun d => All (seed 3 6 d)) v168 v169 v170 v171 v172 v173 v174 v175

lemma pair38 : ∀ d, valid d → All (seed 3 8 d) :=
  eight (fun d => All (seed 3 8 d)) v176 v177 v178 v179 v180 v181 v182 v183

lemma pair39 : ∀ d, valid d → All (seed 3 9 d) :=
  eight (fun d => All (seed 3 9 d)) v184 v185 v186 v187 v188 v189 v190 v191

lemma row3 : ∀ c, valid c → ∀ d, valid d → All (seed 3 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 3 c d))
    pair31 pair32 pair33 pair34 pair35 pair36 pair38 pair39

lemma pair41 : ∀ d, valid d → All (seed 4 1 d) :=
  eight (fun d => All (seed 4 1 d)) v192 v193 v194 v195 v196 v197 v198 v199

lemma pair42 : ∀ d, valid d → All (seed 4 2 d) :=
  eight (fun d => All (seed 4 2 d)) v200 v201 v202 v203 v204 v205 v206 v207

lemma pair43 : ∀ d, valid d → All (seed 4 3 d) :=
  eight (fun d => All (seed 4 3 d)) v208 v209 v210 v211 v212 v213 v214 v215

lemma pair44 : ∀ d, valid d → All (seed 4 4 d) :=
  eight (fun d => All (seed 4 4 d)) v216 v217 v218 v219 v220 v221 v222 v223

lemma pair45 : ∀ d, valid d → All (seed 4 5 d) :=
  eight (fun d => All (seed 4 5 d)) v224 v225 v226 v227 v228 v229 v230 v231

lemma pair46 : ∀ d, valid d → All (seed 4 6 d) :=
  eight (fun d => All (seed 4 6 d)) v232 v233 v234 v235 v236 v237 v238 v239

lemma pair48 : ∀ d, valid d → All (seed 4 8 d) :=
  eight (fun d => All (seed 4 8 d)) v240 v241 v242 v243 v244 v245 v246 v247

lemma pair49 : ∀ d, valid d → All (seed 4 9 d) :=
  eight (fun d => All (seed 4 9 d)) v248 v249 v250 v251 v252 v253 v254 v255

lemma row4 : ∀ c, valid c → ∀ d, valid d → All (seed 4 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 4 c d))
    pair41 pair42 pair43 pair44 pair45 pair46 pair48 pair49

lemma pair51 : ∀ d, valid d → All (seed 5 1 d) :=
  eight (fun d => All (seed 5 1 d)) v256 v257 v258 v259 v260 v261 v262 v263

lemma pair52 : ∀ d, valid d → All (seed 5 2 d) :=
  eight (fun d => All (seed 5 2 d)) v264 v265 v266 v267 v268 v269 v270 v271

lemma pair53 : ∀ d, valid d → All (seed 5 3 d) :=
  eight (fun d => All (seed 5 3 d)) v272 v273 v274 v275 v276 v277 v278 v279

lemma pair54 : ∀ d, valid d → All (seed 5 4 d) :=
  eight (fun d => All (seed 5 4 d)) v280 v281 v282 v283 v284 v285 v286 v287

lemma pair55 : ∀ d, valid d → All (seed 5 5 d) :=
  eight (fun d => All (seed 5 5 d)) v288 v289 v290 v291 v292 v293 v294 v295

lemma pair56 : ∀ d, valid d → All (seed 5 6 d) :=
  eight (fun d => All (seed 5 6 d)) v296 v297 v298 v299 v300 v301 v302 v303

lemma pair58 : ∀ d, valid d → All (seed 5 8 d) :=
  eight (fun d => All (seed 5 8 d)) v304 v305 v306 v307 v308 v309 v310 v311

lemma pair59 : ∀ d, valid d → All (seed 5 9 d) :=
  eight (fun d => All (seed 5 9 d)) v312 v313 v314 v315 v316 v317 v318 v319

lemma row5 : ∀ c, valid c → ∀ d, valid d → All (seed 5 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 5 c d))
    pair51 pair52 pair53 pair54 pair55 pair56 pair58 pair59

lemma pair61 : ∀ d, valid d → All (seed 6 1 d) :=
  eight (fun d => All (seed 6 1 d)) v320 v321 v322 v323 v324 v325 v326 v327

lemma pair62 : ∀ d, valid d → All (seed 6 2 d) :=
  eight (fun d => All (seed 6 2 d)) v328 v329 v330 v331 v332 v333 v334 v335

lemma pair63 : ∀ d, valid d → All (seed 6 3 d) :=
  eight (fun d => All (seed 6 3 d)) v336 v337 v338 v339 v340 v341 v342 v343

lemma pair64 : ∀ d, valid d → All (seed 6 4 d) :=
  eight (fun d => All (seed 6 4 d)) v344 v345 v346 v347 v348 v349 v350 v351

lemma pair65 : ∀ d, valid d → All (seed 6 5 d) :=
  eight (fun d => All (seed 6 5 d)) v352 v353 v354 v355 v356 v357 v358 v359

lemma pair66 : ∀ d, valid d → All (seed 6 6 d) :=
  eight (fun d => All (seed 6 6 d)) v360 v361 v362 v363 v364 v365 v366 v367

lemma pair68 : ∀ d, valid d → All (seed 6 8 d) :=
  eight (fun d => All (seed 6 8 d)) v368 v369 v370 v371 v372 v373 v374 v375

lemma pair69 : ∀ d, valid d → All (seed 6 9 d) :=
  eight (fun d => All (seed 6 9 d)) v376 v377 v378 v379 v380 v381 v382 v383

lemma row6 : ∀ c, valid c → ∀ d, valid d → All (seed 6 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 6 c d))
    pair61 pair62 pair63 pair64 pair65 pair66 pair68 pair69

lemma pair81 : ∀ d, valid d → All (seed 8 1 d) :=
  eight (fun d => All (seed 8 1 d)) v384 v385 v386 v387 v388 v389 v390 v391

lemma pair82 : ∀ d, valid d → All (seed 8 2 d) :=
  eight (fun d => All (seed 8 2 d)) v392 v393 v394 v395 v396 v397 v398 v399

lemma pair83 : ∀ d, valid d → All (seed 8 3 d) :=
  eight (fun d => All (seed 8 3 d)) v400 v401 v402 v403 v404 v405 v406 v407

lemma pair84 : ∀ d, valid d → All (seed 8 4 d) :=
  eight (fun d => All (seed 8 4 d)) v408 v409 v410 v411 v412 v413 v414 v415

lemma pair85 : ∀ d, valid d → All (seed 8 5 d) :=
  eight (fun d => All (seed 8 5 d)) v416 v417 v418 v419 v420 v421 v422 v423

lemma pair86 : ∀ d, valid d → All (seed 8 6 d) :=
  eight (fun d => All (seed 8 6 d)) v424 v425 v426 v427 v428 v429 v430 v431

lemma pair88 : ∀ d, valid d → All (seed 8 8 d) :=
  eight (fun d => All (seed 8 8 d)) v432 v433 v434 v435 v436 v437 v438 v439

lemma pair89 : ∀ d, valid d → All (seed 8 9 d) :=
  eight (fun d => All (seed 8 9 d)) v440 v441 v442 v443 v444 v445 v446 v447

lemma row8 : ∀ c, valid c → ∀ d, valid d → All (seed 8 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 8 c d))
    pair81 pair82 pair83 pair84 pair85 pair86 pair88 pair89

lemma pair91 : ∀ d, valid d → All (seed 9 1 d) :=
  eight (fun d => All (seed 9 1 d)) v448 v449 v450 v451 v452 v453 v454 v455

lemma pair92 : ∀ d, valid d → All (seed 9 2 d) :=
  eight (fun d => All (seed 9 2 d)) v456 v457 v458 v459 v460 v461 v462 v463

lemma pair93 : ∀ d, valid d → All (seed 9 3 d) :=
  eight (fun d => All (seed 9 3 d)) v464 v465 v466 v467 v468 v469 v470 v471

lemma pair94 : ∀ d, valid d → All (seed 9 4 d) :=
  eight (fun d => All (seed 9 4 d)) v472 v473 v474 v475 v476 v477 v478 v479

lemma pair95 : ∀ d, valid d → All (seed 9 5 d) :=
  eight (fun d => All (seed 9 5 d)) v480 v481 v482 v483 v484 v485 v486 v487

lemma pair96 : ∀ d, valid d → All (seed 9 6 d) :=
  eight (fun d => All (seed 9 6 d)) v488 v489 v490 v491 v492 v493 v494 v495

lemma pair98 : ∀ d, valid d → All (seed 9 8 d) :=
  eight (fun d => All (seed 9 8 d)) v496 v497 v498 v499 v500 v501 v502 v503

lemma pair99 : ∀ d, valid d → All (seed 9 9 d) :=
  eight (fun d => All (seed 9 9 d)) v504 v505 v506 v507 v508 v509 v510 v511

lemma row9 : ∀ c, valid c → ∀ d, valid d → All (seed 9 c d) :=
  eight (fun c => ∀ d, valid d → All (seed 9 c d))
    pair91 pair92 pair93 pair94 pair95 pair96 pair98 pair99

theorem complete : ∀ b, valid b → ∀ c, valid c → ∀ d, valid d → All (seed b c d) :=
  eight (fun b => ∀ c, valid c → ∀ d, valid d → All (seed b c d))
    row1 row2 row3 row4 row5 row6 row8 row9

lemma instantiate (b c d x y z : ℕ) :
    atPoint (seed b c d) ⟨x,y,z⟩ =
    d + 10^(x+1) * (c + 10^(y+1) * (b + 10^(z+1) * 1)) := by
  simp only [atPoint, seed, val, dot, one_mul, zero_mul, add_zero, pow_add, pow_one]
  ring

end SevenGap

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R2.H1 := by
  intro p b c d x y z _ hb hc hd hp hx hy hz
  subst p
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have h := SevenGap.complete b hb c hc d hd ⟨x,y,z⟩
  rw [SevenGap.instantiate] at h
  exact Or.inr h
