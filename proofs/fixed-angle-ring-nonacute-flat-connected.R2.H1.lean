import OMAReductions.R_fixed_angle_ring_nonacute_flat_connected_R2
import Mathlib
/-!
# Flat states of nonacute fixed-angle rings with at most seven joints

The statement proved is H1 of the imported split. Take a closed chain in space with m joints,
3 <= m <= 7, with prescribed positive edge lengths and prescribed joint angles between a right
angle and a straight angle. Any two of its flat states with these lengths and angles are
joined by a path of configurations with the same lengths and angles, none of which crosses
itself. The joints are labelled, and straight joints are allowed.

Scope. Rings with eight or more joints are H2 of the split; this file does not settle them,
nor the question as a whole.

Credit. The question is due to G. Aloupis, E. Demaine, V. Dujmovic, J. Erickson, S. Langerman,
H. Meijer, J. O'Rourke, M. Overmars, M. Soss, I. Streinu and G. Toussaint (Flat-state
connectivity of linkages under dihedral motions, ISAAC 2002). No priority is claimed for the
small case.

Outline. Move both flat states into one plane and read their edges as complex numbers. At each
label the two pictures turn alike or oppositely; after reflecting one of them if needed, three cuts
leave three arcs, each carried to its partner by one complex factor. If the three factors
are equal, the pictures are congruent. If not, the angle conditions and m <= 7 force two arcs to
be single edges and the third to have at least five edges, and the pictures agree after a motion
at all labels but one. Rotating that label out of the plane about the line through its two
neighbours joins the two states.
-/

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ}

def mirror (u : E3) : E3 ≃ₗᵢ[ℝ] E3 :=
  (Submodule.span ℝ ({u} : Set E3))ᗮ.reflection

def axis (i : Fin 3) : E3 := EuclideanSpace.single i 1

def Horizontal (v : Fin m → E3) : Prop := ∀ i, v i 2 = 0

def xy (v : Fin m → E3) (i : Fin m) : ℂ := ⟨v i 0, v i 1⟩

def dp (x y : ℂ) : ℝ := (x * star y).re

def vec (p : Fin m → ℂ) (i : Fin m) := p (finRotate m i) - p i

structure PairData (p q : Fin m → ℂ) : Prop where
  inj : Function.Injective p
  nz : ∀ i, vec p i ≠ 0
  size : ∀ i, Complex.normSq (vec q i) = Complex.normSq (vec p i)
  turn : ∀ i, dp (vec q i) (vec q (finRotate m i)) = dp (vec p i) (vec p (finRotate m i))
  fwd : ∀ i, 0 ≤ dp (vec p i) (vec p (finRotate m i))

def SameOff (p q : Fin m → ℂ) : Prop :=
  ∃ b, ∀ i j, i ≠ b → j ≠ b →
    Complex.normSq (q i - q j) = Complex.normSq (p i - p j)

def Cuts (p q : Fin m → ℂ) (s : Finset (Fin m)) : Prop :=
  ∀ i, finRotate m i ∉ s →
    vec q i / vec p i = vec q (finRotate m i) / vec p (finRotate m i)

structure Arc where
  n : ℕ
  x : ℂ
  y : ℂ
  d : ℂ
  r : ℂ

structure Sound (A : Arc) : Prop where
  pos : 0 < A.n
  xn : A.x ≠ 0
  yn : A.y ≠ 0
  dn : A.d ≠ 0
  unit : Complex.normSq A.r = 1
  one : A.n = 1 → A.d = A.x ∧ A.d = A.y
  two : A.n = 2 → A.d = A.x + A.y ∧ 0 ≤ dp A.x A.y
  three : A.n = 3 → ∃ u, u ≠ 0 ∧ A.d = A.x + u + A.y ∧ 0 ≤ dp A.x u ∧ 0 ≤ dp u A.y
  four : A.n = 4 → ∃ u v, A.d = A.x + u + v + A.y ∧
    0 ≤ dp A.x u ∧ 0 ≤ dp u v ∧ 0 ≤ dp v A.y

def Meet (A B : Arc) : Prop :=
  0 ≤ dp A.y B.x ∧ dp (A.r * A.y) (B.r * B.x) = dp A.y B.x

structure Triangle (A B C : Arc) : Prop where
  close : A.d + B.d + C.d = 0
  close' : A.r * A.d + B.r * B.d + C.r * C.d = 0

def SinglePair (A B C : Arc) : Prop :=
  (A.n = 1 ∧ B.n = 1) ∨ (B.n = 1 ∧ C.n = 1) ∨ (C.n = 1 ∧ A.n = 1)

structure Split (p q : Fin m → ℂ) (A B C : Arc) : Prop where
  total : A.n + B.n + C.n = m
  sa : Sound A
  sb : Sound B
  sc : Sound C
  ab : Meet A B
  bc : Meet B C
  ca : Meet C A
  tri : Triangle A B C
  equal : A.r = B.r → B.r = C.r → SameOff p q
  single : SinglePair A B C → SameOff p q

def axial (d x : ℂ) : Prop := (d * star x).im = 0

structure Ends (A : Arc) : Prop where
  straight : A.n = 1 → axial A.d A.x ∧ axial A.d A.y
  short : A.n ≤ 2 → 0 < dp A.d A.x ∧ 0 < dp A.d A.y ∧ (axial A.d A.x ↔ axial A.d A.y)
  medium : A.n ≤ 3 → (0 ≤ dp A.d A.x ∨ 0 ≤ dp A.d A.y) ∧
    (axial A.d A.x → 0 < dp A.d A.x) ∧ (axial A.d A.y → 0 < dp A.d A.y)
  long : A.n ≤ 4 → axial A.d A.x → axial A.d A.y → 0 ≤ dp A.d A.x ∨ 0 ≤ dp A.d A.y

structure Corner (A B : Arc) : Prop where
  line : axial A.d A.y ↔ axial B.d B.x
  left : dp A.d B.d < 0 → 0 < dp A.d A.y → dp B.d B.x < 0
  right : dp A.d B.d < 0 → 0 < dp B.d B.x → dp A.d A.y < 0

end RingSeven
end

noncomputable section
namespace RingSeven
open scoped ComplexConjugate

lemma dp_comm (x y : ℂ) : dp x y = dp y x := by
  simp [dp]
  ring

lemma dp_self (x : ℂ) : dp x x = Complex.normSq x := by
  rw [dp, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

lemma dp_add (x y z : ℂ) : dp (x+y) z = dp x z + dp y z := by
  simp only [dp, add_mul, Complex.add_re]

private lemma parallel_id {d x : ℂ} (h : axial d x) (u : ℂ) :
    dp d x * dp d u = Complex.normSq d * dp x u := by
  simp only [axial, dp, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply] at *
  linear_combination (d.re*u.im - d.im*u.re) * h

private lemma next_pos {d x u : ℂ} (hd : d ≠ 0) (hx : x ≠ 0)
    (hp : axial d x) (hu : 0 < dp d u) (h : 0 ≤ dp x u) : 0 < dp d x := by
  have he := parallel_id hp u
  have hn := mul_nonneg (Complex.normSq_nonneg d) h
  have ne : dp d x ≠ 0 := by
    intro e
    have t := parallel_id hp x
    rw [e, zero_mul, dp_self] at t
    exact (mul_pos (Complex.normSq_pos.mpr hd) (Complex.normSq_pos.mpr hx)).ne t
  exact lt_of_le_of_ne (le_of_mul_le_mul_right (by rw [zero_mul, he]; exact hn) hu) (Ne.symm ne)

variable {A B C : Arc}

theorem ends (s : Sound A) : Ends A := by
  have xp := Complex.normSq_pos.mpr s.xn
  have yp := Complex.normSq_pos.mpr s.yn
  have one (e : A.n = 1) : axial A.d A.x ∧ axial A.d A.y := by
    obtain ⟨h,k⟩ := s.one e
    constructor
    · rw [h, axial, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    · rw [k, axial, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  have short (e : A.n ≤ 2) : 0 < dp A.d A.x ∧ 0 < dp A.d A.y ∧
      (axial A.d A.x ↔ axial A.d A.y) := by
    rcases e.eq_or_lt with h|h
    · obtain ⟨hd,hf⟩ := s.two h
      rw [hd, dp_add, dp_add, dp_self, dp_self, dp_comm A.y]
      refine ⟨by linarith, by linarith, ?_⟩
      simp only [axial, Complex.star_def, Complex.mul_im, Complex.conj_im,
        Complex.conj_re, Complex.add_re, Complex.add_im]
      constructor <;> intro hh <;> linarith
    · have h1 : A.n = 1 := by have := s.pos; omega
      exact ⟨by rw [(s.one h1).1, dp_self]; exact xp,
        by rw [(s.one h1).2, dp_self]; exact yp, iff_of_true (one h1).1 (one h1).2⟩
  have med (e : A.n ≤ 3) : (0 ≤ dp A.d A.x ∨ 0 ≤ dp A.d A.y) ∧
      (axial A.d A.x → 0 < dp A.d A.x) ∧ (axial A.d A.y → 0 < dp A.d A.y) := by
    rcases e.eq_or_lt with h|h
    · obtain ⟨u,hu,hd,hx,hy⟩ := s.three h
      have pos : 0 < dp A.d u := by
        rw [hd, dp_add, dp_add, dp_self, dp_comm A.y]
        linarith [Complex.normSq_pos.mpr hu]
      refine ⟨?_, fun hp => next_pos s.dn s.xn hp pos hx,
        fun hp => next_pos s.dn s.yn hp pos ((dp_comm u A.y) ▸ hy)⟩
      have nn := Complex.normSq_nonneg (A.x+A.y)
      rw [← dp_self, dp_add, dp_comm A.x (A.x+A.y), dp_comm A.y (A.x+A.y),
        dp_add, dp_add] at nn
      rw [hd, dp_add, dp_add, dp_add, dp_add, dp_comm u A.x]
      by_contra! hh
      linarith
    · obtain ⟨x,y,_⟩ := short (by omega)
      exact ⟨.inl x.le, fun _ => x, fun _ => y⟩
  refine ⟨one, short, med, ?_⟩
  intro h ax ay
  rcases h.eq_or_lt with h|h
  · obtain ⟨u,v,hd,hx,_,hy⟩ := s.four h
    by_contra! hh
    have neg {x z : ℂ} (a : axial A.d x) (n : dp A.d x < 0) (f : 0 ≤ dp x z) :
        dp A.d z ≤ 0 := by
      by_contra! hp
      exact (mul_neg_of_neg_of_pos n hp).not_ge
        ((parallel_id a z).symm ▸ mul_nonneg (Complex.normSq_nonneg A.d) f)
    have hu := neg ax hh.1 hx
    have hv := neg ay hh.2 (show 0 ≤ dp A.y v by rwa [dp_comm])
    have t : 0 < dp A.d A.d := by rw [dp_self]; exact Complex.normSq_pos.mpr s.dn
    have z : dp A.d A.d = dp A.x A.d + dp u A.d + dp v A.d + dp A.y A.d := by
      calc
        _ = dp (A.x+u+v+A.y) A.d := congrArg (fun x => dp x A.d) hd
        _ = _ := by rw [dp_add, dp_add, dp_add]
    rw [dp_comm A.x, dp_comm u, dp_comm v, dp_comm A.y] at z
    linarith
  · exact (med (by omega)).1

end RingSeven
end

noncomputable section
namespace RingSeven
variable {A B C : Arc}

lemma Triangle.rotate (t : Triangle A B C) : Triangle B C A :=
  ⟨by linear_combination t.close,
    by linear_combination t.close'⟩

theorem Triangle.dot (t : Triangle A B C) (a : Sound A) (b : Sound B) (c : Sound C) :
    dp (A.r*A.d) (B.r*B.d) = dp A.d B.d := by
  have h := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left t.close)
  have k := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left t.close')
  simp only [Complex.normSq_add, Complex.normSq_neg, Complex.normSq_mul,
    a.unit,b.unit,c.unit,one_mul] at h k
  simp only [dp, Complex.star_def]
  linarith

lemma common_line {r s x y d e : ℂ} (hr : Complex.normSq r = 1)
    (hs : Complex.normSq s = 1) (ne : r ≠ s)
    (h : dp (r*x) (s*y) = dp x y) (k : dp (r*d) (s*e) = dp d e) :
    axial (d * star e) (x * star y) := by
  let z := r * star s
  have hz : z.re - 1 ≠ 0 := by
    have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr ne)
    rw [Complex.normSq_sub,hr,hs] at hn
    unfold z
    rw [Complex.star_def]
    linarith
  have step {p q : ℂ} (g : dp (r*p) (s*q) = dp p q) :
      (z.re-1)*(p*star q).re - z.im*(p*star q).im = 0 := by
    have he : (z * (p*star q)).re = (p*star q).re := by
      unfold dp at g
      rw [star_mul] at g
      rw [show z * (p*star q) = r * p * (star q * star s) by unfold z; ring, g]
    rw [Complex.mul_re] at he
    linarith
  unfold axial
  apply mul_left_cancel₀ hz
  rw [mul_zero, Complex.mul_im]
  generalize hX : x * star y = X
  generalize hD : d * star e = D
  have hx := step h
  have hd := step k
  rw [hX] at hx
  rw [hD] at hd
  rw [Complex.star_def, Complex.conj_re, Complex.conj_im]
  linear_combination D.im * hx - X.im * hd

lemma side_id {x y : ℂ} (h : axial x y) :
    dp x y * x.re = Complex.normSq x * y.re := by
  simp only [axial, dp, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply] at *
  linear_combination -x.im * h

lemma axial_symm {x y : ℂ} (h : axial x y) : axial y x := by
  simp only [axial, Complex.star_def, Complex.mul_im, Complex.conj_im, Complex.conj_re] at *
  linarith

lemma real_test {x y : ℂ} (h : axial x y) (nx : x ≠ 0) (z : x.im = 0) : y.im = 0 := by
  have n : x.re ≠ 0 := fun e => nx (Complex.ext e z)
  simp only [axial, Complex.star_def, Complex.mul_im, Complex.conj_im, Complex.conj_re, z,
    zero_mul,add_zero,mul_neg,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left n

lemma neg_dot {x y : ℂ} (h : axial x y) (nx : x ≠ 0) (ny : y ≠ 0)
    (hx : x.re < 0) (hy : 0 ≤ y.re) : dp x y < 0 := by
  have ns : dp x y ≠ 0 := fun e => mul_ne_zero nx (star_ne_zero.mpr ny) (Complex.ext e h)
  refine lt_of_le_of_ne ?_ ns
  by_contra! hp
  have eq := side_id h
  exact (mul_neg_of_pos_of_neg hp hx).not_ge
    (eq.symm ▸ mul_nonneg (Complex.normSq_nonneg x) hy)

theorem corner (a : Sound A) (b : Sound B) (c : Sound C)
    (t : Triangle A B C) (m : Meet A B) (ne : A.r ≠ B.r) : Corner A B := by
  let D := A.d * star B.d
  let T := A.y * star B.x
  let X := A.d * star A.y
  let Y := B.d * star B.x
  have nd : D ≠ 0 := mul_ne_zero a.dn (star_ne_zero.mpr b.dn)
  have nt : T ≠ 0 := mul_ne_zero a.yn (star_ne_zero.mpr b.xn)
  have nx : X ≠ 0 := mul_ne_zero a.dn (star_ne_zero.mpr a.yn)
  have ny : Y ≠ 0 := mul_ne_zero b.dn (star_ne_zero.mpr b.xn)
  have h : axial D T := common_line a.unit b.unit ne m.2 (t.dot a b c)
  have eq : X * star Y = D * star T := by
    simp only [X,Y,D,T,star_mul,star_star]
    ring
  have line : axial X Y := by rw [axial,eq]; exact h
  have neg (l : D.re < 0) : dp X Y < 0 := by
    rw [dp,eq]
    exact neg_dot h nd nt l m.1
  refine ⟨⟨real_test line nx,real_test (axial_symm line) ny⟩, ?_, ?_⟩
  · intro l g
    have H := mul_neg_of_neg_of_pos (neg l) g
    change dp X Y * X.re < 0 at H
    rw [side_id line] at H
    exact neg_of_mul_neg_right H (Complex.normSq_nonneg X)
  · intro l g
    have H := mul_neg_of_neg_of_pos (neg l) g
    change dp X Y * Y.re < 0 at H
    rw [dp_comm, side_id (axial_symm line)] at H
    exact neg_of_mul_neg_right H (Complex.normSq_nonneg Y)

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {A B C : Arc}

-- Two negative chord products meet at the long arc.
private theorem forced (a : Sound A) (b : Sound B) (c : Sound C)
    (ab : Corner A B) (bc : Corner B C) (ca : Corner C A)
    (sum : A.n+B.n+C.n ≤ 7) (l : dp A.d B.d < 0) (r : dp B.d C.d < 0) :
    C.n = 1 ∧ A.n = 1 := by
  have pa := a.pos
  have pb := b.pos
  have pc := c.pos
  have ea := ends a
  have eb := ends b
  have ec := ends c
  have bigL : 4 ≤ A.n+B.n := by
    by_contra! h
    exact (ab.left l (ea.short (by omega)).2.1).not_ge (eb.short (by omega)).1.le
  have bigR : 4 ≤ B.n+C.n := by
    by_contra! h
    exact (bc.left r (eb.short (by omega)).2.1).not_ge (ec.short (by omega)).1.le
  have smallA : A.n ≤ 2 := by
    by_contra! h
    have one : B.n = 1 ∨ C.n = 1 ∨ (B.n ≤ 2 ∧ C.n ≤ 2) := by omega
    rcases one with ob|oc|⟨ub,uc⟩
    · have line := bc.line.mp (eb.straight ob).2
      exact (bc.left r (eb.short (by omega)).2.1).not_ge ((ec.medium (by omega)).2.1 line).le
    · have line := bc.line.mpr (ec.straight oc).1
      exact (bc.right r (ec.short (by omega)).1).not_ge ((eb.medium (by omega)).2.2 line).le
    · exact (bc.left r (eb.short ub).2.1).not_ge (ec.short uc).1.le
  have smallC : C.n ≤ 2 := by
    by_contra! h
    by_cases oa : A.n = 1
    · have line := ab.line.mp (ea.straight oa).2
      exact (ab.left l (ea.short (by omega)).2.1).not_ge ((eb.medium (by omega)).2.1 line).le
    · exact (ab.left l (ea.short smallA).2.1).not_ge (eb.short (by omega)).1.le
  have ex := ea.short smallA
  have ez := ec.short smallC
  have u := ab.left l ex.2.1
  have v := bc.right r ez.1
  have big : 4 ≤ B.n := by
    by_contra! h
    exact ((eb.medium (by omega)).1.elim u.not_ge v.not_ge)
  have lines : axial C.d C.y ∧ axial A.d A.x := by
    rcases show C.n = 1 ∨ A.n = 1 by omega with e|e
    · exact ⟨(ec.straight e).2, ca.line.mp (ec.straight e).2⟩
    · exact ⟨ca.line.mpr (ea.straight e).1, (ea.straight e).1⟩
  by_cases h : B.n ≤ 4
  · have f := ab.line.mp (ex.2.2.mp lines.2)
    have g := bc.line.mpr (ez.2.2.mpr lines.1)
    exact False.elim ((eb.long h f g).elim u.not_ge v.not_ge)
  omega

private theorem equal_third (t : Triangle A B C) (c : Sound C) (e : A.r = B.r) :
    B.r = C.r := by
  apply mul_right_cancel₀ c.dn
  have u := t.close'
  rw [e] at u
  linear_combination B.r * t.close - u

private theorem two_corners (t : Triangle A B C) (b : Sound B) :
    dp A.d B.d < 0 ∨ dp B.d C.d < 0 := by
  have h : dp (A.d + B.d + C.d) B.d = dp 0 B.d := congrArg (fun z => dp z B.d) t.close
  rw [dp_add,dp_add,dp_self,dp_comm C.d, show dp 0 B.d = 0 by simp [dp]] at h
  by_contra! hn
  linarith [Complex.normSq_pos.mpr b.dn]

variable {m : ℕ} {p q : Fin m → ℂ}

theorem classify (s : Split p q A B C) (hm : m ≤ 7) : SameOff p q := by
  have a := s.sa
  have b := s.sb
  have c := s.sc
  have t := s.tri
  have h := s.total
  by_cases ab : A.r = B.r
  · exact s.equal ab (equal_third t c ab)
  by_cases bc : B.r = C.r
  · exact s.equal ((equal_third t.rotate a bc).symm.trans bc.symm) bc
  by_cases ca : C.r = A.r
  · exact s.equal (equal_third t.rotate.rotate b ca) ((equal_third t.rotate.rotate b ca).symm.trans ca.symm)
  have x := corner a b c t s.ab ab
  have y := corner b c a t.rotate s.bc bc
  have z := corner c a b t.rotate.rotate s.ca ca
  apply s.single
  by_cases l : dp A.d B.d < 0
  · rcases two_corners t.rotate c with r|r
    · exact .inr (.inr (forced a b c x y z (by omega) l r))
    · exact .inr (.inl (forced c a b z x y (by omega) r l))
  exact .inl (forced b c a y z x (by omega) ((two_corners t b).resolve_left l)
    ((two_corners t.rotate.rotate a).resolve_right l))

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {p q : Fin m → ℂ}

namespace CutWalk
open Fin.NatCast

variable [NeZero m] {u v w z : ℕ} {A B : Arc} {r : ℂ}

private def point (p : Fin m → ℂ) (k : ℕ) := p (k : Fin m)
private def step (p : Fin m → ℂ) (k : ℕ) := vec p (k : Fin m)

private lemma nextIndex (k : ℕ) : finRotate m (k : Fin m) = ((k + 1 : ℕ) : Fin m) := by
  rw [finRotate_apply, Nat.cast_add, Nat.cast_one]

private lemma wrap (k : ℕ) : ((k + m : ℕ) : Fin m) = (k : Fin m) := by
  rw [Nat.cast_add, Fin.natCast_self, add_zero]

private lemma residue (k : ℕ) (hk : k < m + m) :
    (k : Fin m).val = k ∨ (k : Fin m).val + m = k := by
  rcases lt_or_ge k m with h | h
  · exact .inl (Fin.val_cast_of_lt h)
  · right
    rw [Fin.val_natCast, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega),
      Nat.sub_add_cancel h]

private lemma step_eq (p : Fin m → ℂ) (k : ℕ) :
    step p k = point p (k + 1) - point p k := by
  rw [step, vec, nextIndex]
  rfl

private lemma telescope (p : Fin m → ℂ) (u k : ℕ) :
    point p k - point p u + step p k = point p (k + 1) - point p u := by
  rw [step_eq, add_comm, sub_add_sub_cancel]

-- The vertex interval is closed, while its edge indices stop at v - 1.
private def Mapped (p q : Fin m → ℂ) (u v : ℕ) (r : ℂ) : Prop :=
  ∀ k, u ≤ k → k ≤ v → point q k - point q u = r * (point p k - point p u)

private lemma Mapped.join (f : Mapped p q u v r) (g : Mapped p q v w r) (hu : u ≤ v) :
    Mapped p q u w r := by
  intro k hk kw
  rcases le_total k v with hv | hv
  · exact f k hk hv
  rw [← sub_add_sub_cancel (point q k) (point q v) (point q u),
    g k hv kw, f v hu le_rfl, ← mul_add, sub_add_sub_cancel]

-- Among the m representatives starting at u, only the final one can be missing.
private lemma Mapped.same (f : Mapped p q u v r) (unit : Complex.normSq r = 1)
    (hu : u < m) (wide : u + m ≤ v + 2) : SameOff p q := by
  let b : Fin m := ((u + m - 1 : ℕ) : Fin m)
  have rep (i : Fin m) (hi : i ≠ b) : ∃ k : ℕ, u ≤ k ∧ k ≤ v ∧ (k : Fin m) = i := by
    obtain ⟨k,lo,up,e⟩ : ∃ k : ℕ, u ≤ k ∧ k < u + m ∧ (k : Fin m) = i := by
      by_cases l : u ≤ i.val
      · exact ⟨i.val, l, by omega, Fin.cast_val_eq_self i⟩
      · exact ⟨i.val + m, by omega, by omega, (wrap i.val).trans (Fin.cast_val_eq_self i)⟩
    have ne : k ≠ u + m - 1 := by
      intro h
      apply hi
      rw [← e, h]
    exact ⟨k, lo, by omega, e⟩
  refine ⟨b, ?_⟩
  intro i j hi hj
  obtain ⟨x,hx,lx,ex⟩ := rep i hi
  obtain ⟨y,hy,ly,ey⟩ := rep j hj
  rw [← ex, ← ey]
  change Complex.normSq (point q x - point q y) = Complex.normSq (point p x - point p y)
  rw [← sub_sub_sub_cancel_right (point q x) (point q y) (point q u),
    f x hx lx, f y hy ly, ← mul_sub, sub_sub_sub_cancel_right, Complex.normSq_mul, unit, one_mul]

private lemma sound (h : PairData p q) (hu : u < m) (uv : u < v) (hv : v < u + m)
    (unit : Complex.normSq r = 1) :
    Sound ⟨v - u, step p u, step p (v - 1), point p v - point p u, r⟩ := by
  have ne : (v : Fin m) ≠ (u : Fin m) := by
    intro e
    have hvu := congrArg Fin.val e
    rw [Fin.val_cast_of_lt hu] at hvu
    have := residue v (show v < m + m by omega)
    omega
  have fwd (k : ℕ) : 0 ≤ dp (step p k) (step p (k + 1)) := by
    have t := h.fwd (k : Fin m)
    rw [nextIndex] at t
    exact t
  refine ⟨Nat.sub_pos_of_lt uv, h.nz _, h.nz _, sub_ne_zero.mpr (h.inj.ne ne), unit,
    ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only
    intro len
  · rw [show v - 1 = u by omega, show v = u + 1 by omega, step_eq]
    exact ⟨rfl, rfl⟩
  · rw [show v - 1 = u + 1 by omega, show v = u + 2 by omega]
    exact ⟨by rw [step_eq p u, telescope], fwd u⟩
  · rw [show v - 1 = u + 2 by omega, show v = u + 3 by omega]
    exact ⟨step p (u + 1), h.nz _, by rw [step_eq p u, telescope, telescope],
      fwd u, fwd (u + 1)⟩
  · rw [show v - 1 = u + 3 by omega, show v = u + 4 by omega]
    exact ⟨step p (u + 1), step p (u + 2), by rw [step_eq p u, telescope, telescope, telescope],
      fwd u, fwd (u + 1), fwd (u + 2)⟩

private structure Run (p q : Fin m → ℂ) (u v : ℕ) (A : Arc) : Prop where
  len : A.n = v - u
  lt : u < v
  ok : Sound A
  first : A.x = step p u
  last : A.y = step p (v - 1)
  first' : A.r * A.x = step q u
  last' : A.r * A.y = step q (v - 1)
  chord : A.d = point p v - point p u
  chord' : A.r * A.d = point q v - point q u
  mapped : Mapped p q u v A.r

private lemma run {s : Finset (Fin m)} (h : PairData p q) (hc : Cuts p q s)
    (hu : u < m) (uv : u < v) (hv : v < u + m)
    (inside : ∀ k : ℕ, u < k → k < v → (k : Fin m) ∉ s) :
    ∃ A, Run p q u v A := by
  let r := step q u / step p u
  have unit : Complex.normSq r = 1 := by
    unfold r step
    rw [Complex.normSq_div, h.size, div_self (Complex.normSq_pos.mpr (h.nz _)).ne']
  have ratio (k : ℕ) (hk : u ≤ k) (kv : k < v) : r = step q k / step p k := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have t := hc (k : Fin m) (by rw [nextIndex]; exact inside (k + 1) (by omega) kv)
      rw [nextIndex] at t
      exact (ih (by omega)).trans t
  have edges (k : ℕ) (hk : u ≤ k) (kv : k < v) : r * step p k = step q k :=
    (eq_div_iff (h.nz _)).mp (ratio k hk kv)
  have f : Mapped p q u v r := by
    intro k hk kv
    induction k, hk using Nat.le_induction with
    | base => rw [sub_self, sub_self, mul_zero]
    | succ k hk ih =>
      have e := edges k hk (by omega)
      rw [step_eq, step_eq] at e
      rw [← sub_add_sub_cancel (point q (k + 1)) (point q k) (point q u),
        ← e, ih (by omega), ← mul_add, sub_add_sub_cancel]
  exact ⟨⟨v - u, step p u, step p (v - 1), point p v - point p u, r⟩,
    rfl, uv, sound h hu uv hv unit, rfl, rfl, edges u le_rfl uv,
    edges (v - 1) (by omega) (by omega), rfl, (f v uv.le le_rfl).symm, f⟩

private lemma Run.meet (f : Run p q u v A) (g : Run p q w z B) (h : PairData p q)
    (e : (v : Fin m) = (w : Fin m)) : Meet A B := by
  have pos := f.lt
  have adj : finRotate m ((v - 1 : ℕ) : Fin m) = (w : Fin m) := by
    rw [nextIndex, Nat.sub_add_cancel (by omega), e]
  have fw := h.fwd ((v - 1 : ℕ) : Fin m)
  have t := h.turn ((v - 1 : ℕ) : Fin m)
  rw [adj] at fw t
  rw [Meet, f.last', g.first', f.last, g.first]
  exact ⟨fw, t⟩

private lemma closePath (p : Fin m → ℂ) (a b c : ℕ) :
    point p b - point p a + (point p c - point p b) + (point p (a + m) - point p c) = 0 := by
  unfold point
  rw [wrap, sub_add_sub_cancel', sub_add_sub_cancel, sub_self]

-- List all possible occurrences of a cut during one walk from the smallest cut.
private lemma orderedCuts (s : Finset (Fin m)) (hs : s.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < m ∧
      ∀ k : ℕ, a ≤ k → k ≤ a + m → (k : Fin m) ∈ s →
        k = a ∨ k = b ∨ k = c ∨ k = a + m := by
  let e := s.orderEmbOfFin hs
  have ab : (e 0).val < (e 1).val := e.strictMono (show (0 : Fin 3) < 1 by decide)
  have bc : (e 1).val < (e 2).val := e.strictMono (show (1 : Fin 3) < 2 by decide)
  have mem (i : Fin m) (hi : i ∈ s) :
      i.val = (e 0).val ∨ i.val = (e 1).val ∨ i.val = (e 2).val := by
    have he : i ∈ Set.range e := by
      rw [show Set.range e = (s : Set (Fin m)) from s.range_orderEmbOfFin hs]
      exact hi
    obtain ⟨j,rfl⟩ := he
    fin_cases j
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  refine ⟨_, _, _, ab, bc, (e 2).isLt, ?_⟩
  intro k lo up hk
  have cut := mem _ hk
  have val := residue k (show k < m + m by omega)
  omega

end CutWalk

-- Walk once around the three runs, recording just their ends and chords.
open CutWalk in
theorem split_at_cuts (hm : 3 ≤ m) (h : PairData p q) (s : Finset (Fin m))
    (hs : s.card = 3) (hc : Cuts p q s) :
    ∃ A B C, Split p q A B C := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨a,b,c,ab,bc,cm,hit⟩ := orderedCuts s hs
  have am : a < m := by omega
  have bm : b < m := by omega
  have ca : c < a + m := by omega
  obtain ⟨A,f⟩ := run h hc am ab (by omega) (by
    intro k lo up hk
    have := hit k lo.le (by omega) hk
    omega)
  obtain ⟨B,g⟩ := run h hc bm bc (by omega) (by
    intro k lo up hk
    have := hit k (by omega) (by omega) hk
    omega)
  obtain ⟨C,j⟩ := run h hc cm ca (by omega) (by
    intro k lo up hk
    have := hit k (by omega) up.le hk
    omega)
  have la := f.len
  have lb := g.len
  have lc := j.len
  refine ⟨A, B, C, by omega, f.ok, g.ok, j.ok, f.meet g h rfl, g.meet j h rfl,
    j.meet f h (wrap a), ?_, ?_, ?_⟩
  · constructor
    · rw [f.chord, g.chord, j.chord]
      exact closePath p a b c
    · rw [f.chord', g.chord', j.chord']
      exact closePath q a b c
  · intro e₁ e₂
    have fa := f.mapped
    rw [e₁] at fa
    have fab := fa.join g.mapped ab.le
    rw [e₂] at fab
    exact (fab.join j.mapped (by omega)).same j.ok.unit am (by omega)
  · rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩)
    · exact j.mapped.same j.ok.unit cm (by omega)
    · exact f.mapped.same f.ok.unit am (by omega)
    · exact g.mapped.same g.ok.unit bm (by omega)

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {v w : Fin m → E3} {l a : Fin m → ℝ}

private theorem pb_rigid (hv : IsConfiguration l a v) (F : E3 →ᵃⁱ[ℝ] E3) :
    IsConfiguration l a (fun i => F (v i)) := by
  have E (i : Fin m) : edge (fun j => F (v j)) i = F '' edge v i :=
    (image_segment ℝ F.toAffineMap _ _).symm
  refine ⟨fun i => (F.dist_map _ _).trans (hv.1 i),
    fun i => (F.angle_map _ _ _).trans (hv.2.1 i), ?_, ?_⟩
  · intro i j h
    rw [E, E]
    rintro _ ⟨⟨x,hx,rfl⟩,y,hy,eq⟩
    obtain rfl := F.injective eq
    exact congrArg F (show y = v j from hv.2.2.1 i j h ⟨hx,hy⟩)
  intro i j hij hi hj
  rw [E, E]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact Set.disjoint_left.mp (hv.2.2.2 i j hij hi hj) hx (F.injective eq ▸ hy)

private theorem pb_center (hv : IsConfiguration l a v) (k : Fin m) :
    JoinedIn (configurations l a) v (fun i => v i - v k) := by
  refine JoinedIn.ofLine (f := fun t i => v i - t • v k) (by fun_prop)
    (by simp) (by simp) ?_
  rintro _ ⟨t, _, rfl⟩
  exact pb_rigid hv (AffineIsometryEquiv.vaddConst ℝ (t • v k)).symm.toAffineIsometry

private theorem pb_vertical (p : E3) : inner ℝ p (axis 2) = p 2 := by
  simp [axis, EuclideanSpace.inner_single_right]

private theorem pb_vertical_norm : ‖axis 2‖ = 1 := by simp [axis]

-- Start at the reflection in the tuple's own plane. The endpoint normal
-- may vanish, in which case the endpoint reflection is the identity.
private theorem pb_reflect (hv : IsConfiguration l a v) {n : E3} (hn : ‖n‖ = 1)
    (hp : ∀ i, inner ℝ (v i) n = 0) (u : E3) (hu : mirror u n = axis 2) :
    JoinedIn (configurations l a) v (fun i => mirror u (v i)) ∧
      Horizontal (fun i => mirror u (v i)) := by
  refine ⟨?_, ?_⟩
  · have fix (b : E3) (h : ∀ i, inner ℝ (v i) b = 0) : (fun i => mirror b (v i)) = v :=
      funext fun i => Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i))
    by_cases h0 : u = 0
    · rw [h0, fix 0 (by simp)]
      exact JoinedIn.refl hv
    have hc : ContinuousOn (fun b i => mirror b (v i)) ({0}ᶜ : Set E3) := by
      apply continuousOn_pi.mpr
      intro i
      simp only [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
        RCLike.ofReal_real_eq_id, id_eq, two_smul]
      have hd : ∀ b ∈ ({0}ᶜ : Set E3), ‖b‖^2 ≠ 0 :=
        fun b hb => pow_ne_zero _ (norm_ne_zero_iff.mpr hb)
      fun_prop (disch := exact hd)
    have hd : 1 < Module.rank ℝ E3 :=
      Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; decide)
    have hn0 : n ≠ 0 := norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
    have path := (isPathConnected_compl_singleton_of_one_lt_rank hd 0).joinedIn n hn0 u h0
    have J := path.map_continuousOn hc
    rw [fix n hp] at J
    apply J.mono
    rintro _ ⟨b, _, rfl⟩
    exact pb_rigid hv (mirror b).toLinearIsometry.toAffineIsometry
  intro i
  change mirror u (v i) 2 = 0
  rw [← pb_vertical, ← hu, (mirror u).inner_map_map, hp]

private theorem pb_sq (zv : Horizontal v) (i j : Fin m) :
    ‖v i - v j‖ ^ 2 = Complex.normSq (xy v i - xy v j) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_succ, zv i, zv j, Complex.normSq_apply, xy]

-- Preserve the Gram matrix outside b while matching a growing set of labels.
private theorem pb_match (hw : IsConfiguration l a w) (zv : Horizontal v) (zw : Horizontal w)
    (b : Fin m) (g : ∀ i j, i ≠ b → j ≠ b → inner ℝ (w i) (w j) = inner ℝ (v i) (v j))
    (s : Finset (Fin m)) (hs : ∀ i ∈ s, i ≠ b) :
    ∃ t, JoinedIn (configurations l a) w t ∧ Horizontal t ∧
      (∀ i j, i ≠ b → j ≠ b → inner ℝ (t i) (t j) = inner ℝ (v i) (v j)) ∧
      ∀ i ∈ s, v i = t i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w, JoinedIn.refl hw, zw, g, by simp⟩
  | insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨t,jt,zt,gt,agree⟩ := ih hs.2
    let d := t i - v i
    have hd : mirror d (axis 2) = axis 2 := by
      apply Submodule.reflection_mem_subspace_eq_self
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [pb_vertical, show d = t i - v i from rfl, PiLp.sub_apply, zt i, zv i, sub_self]
    have ht : IsConfiguration l a t := jt.target_mem
    obtain ⟨jr,zr⟩ := pb_reflect ht pb_vertical_norm (fun j => (pb_vertical _).trans (zt j)) d hd
    refine ⟨_, jt.trans jr, zr, fun j k hj hk =>
      ((mirror d).inner_map_map _ _).trans (gt j k hj hk), ?_⟩
    rw [Finset.forall_mem_insert]
    constructor
    · have h : ‖t i‖ = ‖v i‖ := by
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, gt i i hs.1 hs.1]
      exact (Submodule.reflection_sub h).symm
    intro j hj
    rw [agree j hj]
    symm
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [show d = t i - v i from rfl, inner_sub_right, gt j i (hs.2 j hj) hs.1, agree j hj, sub_self]

theorem align_off (hm : 3 ≤ m) (hv : IsConfiguration l a v) (hw : IsConfiguration l a w)
    (zv : Horizontal v) (zw : Horizontal w) (hs : SameOff (xy v) (xy w)) :
    ∃ u t b, JoinedIn (configurations l a) v u ∧ JoinedIn (configurations l a) w t ∧
      Horizontal u ∧ Horizontal t ∧ ∀ i, i ≠ b → u i = t i := by
  obtain ⟨b,hb⟩ := hs
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k,hk⟩ := exists_ne b
  have eq (i j : Fin m) (hi : i ≠ b) (hj : j ≠ b) : ‖w i - w j‖ = ‖v i - v j‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pb_sq zw, pb_sq zv, hb i j hi hj]
  have gram (i j : Fin m) (hi : i ≠ b) (hj : j ≠ b) :
      inner ℝ (w i - w k) (w j - w k) = inner ℝ (v i - v k) (v j - v k) := by
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, eq i k hi hk, eq j k hj hk, eq i j hi hj]
  have jv := pb_center hv k
  have jw := pb_center hw k
  have cw : IsConfiguration l a (fun i => w i - w k) := jw.target_mem
  have zu : Horizontal (fun i => v i - v k) := by intro i; simp [zv i, zv k]
  have zx : Horizontal (fun i => w i - w k) := by intro i; simp [zw i, zw k]
  obtain ⟨t,jt,zt,_,agree⟩ := pb_match cw zu zx b gram (Finset.univ.erase b)
    (fun _ h => (Finset.mem_erase.mp h).1)
  exact ⟨_, t, b, jv, jw.trans jt, zu, zt, fun i hi =>
    agree i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)⟩

private theorem pb_normal (fv : IsFlat v) (k : Fin m) :
    ∃ n : E3, ‖n‖ = 1 ∧ ∀ i, inner ℝ (v i - v k) n = 0 := by
  let V := vectorSpan ℝ (Set.range v)
  have hne : Vᗮ ≠ ⊥ := by
    intro h
    have H := V.finrank_add_finrank_orthogonal
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at H
    change Module.finrank ℝ V ≤ 2 at fv
    omega
  obtain ⟨b,hb,h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖b‖⁻¹ • b, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h0)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  intro i
  have hi : v i - v k ∈ V :=
    vsub_mem_vectorSpan ℝ (s := Set.range v) (Set.mem_range_self i) (Set.mem_range_self k)
  exact Submodule.inner_right_of_mem_orthogonal hi (Vᗮ.smul_mem ‖b‖⁻¹ hb)

theorem flatten (hm : 3 ≤ m) (hv : IsConfiguration l a v) (fv : IsFlat v) :
    ∃ u, JoinedIn (configurations l a) v u ∧ Horizontal u := by
  let k : Fin m := ⟨0, by omega⟩
  obtain ⟨n,hn,hp⟩ := pb_normal fv k
  have j := pb_center hv k
  have hc : IsConfiguration l a (fun i => v i - v k) := j.target_mem
  obtain ⟨jr,zr⟩ := pb_reflect hc hn hp (n - axis 2)
    (Submodule.reflection_sub (hn.trans pb_vertical_norm.symm))
  exact ⟨_, j.trans jr, zr⟩

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {v w : Fin m → E3} {l a : Fin m → ℝ}

namespace PC

private def shift (v : Fin m → E3) (h : Fin m → ℝ) (u : E3) (i : Fin m) : E3 :=
  v i + h i • u

-- At nonzero height an intersection determines a common point at every displacement.
private theorem pullback (zv : Horizontal v) (h : Fin m → ℝ) {u : E3} (hu : u 2 ≠ 0)
    {i j : Fin m} {z : E3} (hi : z ∈ edge (shift v h u) i) (hj : z ∈ edge (shift v h u) j) :
    ∃ (x : E3) (c : ℝ), z = x + c • u ∧ x ∈ edge v i ∩ edge v j ∧
      ∀ d, x + c • d ∈ edge (shift v h d) i ∩ edge (shift v h d) j := by
  have point (k : Fin m) (hk : z ∈ edge (shift v h u) k) :
      ∃ (x : E3) (c : ℝ), x 2 = 0 ∧ z = x + c • u ∧ x ∈ edge v k ∧
        ∀ d, x + c • d ∈ edge (shift v h d) k := by
    obtain ⟨α, β, ha, hb, hab, he⟩ := hk
    let r := finRotate m k
    have combine (d : E3) :
        α • shift v h d k + β • shift v h d r =
          α • v k + β • v r + (α * h k + β * h r) • d := by
      simp only [shift, smul_add, smul_smul, add_smul]
      exact add_add_add_comm _ _ _ _
    exact ⟨α • v k + β • v r, α * h k + β * h r, by simp [zv k, zv r],
      he.symm.trans (combine u), ⟨α, β, ha, hb, hab, rfl⟩,
      fun d => ⟨α, β, ha, hb, hab, combine d⟩⟩
  obtain ⟨x, c, zx, ex, xi, xd⟩ := point i hi
  obtain ⟨y, e, zy, ey, yj, yd⟩ := point j hj
  have eq := ex.symm.trans ey
  have ht := congrArg (fun p : E3 => p 2) eq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zx, zy, zero_add] at ht
  have ce := mul_right_cancel₀ hu ht
  subst e
  have xy := add_right_cancel eq
  subst y
  exact ⟨x, c, ex, ⟨xi, yj⟩, fun d => ⟨xd d, yd d⟩⟩

private theorem simple (hv : IsConfiguration l a v) (zv : Horizontal v)
    (h : Fin m → ℝ) {d u : E3} (hd : d ≠ 0) (hw : IsConfiguration l a (shift v h d))
    (hu : u 2 ≠ 0) :
    (∀ i j, finRotate m i = j → edge (shift v h u) i ∩ edge (shift v h u) j ⊆
      {shift v h u j}) ∧
    ∀ i j, i ≠ j → finRotate m i ≠ j → finRotate m j ≠ i →
      Disjoint (edge (shift v h u) i) (edge (shift v h u) j) := by
  constructor
  · intro i j adj z hz
    obtain ⟨x, c, ex, hx, hy⟩ := pullback zv h hu hz.1 hz.2
    have start : x = v j := hv.2.2.1 i j adj hx
    have finish : x + c • d = v j + h j • d := hw.2.2.1 i j adj (hy d)
    rw [start] at finish
    have hc := smul_left_injective ℝ hd (add_left_cancel finish)
    change z = v j + h j • u
    rw [ex, start, hc]
  intro i j ne ij ji
  apply Set.disjoint_left.mpr
  intro z hi hj
  obtain ⟨_, _, _, hx, _⟩ := pullback zv h hu hi hj
  exact Set.disjoint_left.mp (hv.2.2.2 i j ne ij ji) hx.1 hx.2

private def height (d : E3) (t : ℝ) : ℝ := Real.sqrt (t * (1 - t) * ‖d‖ ^ 2)

private def step (d : E3) (t : ℝ) : E3 := t • d + height d t • axis 2

private theorem step_z {d : E3} (zd : d 2 = 0) (t : ℝ) : step d t 2 = height d t := by
  simp [step, axis, zd]

-- The choice of height makes even the quadratic term linear in time.
private theorem interpolate {d x y : E3} (zd : d 2 = 0) (zx : x 2 = 0) (zy : y 2 = 0)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (r s : ℝ) :
    inner ℝ (x + r • step d t) (y + s • step d t) =
      (1 - t) * inner ℝ x y + t * inner ℝ (x + r • d) (y + s • d) := by
  have prod (p : E3) :
      inner ℝ p (step d t) = t * inner ℝ p d + height d t * p 2 := by
    simp [step, inner_add_right, real_inner_smul_right, axis, EuclideanSpace.inner_single_right]
  have px : inner ℝ x (step d t) = t * inner ℝ x d := by rw [prod, zx, mul_zero, add_zero]
  have py : inner ℝ (step d t) y = t * inner ℝ d y := by
    rw [real_inner_comm, prod, zy, mul_zero, add_zero, real_inner_comm d y]
  have pp : inner ℝ (step d t) (step d t) = t * inner ℝ d d := by
    have hs : height d t ^ 2 = t * (1 - t) * ‖d‖ ^ 2 :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le)) (sq_nonneg _))
    rw [prod, real_inner_comm d (step d t), prod, zd, mul_zero, add_zero, step_z zd,
      ← sq, hs, real_inner_self_eq_norm_sq]
    ring
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    px, py, pp]
  ring

private theorem metric {p : Fin m → E3} (hv : IsConfiguration l a v) (hw : IsConfiguration l a w)
    (fixed : ∀ i j k,
      inner ℝ (w i - w j) (w k - w j) = inner ℝ (v i - v j) (v k - v j) →
      inner ℝ (p i - p j) (p k - p j) = inner ℝ (v i - v j) (v k - v j)) :
    (∀ i, dist (p i) (p (finRotate m i)) = l i) ∧
    ∀ i, EuclideanGeometry.angle (p ((finRotate m).symm i)) (p i) (p (finRotate m i)) = a i := by
  have len {x : Fin m → E3} (hx : IsConfiguration l a x) (i : Fin m) :
      ‖x i - x (finRotate m i)‖ = l i := by rw [← dist_eq_norm, hx.1]
  have hp (i : Fin m) : ‖p i - p (finRotate m i)‖ = l i := by
    rw [← len hv i]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    apply fixed
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, len hw, len hv]
  refine ⟨fun i => (dist_eq_norm _ _).trans (hp i), ?_⟩
  intro i
  let j := (finRotate m).symm i
  let k := finRotate m i
  have rays {x : Fin m → E3} (hx : ∀ r, ‖x r - x (finRotate m r)‖ = l r) :
      ‖x j - x i‖ * ‖x k - x i‖ = l j * l i := by
    have first : ‖x j - x i‖ = l j := by simpa only [j, Equiv.apply_symm_apply] using hx j
    rw [first, norm_sub_rev, hx i]
  have ang {x : Fin m → E3} (hx : IsConfiguration l a x) :
      InnerProductGeometry.angle (x j - x i) (x k - x i) = a i := hx.2.1 i
  have dot {x : Fin m → E3} (hx : IsConfiguration l a x) :
      inner ℝ (x j - x i) (x k - x i) = Real.cos (a i) * (l j * l i) := by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm, ang hx, rays (len hx)]
  have eq := fixed j i k ((dot hw).trans (dot hv).symm)
  change InnerProductGeometry.angle (p j - p i) (p k - p i) = a i
  rw [← ang hv, InnerProductGeometry.angle, InnerProductGeometry.angle, eq, rays hp, rays (len hv)]

private theorem motion (hv : IsConfiguration l a v) (zv : Horizontal v)
    (h : Fin m → ℝ) {d : E3} (hd : d ≠ 0) (zd : d 2 = 0)
    (hw : IsConfiguration l a (shift v h d)) :
    JoinedIn (configurations l a) v (shift v h d) := by
  have start : shift v h (step d 0) = v := by funext i; simp [shift, step, height]
  have finish : shift v h (step d 1) = shift v h d := by simp [step, height]
  refine JoinedIn.ofLine (f := fun t => shift v h (step d t)) ?_ start finish ?_
  · unfold shift step height
    fun_prop
  rintro _ ⟨t, ht, rfl⟩
  change IsConfiguration l a (shift v h (step d t))
  rcases ht.1.eq_or_lt with e | lo
  · rw [← e, start]
    exact hv
  rcases ht.2.eq_or_lt with e | hi
  · rw [e, finish]
    exact hw
  have hu : step d t 2 ≠ 0 := by
    rw [step_z zd]
    exact (Real.sqrt_pos.mpr (mul_pos (mul_pos lo (sub_pos.mpr hi))
      (pow_pos (norm_pos_iff.mpr hd) 2))).ne'
  let p := shift v h (step d t)
  have dz (i j : Fin m) : (v i - v j) 2 = 0 := by simp [zv i, zv j]
  have diff (u : E3) (i j : Fin m) :
      shift v h u i - shift v h u j = (v i - v j) + (h i - h j) • u := by
    rw [shift, shift, sub_smul, add_sub_add_comm]
  have fixed (i j k : Fin m)
      (he : inner ℝ (shift v h d i - shift v h d j) (shift v h d k - shift v h d j) =
        inner ℝ (v i - v j) (v k - v j)) :
      inner ℝ (p i - p j) (p k - p j) = inner ℝ (v i - v j) (v k - v j) := by
    unfold p
    rw [diff, diff] at he ⊢
    rw [interpolate zd (dz i j) (dz k j) lo hi, he]
    ring
  obtain ⟨lengths, angles⟩ := metric hv hw fixed
  exact ⟨lengths, angles, simple hv zv h hd hw hu⟩

end PC

theorem one_vertex (hv : IsConfiguration l a v) (hw : IsConfiguration l a w)
    (zv : Horizontal v) (zw : Horizontal w) (b : Fin m) (agree : ∀ i, i ≠ b → v i = w i) :
    JoinedIn (configurations l a) v w := by
  let d := w b - v b
  let h : Fin m → ℝ := fun i => if i = b then 1 else 0
  have he : PC.shift v h d = w := by
    funext i
    by_cases hi : i = b
    · subst i
      simp [PC.shift, h, d]
    · simp [PC.shift, h, hi, agree i hi]
  have zd : d 2 = 0 := by simp [d, zv b, zw b]
  rw [← he] at hw ⊢
  by_cases hd : d = 0
  · rw [hd, show PC.shift v h 0 = v by funext i; simp [PC.shift]]
    exact JoinedIn.refl hv
  exact PC.motion hv zv h hd zd hw

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected
open scoped ComplexConjugate

variable {m : ℕ} {p q : Fin m → ℂ}

private lemma pd_or_conj {z t : ℂ} (hn : Complex.normSq z = Complex.normSq t)
    (hr : z.re = t.re) : z = t ∨ conj z = t := by
  rw [Complex.normSq_apply, Complex.normSq_apply, hr] at hn
  have hi : z.im ^ 2 = t.im ^ 2 := by
    rw [sq, sq]
    exact add_left_cancel hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with h | h
  · exact .inl (Complex.ext hr h)
  · exact .inr (Complex.ext hr (by rw [Complex.conj_im, h, neg_neg]))

private lemma pd_ratio {x y u v : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : Complex.normSq v = Complex.normSq y) (e : u * conj v = x * conj y) :
    u / x = v / y := by
  have nv : v ≠ 0 := Complex.normSq_pos.mp (by rw [hv]; exact Complex.normSq_pos.mpr hy)
  apply (div_eq_div_iff hx hy).mpr
  apply mul_right_cancel₀ (show conj v ≠ 0 from star_ne_zero.mpr nv)
  calc
    u * y * conj v = u * conj v * y := mul_right_comm _ _ _
    _ = x * (y * conj y) := by rw [e, mul_assoc, mul_comm (conj y)]
    _ = x * (v * conj v) := by rw [Complex.mul_conj, Complex.mul_conj, hv]
    _ = v * x * conj v := by rw [← mul_assoc, mul_comm x]

-- At every joint at least one of the two choices has constant edge ratio.
private lemma pd_joint (h : PairData p q) (i : Fin m) :
    vec q i / vec p i = vec q (finRotate m i) / vec p (finRotate m i) ∨
    conj (vec q i) / vec p i = conj (vec q (finRotate m i)) / vec p (finRotate m i) := by
  let j := finRotate m i
  have hn : Complex.normSq (vec q i * conj (vec q j)) =
      Complex.normSq (vec p i * conj (vec p j)) := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_conj,
      h.size i, h.size j]
  rcases pd_or_conj hn (h.turn i) with e | e
  · exact .inl (pd_ratio (h.nz i) (h.nz j) (h.size j) e)
  · rw [map_mul] at e
    exact .inr (pd_ratio (h.nz i) (h.nz j) ((Complex.normSq_conj _).trans (h.size j)) e)

private lemma pd_conj_pair (h : PairData p q) : PairData p (fun i => conj (q i)) := by
  have dot (x y : ℂ) : dp (conj x) (conj y) = dp x y := by
    rw [dp, dp, Complex.star_def, ← map_mul, Complex.conj_re]
  refine ⟨h.inj, h.nz, ?_, ?_, h.fwd⟩
  · intro i
    simpa only [vec, ← map_sub, Complex.normSq_conj] using h.size i
  · intro i
    simpa only [vec, ← map_sub, dot] using h.turn i

theorem choose_cuts (hm : 3 ≤ m) (hu : m ≤ 7) (h : PairData p q) :
    ∃ (q' : Fin m → ℂ) (s : Finset (Fin m)), PairData p q' ∧ s.card = 3 ∧ Cuts p q' s ∧
      ∀ i j, Complex.normSq (q i - q j) = Complex.normSq (q' i - q' j) := by
  classical
  let stable (j : Fin m) : Prop :=
    vec q ((finRotate m).symm j) / vec p ((finRotate m).symm j) = vec q j / vec p j
  have room : 3 ≤ Fintype.card (Fin m) := by rwa [Fintype.card_fin]
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) stable
  rw [Finset.card_univ, Fintype.card_fin] at total
  by_cases hc : (Finset.univ.filter fun j => ¬ stable j).card ≤ 3
  · obtain ⟨s, sub, size⟩ := Finset.exists_superset_card_eq hc room
    refine ⟨q, s, h, size, ?_, fun _ _ => rfl⟩
    intro i hi
    have he : stable (finRotate m i) := by
      by_contra hn
      exact hi (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    simpa only [stable, Equiv.symm_apply_apply] using he
  · have hd : (Finset.univ.filter stable).card ≤ 3 := by omega
    obtain ⟨s, sub, size⟩ := Finset.exists_superset_card_eq hd room
    refine ⟨_, s, pd_conj_pair h, size, ?_, ?_⟩
    · intro i hi
      have he : ¬ stable (finRotate m i) :=
        fun hs => hi (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
      simp only [stable, Equiv.symm_apply_apply] at he
      simpa only [vec, map_sub] using (pd_joint h i).resolve_left he
    · intro i j
      rw [← map_sub, Complex.normSq_conj]

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {v w : Fin m → E3} {l a : Fin m → ℝ}

private lemma pd_dot (zv : Horizontal v) (i j k t : Fin m) :
    dp (xy v i - xy v j) (xy v k - xy v t) = inner ℝ (v i - v j) (v k - v t) := by
  unfold Horizontal at zv
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dp, xy, dotProduct, Fin.sum_univ_succ, PiLp.sub_apply, zv]
  ring

private lemma pd_sqdist (zv : Horizontal v) (i j : Fin m) :
    Complex.normSq (xy v i - xy v j) = dist (v i) (v j) ^ 2 := by
  have self (x : ℂ) : dp x x = Complex.normSq x := by
    rw [dp, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [← self, pd_dot zv, real_inner_self_eq_norm_sq, dist_eq_norm]

private lemma pd_length (hv : IsConfiguration l a v) (zv : Horizontal v) (i : Fin m) :
    Complex.normSq (vec (xy v) i) = l i ^ 2 := by
  rw [vec, pd_sqdist zv, dist_comm, hv.1]

private lemma pd_inj (hl : ∀ i, 0 < l i) (hv : IsConfiguration l a v) (zv : Horizontal v) :
    Function.Injective (xy v) := by
  intro i j hij
  have e : v i = v j := by
    have h := (pd_sqdist zv i j).symm
    rw [hij, sub_self, Complex.normSq_zero] at h
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp h)
  have ne (k : Fin m) : v k ≠ v (finRotate m k) :=
    dist_pos.mp (by rw [hv.1]; exact hl k)
  by_contra hn
  have hd := hv.2.2.2 i j hn (fun h => ne i (by rw [h, e])) (fun h => ne j (by rw [h, e]))
  exact Set.disjoint_left.mp hd (show v i ∈ edge v i from left_mem_segment ℝ _ _)
    (by rw [e]; exact left_mem_segment ℝ _ _)

-- The incoming ray at the joint is the negative of the first forward edge.
private lemma pd_turn (hv : IsConfiguration l a v) (zv : Horizontal v) (i : Fin m) :
    dp (vec (xy v) i) (vec (xy v) (finRotate m i)) =
      -(Real.cos (a (finRotate m i)) * (l i * l (finRotate m i))) := by
  let j := finRotate m i
  have angle : InnerProductGeometry.angle (v i - v j) (v (finRotate m j) - v j) = a j := by
    have h := hv.2.1 (finRotate m i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hi : ‖v i - v j‖ = l i := by rw [← dist_eq_norm]; exact hv.1 i
  have hj : ‖v (finRotate m j) - v j‖ = l j := by rw [← dist_eq_norm, dist_comm, hv.1]
  rw [vec, vec, pd_dot zv, ← angle, ← hi, ← hj,
    InnerProductGeometry.cos_angle_mul_norm_mul_norm, ← inner_neg_left, neg_sub]

theorem read_pair (hl : ∀ i, 0 < l i) (ha : ∀ i, Real.pi / 2 ≤ a i ∧ a i ≤ Real.pi)
    (hv : IsConfiguration l a v) (hw : IsConfiguration l a w)
    (zv : Horizontal v) (zw : Horizontal w) : PairData (xy v) (xy w) := by
  refine ⟨pd_inj hl hv zv, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Complex.normSq_pos.mp
    rw [pd_length hv zv]
    exact pow_pos (hl i) _
  · intro i
    rw [pd_length hw zw, pd_length hv zv]
  · intro i
    rw [pd_turn hw zw, pd_turn hv zv]
  · intro i
    obtain ⟨lo, hi⟩ := ha (finRotate m i)
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le lo
      (hi.trans (le_add_of_nonneg_right Real.pi_div_two_pos.le))
    rw [pd_turn hv zv]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc (mul_pos (hl i) (hl _)).le)

end RingSeven
end

noncomputable section
namespace RingSeven
open OMA.S_fixed_angle_ring_nonacute_flat_connected

variable {m : ℕ} {p q : Fin m → ℂ}

theorem same_off (hm : 3 ≤ m) (hu : m ≤ 7) (h : PairData p q) : SameOff p q := by
  obtain ⟨u,s,pu,hs,hc,dist⟩ := choose_cuts hm hu h
  obtain ⟨A,B,C,t⟩ := split_at_cuts hm pu s hs hc
  obtain ⟨b,hb⟩ := classify t hu
  exact ⟨b, fun i j hi hj => (dist i j).trans (hb i j hi hj)⟩

variable {v w : Fin m → E3} {l a : Fin m → ℝ}

theorem small : OMA.R_fixed_angle_ring_nonacute_flat_connected_R2.H1 := by
  intro m l a hm hu hl ha v w hv hw fv fw
  obtain ⟨x,jx,zx⟩ := flatten hm hv fv
  obtain ⟨y,jy,zy⟩ := flatten hm hw fw
  have cx : IsConfiguration l a x := jx.target_mem
  have cy : IsConfiguration l a y := jy.target_mem
  have hs := same_off hm hu (read_pair hl ha cx cy zx zy)
  obtain ⟨u,t,b,ju,jt,zu,zt,agree⟩ := align_off hm cx cy zx zy hs
  have bridge := one_vertex (l := l) (a := a) ju.target_mem jt.target_mem zu zt b agree
  exact (jx.trans ju).trans (bridge.trans (jy.trans jt).symm)

end RingSeven
end

theorem OMA.solution : OMA.R_fixed_angle_ring_nonacute_flat_connected_R2.H1 := RingSeven.small
