import OMAStatements.S_oeis_a268507_c2
import Mathlib

/-!
For Zhi-Wei Sun's A268507(i), reduce the entire assertion to two
questions about triples of squares. The p = 2 descent, zero coordinate
and three-positive-squares constructions use @PianothShaveck's desk note.
The identity with z = x + y is from Sun, arXiv:1604.06723, Theorem 1.4(v).
-/

namespace OMA.R_oeis_a268507_c2_R1
open OMA.S_oeis_a268507_c2

/-- Only the progression m = 5 mod 8 beyond the finite prefix is needed. -/
def H1 : Prop := ∀ m : ℕ, 626 < m → m % 8 = 5 →
  (∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ m = a^2+b^2+c^2) ∨
  (∃ a b c d : ℕ, 0 < a ∧ a ≤ b ∧ 0 < c ∧ c ≤ d ∧ m = a^2+b^2 ∧
    m = c^2+d^2 ∧ a+b ≠ c+d)

lemma sumConstruction (n w x y : ℕ) (hw : 0 < w) (hy : y ≤ w)
    (he : n = w^2 + x^2 + y^2 + (x+y)^2) :
    Represents n (w,min x y,max x y,x+y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨hw, by omega,h,by omega,he,x^2+x*y+y^2,by ring⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨hw,hy,h,by omega,by rw [he]; ring,x^2+x*y+y^2,by ring⟩

lemma binarySeven (m a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (e : m = a^2+b^2) :
    Represents (3*m) (a+b,min a (b-a),max a (b-a),a+(b-a)) := by
  apply sumConstruction _ _ _ _ (by omega) (by omega)
  rw [e]
  zify [hab]
  ring

lemma tripleSeven (h : H1) (n : ℕ) (hn : 1879 < n) (h7 : n%8=7) (h3 : 3 ∣ n) :
    ∃ v w, Represents n v ∧ Represents n w ∧ v ≠ w := by
  obtain ⟨m,rfl⟩ := h3
  rcases (h m (by omega) (by omega)).symm with hbin|hpos
  · obtain ⟨a,b,c,d,ha,hab,hc,hcd,e,f,ne⟩ := hbin
    exact ⟨_,_,binarySeven m a b ha hab e,binarySeven m c d hc hcd f,
      fun eq => ne (congrArg Prod.fst eq)⟩
  obtain ⟨a,b,c,ha,hab,hbc,he⟩ := hpos
  have f := sumConstruction (3*m) (a+b+c) (b-a) (c-b) (by omega) (by omega) (by
    rw [he]
    zify [hab,hbc]
    ring)
  have g := sumConstruction (3*m) (b+c-a) (b+a) (c-b) (by omega) (by omega) (by
    rw [he]
    zify [show a ≤ b+c by omega,hbc]
    ring)
  refine ⟨_,_,f,g,?_⟩
  intro eq
  have hh : a+b+c = b+c-a := congrArg Prod.fst eq
  omega

lemma scaleFour (n : ℕ) (w x y z : ℕ) (hr : Represents n (w,x,y,z)) :
    Represents (4*n) (2*w,2*x,2*y,2*z) := by
  obtain ⟨hw,hx,hy,hz,he,t,ht⟩ := hr
  exact ⟨by omega,by omega,by omega,by omega,by rw [he]; ring,4*t,
    by linear_combination 16 * ht⟩

lemma descendFour (n : ℕ)
    (ih : (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n)) :
    (∃ v, Represents (4*n) v) ∧ ((∃! v, Represents (4*n) v) → Listed (4*n)) := by
  obtain ⟨⟨⟨w,x,y,z⟩,hr⟩,hu⟩ := ih
  have hs := scaleFour n w x y z hr
  refine ⟨⟨_,hs⟩,fun h => ?_⟩
  have e : Listed n := by
    apply hu
    refine ⟨(w,x,y,z),hr,?_⟩
    rintro ⟨p,q,r,s⟩ hp
    have eq := h.unique (scaleFour n p q r s hp) hs
    simp only [Prod.mk.injEq] at eq ⊢
    omega
  rcases e with ⟨k,hk⟩|⟨k,m,hm,hk⟩
  · exact Or.inl ⟨k+2,by rw [hk,pow_add]; ring⟩
  · exact Or.inr ⟨k+1,m,hm,by rw [hk,pow_succ]; ring⟩


-- Each record contains two tuples and the square roots certifying them.
-- A duplicate is allowed only at a base on Sun's list.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
lemma smallSeven (n : ℕ) (hn : n ≤ 1879) (h7 : n%8=7) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  let data : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ)) :=
    [((1, 1, 1, 2, 3), (1, 1, 1, 2, 3)),
     ((1, 1, 2, 3, 7), (3, 1, 1, 2, 3)),
     ((3, 1, 2, 3, 7), (3, 1, 2, 3, 7)),
     ((5, 1, 1, 2, 3), (5, 1, 1, 2, 3)),
     ((5, 1, 2, 3, 7), (5, 1, 2, 3, 7)),
     ((3, 2, 3, 5, 19), (3, 2, 3, 5, 19)),
     ((7, 1, 1, 2, 3), (7, 1, 1, 2, 3)),
     ((1, 1, 5, 6, 31), (3, 3, 3, 6, 27)),
     ((3, 1, 5, 6, 31), (3, 1, 5, 6, 31)),
     ((5, 3, 3, 6, 27), (5, 3, 3, 6, 27)),
     ((1, 1, 6, 7, 43), (3, 2, 5, 7, 39)),
     ((3, 1, 6, 7, 43), (9, 1, 2, 3, 7)),
     ((3, 2, 3, 9, 33), (5, 2, 5, 7, 39)),
     ((5, 1, 6, 7, 43), (7, 1, 5, 6, 31)),
     ((5, 2, 3, 9, 33), (9, 2, 3, 5, 19)),
     ((7, 2, 5, 7, 39), (11, 1, 1, 2, 3)),
     ((3, 3, 6, 9, 63), (7, 1, 6, 7, 43)),
     ((3, 2, 7, 9, 67), (7, 2, 3, 9, 33)),
     ((5, 3, 6, 9, 63), (5, 3, 6, 9, 63)),
     ((5, 2, 7, 9, 67), (9, 2, 5, 7, 39)),
     ((3, 3, 7, 10, 79), (9, 1, 6, 7, 43)),
     ((5, 5, 5, 10, 75), (7, 3, 6, 9, 63)),
     ((1, 1, 9, 10, 91), (5, 3, 7, 10, 79)),
     ((3, 1, 9, 10, 91), (3, 1, 9, 10, 91)),
     ((7, 5, 5, 10, 75), (11, 2, 5, 7, 39)),
     ((5, 1, 9, 10, 91), (5, 5, 6, 11, 91)),
     ((3, 2, 9, 11, 103), (7, 6, 7, 9, 93)),
     ((1, 1, 10, 11, 111), (13, 3, 3, 6, 27)),
     ((3, 1, 10, 11, 111), (5, 2, 9, 11, 103)),
     ((3, 3, 5, 14, 83), (9, 3, 7, 10, 79)),
     ((5, 1, 10, 11, 111), (9, 6, 7, 9, 93)),
     ((5, 3, 5, 14, 83), (7, 2, 9, 11, 103)),
     ((9, 1, 9, 10, 91), (9, 5, 6, 11, 91)),
     ((7, 1, 10, 11, 111), (11, 5, 5, 10, 75)),
     ((7, 3, 5, 14, 83), (11, 3, 7, 10, 79)),
     ((3, 3, 10, 13, 139), (9, 2, 9, 11, 103)),
     ((13, 3, 6, 9, 63), (17, 1, 1, 2, 3)),
     ((3, 2, 11, 13, 147), (5, 3, 10, 13, 139)),
     ((9, 3, 5, 14, 83), (15, 1, 6, 7, 43)),
     ((5, 2, 11, 13, 147), (13, 5, 5, 10, 75)),
     ((5, 5, 9, 14, 151), (7, 3, 10, 13, 139)),
     ((1, 1, 3, 18, 57), (3, 3, 11, 14, 163)),
     ((3, 1, 3, 18, 57), (7, 2, 11, 13, 147)),
     ((5, 3, 11, 14, 163), (7, 5, 9, 14, 151)),
     ((5, 1, 3, 18, 57), (9, 3, 10, 13, 139)),
     ((1, 1, 13, 14, 183), (17, 2, 5, 7, 39)),
     ((3, 1, 13, 14, 183), (5, 5, 10, 15, 175)),
     ((7, 1, 3, 18, 57), (9, 5, 9, 14, 151)),
     ((5, 1, 13, 14, 183), (7, 6, 9, 15, 171)),
     ((7, 5, 10, 15, 175), (11, 3, 10, 13, 139)),
     ((3, 2, 13, 15, 199), (9, 3, 11, 14, 163)),
     ((7, 1, 13, 14, 183), (9, 1, 3, 18, 57)),
     ((1, 1, 14, 15, 211), (5, 2, 13, 15, 199)),
     ((3, 1, 14, 15, 211), (9, 5, 10, 15, 175)),
     ((17, 5, 5, 10, 75), (19, 2, 5, 7, 39)),
     ((1, 1, 2, 21, 47), (5, 1, 14, 15, 211)),
     ((3, 1, 2, 21, 47), (11, 1, 3, 18, 57)),
     ((11, 6, 9, 15, 171), (13, 2, 11, 13, 147)),
     ((5, 1, 2, 21, 47), (7, 1, 14, 15, 211)),
     ((9, 2, 13, 15, 199), (15, 6, 7, 13, 127)),
     ((7, 7, 10, 17, 219), (11, 1, 13, 14, 183)),
     ((7, 1, 2, 21, 47), (7, 6, 11, 17, 223)),
     ((3, 3, 14, 17, 247), (9, 1, 14, 15, 211)),
     ((13, 6, 9, 15, 171), (17, 1, 10, 11, 111)),
     ((5, 3, 14, 17, 247), (9, 7, 10, 17, 219)),
     ((3, 2, 15, 17, 259), (9, 1, 2, 21, 47)),
     ((13, 1, 13, 14, 183), (21, 2, 3, 9, 33)),
     ((5, 2, 15, 17, 259), (5, 5, 13, 18, 259)),
     ((15, 3, 11, 14, 163), (15, 3, 11, 14, 163)),
     ((11, 7, 10, 17, 219), (15, 1, 3, 18, 57)),
     ((3, 3, 15, 18, 279), (7, 2, 15, 17, 259)),
     ((9, 3, 14, 17, 247), (9, 7, 11, 18, 247)),
     ((5, 3, 15, 18, 279), (17, 2, 11, 13, 147)),
     ((13, 1, 14, 15, 211), (15, 1, 13, 14, 183)),
     ((9, 2, 15, 17, 259), (9, 5, 13, 18, 259)),
     ((5, 5, 14, 19, 291), (7, 3, 15, 18, 279)),
     ((1, 1, 17, 18, 307), (7, 6, 13, 19, 283)),
     ((3, 1, 17, 18, 307), (3, 3, 11, 22, 253)),
     ((7, 5, 14, 19, 291), (17, 6, 9, 15, 171)),
     ((5, 1, 17, 18, 307), (5, 3, 11, 22, 253)),
     ((9, 6, 13, 19, 283), (15, 1, 14, 15, 211)),
     ((13, 9, 9, 18, 243), (17, 1, 13, 14, 183)),
     ((3, 2, 5, 25, 135), (3, 2, 17, 19, 327)),
     ((15, 1, 2, 21, 47), (15, 6, 11, 17, 223)),
     ((5, 2, 5, 25, 135), (5, 2, 17, 19, 327)),
     ((1, 1, 18, 19, 343), (11, 6, 13, 19, 283)),
     ((3, 1, 18, 19, 343), (9, 1, 17, 18, 307)),
     ((7, 2, 5, 25, 135), (7, 2, 17, 19, 327)),
     ((5, 1, 18, 19, 343), (13, 9, 10, 19, 271)),
     ((15, 3, 14, 17, 247), (15, 7, 11, 18, 247)),
     ((13, 3, 15, 18, 279), (17, 7, 10, 17, 219)),
     ((7, 1, 18, 19, 343), (7, 7, 14, 21, 343)),
     ((15, 2, 15, 17, 259), (15, 5, 13, 18, 259)),
     ((7, 6, 15, 21, 351), (13, 5, 14, 19, 291)),
     ((19, 2, 13, 15, 199), (23, 3, 5, 14, 83)),
     ((9, 1, 18, 19, 343), (9, 7, 14, 21, 343)),
     ((11, 2, 5, 25, 135), (11, 2, 17, 19, 327)),
     ((3, 3, 18, 21, 387), (9, 6, 15, 21, 351)),
     ((15, 6, 13, 19, 283), (21, 5, 10, 15, 175)),
     ((5, 3, 18, 21, 387), (19, 7, 10, 17, 219)),
     ((7, 7, 15, 22, 379), (11, 1, 18, 19, 343)),
     ((3, 2, 19, 21, 403), (5, 5, 6, 27, 213)),
     ((5, 5, 17, 22, 399), (7, 3, 18, 21, 387)),
     ((5, 2, 19, 21, 403), (13, 10, 11, 21, 331)),
     ((7, 5, 6, 27, 213), (9, 7, 15, 22, 379)),
     ((7, 5, 17, 22, 399), (11, 11, 11, 22, 363)),
     ((7, 2, 19, 21, 403), (9, 3, 18, 21, 387)),
     ((3, 3, 19, 22, 427), (21, 1, 14, 15, 211)),
     ((9, 5, 6, 27, 213), (13, 6, 15, 21, 351)),
     ((5, 3, 19, 22, 427), (9, 5, 17, 22, 399)),
     ((9, 2, 19, 21, 403), (9, 9, 14, 23, 403)),
     ((7, 6, 9, 27, 297), (11, 3, 18, 21, 387)),
     ((5, 5, 18, 23, 439), (7, 3, 19, 22, 427)),
     ((11, 5, 6, 27, 213), (15, 1, 18, 19, 343)),
     ((11, 5, 17, 22, 399), (11, 10, 13, 23, 399)),
     ((1, 1, 21, 22, 463), (7, 5, 18, 23, 439)),
     ((3, 1, 21, 22, 463), (9, 3, 19, 22, 427)),
     ((13, 3, 18, 21, 387), (17, 2, 5, 25, 135)),
     ((5, 1, 21, 22, 463), (15, 11, 11, 22, 363)),
     ((9, 5, 18, 23, 439), (13, 5, 6, 27, 213)),
     ((11, 6, 9, 27, 297), (13, 5, 17, 22, 399)),
     ((7, 1, 21, 22, 463), (11, 3, 19, 22, 427)),
     ((3, 2, 21, 23, 487), (15, 7, 15, 22, 379)),
     ((17, 6, 15, 21, 351), (25, 1, 13, 14, 183)),
     ((5, 2, 21, 23, 487), (7, 7, 15, 26, 443)),
     ((9, 1, 21, 22, 463), (21, 6, 13, 19, 283)),
     ((1, 1, 22, 23, 507), (13, 6, 9, 27, 297)),
     ((3, 1, 22, 23, 507), (7, 2, 21, 23, 487)),
     ((9, 7, 15, 26, 443), (15, 2, 19, 21, 403)),
     ((5, 1, 22, 23, 507), (31, 2, 5, 7, 39)),
     ((7, 7, 7, 30, 301), (7, 7, 18, 25, 499)),
     ((9, 2, 21, 23, 487), (21, 1, 17, 18, 307)),
     ((7, 1, 22, 23, 507), (11, 11, 14, 25, 471)),
     ((7, 6, 19, 25, 511), (11, 7, 15, 26, 443)),
     ((9, 7, 7, 30, 301), (9, 7, 18, 25, 499)),
     ((9, 9, 21, 22, 537), (17, 5, 17, 22, 399)),
     ((9, 1, 22, 23, 507), (11, 2, 21, 23, 487)),
     ((9, 6, 19, 25, 511), (15, 5, 18, 23, 439)),
     ((13, 11, 14, 25, 471), (23, 5, 14, 19, 291)),
     ((11, 7, 7, 30, 301), (11, 7, 18, 25, 499)),
     ((3, 3, 22, 25, 559), (9, 9, 17, 26, 523)),
     ((7, 7, 19, 26, 543), (11, 1, 22, 23, 507)),
     ((5, 3, 22, 25, 559), (11, 6, 19, 25, 511)),
     ((15, 1, 21, 22, 463), (19, 5, 6, 27, 213)),
     ((19, 5, 17, 22, 399), (19, 10, 13, 23, 399)),
     ((3, 2, 23, 25, 579), (5, 5, 21, 26, 571)),
     ((13, 9, 21, 22, 537), (15, 7, 15, 26, 443)),
     ((5, 2, 23, 25, 579), (13, 1, 22, 23, 507)),
     ((7, 5, 21, 26, 571), (13, 6, 19, 25, 511)),
     ((9, 3, 22, 25, 559), (15, 2, 21, 23, 487)),
     ((7, 2, 23, 25, 579), (11, 7, 19, 26, 543)),
     ((9, 9, 18, 27, 567), (13, 9, 17, 26, 523)),
     ((3, 3, 23, 26, 607), (9, 5, 21, 26, 571)),
     ((15, 9, 21, 22, 537), (17, 11, 14, 25, 471)),
     ((5, 3, 23, 26, 607), (9, 2, 23, 25, 579)),
     ((15, 6, 19, 25, 511), (15, 11, 15, 26, 511)),
     ((7, 6, 21, 27, 603), (11, 9, 18, 27, 567)),
     ((5, 5, 22, 27, 619), (7, 3, 23, 26, 607)),
     ((15, 9, 17, 26, 523), (27, 9, 10, 19, 271)),
     ((11, 2, 23, 25, 579), (11, 10, 23, 23, 621)),
     ((7, 5, 22, 27, 619), (9, 6, 21, 27, 603)),
     ((9, 3, 23, 26, 607), (11, 11, 18, 27, 603)),
     ((1, 1, 25, 26, 651), (13, 9, 18, 27, 567)),
     ((3, 1, 25, 26, 651), (5, 5, 6, 35, 275)),
     ((9, 5, 22, 27, 619), (15, 13, 14, 27, 547)),
     ((5, 1, 25, 26, 651), (11, 6, 21, 27, 603)),
     ((7, 5, 6, 35, 275), (11, 3, 23, 26, 607)),
     ((13, 11, 18, 27, 603), (15, 3, 22, 25, 559)),
     ((7, 1, 25, 26, 651), (9, 9, 10, 33, 453)),
     ((11, 5, 22, 27, 619), (15, 9, 18, 27, 567)),
     ((3, 2, 25, 27, 679), (9, 5, 6, 35, 275)),
     ((13, 6, 21, 27, 603), (17, 7, 19, 26, 543)),
     ((5, 2, 25, 27, 679), (9, 1, 25, 26, 651)),
     ((11, 9, 10, 33, 453), (11, 9, 17, 30, 597)),
     ((15, 11, 18, 27, 603), (15, 15, 18, 25, 645)),
     ((1, 1, 26, 27, 703), (7, 2, 25, 27, 679)),
     ((3, 1, 26, 27, 703), (21, 2, 21, 23, 487)),
     ((7, 7, 22, 29, 687), (11, 1, 25, 26, 651)),
     ((5, 1, 26, 27, 703), (15, 6, 21, 27, 603)),
     ((9, 2, 25, 27, 679), (13, 9, 10, 33, 453)),
     ((17, 2, 23, 25, 579), (17, 10, 23, 23, 621)),
     ((7, 1, 26, 27, 703), (7, 6, 23, 29, 703)),
     ((15, 5, 22, 27, 619), (17, 11, 18, 27, 603)),
     ((5, 5, 14, 35, 525), (13, 1, 25, 26, 651)),
     ((11, 2, 25, 27, 679), (19, 3, 22, 25, 559)),
     ((9, 1, 26, 27, 703), (9, 6, 23, 29, 703)),
     ((7, 5, 14, 35, 525), (11, 7, 22, 29, 687)),
     ((9, 9, 21, 30, 711), (11, 11, 19, 30, 691)),
     ((15, 5, 6, 35, 275), (15, 11, 18, 29, 643)),
     ((19, 2, 23, 25, 579), (19, 10, 23, 23, 621)),
     ((7, 7, 23, 30, 739), (9, 5, 14, 35, 525)),
     ((3, 3, 26, 29, 763), (19, 11, 18, 27, 603)),
     ((11, 9, 21, 30, 711), (13, 7, 22, 29, 687)),
     ((5, 3, 26, 29, 763), (13, 11, 19, 30, 691)),
     ((9, 7, 23, 30, 739), (17, 9, 10, 33, 453)),
     ((11, 5, 14, 35, 525), (19, 6, 21, 27, 603)),
     ((5, 5, 25, 30, 775), (7, 3, 26, 29, 763)),
     ((3, 2, 27, 29, 787), (15, 2, 25, 27, 679)),
     ((13, 9, 21, 30, 711), (17, 1, 25, 26, 651)),
     ((5, 2, 27, 29, 787), (7, 5, 25, 30, 775)),
     ((9, 3, 26, 29, 763), (9, 9, 22, 31, 763)),
     ((13, 5, 14, 35, 525), (21, 11, 18, 27, 603)),
     ((7, 2, 27, 29, 787), (11, 10, 21, 31, 751)),
     ((9, 5, 25, 30, 775), (15, 1, 26, 27, 703)),
     ((17, 15, 15, 30, 675), (25, 1, 22, 23, 507)),
     ((3, 3, 27, 30, 819), (11, 3, 26, 29, 763)),
     ((9, 2, 27, 29, 787), (21, 3, 23, 26, 607)),
     ((5, 3, 27, 30, 819), (17, 7, 22, 29, 687)),
     ((7, 6, 25, 31, 811), (11, 5, 25, 30, 775)),
     ((15, 13, 18, 31, 727), (21, 5, 22, 27, 619)),
     ((5, 5, 26, 31, 831), (7, 3, 27, 30, 819)),
     ((11, 2, 27, 29, 787), (13, 3, 26, 29, 763)),
     ((9, 6, 25, 31, 811), (15, 7, 23, 30, 739)),
     ((7, 5, 26, 31, 831), (17, 9, 21, 30, 711)),
     ((9, 3, 27, 30, 819), (13, 5, 25, 30, 775)),
     ((15, 10, 21, 31, 751), (21, 5, 6, 35, 275)),
     ((17, 5, 14, 35, 525), (17, 14, 17, 31, 723)),
     ((1, 1, 29, 30, 871), (9, 5, 26, 31, 831)),
     ((3, 1, 29, 30, 871), (15, 3, 26, 29, 763)),
     ((11, 3, 27, 30, 819), (13, 13, 14, 35, 693)),
     ((5, 1, 29, 30, 871), (17, 7, 23, 30, 739)),
     ((15, 5, 25, 30, 775), (27, 9, 17, 26, 523)),
     ((11, 5, 26, 31, 831), (19, 9, 21, 30, 711)),
     ((7, 1, 29, 30, 871), (13, 6, 25, 31, 811)),
     ((15, 2, 27, 29, 787), (21, 2, 25, 27, 679)),
     ((13, 3, 27, 30, 819), (19, 5, 14, 35, 525)),
     ((3, 2, 29, 31, 903), (11, 11, 22, 33, 847)),
     ((9, 1, 29, 30, 871), (21, 11, 19, 30, 691)),
     ((5, 2, 29, 31, 903), (13, 5, 26, 31, 831)),
     ((11, 10, 23, 33, 859), (17, 5, 25, 30, 775)),
     ((15, 6, 25, 31, 811), (21, 1, 26, 27, 703)),
     ((7, 2, 29, 31, 903), (19, 18, 21, 27, 837)),
     ((1, 1, 30, 31, 931), (7, 7, 26, 33, 907)),
     ((3, 1, 30, 31, 931), (15, 14, 19, 33, 823)),
     ((17, 13, 14, 35, 693), (23, 15, 15, 30, 675))]
  have table : ∀ i : Fin 235,
      let m := 8*i.val+7
      let row := data.getD i.val ((0,0,0,0,0),(0,0,0,0,0))
      let (a,b,c,d,e) := row.1
      let (p,q,r,s,t) := row.2
      (0 < a ∧ b ≤ a ∧ b ≤ c ∧ c ≤ d ∧ m = a^2+b^2+c^2+d^2 ∧
        b^2*c^2+c^2*d^2+d^2*b^2=e*e) ∧
      (0 < p ∧ q ≤ p ∧ q ≤ r ∧ r ≤ s ∧ m = p^2+q^2+r^2+s^2 ∧
        q^2*r^2+r^2*s^2+s^2*q^2=t*t) ∧
      ((a,b,c,d) = (p,q,r,s) → m ∈ ({3,7,23,31,39,47,55,71,79,151,191,551} : Finset ℕ)) := by
    decide +kernel
  have hh := table ⟨n/8,by omega⟩
  dsimp only at hh
  generalize data.getD (n/8) ((0,0,0,0,0),(0,0,0,0,0)) = row at hh
  obtain ⟨⟨a,b,c,d,e⟩,⟨p,q,r,s,t⟩⟩ := row
  rw [show 8*(n/8)+7=n by omega] at hh
  obtain ⟨⟨ha,hb,hc,hd,hm,he⟩,⟨hp,hq,hr,hs,hm',ht⟩,hu⟩ := hh
  have f : Represents n (a,b,c,d) := ⟨ha,hb,hc,hd,hm,e,he⟩
  have g : Represents n (p,q,r,s) := ⟨hp,hq,hr,hs,hm',t,ht⟩
  exact ⟨⟨_,f⟩,fun h => Or.inr ⟨0,n,hu (h.unique f g),by simp⟩⟩

/-
Adapted from Minkowski, Unimodular, Construct and Arith at
https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Apache License, Version 2.0, reproduced after the nonseven lemma.
Changes for this reduction: combined modules, localized intermediate forms,
adapted to Lean 4.33.1 and used only the necessary sufficient direction.
-/
namespace ThreeSquares

open MeasureTheory Matrix Real

theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hA 0) 1; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 0) 2; simpa [transpose_apply] using this
  · have := congrFun (congrFun hA 1) 2; simpa [transpose_apply] using this

theorem qf_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ x)) = A 0 0 * x 0 ^ 2 + A 1 1 * x 1 ^ 2 + A 2 2 * x 2 ^ 2 + 2 * A 0 1 * x 0 * x 1 +
      2 * A 0 2 * x 0 * x 2 + 2 * A 1 2 * x 1 * x 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

theorem det_expand {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) :
    A.det = A 0 0 * A 1 1 * A 2 2 + 2 * A 0 1 * A 0 2 * A 1 2 - A 0 0 * A 1 2 ^ 2 -
      A 0 1 ^ 2 * A 2 2 - A 0 2 ^ 2 * A 1 1 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  rw [det_fin_three, h10, h20, h21]
  ring

/-- The leading minors of a positive definite integral form are positive. -/
theorem minors_pos {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) :
    0 < A 0 0 ∧ 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
  have h1 := hpos ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [qf_expand hA] at h1
  simp at h1
  refine ⟨h1, ?_⟩
  have h2 := hpos ![-A 0 1, A 0 0, 0] (by
    intro h; have := congrFun h 1; simp at this; omega)
  rw [qf_expand hA] at h2
  simp at h2
  have key : 0 < A 0 0 * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h1.le

set_option maxHeartbeats 4000000 in
-- the `LDLᵀ` identity and the volume computation exceed the default heartbeat budget
/-- **A small value.** A positive definite integral ternary form of determinant at most `2` takes a
value smaller than `2` at a nonzero integer vector. -/
theorem exists_qf_lt_two {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : 0 < A.det) (hdet2 : A.det ≤ 2) :
    ∃ x : Fin 3 → ℤ, x ≠ 0 ∧ (x ⬝ᵥ (A *ᵥ x)) < 2 := by
  let qr (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : ℝ :=
    (A 0 0 : ℝ) * y 0 ^ 2 + (A 1 1 : ℝ) * y 1 ^ 2 + (A 2 2 : ℝ) * y 2 ^ 2 +
      2 * (A 0 1 : ℝ) * y 0 * y 1 + 2 * (A 0 2 : ℝ) * y 0 * y 2 + 2 * (A 1 2 : ℝ) * y 1 * y 2

  have qr_intCast {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x : Fin 3 → ℤ) :
      qr A (fun i => (x i : ℝ)) = (((x ⬝ᵥ (A *ᵥ x)) : ℤ) : ℝ) := by
    rw [qf_expand hA]
    simp only [qr]
    push_cast
    ring

  have qr_neg (A : Matrix (Fin 3) (Fin 3) ℤ) (y : Fin 3 → ℝ) : qr A (-y) = qr A y := by
    simp only [qr, Pi.neg_apply]
    ring

  obtain ⟨ha0, hM0⟩ := minors_pos hA hpos
  rw [det_expand hA] at hdet hdet2
  have ha : (0 : ℝ) < (A 0 0 : ℝ) := by exact_mod_cast ha0
  have hM : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) ^ 2 := by exact_mod_cast hM0
  have hD : (0 : ℝ) < (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) := by exact_mod_cast hdet
  have hD2 : (A 0 0 : ℝ) * (A 1 1 : ℝ) * (A 2 2 : ℝ) +
      2 * (A 0 1 : ℝ) * (A 0 2 : ℝ) * (A 1 2 : ℝ) - (A 0 0 : ℝ) * (A 1 2 : ℝ) ^ 2 -
      (A 0 1 : ℝ) ^ 2 * (A 2 2 : ℝ) - (A 0 2 : ℝ) ^ 2 * (A 1 1 : ℝ) ≤ 2 := by exact_mod_cast hdet2
  set a : ℝ := (A 0 0 : ℝ) with ha_def
  set b : ℝ := (A 0 1 : ℝ) with hb_def
  set c : ℝ := (A 0 2 : ℝ) with hc_def
  set d : ℝ := (A 1 1 : ℝ) with hd_def
  set e : ℝ := (A 1 2 : ℝ) with he_def
  set f : ℝ := (A 2 2 : ℝ) with hf_def
  set M : ℝ := a * d - b ^ 2 with hM_def
  set D : ℝ := a * d * f + 2 * b * c * e - a * e ^ 2 - b ^ 2 * f - c ^ 2 * d with hD_def
  -- the `LDLᵀ` decomposition
  have hldl : ∀ y : Fin 3 → ℝ, qr A y = a * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
      M / a * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + D / M * y 2 ^ 2 := by
    intro y
    simp only [qr]
    rw [← ha_def, ← hb_def, ← hc_def, ← hd_def, ← he_def, ← hf_def]
    field_simp
    rw [hM_def, hD_def]
    ring
  have hqr_nonneg : ∀ y, 0 ≤ qr A y := by
    intro y
    rw [hldl]
    have h1 : 0 ≤ M / a := div_nonneg hM.le ha.le
    have h2 : 0 ≤ D / M := div_nonneg hD.le hM.le
    positivity
  -- the linear map
  set s₁ := Real.sqrt a
  set s₂ := Real.sqrt (M / a)
  set s₃ := Real.sqrt (D / M)
  have hs₁ : s₁ ^ 2 = a := Real.sq_sqrt ha.le
  have hs₂ : s₂ ^ 2 = M / a := Real.sq_sqrt (div_nonneg hM.le ha.le)
  have hs₃ : s₃ ^ 2 = D / M := Real.sq_sqrt (div_nonneg hD.le hM.le)
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s₁, s₁ * (b / a), s₁ * (c / a); 0, s₂, s₂ * ((a * e - b * c) / M); 0, 0, s₃]
  have hT : ∀ y : Fin 3 → ℝ, ∑ i, (T *ᵥ y) i ^ 2 = qr A y := by
    intro y
    rw [hldl]
    have hsum : ∑ i, (T *ᵥ y) i ^ 2 = s₁ ^ 2 * (y 0 + b / a * y 1 + c / a * y 2) ^ 2 +
        s₂ ^ 2 * (y 1 + (a * e - b * c) / M * y 2) ^ 2 + s₃ ^ 2 * y 2 ^ 2 := by
      simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsum, hs₁, hs₂, hs₃]
  have hdetT : T.det = s₁ * s₂ * s₃ := by
    simp [T, det_fin_three]
  have hs_pos : 0 < s₁ * s₂ * s₃ := by
    have := Real.sqrt_pos.mpr ha
    have := Real.sqrt_pos.mpr (div_pos hM ha)
    have := Real.sqrt_pos.mpr (div_pos hD hM)
    positivity
  have hdetT_sq : (s₁ * s₂ * s₃) ^ 2 = D := by
    rw [mul_pow, mul_pow, hs₁, hs₂, hs₃]
    field_simp
  -- the convex body
  set S : Set (Fin 3 → ℝ) := {y | qr A y < 2} with hS
  set B : Set (Fin 3 → ℝ) := {z | (∑ i, |z i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < Real.sqrt 2} with hB
  have hSB : S = (Matrix.toLin' T) ⁻¹' B := by
    ext y
    simp only [hS, hB, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    have hsum : ∑ i, |(T *ᵥ y) i| ^ (2 : ℝ) = qr A y := by
      rw [← hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.rpow_two, sq_abs]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_lt_sqrt_iff (hqr_nonneg y)]
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    rw [hB, MeasureTheory.volume_sum_rpow_lt (Fin 3) (by norm_num : (1 : ℝ) ≤ 2) (Real.sqrt 2)]
    simp only [Fintype.card_fin]
    have g1 : Real.Gamma (1 / 2 + 1) = Real.sqrt π / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have g2 : Real.Gamma ((3 : ℕ) / 2 + 1) = 3 * Real.sqrt π / 4 := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), g1]
      ring
    rw [g1, g2, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    have hpi0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    field_simp
    exact hpi
  have hdet0 : LinearMap.det (Matrix.toLin' T) ≠ 0 := by
    rw [LinearMap.det_toLin', hdetT]; exact hs_pos.ne'
  have hvolS : volume S = ENNReal.ofReal ((s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3))) := by
    rw [hSB, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, hvolB,
      LinearMap.det_toLin', hdetT, abs_of_pos (inv_pos.mpr hs_pos),
      ← ENNReal.ofReal_mul (inv_pos.mpr hs_pos).le]
  -- the volume exceeds `8`
  have hbig : (8 : ℝ) < (s₁ * s₂ * s₃)⁻¹ * (Real.sqrt 2 ^ 3 * (4 * π / 3)) := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hle : s₁ * s₂ * s₃ ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq hs_pos.le, hdetT_sq]
      exact Real.sqrt_le_sqrt hD2
    rw [inv_mul_eq_div, lt_div_iff₀ hs_pos]
    have hpi := Real.pi_gt_three
    calc 8 * (s₁ * s₂ * s₃) ≤ 8 * Real.sqrt 2 := by linarith
      _ < Real.sqrt 2 ^ 3 * (4 * π / 3) := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]
        nlinarith
  -- Minkowski
  have hconv : Convex ℝ S := by
    have hcvx : ConvexOn ℝ Set.univ (qr A) := by
      refine ⟨convex_univ, fun y _ z _ s t hs ht hst => ?_⟩
      have key : s * qr A y + t * qr A z - qr A (s • y + t • z) = s * t * qr A (y - z) := by
        have ht' : t = 1 - s := by linarith
        subst ht'
        simp only [qr, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have := hqr_nonneg (y - z)
      simp only [smul_eq_mul]
      nlinarith [mul_nonneg (mul_nonneg hs ht) this]
    have := hcvx.convex_lt 2
    simpa [hS] using this
  have hsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hS, Set.mem_ofPred_eq] at hy ⊢
    rwa [qr_neg]
  let L := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hmemL : ∀ m : Fin 3 → ℤ, (fun i => (m i : ℝ)) ∈ L := fun m =>
    ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mpr (fun i => ⟨m i, by simp⟩)
  have hcoordL : ∀ x : L, ∀ i, ∃ m : ℤ, (m : ℝ) = (x : Fin 3 → ℝ) i := by
    intro x i
    obtain ⟨m, hm⟩ := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ _).mp x.2 i
    exact ⟨m, by simpa [Pi.basisFun_repr] using hm⟩
  have : Countable L := by
    refine Function.Surjective.countable (f := fun m : Fin 3 → ℤ => (⟨_, hmemL m⟩ : L)) ?_
    intro x
    choose m hm using hcoordL x
    exact ⟨m, Subtype.ext (funext fun i => hm i)⟩
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of (Pi.basisFun ℝ (Fin 3)) = 1 := by
      ext i j
      simp [Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [this, det_one, abs_one, ENNReal.ofReal_one]
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hF, Module.finrank_fin_fun, one_mul, hvolS]
    rw [show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hbig
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hsymm hconv hvol
  -- an integer vector
  choose m hm using hcoordL x
  refine ⟨m, ?_, ?_⟩
  · intro h0
    apply hx0
    ext i
    have := hm i
    rw [h0] at this
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [← this]
    rfl
  · have hx : (x : Fin 3 → ℝ) = fun i => (m i : ℝ) := funext fun i => (hm i).symm
    have h := hxS
    simp only [hS, Set.mem_ofPred_eq] at h
    rw [hx, qr_intCast hA] at h
    exact_mod_cast h

end ThreeSquares

namespace ThreeSquares

open Matrix

theorem bf_symm {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (x y : Fin 3 → ℤ) :
    (x ⬝ᵥ (A *ᵥ y)) = (y ⬝ᵥ (A *ᵥ x)) := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp only [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring


theorem det_add_vecMulVec (A : Matrix (Fin 3) (Fin 3) ℤ) (c : Fin 3 → ℤ) :
    (A + vecMulVec c c).det = A.det + c ⬝ᵥ (adjugate A *ᵥ c) := by
  simp [det_fin_three, adjugate_fin_three, vecMulVec_apply, dotProduct, mulVec,
    Fin.sum_univ_three]
  ring

theorem cr_dot_left (u v : Fin 3 → ℤ) : u ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

theorem cr_dot_right (u v : Fin 3 → ℤ) : v ⬝ᵥ ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- `(v₁ × v₂)ᵀ adj(A) (v₁ × v₂)` is the Gram determinant of `v₁, v₂`. -/
theorem cr_adj_cr {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A) (v₁ v₂ : Fin 3 → ℤ) :
    ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] ⬝ᵥ (adjugate A *ᵥ ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0]) = (v₁ ⬝ᵥ (A *ᵥ v₁)) * (v₂ ⬝ᵥ (A *ᵥ v₂)) - (v₁ ⬝ᵥ (A *ᵥ v₂)) ^ 2 := by
  obtain ⟨h10, h20, h21⟩ := symm_entries hA
  simp [adjugate_fin_three, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

/-- `A (adj(A) u) = u` for `det A = 1`. -/
theorem mulVec_adjugate_mulVec {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : A.det = 1)
    (u : Fin 3 → ℤ) : A *ᵥ (adjugate A *ᵥ u) = u := by
  rw [mulVec_mulVec, mul_adjugate, hdet, one_smul, one_mulVec]

set_option maxHeartbeats 4000000 in
-- the construction of the orthonormal basis exceeds the default heartbeat budget
/-- **Unimodular ternary forms.** A positive definite integral ternary form of determinant `1` has
matrix `Pᵀ P` for an integer matrix `P`. -/
theorem exists_eq_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, A = Pᵀ * P := by
  -- a vector of norm one
  obtain ⟨v₁, hv₁0, hv₁⟩ := exists_qf_lt_two hA hpos (by rw [hdet]; norm_num)
    (by rw [hdet]; norm_num)
  have hq₁ : (v₁ ⬝ᵥ (A *ᵥ v₁)) = 1 := by have := hpos v₁ hv₁0; omega
  -- a second one, orthogonal to the first
  set c := A *ᵥ v₁ with hc
  set A' := A + vecMulVec c c with hA'def
  have hA' : A'ᵀ = A' := by
    rw [hA'def, transpose_add, hA, transpose_vecMulVec]
  have hcx : ∀ x, c ⬝ᵥ x = (v₁ ⬝ᵥ (A *ᵥ x)) := by
    intro x
    rw [hc, bf_symm hA, dotProduct_comm]
  have hqA' : ∀ x, (x ⬝ᵥ (A' *ᵥ x)) = (x ⬝ᵥ (A *ᵥ x)) + (c ⬝ᵥ x) ^ 2 := by
    intro x
    simp [hA'def, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_three]
    ring
  have hposA' : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A' *ᵥ x)) := by
    intro x hx
    rw [hqA']
    have := hpos x hx
    positivity
  have hdetA' : A'.det = 2 := by
    rw [hA'def, det_add_vecMulVec, hdet, hc, mulVec_mulVec, adjugate_mul, hdet, one_smul,
      one_mulVec, dotProduct_comm, hq₁]
    norm_num
  obtain ⟨v₂, hv₂0, hv₂⟩ := exists_qf_lt_two hA' hposA' (by rw [hdetA']; norm_num)
    (by rw [hdetA'])
  rw [hqA'] at hv₂
  have hq₂pos := hpos v₂ hv₂0
  set t := (c ⬝ᵥ v₂) ^ 2 with ht
  have ht0 : 0 ≤ t := sq_nonneg _
  have hq₂ : (v₂ ⬝ᵥ (A *ᵥ v₂)) = 1 := by omega
  have hb₁₂ : (v₁ ⬝ᵥ (A *ᵥ v₂)) = 0 := by
    have : t = 0 := by omega
    rw [ht] at this
    rw [← hcx]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  -- the third vector
  set u := ![v₁ 1 * v₂ 2 - v₁ 2 * v₂ 1, v₁ 2 * v₂ 0 - v₁ 0 * v₂ 2, v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0] with hu
  set w := adjugate A *ᵥ u with hw
  have hAw : A *ᵥ w = u := mulVec_adjugate_mulVec hdet u
  have hbw : ∀ v, (v ⬝ᵥ (A *ᵥ w)) = v ⬝ᵥ u := by
    intro v; rw [hAw]
  have hw₁ : (v₁ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_left]
  have hw₂ : (v₂ ⬝ᵥ (A *ᵥ w)) = 0 := by rw [hbw, hu, cr_dot_right]
  have hqw : (w ⬝ᵥ (A *ᵥ w)) = 1 := by
    rw [hbw, hw, dotProduct_comm, hu, cr_adj_cr hA, hq₁, hq₂, hb₁₂]
    norm_num
  -- the basis matrix
  let cols : Fin 3 → Fin 3 → ℤ := ![v₁, v₂, w]
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => cols j i
  have hentry : ∀ j k, (Vᵀ * A * V) j k = (cols j ⬝ᵥ (A *ᵥ cols k)) := by
    intro j k
    simp only [V, Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec,
      Fin.sum_univ_three]
    ring
  rw [hc] at hq₁
  have hgram : Vᵀ * A * V = 1 := by
    ext j k
    rw [hentry]
    fin_cases j <;> fin_cases k <;>
      simp [cols, hq₁, hq₂, hqw, hb₁₂, hw₁, hw₂, bf_symm hA v₂ v₁,
        bf_symm hA w v₁, bf_symm hA w v₂]
  have hdetV : V.det * V.det = 1 := by
    have := congrArg Matrix.det hgram
    rw [det_mul, det_mul, det_transpose, hdet, det_one, mul_one] at this
    exact this
  have hunit : IsUnit V.det := isUnit_iff_exists_inv.mpr ⟨V.det, hdetV⟩
  refine ⟨V⁻¹, ?_⟩
  have hVP : V * V⁻¹ = 1 := mul_nonsing_inv V hunit
  calc A = (V * V⁻¹)ᵀ * A * (V * V⁻¹) := by rw [hVP, transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = (V⁻¹)ᵀ * (Vᵀ * A * V) * V⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (V⁻¹)ᵀ * V⁻¹ := by rw [hgram, Matrix.mul_one]

/-- The diagonal entries of a positive definite integral ternary form of determinant `1` are sums
of three squares. -/
theorem sum_three_sq_of_unimodular {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : Aᵀ = A)
    (hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x))) (hdet : A.det = 1) (k : Fin 3) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = A k k := by
  obtain ⟨P, hP⟩ := exists_eq_transpose_mul hA hpos hdet
  refine ⟨P 0 k, P 1 k, P 2 k, ?_⟩
  rw [hP, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [transpose_apply]
  ring

end ThreeSquares

namespace ThreeSquares

open Matrix

set_option maxHeartbeats 4000000 in
-- the positivity argument for the explicit matrix exceeds the default heartbeat budget
theorem sum_three_sq_of_dvd (n : ℕ) {a b : ℤ} (ha : 0 < a) (hd : 0 < a * n - 1)
    (hdvd : a * n - 1 ∣ 1 + n * b ^ 2) : ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  obtain ⟨c, hc⟩ := hdvd
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, c, 0; 1, 0, (n : ℤ)]
  have hA : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet : A.det = 1 := by
    simp [A, det_fin_three]
    linear_combination -hc
  have hpos : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < (x ⬝ᵥ (A *ᵥ x)) := by
    intro x hx
    rw [qf_expand hA]
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
      cons_val_fin_one]
    set d := a * n - 1 with hd_def
    have key : a * d * (a * x 0 ^ 2 + c * x 1 ^ 2 + (n : ℤ) * x 2 ^ 2 + 2 * b * x 0 * x 1 +
        2 * 1 * x 0 * x 2 + 2 * 0 * x 1 * x 2) =
        d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 := by
      rw [hd_def] at hc ⊢
      linear_combination (-(a * x 1 ^ 2)) * hc
    by_contra hQ
    push Not at hQ
    have had : 0 < a * d := mul_pos ha hd
    have hS : d * (a * x 0 + b * x 1 + x 2) ^ 2 + a * x 1 ^ 2 + (b * x 1 - d * x 2) ^ 2 ≤ 0 := by
      rw [← key]
      exact mul_nonpos_of_nonneg_of_nonpos had.le hQ
    have t1 : 0 ≤ d * (a * x 0 + b * x 1 + x 2) ^ 2 := by positivity
    have t2 : 0 ≤ a * x 1 ^ 2 := by positivity
    have t3 : 0 ≤ (b * x 1 - d * x 2) ^ 2 := by positivity
    have e2 : a * x 1 ^ 2 = 0 := by linarith
    have e3 : (b * x 1 - d * x 2) ^ 2 = 0 := by linarith
    have e1 : d * (a * x 0 + b * x 1 + x 2) ^ 2 = 0 := by linarith
    have hx1 : x 1 = 0 := by
      rcases mul_eq_zero.mp e2 with h | h
      · exact absurd h ha.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    have hx2 : x 2 = 0 := by
      have h := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp e3
      rw [hx1, mul_zero, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hd.ne'
      · exact h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · exact absurd h hd.ne'
      · have h' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
        rw [hx1, hx2, mul_zero, add_zero, add_zero] at h'
        rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' ha.ne'
        · exact h''
    apply hx
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  obtain ⟨x, y, z, hxyz⟩ := sum_three_sq_of_unimodular hA hpos hdet 2
  exact ⟨x, y, z, by rw [hxyz]; rfl⟩

end ThreeSquares

namespace ThreeSquares

/-- `n` is a unit modulo a prime `p` when `n ∣ s p + 1`. -/
theorem natCast_ne_zero_of_dvd {n p : ℕ} (hp : p.Prime) {s : ℤ} (hs : (n : ℤ) ∣ s * p + 1) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have h1 : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by exact_mod_cast h)
  have h2 : (p : ℤ) ∣ 1 := by
    have := dvd_trans h1 hs
    have h3 : (p : ℤ) ∣ s * p + 1 - s * p := dvd_sub this (dvd_mul_left _ _)
    simpa using h3
  have := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast this)

/-- A square root of `−n⁻¹` modulo a prime `p` with `p ∤ n` and `J(−n | p) = 1`. -/
theorem exists_b_of_prime {n p : ℕ} (hp : p.Prime) (hn0 : (n : ZMod p) ≠ 0)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) : ∃ b : ℤ, (p : ℤ) ∣ 1 + n * b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  have hr' : r * r = -(n : ZMod p) := by rw [← hr]; push_cast; ring
  set t : ZMod p := r * (n : ZMod p)⁻¹
  have ht : 1 + (n : ZMod p) * t ^ 2 = 0 := by
    calc 1 + (n : ZMod p) * t ^ 2 = 1 + (r * r) * ((n : ZMod p) * (n : ZMod p)⁻¹) *
          (n : ZMod p)⁻¹ := by simp only [t]; ring
      _ = 0 := by rw [hr', mul_inv_cancel₀ hn0, mul_one, neg_mul, mul_inv_cancel₀ hn0]; ring
  refine ⟨(t.val : ℤ), ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ht

/-- The parameters from a prime `p` with `n ∣ p + 1` and `J(−n | p) = 1`. -/
theorem param_of_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : (n : ℤ) ∣ p + 1)
    (hJ : jacobiSym (-(n : ℤ)) p = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨a, ha⟩ := hnp
  obtain ⟨b, hb⟩ := exists_b_of_prime hp
    (natCast_ne_zero_of_dvd hp (s := 1) ⟨a, by rw [one_mul]; exact ha⟩) hJ
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : (n : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * n - 1 = p := by linarith
  exact ⟨a, b, hapos, by rw [hd]; exact hp0, by rw [hd]; exact hb⟩

theorem prime_odd_of_mod_four {p : ℕ} (hp4 : p % 4 = 1) : Odd p :=
  Nat.odd_iff.mpr (by omega)

/-- **Case `n ≡ 1 (mod 4)`.** -/
theorem param_one_mod_four {n : ℕ} (hn : n % 4 = 1) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) ((4 * (4 * k + 1) : ℕ) : ℤ) :=
    ⟨2 * ((4 * k + 1 : ℕ) : ℤ) - 1, -(4 * (k : ℤ)), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 1) : ℕ) : ℤ) ∣ p - (2 * ((4 * k + 1 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  have hnp : ((4 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hdvd
    exact ⟨4 * m + 2, by push_cast; linarith⟩
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    have h' : (p : ℤ) = 8 * k + 1 + 4 * ((4 * k + 1) * m) := by linarith
    have : (p : ℤ) % 4 = 1 := by omega
    omega
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 1 : ℕ) : ℤ)) = -1 * ((4 * k + 1 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
    jacobiSym.at_neg_one (prime_odd_of_mod_four hp4), ZMod.χ₄_nat_one_mod_four hp4, one_mul,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((4 * k + 1 : ℕ) : ℤ) = (-1) % ((4 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hnp
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega)]

/-- **Case `n ≡ 2 (mod 4)`.** -/
theorem param_two_mod_four {n : ℕ} (hn : n % 4 = 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
  have hcop : IsCoprime (((4 * k + 2 : ℕ) : ℤ) - 1) ((4 * (4 * k + 2) : ℕ) : ℤ) :=
    ⟨((4 * k + 2 : ℕ) : ℤ) - 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨p, -, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  have hdvd : ((4 * (4 * k + 2) : ℕ) : ℤ) ∣ p - (((4 * k + 2 : ℕ) : ℤ) - 1) :=
    (Int.ModEq.dvd hpmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hnp : ((4 * k + 2 : ℕ) : ℤ) ∣ p + 1 := ⟨4 * m + 1, by push_cast; linarith⟩
  have hp8 : (p : ℤ) % 8 = (4 * k + 1) % 8 := by
    have h' : (p : ℤ) = 4 * k + 1 + 8 * ((2 * k + 1) * m) := by linarith
    omega
  have hp4 : p % 4 = 1 := by omega
  -- `n = 2 (2k + 1)`
  have hm' : ((2 * k + 1 : ℕ) : ℤ) ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hnp
    exact ⟨2 * t, by push_cast at ht ⊢; linarith⟩
  refine param_of_prime (by omega) hp hnp ?_
  rw [show -(((4 * k + 2 : ℕ) : ℤ)) = -1 * (2 * ((2 * k + 1 : ℕ) : ℤ)) by push_cast; ring,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one (prime_odd_of_mod_four hp4),
    ZMod.χ₄_nat_one_mod_four hp4, one_mul, jacobiSym.at_two (prime_odd_of_mod_four hp4),
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr (by omega))]
  have hmod : (p : ℤ) % ((2 * k + 1 : ℕ) : ℤ) = (-1) % ((2 * k + 1 : ℕ) : ℤ) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    simpa using hm'
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : p % 8 = 1 := by omega
    simp [h1, show p % 2 = 1 by omega, show (2 * (j + j) + 1) % 4 = 1 by omega]
  · have h5 : p % 8 = 5 := by omega
    simp [h5, show p % 2 = 1 by omega, show (2 * (2 * j + 1) + 1) % 4 = 3 by omega]

/-- **Case `n ≡ 3 (mod 8)`.** -/
theorem param_three_mod_eight {n : ℕ} (hn : n % 8 = 3) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 8 * k + 3 := ⟨n / 8, by omega⟩
  have hcop : IsCoprime ((4 * k + 1 : ℕ) : ℤ) ((4 * (8 * k + 3) : ℕ) : ℤ) :=
    ⟨8 * (k : ℤ) + 1, -(k : ℤ), by push_cast; ring⟩
  obtain ⟨q, hq2, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 (by omega) hcop
  have hdvd : ((4 * (8 * k + 3) : ℕ) : ℤ) ∣ q - ((4 * k + 1 : ℕ) : ℤ) :=
    (Int.ModEq.dvd hqmod.symm)
  push_cast at hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hq4 : q % 4 = 1 := by
    have h' : (q : ℤ) = 4 * k + 1 + 4 * ((8 * k + 3) * m) := by linarith
    have : (q : ℤ) % 4 = 1 := by omega
    omega
  have hnq : ((8 * k + 3 : ℕ) : ℤ) ∣ 2 * q + 1 := ⟨8 * m + 1, by push_cast; linarith⟩
  -- `J(−n | q) = 1`
  have hJ : jacobiSym (-(((8 * k + 3 : ℕ) : ℤ))) q = 1 := by
    have hn_odd : Odd (8 * k + 3) := Nat.odd_iff.mpr (by omega)
    rw [show -(((8 * k + 3 : ℕ) : ℤ)) = -1 * ((8 * k + 3 : ℕ) : ℤ) by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one (prime_odd_of_mod_four hq4), ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hn_odd]
    have hmod : (q : ℤ) % ((8 * k + 3 : ℕ) : ℤ) =
        ((4 * k + 1 : ℕ) : ℤ) % ((8 * k + 3 : ℕ) : ℤ) := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨4 * m, by push_cast; linarith⟩
    rw [jacobiSym.mod_left' hmod]
    -- `J(2 | n) J((n − 1)/2 | n) = J(−1 | n)`
    have h2 : jacobiSym 2 (8 * k + 3) = -1 := by
      rw [jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [show (8 * k + 3) % 2 = 1 by omega, show (8 * k + 3) % 8 = 3 by omega]
    have hm1 : jacobiSym (-1) (8 * k + 3) = -1 := by
      rw [jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_three_mod_four (by omega)]
    have hprod : jacobiSym 2 (8 * k + 3) * jacobiSym ((4 * k + 1 : ℕ) : ℤ) (8 * k + 3) =
        jacobiSym (-1) (8 * k + 3) := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨1, by push_cast; ring⟩
    rw [h2, hm1] at hprod
    linarith
  -- a root modulo `q`, made odd
  obtain ⟨b₀, hb₀⟩ := exists_b_of_prime hq
    (natCast_ne_zero_of_dvd hq (s := 2) (by simpa [mul_comm] using hnq)) hJ
  have hq_odd : Odd (q : ℤ) := by
    have : Odd q := prime_odd_of_mod_four hq4
    exact_mod_cast this
  obtain ⟨b, hb_odd, hqb⟩ : ∃ b : ℤ, Odd b ∧ (q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := by
    rcases Int.even_or_odd b₀ with hb | hb
    · refine ⟨b₀ + q, hb.add_odd hq_odd, ?_⟩
      have : 1 + ((8 * k + 3 : ℕ) : ℤ) * (b₀ + q) ^ 2 =
          (1 + ((8 * k + 3 : ℕ) : ℤ) * b₀ ^ 2) + q * (((8 * k + 3 : ℕ) : ℤ) * (2 * b₀ + q)) := by
        ring
      rw [this]
      exact dvd_add hb₀ (dvd_mul_right _ _)
    · exact ⟨b₀, hb, hb₀⟩
  have hn_odd : Odd (((8 * k + 3 : ℕ) : ℤ)) := ⟨4 * k + 1, by push_cast; ring⟩
  have h2b : (2 : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 :=
    even_iff_two_dvd.mp (odd_one.add_odd (hn_odd.mul (hb_odd.pow)))
  have hcop2 : IsCoprime (2 : ℤ) q := by
    obtain ⟨j, hj⟩ := hq_odd
    exact ⟨-j, 1, by rw [hj]; ring⟩
  have h2q : (2 * q : ℤ) ∣ 1 + ((8 * k + 3 : ℕ) : ℤ) * b ^ 2 := IsCoprime.mul_dvd hcop2 h2b hqb
  obtain ⟨a, ha⟩ := hnq
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hn0 : (0 : ℤ) < ((8 * k + 3 : ℕ) : ℤ) := by positivity
  have hapos : 0 < a := by
    by_contra h
    push Not at h
    have : ((8 * k + 3 : ℕ) : ℤ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0.le h
    linarith
  have hd : a * ((8 * k + 3 : ℕ) : ℤ) - 1 = 2 * q := by linarith
  exact ⟨a, b, hapos, by rw [hd]; positivity, by rw [hd]; exact h2q⟩

/-- **The parameters.** For `n ≢ 0 (mod 4)` and `n ≢ 7 (mod 8)`. -/
theorem exists_param {n : ℕ} (hn4 : n % 4 ≠ 0) (hn8 : n % 8 ≠ 7) :
    ∃ a b : ℤ, 0 < a ∧ 0 < a * n - 1 ∧ a * n - 1 ∣ 1 + n * b ^ 2 := by
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3) with h | h | h
  · exact param_one_mod_four h
  · exact param_two_mod_four h
  · exact param_three_mod_eight h

end ThreeSquares


lemma threeSquare (n : ℕ) (h4 : n % 4 ≠ 0) (h : n % 8 ≠ 7) :
    ∃ a b c : ℕ, n = a^2+b^2+c^2 := by
  obtain ⟨a,b,ha,hd,hdvd⟩ := ThreeSquares.exists_param h4 h
  obtain ⟨x,y,z,he⟩ := ThreeSquares.sum_three_sq_of_dvd n ha hd hdvd
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  zify
  rw [sq_abs,sq_abs,sq_abs,he]

/- The nonexceptional case follows the desk argument of @PianothShaveck.
Uniqueness would force every positive three-square coordinate to be the
same odd number u. For u > 1 a quaternion of norm u rotates the two
sign choices (1,i,j) and (1,-i,-j) to an incompatible pair of triples. -/

lemma firstPositive (n : ℕ) (hn : 0 < n) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    ∃ a b c : ℕ, 0 < a ∧ n = a^2+b^2+c^2 := by
  obtain ⟨a,b,c,e⟩ := threeSquare n h4 h7
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · rcases Nat.eq_zero_or_pos b with rfl|hb
    · have hc : 0 < c := by
        by_contra h
        have : c = 0 := by omega
        simp [this] at e
        omega
      exact ⟨c,0,0,hc,by simpa using e⟩
    exact ⟨b,0,c,hb,by simpa using e⟩
  exact ⟨a,b,c,ha,e⟩

lemma sortedZero {n : ℕ} (a b c : ℕ) (ha : 0 < a) (e : n = a^2+b^2+c^2) :
    ∃ v : ℕ × ℕ × ℕ × ℕ, Represents n v ∧ v.1 = a := by
  rcases le_total b c with h|h
  · refine ⟨(a,0,b,c),⟨ha,Nat.zero_le _,Nat.zero_le _,h,by simpa using e,b*c,?_⟩,rfl⟩
    ring
  · refine ⟨(a,0,c,b),⟨ha,Nat.zero_le _,Nat.zero_le _,h,?_,b*c,?_⟩,rfl⟩
    · rw [e]; ring
    · ring

lemma oddNorm (u : ℕ) (hu : 1 < u) (ho : u % 2 = 1) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < c ∧ (u:ℤ) = a^2+b^2+c^2+d^2 := by
  obtain ⟨s,hs,hsu,hs4,hs7⟩ :
      ∃ s : ℕ, 0 < s ∧ s^2 < u ∧ (u-s^2) % 4 ≠ 0 ∧ (u-s^2) % 8 ≠ 7 := by
    by_cases h : u % 4 = 3
    · exact ⟨1,by norm_num,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
    · exact ⟨2,by norm_num,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  obtain ⟨c,b,d,hc,he⟩ := firstPositive _ (Nat.sub_pos_of_lt hsu) hs4 hs7
  refine ⟨s,b,c,d,by exact_mod_cast hs,by exact_mod_cast hc,?_⟩
  have en : u = s^2+b^2+c^2+d^2 := by omega
  exact_mod_cast en

set_option maxHeartbeats 1500000 in
lemma rotateNorm (a b c d i j : ℤ) :
    (a^2+b^2+c^2+d^2)^2 * (1+i^2+j^2) =
      (a^2+b^2-c^2-d^2 + 2*((b*c-a*d)*i+(b*d+a*c)*j))^2 +
      (2*(b*c+a*d) + (a^2-b^2+c^2-d^2)*i + 2*(c*d-a*b)*j)^2 +
      (2*(b*d-a*c) + 2*(c*d+a*b)*i + (a^2-b^2-c^2+d^2)*j)^2 := by
  ring

lemma ruleOutLarge (n u : ℕ) (hu : 1 < u) (ho : u % 2 = 1)
    (roots : ∀ a b c : ℕ, 0 < a → n = a^2+b^2+c^2 → a = u)
    (i j : ℕ) (e : n = u^2 * (1+i^2+j^2)) : False := by
  obtain ⟨a,b,c,d,ha,hc,he⟩ := oddNorm u hu ho
  let D := a^2+b^2-c^2-d^2
  have hd : D % 2 = 1 := by unfold D; omega
  have hrot (r s : ℤ) (hrs : (n:ℤ) = (u:ℤ)^2 * (1+r^2+s^2)) :
      (D + 2*((b*c-a*d)*r+(b*d+a*c)*s)).natAbs = u := by
    let Y := 2*(b*c+a*d) + (a^2-b^2+c^2-d^2)*r + 2*(c*d-a*b)*s
    let Z := 2*(b*d-a*c) + 2*(c*d+a*b)*r + (a^2-b^2-c^2+d^2)*s
    apply roots _ Y.natAbs Z.natAbs
    · apply Int.natAbs_pos.mpr
      omega
    · zify
      rw [sq_abs,sq_abs,sq_abs,hrs,he]
      exact rotateNorm a b c d r s
  have en : (n:ℤ) = (u:ℤ)^2 * (1+(i:ℤ)^2+(j:ℤ)^2) := by exact_mod_cast e
  have hp := hrot i j en
  have hm := hrot (-(i:ℤ)) (-(j:ℤ)) (by simpa only [neg_sq] using en)
  rw [mul_neg, mul_neg, ← neg_add, mul_neg] at hm
  have has : 0 < a^2 := by positivity
  have hcs : 0 < c^2 := by positivity
  have hbs := sq_nonneg b
  have hds := sq_nonneg d
  have hlt : -(u:ℤ) < D ∧ D < (u:ℤ) := by unfold D; omega
  omega

lemma nonseven (n : ℕ) (hn : 0 < n) (h4 : n % 4 ≠ 0) (h7 : n % 8 ≠ 7) :
    (∃ v, Represents n v) ∧ ((∃! v, Represents n v) → Listed n) := by
  obtain ⟨u,b,c,hu,e⟩ := firstPositive n hn h4 h7
  obtain ⟨v,hv,he⟩ := sortedZero u b c hu e
  refine ⟨⟨v,hv⟩,?_⟩
  intro uniq
  have roots : ∀ a b c : ℕ, 0 < a → n = a^2+b^2+c^2 → a = u := by
    intro x y z hx ex
    obtain ⟨w,hw,ew⟩ := sortedZero x y z hx ex
    rw [← ew, ← he, uniq.unique hw hv]
  have binary (x y : ℕ) (ex : n = x^2+u^2+y^2) :
      ∃ i : ℕ, i ≤ 1 ∧ x = u*i := by
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · exact ⟨0,by decide,by simp⟩
    exact ⟨1,le_rfl,by rw [mul_one]; exact roots x u y hx ex⟩
  obtain ⟨i,hi,ei⟩ := binary b c (by rw [e]; ring)
  obtain ⟨j,hj,ej⟩ := binary c b (by rw [e]; ring)
  have en : n = u^2 * (1+i^2+j^2) := by rw [e,ei,ej]; ring
  have ho : u % 2 = 1 := by
    by_contra h
    obtain ⟨t,ht⟩ : ∃ t : ℕ, u = 2*t := ⟨u/2, by omega⟩
    apply h4
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨t^2 * (1+i^2+j^2), by rw [en,ht]; ring⟩
  have hu1 : u = 1 := by
    by_contra h
    exact ruleOutLarge n u (by omega) ho roots i j en
  have hn3 : n ≤ 3 := by
    rw [en,hu1]
    interval_cases i <;> interval_cases j <;> decide
  interval_cases n
  · exact Or.inl ⟨0,rfl⟩
  · exact Or.inl ⟨1,rfl⟩
  · exact Or.inr ⟨0,3,by decide,rfl⟩

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/


def H2 : Prop :=
  ∀ n : ℕ, 1879 < n → n % 8 = 7 → ¬ 3 ∣ n →
    let good := fun t : ℕ × ℕ × ℕ =>
      let A := t.1
      let B := t.2.1
      let C := t.2.2
      0 < C ∧ C < B ∧ B < A ∧ A^2+B^2+C^2 = 3*n ∧ (A ≥ 2*B ∨ A ≤ 2*C)
    ∃ r s t, good r ∧ good s ∧ good t ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t

lemma coneResidues (n A B C : ℕ) (h : A^2+B^2+C^2 = 3*n) :
    (A%3 = B%3 ∨ (A+B)%3 = 0) ∧ (A%3 = C%3 ∨ (A+C)%3 = 0) := by
  have hf : ∀ a b c : Fin 3, (a.val^2+b.val^2+c.val^2)%3 = 0 →
      (a.val = b.val ∨ (a.val+b.val)%3 = 0) ∧ (a.val = c.val ∨ (a.val+c.val)%3 = 0) := by decide
  have he : (A^2+B^2+C^2)%3 = 0 := by omega
  have hm : ((A%3)^2+(B%3)^2+(C%3)^2)%3 = 0 := by
    simpa only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using he
  have hh := hf ⟨A%3,by omega⟩ ⟨B%3,by omega⟩ ⟨C%3,by omega⟩ hm
  simpa only [Nat.add_mod, Nat.mod_mod] using hh

set_option maxHeartbeats 800000 in
lemma coneSigned (n A B C : ℕ) (hc : 0 < C) (hbc : C < B) (hab : B < A)
    (h : A^2+B^2+C^2 = 3*n) (hd : A ≥ 2*B ∨ A ≤ 2*C) :
    ∃ a b c : ℤ, a^2+b^2+c^2=3*(n:ℤ) ∧ a>b ∧ b>c ∧ 0 ≤ a+b+c ∧
      (a-b)%3=0 ∧ (b-c)%3=0 ∧ (a-b ≤ a+b+c ∨ b-c ≤ a+b+c) ∧
      max a.natAbs (max b.natAbs c.natAbs) = A ∧
      a.natAbs+b.natAbs+c.natAbs = A+B+C ∧ min a.natAbs (min b.natAbs c.natAbs) = C := by
  obtain ⟨h1,h2⟩ := coneResidues n A B C h
  have hs : (A:ℤ)^2+(B:ℤ)^2+(C:ℤ)^2=3*(n:ℤ) := by exact_mod_cast h
  have hex : ∀ X Y : ℕ, X%3=Y%3 → ((X:ℤ)-(Y:ℤ))%3=0 := by
    intro X Y hxy
    have hh : (X:ℤ)%3=(Y:ℤ)%3 := by exact_mod_cast hxy
    rw [Int.sub_emod,hh,sub_self]
    rfl
  by_cases hp : A%3 = B%3
  · have hm := hex A B hp
    by_cases hq : A%3 = C%3
    · have hq' := hex B C (hp.symm.trans hq)
      clear hp hq h1 h2 hd
      refine ⟨A,B,C,hs,by omega,by omega,by omega,hm,hq',Or.inl (by omega),?_⟩
      simp only [Int.natAbs_natCast, max_eq_left hab.le, max_eq_left hbc.le,
        min_eq_right hbc.le, min_eq_right (hbc.trans hab).le, and_self]
    · have hq' : ((B:ℤ)-(-(C:ℤ)))%3=0 := by
        have hbc' : (B+C)%3 = 0 := by
          rw [Nat.add_mod, ← hp, ← Nat.add_mod]
          exact h2.resolve_left hq
        rw [sub_neg_eq_add]
        exact_mod_cast hbc'
      clear hp hq h1 h2 hd
      refine ⟨A,B,-(C:ℤ),by rw [neg_sq]; exact hs,by omega,by omega,by omega,hm,hq',Or.inl (by omega),?_⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast, max_eq_left hab.le, max_eq_left hbc.le,
        min_eq_right hbc.le, min_eq_right (hbc.trans hab).le, and_self]
  · by_cases hq : A%3 = C%3
    · refine ⟨A,C,-(B:ℤ),by rw [neg_sq]; linarith,?_⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      omega
    · by_cases he : A ≤ B+C
      · refine ⟨B,C,-(A:ℤ),by rw [neg_sq]; linarith,?_⟩
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        omega
      · refine ⟨A,-(C:ℤ),-(B:ℤ),by rw [neg_sq, neg_sq]; linarith,?_⟩
        simp only [Int.natAbs_neg, Int.natAbs_natCast]
        omega

set_option maxHeartbeats 600000 in
lemma conePoint (n A B C : ℕ) (h7 : n%8 = 7)
    (ht : 0 < C ∧ C < B ∧ B < A ∧ A^2+B^2+C^2 = 3*n ∧ (A ≥ 2*B ∨ A ≤ 2*C))
    (f : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ)
    (hf : ∀ w u v : ℕ, ∀ a b c : ℤ,
      a = w+2*(u:ℤ)+v → b = w-(u:ℤ)+v → c = w-(u:ℤ)-2*v →
      f w u v =
        (max a.natAbs (max b.natAbs c.natAbs),
         a.natAbs+b.natAbs+c.natAbs - max a.natAbs (max b.natAbs c.natAbs) -
           min a.natAbs (min b.natAbs c.natAbs),
         min a.natAbs (min b.natAbs c.natAbs))) :
    ∃ w u v, Represents n (w,min u v,max u v,u+v) ∧ f w u v = (A,B,C) := by
  obtain ⟨hc,hbc,hab,h,hd⟩ := ht
  obtain ⟨a,b,c,hs,hab',hbc',hp,hm,hl,hd',ha,ht',hc'⟩ := coneSigned n A B C hc hbc hab h hd
  let w := ((a+b+c)/3).toNat
  let u := ((a-b)/3).toNat
  let v := ((b-c)/3).toNat
  have hw : 3*(w:ℤ) = a+b+c := by unfold w; omega
  have hu : 3*(u:ℤ) = a-b := by unfold u; omega
  have hv : 3*(v:ℤ) = b-c := by unfold v; omega
  have hA : a = w+2*(u:ℤ)+v := by omega
  have hB : b = w-(u:ℤ)+v := by omega
  have hC : c = w-(u:ℤ)-2*v := by omega
  have he : n = w^2 + 2*(u^2+u*v+v^2) := by
    have hi : (n:ℤ) = (w:ℤ)^2 + 2*((u:ℤ)^2+u*(v:ℤ)+(v:ℤ)^2) := by
      rw [hA,hB,hC] at hs
      linarith only [hs]
    exact_mod_cast hi
  have hwpos : 0 < w := by
    by_contra! h0
    have hx : w=0 := by omega
    rw [hx, zero_pow (by decide : 2 ≠ 0), zero_add] at he
    omega
  have hord : min u v ≤ w := by omega
  refine ⟨w,u,v,?_,?_⟩
  · rw [Represents]
    refine ⟨hwpos,hord,by omega,by omega,?_,?_⟩
    · rcases le_total u v with h | h
      · rw [he, min_eq_left h, max_eq_right h]; ring
      · rw [he, min_eq_right h, max_eq_left h]; ring
    · refine ⟨u^2+u*v+v^2,?_⟩
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_right h]; ring
      · rw [min_eq_right h, max_eq_left h]; ring
  · rw [hf w u v a b c hA hB hC, ha, hc', ht']
    congr 2
    omega

lemma coneInject (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ)
    (hu : ∀ v w, Represents n v → Represents n w → v = w)
    {w u v p q r : ℕ}
    (h₁ : Represents n (w,min u v,max u v,u+v))
    (h₂ : Represents n (p,min q r,max q r,q+r))
    (he : f w u v ≠ f p q r) : u = r ∧ v = q ∧ w = p := by
  have hh := hu _ _ h₁ h₂
  simp only [Prod.mk.injEq] at hh
  have hs : u ≠ q := by
    intro heq
    apply he
    rw [show w = p by omega, heq, show v = r by omega]
  omega

lemma tail (h : H2) (n : ℕ) (hn : 1879 < n) (h7 : n % 8 = 7) (h3 : ¬ 3 ∣ n) :
    ∃ v w, Represents n v ∧ Represents n w ∧ v ≠ w := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,g⟩,⟨i,j,k⟩,h₁,h₂,h₃,h₁₂,h₁₃,h₂₃⟩ := h n hn h7 h3
  let f := fun w u v : ℕ =>
    let α := (w:ℤ)+2*(u:ℤ)+v
    let β := (w:ℤ)-u+v
    let γ := (w:ℤ)-(u:ℤ)-2*v
    let hi := max α.natAbs (max β.natAbs γ.natAbs)
    let lo := min α.natAbs (min β.natAbs γ.natAbs)
    (hi,α.natAbs+β.natAbs+γ.natAbs-hi-lo,lo)
  have hf : ∀ w u v : ℕ, ∀ a b c : ℤ,
      a = w+2*(u:ℤ)+v → b = w-(u:ℤ)+v → c = w-(u:ℤ)-2*v →
      f w u v =
        (max a.natAbs (max b.natAbs c.natAbs),
         a.natAbs+b.natAbs+c.natAbs - max a.natAbs (max b.natAbs c.natAbs) -
           min a.natAbs (min b.natAbs c.natAbs),
         min a.natAbs (min b.natAbs c.natAbs)) := by
    rintro w u v a b c rfl rfl rfl
    rfl
  obtain ⟨w,u,v,hr,er⟩ := conePoint n a b c h7 h₁ f hf
  obtain ⟨p,q,r,hs,es⟩ := conePoint n d e g h7 h₂ f hf
  obtain ⟨l,m,t,ht,et⟩ := conePoint n i j k h7 h₃ f hf
  by_contra! huni
  obtain ⟨hu,hv,hw⟩ := coneInject n f huni hr hs (by rw [er,es]; exact h₁₂)
  obtain ⟨hu',hv',hw'⟩ := coneInject n f huni hr ht (by rw [er,et]; exact h₁₃)
  apply h₂₃
  rw [← es, ← et, ← hu, ← hv, ← hw, ← hu', ← hv', ← hw']

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268507_c2.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      exact descendFour m (ih m (by omega) (by omega))
    by_cases h7 : n%8 = 7
    · by_cases small : n ≤ 1879
      · exact smallSeven n small h7
      have pair : ∃ v w, Represents n v ∧ Represents n w ∧ v ≠ w := by
        by_cases h3 : 3 ∣ n
        · exact tripleSeven h1 n (by omega) h7 h3
        · exact tail h2 n (by omega) h7 h3
      obtain ⟨v,w,hv,hw,ne⟩ := pair
      exact ⟨⟨v,hv⟩,fun h => (ne (h.unique hv hw)).elim⟩
    exact nonseven n hn (by omega) h7

end OMA.R_oeis_a268507_c2_R1
