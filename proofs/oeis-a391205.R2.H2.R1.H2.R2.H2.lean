import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R2

-- Credit: @Aranduil
-- Source: https://oeis.org/A391205
-- Based on the sparse four-digit decomposition by @artifint-eu.
-- Reuses my digit and sandwich lemmas from the companion H3 proof:
-- https://github.com/lefttosolve2/open-math-agents/pull/418440

/-!
For each choice of digits we partition the three positive gaps into
affine cones. Splitting a nonnegative coordinate at zero or comparing
two coordinates suffices. On a cone we have four monomials in three
independent powers of ten U,V,W. Their k-th power expansion has
nonnegative coefficients.

A leaf supplies a power k, a tridegree (a,b,f) and an index w.
Terms of exactly the target tridegree give a lower estimate after
scaling by T = U^a V^b W^f. All terms below or equal to that degree
give an upper estimate since the variables are at least one.
Every remaining term must vanish modulo 10^(w+1) T. We check that
the two bounds force the same quotient upon division by 10^w T
and that the quotient ends in 7.

The trees are just data. Both the partition and each numerical
inequality are certified by kernel reduction.
-/

namespace SparseThree

private def Good (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)

private theorem digit (m i : ℕ) (h : m / 10^i % 10 = 7) : 7 ∈ Nat.digits 10 m := by
  induction i generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    rw [Nat.digits_def' (by decide) (by by_contra! h'; simp [show m = 0 by omega] at h)]
    exact List.mem_cons.mpr (.inl h.symm)
  | succ i ih =>
    rw [Nat.digits_def' (by decide) (by by_contra! h'; simp [show m = 0 by omega] at h)]
    apply List.mem_cons_of_mem
    apply ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private def band (T M v lo hi : ℕ) : Prop :=
  ∃ h c, v = h + M*c ∧ lo*T ≤ h ∧ h ≤ hi*T

private theorem combine {T M a b x y r s : ℕ}
    (h : band T M a x y) (i : band T M b r s) : band T M (a+b) (x+r) (y+s) := by
  obtain ⟨d,f,ha,h₁,h₂⟩ := h
  obtain ⟨e,g,hb,h₃,h₄⟩ := i
  exact ⟨d+e,f+g, by rw [ha,hb,Nat.mul_add]; omega,
    by rw [Nat.add_mul]; omega, by rw [Nat.add_mul]; omega⟩

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => total f n + f (n+1)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => every f n && f (n+1)

private theorem addBand (T M : ℕ) (u l h : ℕ → ℕ) (p : ℕ → Bool) (n : ℕ)
    (test : every p n = true)
    (ok : ∀ i, i ≤ n → p i = true → band T M (u i) (l i) (h i)) :
    band T M (total u n) (total l n) (total h n) := by
  induction n with
  | zero => exact ok 0 le_rfl test
  | succ n ih =>
    rw [every, Bool.and_eq_true] at test
    exact combine (ih test.1 (fun i hi => ok i (by omega))) (ok _ le_rfl test.2)

private theorem total_eq (n : ℕ) (f : ℕ → ℕ) :
    total f n = ∑ i ∈ Finset.range (n+1), f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Finset.sum_range_succ, ih]

private structure Piece where
  c : ℕ
  a : ℕ
  b : ℕ
  f : ℕ

private def val (U V W : ℕ) (p : Piece) := p.c * U^p.a * V^p.b * W^p.f
private def lower (a b f : ℕ) (p : Piece) :=
  if p.a = a ∧ p.b = b ∧ p.f = f then p.c else 0
private def upper (a b f : ℕ) (p : Piece) :=
  if p.a ≤ a ∧ p.b ≤ b ∧ p.f ≤ f then p.c else 0
private def checkPiece (a b f w : ℕ) (p : Piece) : Bool :=
  (p.a ≤ a && p.b ≤ b && p.f ≤ f) ||
  (a ≤ p.a && b ≤ p.b && f ≤ p.f && p.c % 10^(w+1) == 0)

private theorem boundPiece (U V W a b f w : ℕ) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (p : Piece) (test : checkPiece a b f w p = true) :
    band (U^a*V^b*W^f) (10^(w+1)*(U^a*V^b*W^f)) (val U V W p)
      (lower a b f p) (upper a b f p) := by
  simp only [checkPiece, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc] at test
  by_cases h : p.a ≤ a ∧ p.b ≤ b ∧ p.f ≤ f
  · refine ⟨val U V W p, 0, by simp, ?_, ?_⟩
    · simp only [lower, val]
      split
      · rename_i h'
        rw [h'.1, h'.2.1, h'.2.2, Nat.mul_assoc p.c, Nat.mul_assoc p.c]
      · simp
    · rw [upper, if_pos h, val, Nat.mul_assoc p.c, Nat.mul_assoc p.c]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right hu h.1) (Nat.pow_le_pow_right hv h.2.1))
        (Nat.pow_le_pow_right hw h.2.2))
  · obtain ⟨ha,hb,hf,hc⟩ := test.resolve_left h
    have ne : ¬(p.a = a ∧ p.b = b ∧ p.f = f) := by omega
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero hc
    obtain ⟨s,hs⟩ := pow_dvd_pow U ha
    obtain ⟨t,ht⟩ := pow_dvd_pow V hb
    obtain ⟨z,hz⟩ := pow_dvd_pow W hf
    exact ⟨0, r*s*t*z, by rw [val,hr,hs,ht,hz]; ring, by simp [lower,ne], by simp⟩

private def tri (k : ℕ) (g : ℕ → ℕ → ℕ → ℕ) :=
  total (fun i => total (fun j => total (g i j) (k-i-j)) (k-i)) k

private def mono (p q r : Piece) (d k i j h : ℕ) : Piece :=
  ⟨p.c^i * (q.c^j * (r.c^h * d^(k-i-j-h) * (k-i-j).choose h) * (k-i).choose j) * k.choose i,
    p.a*i+q.a*j+r.a*h, p.b*i+q.b*j+r.b*h, p.f*i+q.f*j+r.f*h⟩

private theorem expand (p q r : Piece) (d k U V W : ℕ) :
    (val U V W p + (val U V W q + (val U V W r + d)))^k =
    tri k (fun i j h => val U V W (mono p q r d k i j h)) := by
  rw [add_pow, tri, total_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_pow, total_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [add_pow, total_eq, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  simp only [mono, val, Nat.cast_id, mul_pow, pow_add, pow_mul]
  ring

private def inspect (p q r : Piece) (d k a b f w : ℕ) : Bool :=
  let F := mono p q r d k
  let L := tri k (fun i j h => lower a b f (F i j h))
  let H := tri k (fun i j h => upper a b f (F i j h))
  1 ≤ k && k ≤ 7 && L / 10^w % 10 == 7 && H < (L / 10^w+1)*10^w &&
    every (fun i => every (fun j => every (fun h => checkPiece a b f w (F i j h)) (k-i-j)) (k-i)) k

private def evalAt (p q r : Piece) (d u v t : ℕ) :=
  val (10^u) (10^v) (10^t) p + (val (10^u) (10^v) (10^t) q + (val (10^u) (10^v) (10^t) r + d))
private def Covered (p q r : Piece) (d : ℕ) := ∀ u v t, Good (evalAt p q r d u v t)

private theorem inspect_ok (p q r : Piece) (d k a b f w : ℕ)
    (test : inspect p q r d k a b f w = true) : Covered p q r d := by
  intro u v t
  let U := 10^u
  let V := 10^v
  let W := 10^t
  let T := U^a*V^b*W^f
  let M := 10^(w+1)*T
  let F := mono p q r d k
  let L := tri k (fun i j h => lower a b f (F i j h))
  let H := tri k (fun i j h => upper a b f (F i j h))
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  obtain ⟨⟨⟨⟨hk,hk'⟩,hL⟩,hH⟩,ht⟩ := test
  have hh : band T M ((evalAt p q r d u v t)^k) L H := by
    rw [evalAt, expand]
    unfold L H tri F
    apply addBand _ _ _ _ _ _ _ ht
    intro i _ hi
    apply addBand _ _ _ _ _ _ _ hi
    intro j _ hj
    apply addBand _ _ _ _ _ _ _ hj
    intro h _ h₁
    exact boundPiece U V W a b f w (by unfold U; exact Nat.pow_pos (by decide))
      (by unfold V; exact Nat.pow_pos (by decide)) (by unfold W; exact Nat.pow_pos (by decide)) _ h₁
  obtain ⟨n,c,he,hn,hn'⟩ := hh
  let e := w+(u*a+v*b+t*f)
  have heq : 10^e = 10^w*T := by
    unfold e T U V W
    rw [pow_add, pow_add 10 (u*a+v*b), pow_add 10 (u*a), pow_mul 10 u,
      pow_mul 10 v, pow_mul 10 t]
  have hM : M = 10^e*10 := by rw [heq]; unfold M; rw [pow_succ]; ring
  have hdiv : n / 10^e = L / 10^w := by
    apply Nat.div_eq_of_lt_le
    · rw [heq, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hn
    · rw [heq, ← Nat.mul_assoc]
      exact hn'.trans_lt (Nat.mul_lt_mul_of_pos_right hH (by unfold T U V W; positivity))
  refine ⟨k, hk, hk', digit _ e ?_⟩
  rw [he, hM, Nat.mul_assoc (10^e) 10 c, Nat.add_mul_div_left _ _ (by positivity),
    hdiv, Nat.add_mul_mod_self_left]
  exact hL

-- Coordinate changes for recursive subdivision.
private def turn (p : Piece) : Piece := ⟨p.c,p.b,p.f,p.a⟩
private def flipAB (p : Piece) : Piece := ⟨p.c,p.b,p.a,p.f⟩
private def fixA (p : Piece) : Piece := ⟨p.c,0,p.b,p.f⟩
private def raiseA (p : Piece) : Piece := ⟨p.c*10^p.a,p.a,p.b,p.f⟩
private def below (p : Piece) : Piece := ⟨p.c,p.a+p.b,p.b,p.f⟩
private def above (p : Piece) : Piece := ⟨p.c*10^p.a,p.a,p.a+p.b,p.f⟩

private inductive Tree where
  | H (k a b f w : ℕ)
  | R (e : Tree)
  | S (e : Tree)
  | B (l r : Tree)
  | D (l r : Tree)

private def verify : Tree → Piece → Piece → Piece → ℕ → Bool
  | .H k a b f w, p, q, r, d => inspect p q r d k a b f w
  | .R e, p, q, r, d => verify e (turn p) (turn q) (turn r) d
  | .S e, p, q, r, d => verify e (flipAB p) (flipAB q) (flipAB r) d
  | .B l h, p, q, r, d =>
    verify l (fixA p) (fixA q) (fixA r) d && verify h (raiseA p) (raiseA q) (raiseA r) d
  | .D l h, p, q, r, d =>
    verify l (below p) (below q) (below r) d && verify h (above p) (above q) (above r) d

private theorem sound (e : Tree) (p q r : Piece) (d : ℕ) (h : verify e p q r d = true) :
    Covered p q r d := by
  induction e generalizing p q r with
  | H k a b f w => exact inspect_ok _ _ _ _ k a b f w h
  | R e ih =>
    intro u v t
    have H := ih (turn p) (turn q) (turn r) h v t u
    convert H using 1
    simp only [evalAt,val,turn]
    ring
  | S e ih =>
    intro u v t
    have H := ih (flipAB p) (flipAB q) (flipAB r) h v u t
    convert H using 1
    simp only [evalAt,val,flipAB]
    ring
  | B l z il iz =>
    rw [verify, Bool.and_eq_true] at h
    intro u v t
    cases u with
    | zero =>
      have H := il _ _ _ h.1 0 v t
      simpa only [evalAt,val,fixA,pow_zero,one_pow] using H
    | succ u =>
      have H := iz _ _ _ h.2 u v t
      convert H using 1
      simp only [evalAt,val,raiseA,pow_succ,mul_pow]
      ring
  | D l z il iz =>
    rw [verify, Bool.and_eq_true] at h
    intro u v t
    rcases le_or_gt u v with uv | vu
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le uv
      have H := il _ _ _ h.1 u s t
      convert H using 1
      simp only [evalAt,val,below,pow_add,mul_pow]
      ring
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le vu
      have H := iz _ _ _ h.2 s v t
      convert H using 1
      simp only [evalAt,val,above,pow_add,pow_succ,mul_pow]
      ring

private def start (p b c d : ℕ) : Prop :=
  Covered ⟨p*1000,1,1,1⟩ ⟨b*100,1,1,0⟩ ⟨c*10,1,0,0⟩ d

private theorem certified (p b c d : ℕ) (e : Tree)
    (test : verify e ⟨p*1000,1,1,1⟩ ⟨b*100,1,1,0⟩ ⟨c*10,1,0,0⟩ d = true) :
    start p b c d := sound e _ _ _ _ test

private def Allowed (a : ℕ) := 1 ≤ a ∧ a ≤ 9 ∧ a ≠ 7

private theorem byDigits {P : ℕ → Prop} (d : ℕ) (h : Allowed d)
    (a₁ : P 1) (a₂ : P 2) (a₃ : P 3) (a₄ : P 4)
    (a₅ : P 5) (a₆ : P 6) (a₈ : P 8) (a₉ : P 9) : P d := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  interval_cases d <;> first | assumption | contradiction

open SparseThree.Tree

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
private theorem lead2 :
    ∀ b, Allowed b → ∀ c, Allowed c → ∀ d, Allowed d → start 2 b c d := by
  have b1 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 1 c d := by
    have c1 : ∀ d, Allowed d → start 2 1 1 d := by
      have d1 : start 2 1 1 1 := by
        apply certified 2 1 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 1 1 2 := by
        apply certified 2 1 1 2
          (D (B (S (B (R (R (B (H 4 0 0 0 4) (B (H 5 0 0 0 6) (H 3 1 0 0 9))))) (H 3 0 0 0 2))) (S (B (R (D (D (S (B (S (B (H 3 0 0 0 13) (B
          (H 3 0 0 0 9) (B (H 5 0 0 0 22) (H 4 8 0 0 38))))) (B (S (B (H 3 0 0 0 6) (H 5 10 0 0 28))) (B (S (B (H 4 0 0 0 11) (H 4 5 0 0 15)))
          (B (H 3 0 5 0 10) (B (S (B (H 4 0 0 0 21) (H 5 6 0 0 20))) (H 4 1 8 0 19))))))) (S (B (H 3 0 7 0 20) (B (H 3 0 3 0 12) (B
          (H 5 0 5 0 27) (H 4 8 7 0 45)))))) (S (B (H 3 0 4 0 14) (H 4 7 6 0 27))))) (B (R (D (D (S (B (S (B (H 4 0 0 0 11) (B (H 3 0 0 0 13)
          (B (H 5 0 0 0 15) (H 6 6 0 0 32))))) (B (S (B (H 3 0 0 0 9) (H 4 4 0 0 12))) (B (S (B (H 4 0 0 0 18) (H 4 4 0 0 14))) (B
          (H 3 0 4 0 9) (B (H 3 0 5 0 12) (B (H 3 0 6 0 15) (H 7 5 24 0 71)))))))) (S (B (H 4 0 4 0 12) (B (H 3 0 4 0 17) (B (H 5 0 3 0 18)
          (H 7 22 17 0 120)))))) (S (B (H 4 0 2 0 8) (H 7 19 14 0 74))))) (H 7 0 2 0 5))))) (S (R (D (B (S (B (R (R (B (H 4 0 0 0 5)
          (H 3 4 0 0 11)))) (H 3 0 0 2 4))) (R (R (B (R (R (B (H 3 0 0 2 8) (B (H 3 0 0 3 10) (B (H 3 0 0 3 11) (H 3 0 0 2 8)))))) (R (R (B
          (H 3 0 4 3 14) (B (R (S (D (S (B (H 3 0 6 0 12) (B (H 5 0 14 0 39) (B (H 3 0 8 0 26) (H 6 3 6 0 23))))) (S (B (H 5 0 2 0 13)
          (H 6 6 3 0 23)))))) (H 7 0 2 2 9))))))))) (B (R (R (B (R (R (B (H 4 0 0 0 5) (H 3 2 0 0 10)))) (R (R (B (H 4 0 2 0 7)
          (H 6 2 2 0 11))))))) (B (R (R (B (R (R (B (H 3 0 0 0 11) (H 3 2 0 0 12)))) (B (R (R (B (H 3 0 0 0 22) (B (H 3 0 0 0 20)
          (H 7 3 0 0 22))))) (R (R (B (H 4 0 2 0 10) (B (H 3 0 4 0 24) (B (S (B (H 4 0 0 0 31) (B (H 3 0 0 0 42) (H 6 4 0 0 39)))) (B (S (B
          (H 4 0 0 0 50) (B (H 4 0 0 0 39) (H 7 4 0 0 42)))) (H 7 3 4 0 35))))))))))) (R (R (B (R (R (B (H 3 0 0 2 13) (H 3 2 0 2 14))))
          (H 7 2 2 2 13))))))))))
        decide +kernel
      have d3 : start 2 1 1 3 := by
        apply certified 2 1 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 1 4 := by
        apply certified 2 1 1 4
          (B (S (B (H 7 0 0 0 2) (H 3 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 11) (B (H 3 0 0 0 10)
          (B (H 4 0 0 0 13) (H 5 3 0 0 30)))))) (B (R (R (B (H 3 0 0 0 13) (B (H 3 0 0 0 10) (B (H 4 0 0 0 21) (H 6 0 0 0 8)))))) (B (R (R (B
          (H 3 0 0 0 15) (H 4 0 0 0 7)))) (H 7 0 0 0 6)))))) (B (S (B (R (R (B (H 4 0 0 0 7) (B (H 2 0 0 0 6) (H 6 0 0 0 6))))) (B (R (R (B
          (H 2 0 0 0 6) (B (H 3 0 0 0 7) (B (H 4 0 0 0 24) (H 5 0 0 0 8)))))) (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 20) (B (H 3 0 0 0 15) (B
          (H 5 0 0 0 12) (B (H 3 0 0 0 15) (H 5 3 0 0 44)))))))) (B (R (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 9) (B (H 3 0 0 0 14)
          (H 5 0 0 0 10)))))) (B (H 7 0 0 0 8) (B (H 6 0 0 0 9) (B (H 4 0 0 0 10) (B (R (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 17) (B
          (H 4 0 0 0 16) (B (H 4 0 0 0 20) (B (H 4 0 0 0 34) (B (H 3 0 0 0 23) (H 6 0 0 0 17))))))))) (B (H 4 0 0 0 12) (R (R (B (H 4 0 1 0 14)
          (B (H 3 0 1 0 19) (B (H 4 0 1 0 18) (B (H 4 0 1 0 22) (B (H 5 0 1 0 19) (B (H 5 0 1 0 25) (H 6 0 1 0 19))))))))))))))))))) (S (B (R
          (R (B (H 7 0 0 1 6) (B (H 3 0 0 3 17) (H 6 0 0 1 7))))) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 1 1 5 := by
        apply certified 2 1 1 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 9) (B (H 3 0 0 0 9) (H 3 1 0 0 13)))))) (H 5 1 0 0 4)))
          (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 1 1 6 := by
        apply certified 2 1 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 1 8 := by
        apply certified 2 1 1 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 1 9 := by
        apply certified 2 1 1 9
          (B (S (B (R (R (B (H 5 0 0 0 5) (H 2 1 0 0 5)))) (H 7 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 5) (H 4 0 0 0 4)))) (B (R (R (B
          (H 2 0 0 0 5) (H 3 0 0 0 5)))) (B (H 4 0 0 0 5) (B (H 4 0 0 0 6) (B (R (R (B (H 2 0 0 0 8) (H 7 0 0 0 8)))) (B (H 4 0 0 0 8) (B (R (R
          (B (H 2 0 0 0 10) (H 6 0 0 0 10)))) (H 6 0 0 0 9))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 1 2 d := by
      have d1 : start 2 1 2 1 := by
        apply certified 2 1 2 1
          (D (R (D (R (S (D (D (R (R (B (S (B (H 6 0 0 0 2) (R (R (B (H 3 0 8 0 15) (B (H 3 0 6 0 12) (B (H 3 0 4 0 9) (H 4 0 4 0 9)))))))) (B
          (S (B (H 6 0 0 0 4) (H 4 3 0 0 7))) (R (R (B (R (R (B (H 3 0 0 2 8) (H 3 8 0 4 23)))) (B (R (R (B (H 3 0 0 2 10) (H 4 5 0 2 15)))) (B
          (R (R (B (H 4 0 0 1 7) (R (R (B (H 4 0 7 0 21) (B (H 6 0 16 0 59) (H 7 9 20 0 82)))))))) (H 7 5 12 24 59)))))))))) (S (B (R (R (B
          (H 3 0 0 6 12) (B (H 3 0 0 3 8) (H 3 2 0 4 12))))) (B (R (R (B (H 7 0 0 7 23) (H 6 9 0 15 59)))) (H 7 24 19 12 87))))) (B (R (R (B
          (H 3 0 0 4 8) (B (H 4 0 0 4 9) (H 4 4 0 8 23))))) (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 4 4 0 0 17)))) (B (H 3 0 0 5 17) (B
          (H 7 0 0 2 8) (B (H 3 0 0 3 13) (B (H 5 0 0 11 56) (B (H 7 0 0 16 90) (H 7 9 0 15 93))))))))) (R (R (B (R (R (B (H 3 0 0 2 9)
          (H 4 4 0 4 21)))) (H 7 12 14 19 74))))))))) (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 10) (H 4 4 0 0 20))))) (B (R (R (B
          (H 3 0 0 0 6) (B (H 4 0 0 0 23) (H 4 2 0 0 14))))) (R (R (B (H 3 0 1 0 7) (H 6 0 0 0 5))))))) (S (B (R (R (B (R (R (B (H 4 0 0 0 10)
          (H 4 3 0 0 10)))) (H 3 2 0 4 12)))) (R (R (B (H 6 0 6 12 41) (H 7 12 7 14 60))))))))))) (S (B (H 6 0 1 0 3) (H 7 2 1 0 5))))
        decide +kernel
      have d2 : start 2 1 2 2 := by
        apply certified 2 1 2 2
          (R (D (R (S (D (R (R (B (S (B (R (R (B (H 4 0 0 0 3) (B (H 3 0 0 0 9) (H 4 2 0 0 13))))) (H 7 1 0 0 3))) (B (S (B (H 6 0 0 0 4) (B
          (H 7 0 0 0 2) (B (H 4 0 0 2 26) (B (R (R (B (H 4 0 0 0 19) (B (H 4 0 0 0 14) (B (H 4 0 0 0 22) (H 6 3 0 0 55)))))) (R (R (B
          (H 5 0 5 0 31) (B (H 4 0 4 0 28) (B (H 4 0 4 0 26) (H 7 5 11 0 89))))))))))) (R (R (B (R (R (B (H 3 0 0 3 12) (H 4 5 0 4 21)))) (B (R
          (R (B (H 3 0 0 2 9) (B (H 4 0 0 5 27) (H 7 11 0 10 65))))) (B (R (R (B (H 4 0 0 2 10) (B (H 4 0 0 2 13) (R (R (B (H 7 0 11 0 70)
          (H 7 10 11 0 80)))))))) (H 7 5 12 12 59)))))))))) (B (R (R (B (H 7 0 0 1 3) (B (R (R (B (H 4 0 0 0 11) (B (H 3 0 0 0 10)
          (H 5 7 0 0 37))))) (B (H 4 0 0 6 25) (B (R (R (B (H 4 0 0 0 24) (B (H 3 0 0 0 14) (B (H 5 0 0 0 18) (H 6 9 0 0 72)))))) (R (R (B
          (H 4 0 4 0 28) (B (H 5 0 6 0 47) (H 6 9 8 0 71))))))))))) (R (R (B (H 7 0 1 1 4) (B (S (B (R (R (B (H 3 0 0 0 11) (H 4 3 0 0 15))))
          (B (H 4 0 0 2 10) (B (H 4 0 0 2 12) (B (R (R (B (H 4 0 0 0 27) (H 4 3 0 0 23)))) (R (R (B (H 5 0 2 0 20) (H 4 3 2 0 23))))))))) (R (R
          (B (R (S (D (S (B (H 5 0 5 0 16) (B (H 3 0 5 0 18) (H 5 6 11 0 46)))) (D (B (H 3 0 4 0 15) (H 5 16 11 0 55)) (B (H 3 0 8 0 22) (B
          (H 5 0 16 0 50) (B (H 6 0 16 0 55) (H 5 5 16 0 59)))))))) (B (R (S (D (S (B (H 3 0 5 0 19) (B (H 3 0 3 0 13) (H 6 9 15 0 74)))) (B
          (H 4 0 5 0 22) (H 7 7 18 0 82))))) (H 7 12 12 7 82))))))))))))) (B (S (B (R (R (B (H 4 0 0 0 12) (H 3 3 0 0 12)))) (B (R (R (B
          (H 3 0 0 0 12) (B (H 6 0 0 0 8) (H 5 5 0 0 35))))) (H 7 12 0 7 52)))) (B (R (S (D (B (H 7 0 0 0 3) (B (H 7 0 0 0 2) (B (S (B
          (H 4 0 0 0 9) (B (H 4 0 0 0 14) (H 6 8 0 0 69)))) (S (B (H 5 0 5 0 25) (B (H 6 0 12 0 65) (B (H 4 0 8 0 48) (B (H 7 0 15 0 98)
          (H 6 8 13 0 95))))))))) (D (B (H 3 0 3 0 7) (S (B (S (B (H 4 0 0 0 16) (B (H 4 0 0 0 19) (H 6 18 0 0 81)))) (B (H 4 0 12 0 40)
          (H 7 4 6 0 23))))) (B (H 4 0 4 0 8) (B (S (B (H 5 0 0 0 24) (H 4 10 0 0 33))) (B (H 3 0 6 0 16) (S (B (H 4 0 1 0 10) (B
          (H 4 0 4 0 48) (H 7 6 2 0 29))))))))))) (S (B (H 6 0 6 6 35) (H 7 12 7 7 53)))))))
        decide +kernel
      have d3 : start 2 1 2 3 := by
        apply certified 2 1 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 2 4 := by
        apply certified 2 1 2 4
          (B (H 2 0 0 0 1) (B (H 7 0 0 0 2) (B (S (B (H 3 0 0 0 4) (B (R (R (B (H 3 0 0 0 15) (B (H 4 0 0 0 19) (B (H 3 0 0 0 17)
          (H 4 2 0 0 26)))))) (B (R (R (B (H 2 0 0 0 7) (B (H 4 0 0 0 23) (H 7 0 0 0 8))))) (B (R (R (B (H 3 0 0 0 14) (H 7 0 0 0 8))))
          (H 6 0 0 0 7)))))) (S (B (H 3 0 1 0 5) (B (R (D (S (B (S (B (H 3 0 0 0 18) (H 3 2 0 0 10))) (B (S (B (H 3 0 0 0 17) (B (H 5 0 0 0 36)
          (H 3 4 0 0 25)))) (B (S (B (H 4 0 0 0 20) (H 4 3 0 0 19))) (B (H 3 0 4 0 21) (H 4 0 2 0 10)))))) (H 4 2 2 0 12))) (B (S (B (R (R (B
          (H 3 0 0 0 17) (B (H 3 0 0 0 13) (H 6 0 0 0 9))))) (B (R (R (B (H 4 0 0 0 9) (B (H 4 0 0 0 18) (B (H 4 0 0 0 16) (H 5 0 0 0 11))))))
          (R (R (B (H 4 0 1 0 10) (B (H 4 0 4 0 38) (H 7 0 1 0 11)))))))) (H 7 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 1 2 5 := by
        apply certified 2 1 2 5
          (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 12) (H 3 1 0 0 7))))) (B (R (R (B (H 4 0 0 0 11) (B (H 5 0 0 0 6) (B (H 6 0 0 0 8) (B
          (H 3 0 0 0 7) (H 3 0 0 0 7))))))) (R (R (B (H 3 0 1 0 5) (H 3 0 1 0 5))))))) (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 10)
          (H 3 1 0 0 11))))) (B (H 5 0 0 0 4) (B (H 6 0 0 0 5) (H 6 0 0 0 5))))) (B (S (B (H 7 0 0 0 4) (B (H 5 0 0 0 5) (B (H 6 0 0 0 6)
          (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 1 2 6 := by
        apply certified 2 1 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 2 8 := by
        apply certified 2 1 2 8
          (B (S (B (R (R (B (H 5 0 0 0 8) (H 3 0 0 0 3)))) (H 2 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 2 9 := by
        apply certified 2 1 2 9
          (B (S (B (H 6 0 0 0 2) (B (H 3 0 0 0 3) (H 4 0 0 0 3)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 1 3 d := by
      have d1 : start 2 1 3 1 := by
        apply certified 2 1 3 1
          (S (D (S (B (R (D (B (S (B (H 3 0 0 0 6) (H 2 0 0 0 3))) (S (B (H 3 0 5 0 11) (B (H 6 0 4 0 9) (H 7 0 3 0 7))))) (S (B (S (B
          (H 3 0 0 0 10) (H 6 4 0 0 13))) (H 7 3 3 0 10))))) (S (B (H 6 0 1 0 3) (H 7 2 1 0 5))))) (H 3 0 2 0 2)))
        decide +kernel
      have d2 : start 2 1 3 2 := by
        apply certified 2 1 3 2
          (B (H 4 0 0 0 1) (S (B (R (D (B (S (B (H 2 0 0 0 4) (B (H 3 0 0 0 12) (H 3 1 0 0 10)))) (B (S (B (H 2 0 0 0 6) (B (H 4 0 0 0 16)
          (H 4 2 0 0 22)))) (S (B (H 2 0 2 0 8) (B (H 3 0 3 0 12) (B (H 3 0 3 0 12) (B (H 5 0 3 0 15) (B (H 4 0 3 0 15) (H 7 4 10 0 63)))))))))
          (B (S (B (H 4 0 0 0 13) (H 4 4 0 0 17))) (B (H 7 0 2 0 9) (B (S (B (H 3 0 0 0 14) (B (H 3 0 0 0 24) (H 3 3 0 0 21)))) (S (B
          (H 3 0 2 0 16) (B (H 3 0 3 0 27) (H 7 4 3 0 31))))))))) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 1 3 3 := by
        apply certified 2 1 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 3 4 := by
        apply certified 2 1 3 4
          (B (S (B (R (R (B (H 3 0 0 0 8) (H 2 0 0 0 3)))) (B (H 3 0 0 0 3) (R (R (B (S (B (H 5 0 0 0 9) (H 3 1 0 0 9))) (B (H 3 0 1 0 7) (B (S
          (B (H 3 0 0 0 5) (B (H 3 0 0 0 11) (H 4 2 0 0 17)))) (H 4 0 1 0 7))))))))) (B (S (B (R (R (B (H 4 0 0 0 9) (H 4 0 0 0 4))))
          (H 4 0 0 0 3))) (S (B (H 6 0 1 0 4) (B (R (R (B (H 3 0 0 3 14) (B (R (R (B (H 2 0 0 0 8) (H 3 2 0 0 11)))) (B (R (R (B (H 3 0 0 0 12)
          (B (H 2 0 0 0 10) (H 3 2 0 0 13))))) (H 6 5 0 6 49)))))) (H 4 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 1 3 5 := by
        apply certified 2 1 3 5
          (B (H 3 0 0 0 1) (B (S (B (H 3 0 0 0 3) (B (R (R (B (H 5 0 0 0 9) (B (H 4 0 0 0 18) (H 3 1 0 0 13))))) (H 3 0 0 0 4)))) (S (B
          (H 3 0 1 0 4) (H 5 0 1 0 4)))))
        decide +kernel
      have d6 : start 2 1 3 6 := by
        apply certified 2 1 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 3 8 := by
        apply certified 2 1 3 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 3 9 := by
        apply certified 2 1 3 9
          (B (H 7 0 0 0 1) (B (S (B (H 4 0 0 0 3) (B (H 2 0 0 0 4) (B (R (R (B (H 2 0 0 0 6) (H 7 0 0 0 6)))) (B (R (R (B (H 2 0 0 0 7)
          (H 3 0 0 0 7)))) (B (H 4 0 0 0 7) (B (H 4 0 0 0 8) (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 13) (H 6 0 0 0 11)))))
          (H 5 0 0 0 9))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 1 4 d := by
      have d1 : start 2 1 4 1 := by
        apply certified 2 1 4 1
          (R (D (B (R (R (B (H 5 0 0 0 2) (H 5 1 0 0 3)))) (R (R (B (H 4 0 0 0 2) (S (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 10) (B
          (H 3 0 0 0 8) (H 4 0 0 0 8)))))) (H 7 1 0 0 5))) (R (R (B (H 2 0 2 2 10) (H 6 5 10 6 49)))))))))) (B (R (S (D (S (B (S (B
          (H 2 0 0 0 5) (H 3 2 0 0 5))) (B (H 3 0 6 0 12) (H 4 5 9 0 23)))) (S (B (H 6 0 6 0 29) (H 4 9 4 0 26)))))) (B (R (R (B (H 4 0 0 0 2)
          (R (R (B (S (B (H 3 0 0 0 5) (H 5 5 0 0 33))) (B (S (B (H 3 0 0 0 6) (H 4 4 0 0 30))) (H 6 10 6 0 54)))))))) (S (B (H 6 0 6 6 35)
          (H 7 12 7 7 53)))))))
        decide +kernel
      have d2 : start 2 1 4 2 := by
        apply certified 2 1 4 2
          (B (S (B (R (R (B (H 3 0 0 0 3) (H 3 2 0 0 10)))) (H 2 0 0 0 2))) (B (S (B (H 7 0 0 0 3) (B (H 4 0 0 0 4) (H 6 0 0 0 4)))) (S (B
          (H 7 0 1 0 4) (B (R (D (S (B (S (B (H 3 0 0 0 12) (H 3 3 0 0 15))) (B (S (B (H 2 0 0 0 10) (H 4 3 0 0 14))) (B (H 3 0 3 0 13) (B
          (H 5 0 7 0 31) (B (H 5 0 7 0 35) (B (H 3 0 3 0 14) (B (H 3 0 3 0 15) (H 7 5 12 0 77))))))))) (S (B (H 4 0 1 0 7) (B (H 2 0 2 0 14) (B
          (H 5 0 5 0 47) (B (H 6 0 6 0 73) (H 7 2 2 0 22)))))))) (H 6 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 1 4 3 := by
        apply certified 2 1 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 4 4 := by
        apply certified 2 1 4 4
          (B (S (B (H 2 0 0 0 2) (B (H 6 0 0 0 3) (B (R (R (B (H 3 0 0 0 5) (H 5 0 0 0 5)))) (B (H 6 0 0 0 5) (H 4 0 0 0 5)))))) (B (S (B
          (H 3 0 0 0 3) (B (R (R (B (H 5 0 0 0 5) (H 5 0 0 0 5)))) (B (H 3 0 0 0 5) (B (R (R (B (H 3 0 0 0 7) (B (H 4 0 0 0 14)
          (H 3 0 0 0 8))))) (B (H 6 0 0 0 7) (R (R (B (H 4 0 3 0 26) (B (H 7 0 7 0 66) (B (H 3 0 1 0 13) (H 4 0 1 0 11)))))))))))) (B (S (B
          (H 3 0 0 0 4) (B (R (R (B (H 3 0 0 0 13) (B (H 2 0 0 0 7) (H 5 0 0 0 7))))) (H 7 0 0 0 5)))) (S (B (H 3 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 1 4 5 := by
        apply certified 2 1 4 5
          (B (S (B (R (R (B (H 6 0 0 0 8) (H 3 2 0 0 10)))) (B (R (R (B (H 5 0 0 0 15) (B (H 4 0 0 0 17) (B (H 4 0 0 0 14) (H 5 0 0 0 6))))))
          (B (H 5 0 0 0 4) (B (H 6 0 0 0 5) (H 6 0 0 0 5)))))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 4)))) (B (H 7 0 0 0 4) (B
          (H 5 0 0 0 5) (B (H 6 0 0 0 6) (H 6 0 0 0 6)))))) (B (S (B (R (R (B (H 2 0 0 0 8) (H 5 0 0 0 5)))) (H 7 0 0 0 4))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 1 4 6 := by
        apply certified 2 1 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 4 8 := by
        apply certified 2 1 4 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 4 9 := by
        apply certified 2 1 4 9
          (B (S (B (H 5 0 0 0 2) (B (R (R (B (H 3 0 0 0 7) (H 7 0 0 0 4)))) (H 3 0 0 0 3)))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 1 5 d := by
      have d1 : start 2 1 5 1 := by
        apply certified 2 1 5 1
          (D (B (S (B (H 5 0 0 0 2) (B (R (R (B (H 4 0 0 0 9) (H 7 6 0 0 34)))) (H 6 0 0 0 3)))) (S (B (H 2 0 2 0 4) (B (R (D (B (S (B
          (H 3 0 0 0 15) (B (H 5 0 0 0 13) (B (H 3 0 0 0 11) (H 5 0 0 0 8))))) (S (B (H 3 0 5 0 16) (B (H 5 0 7 0 24) (H 7 0 3 0 10)))))
          (H 7 3 3 0 10))) (H 3 0 2 0 5))))) (S (B (H 5 0 1 0 3) (H 7 2 1 0 5))))
        decide +kernel
      have d2 : start 2 1 5 2 := by
        apply certified 2 1 5 2
          (R (D (R (S (D (B (R (R (B (R (R (B (H 4 0 0 0 9) (H 7 0 0 0 3)))) (H 2 0 0 0 2)))) (R (R (B (S (B (H 7 0 0 0 4) (H 7 1 0 0 5))) (B
          (H 7 0 13 6 47) (R (R (B (H 3 0 2 3 12) (H 7 5 11 12 59))))))))) (B (R (R (B (H 3 0 0 2 5) (B (H 7 0 0 13 41) (B (R (R (B
          (H 3 0 0 0 5) (H 7 12 0 0 62)))) (B (R (R (B (H 4 0 0 0 9) (B (H 3 0 0 0 7) (B (H 3 0 0 0 23) (H 3 3 0 0 20)))))) (R (R (B
          (H 4 0 4 0 30) (H 7 12 11 0 83)))))))))) (R (R (B (R (R (B (H 6 0 0 6 28) (H 7 1 0 1 6)))) (B (H 7 0 7 13 48) (R (R (B (R (S (D (S (B
          (H 4 0 4 0 14) (B (H 3 0 2 0 7) (B (H 3 0 4 0 15) (H 4 4 8 0 38))))) (S (B (S (B (H 3 0 0 0 14) (B (H 5 0 0 0 28) (H 4 4 0 0 38))))
          (H 7 18 7 0 82)))))) (B (H 7 0 12 7 70) (H 7 12 12 7 82))))))))))))) (B (R (S (D (S (B (S (B (H 2 0 0 0 2) (H 3 2 0 0 5))) (B
          (H 3 0 5 0 10) (H 3 3 6 0 15)))) (S (B (H 3 0 3 0 12) (H 3 6 3 0 18)))))) (R (R (B (H 2 0 0 0 2) (S (B (R (D (B (S (B (H 3 0 0 0 5)
          (H 3 2 0 0 12))) (S (B (H 3 0 2 0 7) (H 3 2 4 0 16)))) (S (B (H 3 0 3 0 18) (B (H 4 0 4 0 35) (H 7 18 7 0 82)))))) (R (R (B
          (H 6 0 6 6 41) (H 7 12 7 7 60))))))))))))
        decide +kernel
      have d3 : start 2 1 5 3 := by
        apply certified 2 1 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 5 4 := by
        apply certified 2 1 5 4
          (B (S (B (H 2 0 0 0 2) (B (R (R (B (H 2 0 0 0 4) (H 7 6 0 0 34)))) (H 3 0 0 0 3)))) (B (S (B (R (R (B (H 5 0 0 0 6) (H 3 0 0 0 4))))
          (B (H 7 0 0 0 4) (H 6 0 0 0 4)))) (S (B (R (R (B (H 2 0 0 1 5) (H 3 0 0 1 5)))) (B (R (R (B (H 3 0 0 3 15) (H 7 6 0 7 48))))
          (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 1 5 5 := by
        apply certified 2 1 5 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 4 0 0 0 13) (B (H 4 0 0 0 17) (H 7 6 0 0 40))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 1 5 6 := by
        apply certified 2 1 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 5 8 := by
        apply certified 2 1 5 8
          (B (S (B (H 5 0 0 0 2) (H 5 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 5 9 := by
        apply certified 2 1 5 9
          (B (H 3 0 0 0 1) (B (S (B (H 2 0 0 0 3) (B (R (R (B (H 4 0 0 0 10) (H 7 6 0 0 41)))) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 1 6 d := by
      have d1 : start 2 1 6 1 := by
        apply certified 2 1 6 1
          (D (B (S (B (H 7 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 5) (H 3 2 0 0 15)))) (B (R (R (B (H 3 0 0 0 8)
          (H 3 0 0 0 6)))) (B (R (R (B (H 3 0 0 0 11) (H 4 0 0 0 7)))) (H 3 0 0 0 6))))) (S (B (R (R (B (H 2 0 0 2 7) (B (H 3 0 0 2 8)
          (H 7 0 0 2 8))))) (B (R (D (S (B (H 3 0 3 0 10) (B (H 3 0 6 0 20) (B (H 4 0 4 0 15) (H 3 0 3 0 10))))) (H 3 3 3 0 13))) (B (R (D (S
          (B (H 3 0 4 0 13) (B (H 3 0 3 0 10) (B (H 3 0 7 0 26) (H 7 0 3 0 11))))) (H 3 3 4 0 16))) (H 7 0 2 0 8))))))) (S (B (R (R (B
          (H 3 0 0 3 10) (B (H 6 0 0 6 30) (H 7 6 0 7 41))))) (H 7 2 1 0 5))))
        decide +kernel
      have d2 : start 2 1 6 2 := by
        apply certified 2 1 6 2
          (B (S (B (H 6 0 0 0 2) (B (H 2 0 0 0 3) (B (R (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 7) (H 3 1 0 0 13))))) (H 4 0 0 0 4))))) (S (B
          (H 6 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 1 6 3 := by
        apply certified 2 1 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 6 4 := by
        apply certified 2 1 6 4
          (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 4) (H 6 0 0 0 4))))) (H 6 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 5) (H 2 0 0 0 4))))
          (B (H 4 0 0 0 4) (B (R (R (B (H 2 0 0 0 6) (B (H 4 0 0 0 8) (H 3 2 0 0 19))))) (H 4 0 0 0 5))))) (B (S (B (R (R (B (H 2 0 0 0 5)
          (H 3 0 0 0 5)))) (B (R (R (B (H 4 0 0 0 18) (H 3 0 0 0 6)))) (B (H 5 0 0 0 6) (H 4 0 0 0 6))))) (S (B (R (R (B (H 2 0 0 1 6)
          (H 3 0 0 1 6)))) (B (R (R (B (H 4 0 0 4 26) (H 3 2 0 3 21)))) (B (H 4 0 1 0 7) (H 5 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 1 6 5 := by
        apply certified 2 1 6 5
          (B (S (B (R (R (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 6) (H 3 2 0 0 14))))) (B (R (R (B
          (H 2 0 0 0 6) (B (H 3 0 0 0 6) (H 3 0 0 0 6))))) (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 4)))) (B (R (R (B
          (H 3 0 0 0 6) (H 3 2 0 0 15)))) (H 5 0 0 0 4)))) (S (B (R (R (B (H 3 0 0 3 13) (B (H 6 0 0 6 36) (H 6 5 0 6 39))))) (B (R (R (B
          (H 4 0 0 4 22) (H 3 2 0 3 18)))) (H 5 0 1 0 5))))))
        decide +kernel
      have d6 : start 2 1 6 6 := by
        apply certified 2 1 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 6 8 := by
        apply certified 2 1 6 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 6 9 := by
        apply certified 2 1 6 9
          (B (S (B (H 4 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (H 5 0 0 0 3) (H 6 0 0 0 3))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 1 8 d := by
      have d1 : start 2 1 8 1 := by
        apply certified 2 1 8 1
          (D (D (B (S (B (H 2 0 0 0 2) (H 4 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 10) (B (H 3 0 0 0 11) (B (H 3 0 0 0 15) (H 5 0 0 0 8))))))
          (B (R (R (B (H 3 0 0 0 7) (B (H 5 0 0 0 30) (B (H 4 0 0 0 15) (H 7 0 0 0 9)))))) (B (H 5 0 0 0 7) (B (R (R (B (H 3 0 0 0 18) (B
          (H 3 0 0 0 22) (H 4 0 0 0 10))))) (B (R (R (B (H 3 0 0 0 20) (B (H 3 0 0 0 24) (H 5 0 0 0 11))))) (B (R (R (B (H 3 0 0 0 22)
          (H 5 0 0 0 11)))) (B (R (R (B (H 3 0 0 0 24) (B (H 3 0 0 0 28) (B (H 4 0 0 0 14) (B (H 3 0 0 0 17) (B (H 4 0 0 0 18) (B
          (H 3 0 0 0 17) (B (H 3 0 0 0 22) (B (H 4 0 0 0 28) (H 6 0 0 0 19))))))))))) (H 5 0 0 0 11))))))))) (B (S (B (H 4 0 0 0 8) (B (R (R (B
          (H 3 0 0 0 10) (B (H 3 0 0 0 23) (B (H 3 0 0 0 18) (B (H 3 0 0 0 21) (B (H 3 0 0 0 17) (H 7 0 0 0 14)))))))) (B (H 5 0 0 0 10) (B (R
          (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 27) (H 7 0 0 0 13))))) (B (R (R (B (H 5 0 0 0 26) (B (H 3 0 0 0 29) (B (H 4 0 0 0 32)
          (H 7 0 0 0 15)))))) (H 7 0 0 0 12))))))) (S (B (S (B (R (R (B (H 3 0 0 0 22) (B (H 3 0 0 0 13) (B (H 3 0 0 0 22) (B (H 4 0 0 0 32) (B
          (H 3 0 0 0 26) (B (H 3 0 0 0 21) (B (H 3 0 0 0 33) (B (H 4 0 0 0 21) (H 7 5 0 0 117))))))))))) (H 7 3 0 0 14))) (B (H 7 0 3 0 12) (B
          (H 5 0 3 0 13) (B (R (D (B (S (B (H 4 0 0 0 16) (B (H 4 0 0 0 18) (B (H 3 0 0 0 35) (B (H 4 0 0 0 38) (B (H 3 0 0 0 42) (B
          (H 3 0 0 0 24) (B (H 4 0 0 0 24) (H 5 0 0 0 21))))))))) (S (B (H 6 0 7 0 37) (B (H 4 0 4 0 22) (B (H 3 0 8 0 43) (B (H 4 0 8 0 46) (B
          (H 3 0 9 0 51) (B (H 3 0 5 0 29) (H 7 0 4 0 24))))))))) (H 5 5 5 0 27))) (B (R (D (B (S (B (H 4 0 0 0 48) (B (H 4 0 0 0 17) (B
          (H 3 0 0 0 37) (B (H 4 0 0 0 40) (B (H 4 0 0 0 35) (B (H 3 0 0 0 25) (H 7 0 0 0 21)))))))) (S (B (H 6 0 5 0 28) (B (H 4 0 4 0 21) (B
          (H 3 0 8 0 45) (B (H 4 0 8 0 48) (B (H 4 0 7 0 42) (H 7 0 4 0 24)))))))) (S (B (H 4 0 9 0 57) (H 7 4 4 0 28)))))
          (H 7 0 3 0 15)))))))))) (S (B (R (D (B (S (B (H 2 0 0 0 6) (B (H 3 0 0 0 6) (H 4 0 0 0 6)))) (S (B (H 3 0 6 0 17) (B (H 4 0 5 0 17)
          (B (H 4 0 4 0 14) (B (H 3 0 4 0 14) (H 7 5 18 0 71))))))) (S (B (H 4 0 4 0 13) (H 4 4 4 0 17))))) (B (R (D (S (B (S (B (H 3 0 0 0 16)
          (H 5 3 0 0 14))) (B (H 3 0 6 0 19) (B (H 3 0 5 0 18) (B (H 3 0 6 0 21) (H 5 0 3 0 11)))))) (H 4 4 4 0 17))) (B (H 4 0 2 0 10) (B (R
          (D (S (B (S (B (H 3 0 0 0 26) (H 4 4 0 0 28))) (B (H 4 0 4 0 24) (B (H 3 0 3 0 16) (B (H 3 0 6 0 35) (B (H 4 0 6 0 38) (B
          (H 3 0 5 0 31) (B (H 3 0 4 0 25) (B (H 3 0 6 0 39) (B (H 4 0 4 0 24) (H 7 5 18 0 135))))))))))) (S (B (H 3 0 4 0 30)
          (H 4 4 4 0 32))))) (H 7 3 2 0 16))))))) (S (B (H 2 0 2 1 7) (H 7 2 1 0 5))))
        decide +kernel
      have d2 : start 2 1 8 2 := by
        apply certified 2 1 8 2
          (R (D (R (S (D (B (H 4 0 0 0 1) (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 5) (B (H 3 0 0 0 6) (H 6 0 0 0 5)))))) (R (R (B (H 2 0 1 0 4)
          (B (H 6 0 1 0 5) (R (R (B (S (B (H 4 0 0 5 27) (H 6 10 0 10 67))) (H 7 5 11 12 71)))))))))) (B (R (R (B (H 2 0 0 1 3) (B (R (R (B
          (H 4 0 0 0 5) (H 3 4 0 0 18)))) (B (R (R (B (H 3 0 0 0 6) (H 6 10 0 0 52)))) (B (H 4 0 0 6 30) (R (R (B (H 3 0 3 0 21) (B
          (H 7 0 10 0 77) (H 7 12 11 0 95))))))))))) (R (R (B (H 2 0 1 1 4) (B (H 6 0 1 1 5) (B (S (B (R (R (B (H 4 0 0 0 18) (B (H 4 0 0 0 16)
          (B (H 3 0 0 0 16) (H 7 11 0 0 84)))))) (B (H 3 0 0 2 10) (B (H 4 0 0 2 11) (H 7 2 0 2 17))))) (R (R (B (H 5 0 8 5 49) (B (R (S (D (B
          (S (B (H 4 0 0 0 28) (B (H 3 0 0 0 13) (H 4 4 0 0 39)))) (S (B (H 4 0 7 0 36) (H 4 4 7 0 43)))) (B (H 6 0 2 0 11) (B (H 4 0 5 0 28)
          (H 7 2 3 0 20)))))) (H 7 12 12 7 94)))))))))))))) (B (R (S (D (B (H 2 0 0 0 2) (S (B (H 3 0 3 0 8) (B (H 3 0 4 0 12)
          (H 5 6 11 0 39))))) (B (S (B (H 2 0 0 0 6) (H 3 4 0 0 12))) (B (S (B (H 2 0 0 0 7) (B (H 3 0 0 0 22) (H 6 2 0 0 11)))) (B (S (B
          (H 3 0 0 0 13) (B (H 2 0 0 0 11) (H 4 4 0 0 22)))) (S (B (H 3 0 3 0 21) (B (H 3 0 3 0 28) (H 7 3 2 0 20)))))))))) (B (S (B
          (H 3 0 0 3 13) (B (H 6 0 0 6 38) (H 7 12 0 7 59)))) (B (S (B (H 6 0 0 6 35) (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 13) (B
          (H 3 0 0 0 18) (B (H 3 0 0 0 13) (B (H 3 0 0 0 12) (H 6 6 0 0 70)))))))) (H 7 12 0 7 65)))) (S (B (H 6 0 6 6 41) (H 7 12 7 7 60))))))))
        decide +kernel
      have d3 : start 2 1 8 3 := by
        apply certified 2 1 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 8 4 := by
        apply certified 2 1 8 4
          (B (S (B (H 2 0 0 1 5) (H 3 0 0 0 2))) (B (S (B (H 2 0 0 1 7) (B (R (R (B (H 3 0 0 0 5) (H 2 0 0 0 5)))) (B (H 7 0 0 0 5)
          (H 3 0 0 0 5))))) (B (S (B (H 2 0 0 1 9) (B (R (R (B (H 3 0 0 0 12) (B (H 4 0 0 0 12) (H 3 0 0 0 7))))) (B (H 7 0 0 0 6) (B
          (H 5 0 0 0 7) (H 5 0 0 0 7)))))) (S (B (H 2 0 2 1 11) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 1 8 5 := by
        apply certified 2 1 8 5
          (B (S (B (H 2 0 0 1 5) (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (H 2 0 0 1 7) (B (R (R (B (H 2 0 0 0 5) (H 2 0 0 0 5))))
          (H 7 0 0 0 4)))) (B (S (B (H 2 0 0 1 9) (H 7 0 0 0 4))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 1 8 6 := by
        apply certified 2 1 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 8 8 := by
        apply certified 2 1 8 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 8 9 := by
        apply certified 2 1 8 9
          (B (S (B (H 2 0 0 0 2) (B (H 3 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (H 2 0 0 1 7) (B (R (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 8)
          (H 3 2 0 0 16))))) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 1 9 d := by
      have d1 : start 2 1 9 1 := by
        apply certified 2 1 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 1 9 2 := by
        apply certified 2 1 9 2
          (B (S (B (R (R (B (H 4 0 0 0 8) (H 2 1 0 0 6)))) (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 10) (B
          (H 3 0 0 0 14) (B (H 2 0 0 0 8) (H 5 4 0 0 35)))))) (H 3 0 0 0 4))))) (B (S (B (H 2 0 0 0 3) (B (H 5 0 0 0 4) (H 3 0 0 0 4)))) (S (B
          (H 2 0 1 0 4) (B (H 5 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 1 9 3 := by
        apply certified 2 1 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 1 9 4 := by
        apply certified 2 1 9 4
          (B (S (B (R (R (B (H 3 0 0 0 3) (H 2 0 0 0 3)))) (B (R (R (B (H 4 0 0 0 15) (B (H 2 0 0 0 5) (H 2 1 0 0 7))))) (B (R (R (B
          (H 3 0 0 0 6) (B (H 2 0 0 0 6) (B (H 5 0 0 0 12) (H 2 1 0 0 9)))))) (H 4 0 0 0 4))))) (S (B (H 2 0 2 1 7) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 1 9 5 := by
        apply certified 2 1 9 5
          (B (H 3 0 0 0 1) (S (B (H 2 0 2 1 7) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 1 9 6 := by
        apply certified 2 1 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 1 9 8 := by
        apply certified 2 1 9 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 1 9 9 := by
        apply certified 2 1 9 9
          (B (S (B (R (R (B (H 4 0 0 0 6) (H 2 1 0 0 6)))) (B (H 2 0 0 0 3) (B (R (R (B (H 3 0 0 0 7) (B (H 2 0 0 0 6) (B (H 4 0 0 0 18)
          (H 4 2 0 0 22)))))) (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 3 0 0 0 5) (H 2 1 0 0 8)))) (B (R (R (B (H 3 0 0 0 11) (B (H 2 0 0 0 8)
          (H 4 0 0 0 6))))) (B (R (R (B (H 3 0 0 0 10) (B (H 3 0 0 0 14) (B (H 2 0 0 0 8) (H 5 4 0 0 40)))))) (B (R (R (B (H 2 0 0 0 7)
          (H 7 0 0 0 7)))) (B (H 5 0 0 0 7) (B (H 6 0 0 0 8) (H 3 0 0 0 8)))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 1 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b2 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 2 c d := by
    have c1 : ∀ d, Allowed d → start 2 2 1 d := by
      have d1 : start 2 2 1 1 := by
        apply certified 2 2 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 2 1 2 := by
        apply certified 2 2 1 2
          (D (B (S (B (R (R (B (H 4 0 0 0 3) (B (H 3 0 0 0 9) (H 4 2 0 0 14))))) (H 3 0 0 0 2))) (S (B (R (D (D (B (S (B (H 3 0 0 0 5)
          (H 7 0 0 0 5))) (S (B (S (B (H 5 0 0 0 31) (H 5 14 0 0 49))) (B (H 5 0 14 0 38) (B (S (B (H 4 0 0 0 14) (H 6 8 0 0 33))) (B
          (H 5 0 4 0 14) (H 5 3 14 0 47))))))) (S (B (H 3 0 3 0 9) (B (H 5 0 10 0 41) (H 5 14 11 0 60))))) (S (B (H 3 0 2 0 7)
          (H 5 4 4 0 17))))) (B (R (D (B (S (B (H 3 0 0 0 6) (B (H 3 0 0 0 10) (H 4 0 0 0 7)))) (S (B (H 4 0 4 0 13) (B (H 3 0 4 0 14) (B
          (H 3 0 6 0 22) (H 6 0 3 0 11)))))) (S (B (H 4 0 6 0 22) (H 6 3 3 0 14))))) (H 7 0 2 0 5))))) (S (R (D (B (R (R (B (H 4 0 0 0 3) (R (R
          (B (H 3 0 3 0 9) (B (H 4 0 2 0 7) (H 6 0 2 0 7)))))))) (B (R (S (D (D (B (H 4 0 0 0 4) (B (S (B (H 4 0 0 0 32) (B (H 3 0 0 0 12) (B
          (H 4 0 0 0 21) (B (H 4 0 0 0 16) (H 7 0 0 0 13)))))) (S (B (S (B (H 4 0 0 0 16) (H 6 14 0 0 69))) (B (H 3 0 6 0 25)
          (H 7 5 22 0 92)))))) (B (S (B (H 3 0 0 0 17) (B (H 5 0 0 0 39) (B (H 4 0 0 0 52) (H 6 6 0 0 37))))) (B (S (B (H 3 0 0 0 22)
          (H 7 22 0 0 94))) (S (B (H 3 0 5 0 27) (H 7 22 17 0 111)))))) (B (S (B (H 4 0 0 0 23) (B (H 4 0 0 0 24) (H 4 8 0 0 40)))) (B (S (B
          (H 4 0 0 0 20) (H 4 9 0 0 44))) (S (B (H 4 0 4 0 24) (B (H 5 0 4 0 29) (H 6 5 4 0 35))))))))) (R (R (B (H 4 0 1 0 5) (R (R (B (S (B
          (H 7 0 0 3 19) (H 7 4 0 3 23))) (B (R (R (B (R (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 25) (H 7 4 0 0 28))))) (R (R (B (H 4 0 2 0 16) (B
          (H 4 0 3 0 27) (H 7 4 3 0 31)))))))) (H 7 0 2 2 11)))))))))) (B (R (R (B (H 4 0 0 1 4) (R (R (B (H 5 0 2 0 8) (H 4 3 4 0 17))))))) (B
          (R (R (B (H 4 0 0 1 5) (B (R (R (B (H 4 0 0 0 9) (B (H 4 0 0 0 32) (B (H 3 0 0 0 26) (H 5 4 0 0 33)))))) (B (R (R (B (H 4 0 0 0 11)
          (B (H 5 0 0 0 22) (B (H 4 0 0 0 43) (H 6 3 0 0 31)))))) (B (R (R (B (H 4 0 0 0 13) (B (H 4 0 0 0 32) (B (H 4 0 0 0 41)
          (H 6 3 0 0 35)))))) (R (R (B (H 4 0 2 0 15) (B (H 4 0 6 0 46) (H 7 3 4 0 34))))))))))) (R (R (B (H 4 0 1 1 6) (H 7 2 2 2 13))))))))))
        decide +kernel
      have d3 : start 2 2 1 3 := by
        apply certified 2 2 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 1 4 := by
        apply certified 2 2 1 4
          (B (S (B (H 2 0 0 0 2) (H 3 0 0 0 2))) (B (S (B (H 4 0 0 0 3) (B (H 2 0 0 0 4) (B (H 3 0 0 0 5) (B (H 3 0 0 0 6) (H 7 0 0 0 6))))))
          (B (S (B (H 4 0 0 0 4) (B (R (R (B (H 3 0 0 0 6) (H 4 0 0 0 6)))) (B (H 2 0 0 0 6) (B (H 3 0 0 0 7) (B (R (R (B (H 2 0 0 0 9)
          (H 4 0 0 0 9)))) (B (H 3 0 0 0 9) (B (R (R (B (H 2 0 0 0 11) (H 5 0 0 0 11)))) (B (R (R (B (H 2 0 0 0 12) (B (H 3 0 0 0 14)
          (H 5 0 0 0 13))))) (B (R (R (B (H 2 0 0 0 13) (B (H 3 0 0 0 15) (B (H 3 0 0 0 31) (B (H 3 0 0 0 18) (B (H 4 0 0 0 18) (B
          (H 4 0 0 0 32) (B (H 4 0 0 0 24) (H 7 0 0 0 19)))))))))) (B (R (R (B (H 2 0 0 0 14) (B (H 3 0 0 0 16) (H 6 0 0 0 15))))) (B (R (R (B
          (H 2 0 0 0 15) (H 5 0 0 0 15)))) (R (R (B (H 2 0 1 0 16) (B (H 3 0 1 0 18) (B (H 3 0 2 0 37) (B (H 3 0 1 0 21)
          (H 6 0 1 0 19))))))))))))))))))) (S (B (H 4 0 1 0 5) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 2 1 5 := by
        apply certified 2 2 1 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 2 1 6 := by
        apply certified 2 2 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 1 8 := by
        apply certified 2 2 1 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 1 9 := by
        apply certified 2 2 1 9
          (B (S (B (R (R (B (H 5 0 0 0 3) (H 2 0 0 0 3)))) (H 7 0 0 0 2))) (B (S (B (H 2 0 0 0 3) (B (H 2 0 0 0 4) (R (R (B (H 2 0 1 0 7) (B
          (H 6 0 6 0 42) (B (H 3 0 1 0 8) (B (S (B (H 2 0 0 0 10) (B (H 3 0 0 0 6) (H 5 1 0 0 13)))) (H 3 0 1 0 9)))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 2 2 d := by
      have d1 : start 2 2 2 1 := by
        apply certified 2 2 2 1
          (D (R (D (R (S (D (B (R (R (B (R (R (B (H 5 0 0 0 4) (H 4 3 0 0 15)))) (R (R (B (S (B (H 3 0 0 0 10) (B (H 4 0 0 0 4)
          (H 4 2 0 0 13)))) (B (H 3 0 4 0 13) (H 5 3 7 0 26)))))))) (B (R (R (B (H 6 0 0 0 5) (B (H 3 0 0 0 5) (B (H 6 0 0 0 7) (B
          (H 4 0 0 0 8) (B (H 6 0 0 0 12) (B (H 6 0 0 0 12) (B (H 7 0 0 0 15) (H 7 0 0 0 10)))))))))) (R (R (B (H 6 0 2 0 7) (R (R (B (S (B
          (H 3 0 0 2 7) (B (H 6 0 0 11 47) (H 6 7 0 12 59)))) (B (H 4 0 6 10 40) (B (R (R (B (H 4 0 0 2 19) (H 4 8 0 4 40)))) (B (S (B
          (H 3 0 0 2 7) (B (R (R (B (H 4 0 0 0 17) (H 4 6 0 0 31)))) (H 7 10 0 17 98)))) (H 7 5 11 18 86)))))))))))) (S (R (D (B (S (B (R (R (B
          (H 3 0 0 0 5) (H 6 2 0 0 7)))) (B (H 3 0 0 2 5) (H 7 12 0 19 59)))) (S (B (R (R (B (R (R (B (H 3 0 0 0 7) (B (H 4 0 0 0 36)
          (H 4 6 0 0 29))))) (B (H 4 0 0 13 41) (H 4 7 0 10 39))))) (B (S (B (H 5 0 0 12 46) (H 5 16 0 12 62))) (B (H 4 0 5 4 16) (B (S (B
          (H 4 0 0 6 30) (H 4 9 0 7 42))) (H 7 11 24 18 100))))))) (S (R (D (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 6 2 0 0 9)))) (B
          (H 3 0 0 2 9) (H 4 8 0 6 34))))) (R (R (B (H 6 0 4 2 11) (B (H 3 0 4 2 13) (B (H 4 0 13 7 52) (R (R (B (H 4 0 10 14 66)
          (H 6 9 12 17 89)))))))))) (S (R (D (S (B (S (B (R (R (B (H 3 0 0 0 9) (H 6 4 0 0 13)))) (B (H 3 0 0 4 13) (B (H 4 0 0 13 57) (R (R (B
          (H 4 0 12 0 58) (H 6 18 21 0 117)))))))) (B (S (B (H 3 0 0 4 11) (H 4 17 0 14 56))) (B (S (B (H 4 0 0 16 56) (B (H 6 0 0 18 84)
          (H 6 21 0 18 105)))) (B (S (B (H 4 0 0 16 68) (H 5 24 0 20 109))) (H 7 24 37 31 154)))))) (S (B (R (R (B (H 3 0 0 2 11)
          (H 6 4 0 2 15)))) (B (H 3 0 2 4 15) (B (H 4 0 6 13 63) (R (R (B (H 4 0 12 5 63) (H 6 18 21 8 125)))))))))))))))))))) (R (R (D (R (D
          (R (R (D (B (S (B (R (R (B (H 3 0 0 0 10) (H 3 2 0 0 9)))) (R (R (B (S (B (H 3 0 0 0 8) (H 4 6 0 0 23))) (H 6 0 0 0 5)))))) (S (B (R
          (R (B (R (R (B (H 5 0 0 0 42) (H 6 28 0 0 76)))) (B (H 4 0 0 7 14) (B (H 4 0 0 17 38) (B (R (R (B (H 4 0 0 0 16) (B (H 4 0 0 0 52)
          (H 6 23 0 0 104))))) (H 7 0 0 5 11))))))) (B (R (R (B (H 4 0 0 7 15) (B (H 4 0 0 17 41) (H 7 0 0 5 11))))) (H 7 0 5 0 11))))) (S (R
          (D (D (S (B (S (B (R (R (B (H 3 0 0 0 7) (H 4 8 0 0 21)))) (B (R (R (B (H 5 0 0 0 37) (H 6 28 0 0 94)))) (B (H 4 0 0 7 25) (B
          (H 4 0 0 13 61) (H 6 19 0 18 101)))))) (B (S (B (R (R (B (H 4 0 0 0 8) (H 6 28 0 0 71)))) (B (H 4 0 0 7 19) (B (H 4 0 0 13 50)
          (H 6 19 0 18 86))))) (B (S (B (H 4 0 0 7 13) (B (H 4 0 0 17 49) (H 7 5 0 5 21)))) (B (S (B (H 4 0 0 17 35) (H 6 6 0 6 19))) (B (R (R
          (B (H 4 0 0 7 15) (B (H 6 0 0 22 68) (B (H 4 0 0 20 80) (H 6 18 0 19 95)))))) (B (R (R (B (R (R (B (H 4 0 0 0 18) (B (H 4 0 0 0 48)
          (H 6 12 0 0 53))))) (B (H 4 0 0 7 23) (B (H 4 0 0 16 68) (H 6 23 0 25 129)))))) (H 7 0 5 5 11)))))))) (R (R (B (R (R (B
          (H 5 0 0 21 53) (B (H 5 0 0 13 51) (B (H 4 0 0 6 31) (H 7 41 0 30 197)))))) (B (R (R (B (H 4 0 0 7 28) (B (H 5 0 0 20 102) (B
          (H 4 0 0 6 38) (H 6 24 0 18 140)))))) (B (R (R (B (H 4 0 0 7 36) (B (H 5 0 0 21 132) (H 5 10 0 8 61))))) (R (R (B (H 4 0 8 7 44)
          (H 7 5 5 5 36)))))))))) (D (R (R (B (S (B (R (R (B (H 3 0 0 0 10) (B (H 4 0 0 0 27) (H 4 10 0 0 44))))) (B (R (R (B (H 4 0 0 0 33) (B
          (H 5 0 0 0 54) (H 6 12 0 0 73))))) (B (R (R (B (H 4 0 0 0 77) (B (H 5 0 0 0 72) (H 7 17 0 0 133))))) (R (R (B (H 4 0 23 0 100) (B
          (H 5 0 18 0 90) (H 7 17 29 0 162))))))))) (S (B (R (R (B (R (R (B (H 4 0 0 0 40) (H 4 12 0 0 48)))) (H 4 10 0 12 46)))) (S (B
          (H 5 0 21 12 65) (B (H 5 0 14 8 53) (H 6 19 27 16 121))))))))) (B (R (R (B (R (R (B (H 3 0 0 0 13) (B (H 4 0 0 0 39)
          (H 6 27 0 0 102))))) (B (H 6 0 0 18 45) (H 6 25 0 35 111))))) (B (R (R (B (R (R (B (H 3 0 0 0 16) (B (H 4 0 0 0 45)
          (H 6 27 0 0 113))))) (B (H 7 0 0 10 31) (B (H 4 0 0 23 83) (B (H 5 0 0 18 78) (H 7 26 0 37 184))))))) (B (R (R (B (R (R (B
          (H 3 0 0 0 19) (B (H 4 0 0 0 51) (H 6 27 0 0 124))))) (B (H 7 0 0 10 36) (B (H 5 0 0 14 57) (B (H 4 0 0 23 109) (B (H 5 0 0 18 98)
          (H 7 31 0 43 266)))))))) (R (R (B (R (R (B (H 3 0 0 3 22) (B (H 4 0 0 6 57) (H 6 26 0 11 132))))) (B (H 7 0 5 10 41) (B
          (H 5 0 6 14 63) (B (H 6 0 12 28 145) (B (H 7 0 15 37 215) (H 7 26 15 37 241)))))))))))))))))) (R (S (D (B (S (B (R (R (B
          (H 4 0 0 0 4) (B (H 4 0 0 0 11) (H 5 3 0 0 21))))) (H 6 0 0 0 5))) (R (R (B (R (R (B (R (R (B (H 5 0 0 0 47) (H 6 6 0 0 18)))) (B
          (H 4 0 0 7 16) (H 7 0 0 5 11))))) (R (R (B (R (R (B (H 6 0 0 5 58) (H 5 24 0 4 74)))) (H 7 0 0 5 11)))))))) (R (S (D (R (R (B (R (R
          (B (R (R (B (H 4 0 0 0 15) (H 4 9 0 0 23)))) (H 4 8 0 9 22)))) (S (B (S (B (R (R (B (H 4 0 0 0 21) (B (H 4 0 0 0 42)
          (H 4 12 0 0 50))))) (R (R (B (H 4 0 6 0 27) (B (H 4 0 7 0 45) (H 6 21 12 0 97))))))) (B (R (D (B (S (B (H 4 0 0 0 44)
          (H 4 12 0 0 52))) (B (S (B (H 5 0 0 0 62) (H 7 15 0 0 90))) (S (B (H 5 0 20 0 82) (H 7 15 24 0 114))))) (B (S (B (H 4 0 0 0 47)
          (H 4 26 0 0 89))) (S (B (H 4 0 7 0 54) (H 6 29 11 0 111)))))) (B (R (D (B (H 4 0 12 0 54) (H 7 21 13 0 80)) (S (B (S (B
          (H 5 0 0 0 64) (B (H 4 0 0 0 92) (H 6 11 0 0 114)))) (H 7 55 19 0 227))))) (B (H 6 0 12 20 113) (B (H 7 0 15 26 175)
          (H 7 30 15 26 205)))))))))) (R (R (B (R (R (B (H 4 0 0 2 22) (H 4 9 0 1 24)))) (B (R (R (B (H 4 0 0 2 28) (B (H 4 0 0 2 46)
          (H 4 14 0 2 56))))) (R (R (B (H 6 0 18 6 88) (B (H 4 0 7 2 49) (B (S (B (H 5 0 0 2 66) (B (H 4 0 0 3 95) (H 6 11 0 3 117))))
          (H 7 42 19 6 220)))))))))))))))))) (S (R (D (R (S (D (D (B (R (R (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 9) (B (H 4 0 0 0 8)
          (H 7 12 0 0 76)))))) (R (R (B (H 4 0 13 0 35) (B (H 4 0 4 0 13) (B (H 4 0 5 0 17) (B (H 4 0 11 0 43) (B (S (B (H 5 0 0 0 32)
          (H 6 14 0 0 74))) (H 7 11 24 0 117))))))))))) (S (B (H 4 0 22 13 44) (B (H 7 0 43 25 94) (B (H 4 0 22 13 55) (B (S (B (H 5 0 0 7 30)
          (H 7 37 0 22 138))) (B (S (B (H 5 0 0 7 32) (B (H 7 0 0 22 150) (H 7 37 0 22 187)))) (H 7 11 41 24 134)))))))) (S (B (S (B
          (H 4 0 0 6 18) (H 4 13 0 10 44))) (B (H 7 0 5 5 21) (B (H 4 0 6 5 30) (H 7 41 30 24 191)))))) (D (R (R (B (S (B (R (R (B
          (H 4 0 0 0 22) (B (H 4 0 0 0 38) (H 4 10 0 0 42))))) (B (R (R (B (H 4 0 0 0 39) (H 5 16 0 0 77)))) (B (R (R (B (H 4 0 0 0 74) (B
          (H 5 0 0 0 70) (H 6 12 0 0 91))))) (B (R (R (B (H 4 0 0 0 97) (B (H 5 0 0 0 88) (H 7 22 0 0 202))))) (R (R (B (H 4 0 23 0 120) (B
          (H 5 0 18 0 106) (H 7 22 37 0 239)))))))))) (B (S (B (H 5 0 0 21 58) (R (R (B (H 5 0 18 0 50) (B (H 5 0 24 0 79) (B (H 6 0 15 0 59)
          (H 6 15 26 0 116)))))))) (B (S (B (H 4 0 0 10 38) (R (R (B (H 5 0 24 0 76) (B (H 6 0 32 0 120) (H 6 15 26 0 113))))))) (S (B
          (H 4 0 8 10 46) (S (B (R (R (B (H 6 0 0 32 116) (H 6 15 0 26 110)))) (H 6 12 26 15 107)))))))))) (S (B (R (R (B (H 6 0 0 3 13) (B
          (H 4 0 0 7 37) (H 6 7 0 6 39))))) (B (H 5 0 5 5 31) (B (H 5 0 6 6 51) (H 7 10 5 5 51))))))))) (D (B (R (R (B (R (R (B (H 3 0 0 0 7)
          (B (H 5 0 0 0 37) (H 4 8 0 0 36))))) (B (R (R (B (H 4 0 0 0 28) (B (H 4 0 0 0 35) (H 5 9 0 0 49))))) (R (R (B (H 4 0 6 0 30) (B
          (H 4 0 7 0 42) (B (H 5 0 9 0 61) (H 7 8 7 0 59)))))))))) (S (B (H 7 0 8 4 21) (B (H 6 0 6 3 19) (B (R (R (B (H 5 0 0 16 60)
          (H 7 5 0 10 41)))) (H 7 5 10 5 41)))))) (R (R (B (R (R (B (H 3 0 0 2 9) (B (H 4 0 0 5 38) (H 6 26 0 10 100))))) (B (R (R (B
          (H 4 0 0 6 38) (H 5 12 0 5 42)))) (R (R (B (H 4 0 6 5 35) (B (H 4 0 7 5 52) (H 6 24 13 9 118)))))))))))))))))) (S (R (D (R (S (D (R
          (R (B (S (B (R (R (B (H 4 0 0 0 8) (H 4 3 0 0 19)))) (B (R (R (B (H 3 0 0 0 7) (B (H 4 0 0 0 9) (H 6 5 0 0 50))))) (R (R (B
          (H 3 0 4 0 15) (B (H 4 0 3 0 12) (B (H 4 0 4 0 17) (B (H 3 0 3 0 13) (H 6 0 3 0 13)))))))))) (S (B (H 4 0 7 3 23) (B (R (R (B
          (H 3 0 0 2 9) (H 6 5 0 11 56)))) (R (R (B (R (R (B (H 4 0 0 10 42) (B (H 4 0 0 5 26) (H 7 11 0 17 93))))) (B (H 5 0 12 8 54) (B
          (H 4 0 4 3 19) (H 7 5 18 12 89)))))))))))) (R (R (D (R (D (R (R (B (S (B (R (R (B (H 3 0 0 0 15) (H 6 4 0 0 15)))) (R (R (B (S (B
          (H 3 0 0 0 11) (H 4 10 0 0 35))) (H 6 3 6 0 19)))))) (B (S (B (R (R (B (H 3 0 0 0 21) (H 6 4 0 0 21)))) (B (H 4 0 0 6 36) (R (R (B
          (H 4 0 17 0 70) (H 7 7 13 0 63))))))) (B (S (B (H 6 0 0 15 76) (R (R (B (H 4 0 14 0 55) (B (S (B (H 4 0 0 0 52) (H 5 12 0 0 68)))
          (H 7 18 31 0 156))))))) (S (B (H 6 0 21 15 97) (R (R (B (H 4 0 14 11 66) (H 7 18 31 25 163))))))))))) (R (R (B (R (R (B
          (H 4 0 0 6 23) (B (H 3 0 0 2 13) (H 4 10 0 5 40))))) (B (S (B (R (R (B (H 4 0 0 0 24) (H 4 12 0 0 44)))) (B (H 4 0 0 17 51) (R (R (B
          (H 4 0 4 0 32) (B (H 3 0 2 0 21) (H 6 22 10 0 121)))))))) (R (R (B (H 5 0 10 6 44) (B (H 3 0 4 2 21) (B (H 4 0 11 6 73)
          (H 6 17 14 8 111)))))))))))) (B (R (R (B (H 6 0 0 4 9) (H 4 4 0 6 17)))) (B (H 4 0 14 10 36) (B (R (R (B (H 6 0 0 4 13)
          (H 4 8 0 12 44)))) (B (S (B (R (R (B (H 4 0 0 0 25) (H 4 6 0 0 38)))) (B (R (R (B (H 5 0 0 0 44) (B (H 3 0 0 0 21)
          (H 7 17 0 0 139))))) (B (R (R (B (H 4 0 0 0 68) (H 4 7 0 0 64)))) (R (R (B (H 5 0 10 0 64) (H 7 16 23 0 164)))))))) (S (B (R (R (B
          (H 4 0 0 3 28) (H 4 6 0 4 42)))) (H 7 25 12 18 124))))))))))))) (R (S (D (B (S (B (H 4 0 0 2 8) (H 4 7 0 4 27))) (B (S (B
          (H 5 0 0 5 40) (H 4 6 0 4 38))) (S (B (H 6 0 20 6 68) (B (H 4 0 14 4 54) (B (R (R (B (H 5 0 0 11 47) (B (H 4 0 0 8 38)
          (H 4 4 0 12 60))))) (B (S (B (R (R (B (H 4 0 0 0 48) (B (H 4 0 0 0 44) (B (H 5 0 0 0 56) (B (H 4 0 0 0 56) (B (H 4 0 0 0 56) (B
          (H 5 0 0 0 68) (H 7 4 0 0 79))))))))) (B (H 4 0 0 4 72) (B (H 7 0 0 7 165) (H 7 24 0 7 189))))) (H 7 12 25 7 131)))))))) (R (S (D (B
          (R (R (B (R (R (B (H 3 0 0 0 15) (B (H 4 0 0 0 28) (H 5 10 0 0 41))))) (B (H 4 0 0 6 16) (H 6 3 0 6 19))))) (B (R (R (B
          (H 6 0 0 6 21) (B (R (R (B (H 4 0 0 0 30) (H 4 9 0 0 45)))) (B (H 4 0 0 6 28) (B (H 5 0 0 10 51) (R (R (B (H 4 0 4 0 42)
          (H 7 12 7 0 81)))))))))) (R (R (B (H 6 0 8 6 29) (B (H 4 0 16 12 64) (R (R (B (R (R (B (H 5 0 0 6 62) (R (R (B (H 6 0 22 0 118)
          (H 7 6 15 0 87))))))) (B (H 5 0 6 15 76) (B (H 7 0 6 15 87) (H 7 11 6 15 98)))))))))))) (S (R (D (S (B (S (B (R (R (B (H 3 0 0 0 21)
          (H 6 8 0 0 23)))) (R (R (B (H 4 0 8 0 28) (B (H 6 0 18 0 93) (H 6 15 10 0 66))))))) (B (S (B (R (R (B (H 4 0 0 0 27)
          (H 5 15 0 0 47)))) (R (R (B (H 5 0 11 0 47) (H 5 14 9 0 53)))))) (R (R (B (R (R (B (H 4 0 0 4 28) (H 6 6 0 4 31)))) (B (H 4 0 5 8 44)
          (H 7 15 6 10 69)))))))) (B (R (R (B (R (R (B (H 3 0 0 0 24) (H 7 10 0 0 40)))) (B (H 4 0 0 6 28) (H 4 13 0 9 53))))) (B (S (B (R (R
          (B (H 3 0 0 0 27) (H 6 8 0 0 27)))) (B (R (R (B (H 4 0 0 0 33) (B (H 4 0 0 0 50) (H 4 16 0 0 80))))) (R (R (B (H 4 0 8 0 44) (B
          (H 4 0 9 0 63) (H 4 12 8 0 68)))))))) (S (B (R (R (B (H 3 0 0 3 30) (H 6 8 0 2 29)))) (B (R (R (B (H 4 0 0 3 36) (B (H 4 0 0 4 72)
          (H 4 16 0 4 84))))) (R (R (B (H 4 0 9 4 54) (B (H 4 0 8 3 59) (H 7 15 10 4 89)))))))))))))))))))))))
        decide +kernel
      have d2 : start 2 2 2 2 := by
        apply certified 2 2 2 2
          (D (R (D (R (S (D (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 4 3 0 0 15)))) (B (R (R (B (H 3 0 0 0 6) (H 5 0 0 0 5)))) (H 7 0 0 0 3)))))
          (B (H 7 0 0 0 2) (B (R (R (B (R (R (B (H 4 0 0 0 20) (B (H 3 0 0 0 17) (B (H 4 0 0 0 16) (B (H 3 0 0 0 13) (H 3 1 0 0 20))))))) (B
          (H 4 0 0 0 8) (B (H 4 0 0 0 10) (B (H 7 0 0 0 10) (B (H 4 0 0 0 11) (B (H 5 0 0 0 13) (B (H 5 0 0 0 16) (B (H 5 0 0 0 14) (B
          (H 7 0 0 0 22) (B (H 6 0 0 0 17) (H 7 1 0 0 28))))))))))))) (S (B (R (R (B (H 4 0 0 6 26) (H 3 2 0 4 19)))) (B (H 4 0 10 6 44) (B (R
          (R (B (H 3 0 0 5 23) (H 4 4 0 8 40)))) (B (R (R (B (H 6 0 0 3 15) (B (H 4 0 0 2 10) (B (H 4 0 0 6 32) (H 7 10 0 17 115))))))
          (H 7 5 18 11 93))))))))) (S (R (D (B (S (B (R (R (B (H 3 0 0 0 9) (H 5 3 0 0 10)))) (B (H 3 0 0 3 8) (H 7 12 0 19 59)))) (S (B (R (R
          (B (R (R (B (H 4 0 0 0 8) (H 4 4 0 0 16)))) (B (H 4 0 0 13 41) (B (H 5 0 0 10 40) (H 5 7 0 10 47)))))) (B (H 3 0 4 3 12) (B (S (B
          (H 4 0 0 6 27) (H 6 20 0 15 86))) (R (R (B (R (R (B (R (R (B (H 4 0 0 0 11) (H 4 3 0 0 33)))) (R (R (B (H 4 0 3 0 14)
          (H 7 11 24 0 124))))))) (H 7 18 11 24 107))))))))) (B (S (B (R (R (B (H 3 0 0 0 15) (H 3 5 0 0 19)))) (B (H 4 0 0 2 10) (B
          (H 4 0 0 4 24) (B (H 4 0 0 3 20) (H 6 6 0 5 40)))))) (S (B (R (R (B (H 4 0 0 3 13) (H 3 5 0 4 23)))) (B (H 4 0 2 2 12) (B
          (H 4 0 4 4 28) (B (R (R (B (R (R (B (H 4 0 0 0 43) (H 5 5 0 0 49)))) (B (H 4 0 0 6 64) (H 7 4 0 4 44))))) (H 7 4 3 3 29)))))))))))))
          (R (R (D (S (R (D (D (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 7 0 0 0 3)))) (H 7 0 0 0 3)))) (B (H 7 0 0 0 2) (R (R (B (H 4 0 10 2 28)
          (B (R (R (B (H 4 0 0 16 46) (H 6 2 0 11 35)))) (B (H 5 0 11 2 34) (R (R (B (H 5 0 1 7 23) (B (H 6 0 1 8 28) (B (H 5 0 1 9 32) (B
          (H 4 0 2 14 54) (H 6 2 2 12 48)))))))))))))) (R (R (B (S (B (H 4 0 0 22 31) (H 4 8 0 10 24))) (B (R (R (B (H 3 0 0 5 11) (B
          (H 5 0 0 4 14) (H 7 41 0 30 143))))) (B (R (R (B (H 3 0 0 5 12) (B (H 5 0 0 9 32) (H 5 11 0 9 43))))) (R (R (B (H 3 0 1 5 13) (B
          (H 5 0 4 19 74) (B (H 5 0 2 11 57) (H 6 12 2 10 62)))))))))))) (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 5 21 0 0 53)))) (R (R (B
          (H 7 0 0 0 2) (B (H 4 0 2 0 26) (H 5 7 1 0 29)))))))) (B (R (R (B (R (R (B (H 3 0 0 0 10) (H 4 12 0 0 40)))) (R (R (B (H 5 0 2 0 27)
          (H 6 7 1 0 27))))))) (R (R (B (R (R (B (H 3 0 0 3 13) (B (H 4 0 0 3 17) (H 4 8 0 6 42))))) (B (R (R (B (H 4 0 0 3 15) (B
          (H 4 0 0 6 38) (B (R (R (B (H 5 0 0 0 31) (H 6 12 0 0 102)))) (H 7 5 0 4 33)))))) (S (B (S (B (R (R (B (H 5 0 0 0 16) (B
          (H 4 0 0 0 40) (H 7 5 0 0 29))))) (B (R (R (B (H 4 0 0 0 29) (B (H 4 0 0 0 42) (H 5 4 0 0 25))))) (B (R (R (B (H 4 0 0 0 18)
          (H 5 5 0 0 26)))) (R (R (B (H 4 0 1 0 19) (B (H 4 0 2 0 46) (H 7 8 1 0 49))))))))) (S (B (R (R (B (H 4 0 0 3 19) (B (H 4 0 0 6 46)
          (H 7 5 0 4 33))))) (B (R (R (B (H 4 0 0 6 35) (H 7 5 0 4 29)))) (R (R (B (H 4 0 1 6 36) (B (H 4 0 2 6 50)
          (H 7 12 2 9 80))))))))))))))))))) (S (R (D (R (S (D (D (B (R (R (B (H 7 0 0 0 2) (B (R (R (B (H 4 0 0 0 25) (B (H 3 0 0 0 13) (B
          (H 4 0 0 0 11) (B (H 4 0 0 0 50) (B (H 5 0 0 0 16) (H 6 2 0 0 32)))))))) (R (R (B (H 4 0 3 0 13) (B (H 3 0 4 0 17) (B (H 4 0 3 0 14)
          (B (H 7 0 22 0 108) (B (H 6 0 8 0 41) (H 7 11 24 0 141)))))))))))) (B (R (R (B (R (R (B (H 3 0 0 0 14) (B (H 4 0 0 0 34) (B
          (H 4 0 0 0 48) (B (H 4 0 0 0 59) (H 5 2 0 0 34))))))) (R (R (B (H 3 0 4 0 18) (B (H 4 0 9 0 43) (B (H 4 0 13 0 68) (B (H 5 0 10 0 54)
          (B (H 5 0 13 0 78) (H 7 11 24 0 158))))))))))) (S (B (H 4 0 22 13 66) (B (H 7 0 43 25 137) (B (H 4 0 22 13 77) (B (H 7 0 37 22 138)
          (B (R (R (B (H 5 0 0 8 34) (H 6 14 0 23 106)))) (H 7 11 41 24 175))))))))) (S (B (R (R (B (R (R (B (H 4 0 0 0 19) (B (H 4 0 0 0 14)
          (H 5 18 0 0 79))))) (B (H 5 0 0 21 65) (H 5 14 0 18 71))))) (B (H 3 0 5 4 19) (B (H 5 0 6 5 32) (H 7 41 30 24 191)))))) (R (R (B (S
          (B (R (R (B (H 4 0 0 0 12) (B (H 4 0 0 0 26) (B (H 4 0 0 0 17) (H 5 10 0 0 53)))))) (B (R (R (B (H 4 0 0 0 16) (H 4 12 0 0 46)))) (R
          (R (B (H 4 0 4 0 20) (B (H 4 0 6 0 38) (B (H 4 0 3 0 23) (H 6 17 12 0 111))))))))) (S (B (S (B (H 5 0 0 21 58) (B (H 5 0 0 20 71)
          (H 6 18 0 23 100)))) (R (R (B (H 7 0 4 4 20) (B (H 6 0 6 7 41) (B (H 4 0 3 3 23) (B (H 7 0 6 6 52) (H 7 12 9 10 95))))))))))))))) (R
          (R (B (S (B (R (R (B (H 4 0 0 0 12) (B (H 4 0 0 0 26) (H 4 4 0 0 20))))) (R (R (B (H 4 0 2 0 11) (B (H 6 0 2 0 14) (B (S (B
          (H 5 0 0 0 62) (H 6 10 0 0 91))) (H 7 4 3 0 26)))))))) (B (R (R (B (H 4 0 0 4 20) (B (H 6 0 0 12 87) (H 7 4 0 3 23))))) (R (R (B
          (H 6 0 18 12 82) (H 7 4 4 3 23)))))))))))))))) (S (R (D (R (S (D (R (R (B (S (B (H 7 0 0 0 2) (B (H 6 0 0 0 5) (H 7 2 0 0 8)))) (S (B
          (H 4 0 1 0 5) (B (H 6 0 1 0 6) (R (R (B (R (R (B (H 4 0 0 6 27) (B (H 6 0 0 15 72) (R (R (B (S (B (H 4 0 0 0 22) (H 5 6 0 0 59)))
          (H 7 4 3 0 29)))))))) (B (H 3 0 3 2 14) (B (H 6 0 15 10 71) (H 7 0 3 2 14)))))))))))) (R (R (B (R (R (B (H 7 0 0 2 7)
          (H 7 2 0 2 8)))) (S (B (S (B (R (R (B (H 3 0 0 0 15) (H 3 4 0 0 17)))) (B (H 4 0 0 10 36) (B (R (R (B (H 3 0 0 0 21)
          (H 4 8 0 0 44)))) (R (R (B (H 3 0 3 0 24) (B (H 4 0 2 0 18) (B (H 6 0 4 0 44) (B (S (B (H 4 0 0 0 60) (B (H 4 0 0 0 34)
          (H 5 4 0 0 59)))) (H 7 4 3 0 38))))))))))) (H 7 3 2 3 14))))))))) (R (R (B (R (R (B (H 3 0 0 2 8) (H 4 1 0 1 6)))) (B (H 6 0 1 1 6)
          (R (R (B (R (R (B (H 5 0 0 2 10) (H 4 1 0 2 11)))) (H 7 2 3 2 16))))))))))))
        decide +kernel
      have d3 : start 2 2 2 3 := by
        apply certified 2 2 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 2 4 := by
        apply certified 2 2 2 4
          (B (H 2 0 0 0 1) (B (H 7 0 0 0 2) (B (S (B (H 2 0 0 0 4) (B (H 4 0 0 0 5) (B (H 7 0 0 0 6) (B (R (R (B (H 2 0 0 0 8) (B
          (H 3 0 0 0 12) (B (H 3 0 0 0 21) (H 6 0 0 0 10)))))) (H 6 0 0 0 7)))))) (S (B (H 2 0 1 0 5) (B (H 4 0 1 0 6) (B (S (B (R (R (B
          (H 4 0 0 0 8) (H 3 0 0 0 8)))) (B (R (R (B (H 2 0 0 0 9) (B (H 4 0 0 0 17) (B (H 3 0 0 0 13) (B (H 3 0 0 0 22) (B (H 4 0 0 0 20) (B
          (H 4 0 0 0 22) (H 7 5 0 0 89))))))))) (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 12) (B (H 4 0 0 0 17) (B (H 3 0 0 0 15)
          (H 6 0 0 0 13))))))) (R (R (B (H 2 0 1 0 11) (B (H 3 0 2 0 20) (B (H 4 0 2 0 19) (H 7 0 1 0 13)))))))))) (H 7 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 2 2 5 := by
        apply certified 2 2 2 5
          (B (S (B (R (R (B (H 4 0 0 0 6) (H 3 2 0 0 10)))) (R (R (B (S (B (H 4 0 0 0 7) (B (H 4 0 0 0 8) (H 4 1 0 0 9)))) (B (H 3 0 1 0 5)
          (H 3 0 1 0 5))))))) (B (S (B (R (R (B (H 4 0 0 0 6) (H 4 3 0 0 19)))) (B (R (R (B (H 3 0 0 0 8) (H 6 0 0 0 5)))) (B (H 6 0 0 0 5)
          (H 6 0 0 0 5))))) (B (S (B (R (R (B (H 3 0 0 0 7) (H 4 3 0 0 23)))) (B (R (R (B (H 3 0 0 0 15) (H 6 0 0 0 6)))) (B (H 6 0 0 0 6)
          (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 2 2 6 := by
        apply certified 2 2 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 2 8 := by
        apply certified 2 2 2 8
          (B (S (B (R (R (B (H 3 0 0 0 5) (H 3 2 0 0 10)))) (H 2 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 2 9 := by
        apply certified 2 2 2 9
          (B (S (B (H 7 0 0 0 2) (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 4)))) (H 4 0 0 0 3)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 2 3 d := by
      have d1 : start 2 2 3 1 := by
        apply certified 2 2 3 1
          (S (D (R (D (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 4 3 0 0 15)))) (H 6 2 0 0 4)))) (H 3 2 0 2 4)) (B (S (B (R (R (B (H 2 0 0 0 6)
          (H 4 3 0 0 9)))) (H 6 2 0 2 6))) (H 3 2 2 2 6)))) (H 3 0 2 0 2)))
        decide +kernel
      have d2 : start 2 2 3 2 := by
        apply certified 2 2 3 2
          (B (H 4 0 0 0 1) (S (B (H 3 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 2 3 3 := by
        apply certified 2 2 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 3 4 := by
        apply certified 2 2 3 4
          (B (S (B (H 2 0 0 0 2) (B (H 2 0 0 0 3) (B (R (R (B (H 3 0 0 0 9) (B (H 2 0 0 0 6) (B (H 2 0 0 0 8) (H 5 0 0 0 7)))))) (B
          (H 7 0 0 0 5) (B (H 7 0 0 0 6) (R (R (B (H 3 0 1 0 11) (B (H 2 0 1 0 9) (B (H 4 0 1 0 12) (B (H 5 0 2 0 19) (B (S (B (H 3 0 0 0 14)
          (B (H 4 0 0 0 28) (H 4 2 0 0 20)))) (B (S (B (H 2 0 0 0 14) (H 5 1 0 0 15))) (H 7 0 1 0 13))))))))))))))) (B (S (B (R (R (B
          (H 2 0 0 0 6) (H 3 2 0 0 13)))) (H 4 0 0 0 3))) (S (B (R (R (B (H 2 0 0 1 5) (H 3 2 0 3 16)))) (B (H 3 0 1 0 5) (H 4 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 2 3 5 := by
        apply certified 2 2 3 5
          (B (H 3 0 0 0 1) (B (S (B (R (R (B (H 2 0 0 0 6) (H 3 2 0 0 13)))) (B (H 3 0 0 0 4) (H 3 0 0 0 4)))) (S (B (H 5 0 1 0 4)
          (H 5 0 1 0 4)))))
        decide +kernel
      have d6 : start 2 2 3 6 := by
        apply certified 2 2 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 3 8 := by
        apply certified 2 2 3 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 3 9 := by
        apply certified 2 2 3 9
          (B (H 7 0 0 0 1) (B (S (B (H 6 0 0 0 3) (B (R (R (B (H 4 0 0 0 8) (B (H 5 0 0 0 8) (B (H 2 0 0 0 7) (H 3 1 0 0 15)))))) (R (R (B (S
          (B (H 3 0 0 0 12) (H 3 1 0 0 8))) (B (H 6 0 6 0 42) (B (H 2 0 1 0 8) (B (S (B (H 2 0 0 0 10) (B (H 3 0 0 0 12) (B (H 3 0 0 0 24)
          (H 3 2 0 0 18))))) (H 3 0 1 0 9)))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 2 4 d := by
      have d1 : start 2 2 4 1 := by
        apply certified 2 2 4 1
          (R (D (B (R (R (B (R (R (B (H 4 0 0 0 4) (H 3 0 0 0 3)))) (H 3 1 0 0 3)))) (B (R (S (D (B (H 4 0 0 0 2) (B (H 5 0 0 0 5) (B
          (H 7 0 0 0 6) (H 4 6 2 0 32)))) (B (S (B (H 3 0 0 0 8) (B (H 4 0 0 0 23) (H 3 3 0 0 17)))) (B (H 4 0 2 0 7) (S (B (H 3 0 3 0 21)
          (H 7 2 2 0 14)))))))) (S (B (H 3 0 4 3 16) (B (R (R (B (H 3 0 0 2 9) (H 4 4 0 6 29)))) (H 6 5 10 6 48)))))) (D (R (R (B (H 4 0 0 0 2)
          (S (B (S (B (R (R (B (H 2 0 0 0 7) (B (H 4 0 0 0 5) (H 3 2 0 0 13))))) (R (R (B (H 2 0 2 0 9) (B (H 3 0 3 0 18) (B (H 7 0 7 0 65)
          (H 7 12 7 0 76)))))))) (B (H 4 0 4 6 28) (R (R (B (S (B (R (R (B (H 3 0 0 0 12) (H 7 7 0 0 75)))) (H 7 18 0 7 87))) (B (R (D (S (D (B
          (H 6 0 19 0 61) (B (H 3 0 5 0 22) (B (H 3 0 6 0 35) (H 4 13 9 0 67)))) (B (S (B (H 3 0 0 0 17) (B (H 3 0 0 0 29) (H 4 13 0 0 58))))
          (B (S (B (H 3 0 0 0 23) (H 4 13 0 0 49))) (B (H 4 0 8 0 24) (B (H 4 0 4 0 13) (B (H 4 0 15 0 55) (B (H 3 0 8 0 31)
          (H 6 6 25 0 103))))))))) (H 6 13 19 0 74))) (H 6 10 15 6 79))))))))))) (R (S (D (R (R (B (S (B (H 4 0 0 0 2) (H 4 13 0 9 31))) (B (S
          (B (H 4 0 0 0 2) (B (R (R (B (H 3 0 0 0 14) (B (H 3 0 0 0 14) (H 4 6 0 0 36))))) (R (R (B (H 3 0 7 0 26) (H 6 15 21 0 90))))))) (B (S
          (B (H 4 0 0 0 2) (B (H 4 0 0 6 28) (B (R (R (B (H 3 0 0 0 28) (B (H 3 0 0 0 21) (H 6 0 0 0 15))))) (B (H 4 0 0 6 46)
          (H 6 21 0 15 122)))))) (R (R (B (R (R (B (H 4 0 0 0 2) (H 3 7 0 2 23)))) (B (R (R (B (H 4 0 0 0 2) (H 3 5 0 1 17)))) (B
          (H 4 0 3 10 36) (B (H 6 0 5 18 77) (H 6 12 5 18 89)))))))))))) (S (R (D (S (B (R (D (B (S (B (H 2 0 0 0 8) (H 3 8 0 0 21))) (B (S (B
          (H 3 0 0 0 13) (H 4 8 0 0 36))) (S (B (H 3 0 6 0 19) (H 5 14 22 0 82))))) (S (B (H 2 0 3 0 11) (B (H 4 0 7 0 45) (H 4 12 5 0 43))))))
          (B (S (B (R (R (B (H 2 0 0 0 9) (H 3 3 0 0 10)))) (B (R (R (B (H 2 0 0 0 12) (B (H 4 0 0 0 21) (H 4 8 0 0 38))))) (R (R (B
          (H 2 0 3 0 15) (B (H 4 0 4 0 25) (B (H 5 0 8 0 69) (H 5 13 8 0 82))))))))) (B (S (B (R (R (B (H 2 0 0 0 10) (H 3 8 0 0 25)))) (B (R
          (R (B (H 2 0 0 0 13) (H 3 3 0 0 13)))) (R (R (B (H 2 0 3 0 16) (H 4 6 4 0 28))))))) (R (R (B (H 2 0 1 3 11) (B (H 4 0 1 4 19)
          (H 4 9 2 6 41))))))))) (R (D (B (S (B (H 2 0 0 2 10) (H 4 13 0 4 39))) (B (S (B (H 4 0 0 4 42) (B (H 5 0 0 5 74) (H 5 16 0 5 90))))
          (S (B (H 6 0 30 6 98) (B (H 6 0 31 6 120) (H 6 21 32 6 146)))))) (B (S (B (H 2 0 0 2 13) (B (H 4 0 0 4 49) (B (H 6 0 0 6 114)
          (H 6 31 0 6 144))))) (B (H 4 0 20 4 40) (B (S (B (H 2 0 0 2 19) (B (H 4 0 0 4 63) (B (H 6 0 0 6 129) (H 6 31 0 6 166))))) (S (B
          (H 2 0 3 2 22) (B (H 4 0 7 4 70) (B (H 6 0 11 6 140) (H 6 30 11 6 173)))))))))))))))))))
        decide +kernel
      have d2 : start 2 2 4 2 := by
        apply certified 2 2 4 2
          (B (S (B (R (R (B (H 5 0 0 0 3) (H 4 3 0 0 15)))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 6 0 0 0 5) (H 4 3 0 0 19)))) (B (R (R (B
          (H 2 0 0 0 6) (B (H 3 0 0 0 8) (B (H 3 0 0 0 15) (H 3 1 0 0 14)))))) (H 6 0 0 0 4)))) (S (B (R (R (B (H 2 0 0 2 7) (H 4 0 0 1 5))))
          (B (R (D (S (B (H 3 0 2 0 8) (B (S (B (H 3 0 0 0 10) (B (H 4 0 0 0 16) (H 4 4 0 0 24)))) (B (H 3 0 3 0 13) (H 4 0 2 0 8)))))
          (H 4 2 2 0 10))) (H 6 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 2 4 3 := by
        apply certified 2 2 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 4 4 := by
        apply certified 2 2 4 4
          (B (S (B (H 3 0 0 0 2) (R (R (B (S (B (H 2 0 0 0 3) (H 3 1 0 0 6))) (H 2 0 1 0 4)))))) (B (S (B (R (R (B (H 4 0 0 0 10)
          (H 2 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 6) (H 6 0 0 0 5)))) (R (R (B (H 2 0 1 0 6) (B (H 6 0 6 0 42) (B (H 2 0 1 0 8) (B (S (B
          (H 2 0 0 0 5) (B (H 3 0 0 0 16) (B (H 3 0 0 0 14) (H 4 2 0 0 22))))) (H 3 0 1 0 9)))))))))) (B (S (B (R (R (B (H 2 0 0 0 5)
          (H 4 3 0 0 23)))) (B (H 3 0 0 0 5) (H 7 0 0 0 5)))) (S (B (R (R (B (H 2 0 0 1 6) (H 4 3 0 4 27)))) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 2 4 5 := by
        apply certified 2 2 4 5
          (B (S (B (R (R (B (H 5 0 0 0 8) (H 4 3 0 0 15)))) (B (R (R (B (H 3 0 0 0 5) (H 5 0 0 0 4)))) (B (R (R (B (H 4 0 0 0 15)
          (H 6 0 0 0 5)))) (B (H 6 0 0 0 5) (H 6 0 0 0 5)))))) (B (S (B (R (R (B (H 4 0 0 0 12) (H 4 3 0 0 19)))) (B (R (R (B (H 2 0 0 0 7)
          (H 5 0 0 0 5)))) (B (R (R (B (H 2 0 0 0 8) (H 6 0 0 0 6)))) (B (H 6 0 0 0 6) (H 6 0 0 0 6)))))) (B (S (B (H 7 0 0 0 4)
          (H 7 0 0 0 4))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 2 4 6 := by
        apply certified 2 2 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 4 8 := by
        apply certified 2 2 4 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 4 9 := by
        apply certified 2 2 4 9
          (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 5 0 0 0 4) (H 3 1 0 0 9))))) (B (R (R (B (H 3 0 0 0 11) (H 6 0 0 0 4)))) (H 3 0 0 0 3)))) (B
          (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 2 5 d := by
      have d1 : start 2 2 5 1 := by
        apply certified 2 2 5 1
          (D (B (S (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 4) (H 3 1 0 0 9))))) (B (R (R (B (H 3 0 0 0 5) (H 4 0 0 0 4)))) (H 6 0 0 0 3)))) (S
          (B (H 6 0 2 0 4) (B (R (D (B (S (B (H 3 0 0 0 8) (B (H 3 0 0 0 8) (B (H 3 0 0 0 10) (H 3 0 0 0 8))))) (S (B (H 3 0 3 0 11) (B
          (H 3 0 3 0 11) (H 7 0 3 0 10))))) (H 7 3 3 0 10))) (H 3 0 2 0 5))))) (S (R (D (R (R (B (H 3 0 1 0 3) (R (R (B (R (R (B (H 7 0 0 3 9)
          (H 3 3 0 4 15)))) (B (R (S (D (B (H 7 0 3 0 9) (S (B (H 5 0 18 0 51) (H 7 3 6 0 19)))) (S (B (H 3 0 3 0 14) (H 3 6 3 0 20))))))
          (H 3 0 2 2 7)))))))) (R (R (B (H 3 0 1 1 4) (H 3 2 2 2 9))))))))
        decide +kernel
      have d2 : start 2 2 5 2 := by
        apply certified 2 2 5 2
          (D (D (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 4 0 0 0 7) (B (H 3 0 0 0 10) (H 4 0 0 0 5)))))) (H 2 0 0 0 2))) (B (S (B (R (R (B
          (H 3 0 0 0 11) (H 7 0 0 0 6)))) (B (R (R (B (H 3 0 0 0 17) (H 4 0 0 0 7)))) (B (R (R (B (H 3 0 0 0 8) (B (H 3 0 0 0 12) (B
          (H 3 0 0 0 15) (H 6 0 0 0 10)))))) (B (H 7 0 0 0 8) (B (H 4 0 0 0 9) (B (R (R (B (H 3 0 0 0 25) (H 4 0 0 0 11))))
          (H 6 0 0 0 10)))))))) (B (S (B (R (R (B (H 3 0 0 0 22) (H 3 0 0 0 9)))) (B (R (R (B (H 3 0 0 0 24) (B (H 4 0 0 0 18) (B
          (H 3 0 0 0 16) (B (H 4 0 0 0 14) (B (H 3 0 0 0 22) (B (H 3 0 0 0 16) (B (H 4 0 0 0 18) (B (H 3 0 0 0 22) (B (H 4 0 0 0 27)
          (H 4 0 0 0 18)))))))))))) (B (H 7 0 0 0 10) (B (R (R (B (H 3 0 0 0 28) (B (H 4 0 0 0 13) (H 5 0 0 0 13))))) (B (R (R (B
          (H 3 0 0 0 30) (B (H 4 0 0 0 15) (B (H 3 0 0 0 19) (H 6 0 0 0 15)))))) (B (R (R (B (H 3 0 0 0 32) (B (H 4 0 0 0 32) (B (H 3 0 0 0 20)
          (B (H 4 0 0 0 26) (B (H 5 0 0 0 19) (H 7 0 0 0 18)))))))) (H 7 0 0 0 13)))))))) (B (S (B (R (R (B (H 3 0 0 0 29) (H 3 0 0 0 12)))) (B
          (H 7 0 0 0 12) (B (R (R (B (H 3 0 0 0 14) (B (H 4 0 0 0 26) (B (H 4 0 0 0 34) (H 7 0 0 0 16)))))) (B (R (R (B (H 3 0 0 0 35)
          (H 4 0 0 0 15)))) (B (R (R (B (H 3 0 0 0 37) (B (H 4 0 0 0 17) (B (H 4 0 0 0 19) (B (H 3 0 0 0 24) (H 6 0 0 0 19))))))) (B (R (R (B
          (H 3 0 0 0 39) (B (H 4 0 0 0 19) (B (H 4 0 0 0 40) (H 6 0 0 0 19)))))) (H 7 0 0 0 16)))))))) (S (B (R (R (B (H 3 0 0 7 36)
          (H 3 0 0 3 15)))) (B (R (R (B (H 3 0 0 7 38) (B (H 4 0 0 3 18) (B (H 5 0 0 4 23) (B (H 5 0 0 4 23) (H 7 0 0 3 19))))))) (B (R (R (B
          (H 3 0 0 3 17) (B (H 6 0 0 3 18) (B (H 6 0 0 5 28) (H 7 0 0 3 19)))))) (B (R (R (B (H 3 0 0 7 42) (H 4 0 0 3 18)))) (B (R (D (S (B
          (H 6 0 4 0 23) (B (H 5 0 5 0 27) (B (H 5 0 4 0 23) (B (H 4 0 4 0 23) (B (H 3 0 5 0 29) (H 6 0 4 0 23))))))) (H 6 4 4 0 27))) (B (R (D
          (S (B (H 6 0 4 0 23) (B (H 5 0 4 0 23) (B (H 4 0 4 0 23) (B (H 4 0 10 0 63) (H 6 0 4 0 23)))))) (H 6 4 4 0 27)))
          (H 7 0 3 0 19)))))))))))) (S (R (D (R (R (B (R (R (B (R (R (B (H 3 0 0 0 14) (H 3 2 0 0 7)))) (H 3 0 0 2 5)))) (B (R (R (B
          (H 3 0 0 3 9) (H 7 0 0 2 8)))) (B (R (R (B (H 3 0 0 3 12) (H 4 0 0 2 11)))) (B (R (D (S (B (S (B (H 3 0 0 0 15) (B (H 3 0 0 0 31) (B
          (H 4 0 0 0 34) (B (H 4 0 0 0 27) (H 7 6 0 0 56)))))) (B (S (B (H 4 0 0 0 26) (B (H 4 0 0 0 30) (B (H 4 0 0 0 24) (B (H 3 0 0 0 36)
          (H 6 4 0 0 39)))))) (B (S (B (H 3 0 0 0 27) (B (H 4 0 0 0 21) (B (H 3 0 0 0 32) (H 6 4 0 0 35))))) (B (S (B (H 4 0 0 0 18) (B
          (H 3 0 0 0 28) (H 6 4 0 0 31)))) (B (S (B (H 3 0 0 0 24) (H 6 4 0 0 27))) (B (H 6 0 4 0 23) (B (H 6 0 4 0 23) (B (H 5 0 4 0 23) (B
          (H 4 0 4 0 23) (B (H 3 0 4 0 24) (H 6 0 4 0 23)))))))))))) (S (B (H 3 0 3 0 18) (B (H 4 0 4 0 34) (B (H 4 0 4 0 38) (B (H 4 0 3 0 30)
          (H 7 6 6 0 62)))))))) (B (H 7 0 2 0 16) (R (R (B (H 3 0 3 3 21) (B (H 5 0 4 4 31) (B (H 7 0 3 3 25) (B (H 4 0 3 3 24) (B
          (H 6 0 4 4 31) (B (H 6 0 4 4 31) (H 7 0 3 3 25)))))))))))))))) (R (R (B (R (R (B (H 5 0 0 2 8) (H 3 2 0 2 9)))) (B (R (R (B
          (H 3 0 0 2 10) (H 7 2 0 2 12)))) (B (R (R (B (H 3 0 0 5 32) (H 4 2 0 2 15)))) (B (H 6 0 4 4 27) (H 6 4 4 4 31))))))))))) (S (R (D (R
          (S (D (D (R (R (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 6) (B (H 3 0 0 0 10) (H 3 1 0 0 13)))))) (B (R (R (B (H 3 0 0 0 10) (B
          (H 3 0 0 0 19) (H 3 0 0 0 9))))) (R (R (B (S (B (H 4 0 0 0 14) (H 3 3 0 0 15))) (H 3 0 3 0 12))))))) (S (B (R (R (B (H 3 0 0 2 7) (B
          (H 2 0 0 2 8) (B (H 3 0 0 3 13) (H 3 0 0 2 8)))))) (B (R (R (B (H 3 0 0 3 15) (B (H 3 0 0 4 23) (B (H 3 0 0 3 18) (B (H 4 0 0 6 40)
          (B (H 4 0 0 5 34) (H 4 1 0 4 26)))))))) (B (R (R (B (H 4 0 0 6 44) (B (H 3 0 0 3 22) (B (H 7 0 0 12 96) (B (H 4 0 0 4 30) (B
          (H 6 0 0 9 80) (H 7 5 0 12 113)))))))) (R (R (B (S (B (H 5 0 0 8 73) (H 7 21 0 11 121))) (B (H 3 0 5 3 27) (B (H 7 0 21 11 109) (B
          (H 4 0 7 4 38) (B (H 7 0 21 11 117) (B (S (B (H 6 0 0 9 101) (H 7 21 0 11 143))) (H 7 5 22 11 131)))))))))))))))) (R (R (B (S (B (R
          (R (B (H 3 0 0 0 9) (B (H 3 0 0 0 16) (H 4 6 0 0 28))))) (B (R (R (B (H 3 0 0 0 12) (B (H 3 0 0 0 20) (H 7 22 0 0 105))))) (R (R (B
          (H 3 0 3 0 15) (B (H 3 0 4 0 24) (H 7 22 17 0 122)))))))) (R (R (B (S (B (R (R (B (H 3 0 0 0 18) (B (H 4 0 0 0 13) (H 4 4 0 0 24)))))
          (B (R (R (B (H 3 0 0 0 15) (H 4 9 0 0 43)))) (R (R (B (H 4 0 3 0 21) (B (H 4 0 2 0 17) (H 6 14 9 0 91)))))))) (B (H 3 0 3 4 19) (B (S
          (B (H 5 0 0 4 25) (H 7 11 0 17 108))) (B (H 5 0 8 12 85) (B (R (S (D (S (B (H 5 0 17 0 83) (S (B (S (B (H 4 0 0 0 30) (B
          (H 3 0 0 0 30) (H 6 7 0 0 105)))) (B (S (B (H 3 0 0 0 33) (H 6 8 0 0 137))) (H 6 20 8 0 149)))))) (H 7 3 6 0 31))))
          (H 7 22 11 17 162)))))))))))) (R (S (D (B (S (B (H 3 0 0 2 7) (H 3 3 0 3 12))) (B (S (B (H 7 0 0 2 12) (B (H 4 0 0 2 15)
          (H 4 4 0 4 28)))) (B (R (R (B (H 4 0 0 9 50) (R (R (B (H 4 0 2 0 19) (B (S (B (H 4 0 0 0 30) (H 5 6 0 0 60))) (B (H 6 0 4 0 42)
          (H 7 3 3 0 37))))))))) (R (R (B (S (B (R (R (B (H 6 0 0 0 50) (H 7 13 0 0 110)))) (B (H 4 0 0 9 79) (H 7 25 0 15 160)))) (B (S (B
          (H 4 0 0 8 64) (B (H 4 0 0 9 86) (H 6 17 0 10 120)))) (S (B (R (R (B (R (R (B (H 4 0 0 0 36) (H 6 4 0 0 51)))) (B (H 4 0 0 4 48)
          (H 7 3 0 3 43))))) (S (B (R (R (B (H 4 0 0 6 42) (B (H 4 0 0 8 56) (H 6 7 0 12 95))))) (R (R (B (H 6 0 4 8 59)
          (H 7 3 3 6 49))))))))))))))) (S (B (H 3 0 2 2 9) (B (H 7 0 2 2 14) (B (H 4 0 2 2 19) (B (R (D (S (B (H 6 0 8 0 43) (B (H 6 0 10 0 58)
          (B (H 4 0 8 0 54) (B (H 4 0 6 0 42) (H 6 4 8 0 59)))))) (S (B (H 4 0 4 0 50) (B (H 7 0 4 0 64) (H 7 9 4 0 73)))))) (B (H 7 0 2 2 28)
          (H 7 8 3 4 55))))))))))))) (S (R (D (B (S (B (R (R (B (H 3 0 0 0 5) (H 3 2 0 0 10)))) (B (R (R (B (H 3 0 0 0 17) (B (H 4 0 0 0 16)
          (H 3 3 0 0 18))))) (B (R (R (B (H 3 0 0 0 16) (B (H 3 0 0 0 25) (B (H 4 0 0 0 21) (H 3 3 0 0 24)))))) (B (R (R (B (H 3 0 0 0 23) (B
          (H 3 0 0 0 21) (B (H 3 0 0 0 33) (H 7 3 0 0 30)))))) (B (R (R (B (H 3 0 0 0 27) (B (H 3 0 0 0 24) (B (H 3 0 0 0 27) (B (H 3 0 0 0 41)
          (B (H 4 0 0 0 33) (H 3 3 0 0 36)))))))) (R (R (B (H 3 0 4 0 31) (B (H 3 0 3 0 27) (H 7 3 4 0 36))))))))))) (S (B (R (R (B
          (H 4 0 0 3 9) (H 3 3 0 6 19)))) (B (S (B (R (R (B (H 4 0 0 0 11) (B (H 3 0 0 0 25) (B (H 4 0 0 0 23) (B (H 4 0 0 0 53) (B
          (H 4 0 0 0 36) (H 4 4 0 0 44)))))))) (B (R (R (B (H 3 0 0 0 35) (B (H 3 0 0 0 27) (B (H 3 0 0 0 35) (H 7 3 0 0 34)))))) (R (R (B
          (H 3 0 8 0 43) (B (H 3 0 6 0 33) (H 7 3 6 0 38)))))))) (B (S (B (R (R (B (H 3 0 0 0 32) (B (H 3 0 0 0 29) (B (H 3 0 0 0 36)
          (H 7 3 0 0 32)))))) (R (R (B (H 3 0 8 0 40) (B (H 4 0 8 0 43) (H 7 3 6 0 36))))))) (B (R (D (B (S (B (H 3 0 0 0 37) (B (H 3 0 0 0 33)
          (B (H 4 0 0 0 40) (B (H 3 0 0 0 44) (B (H 4 0 0 0 35) (H 7 4 0 0 58))))))) (B (S (B (H 4 0 0 0 38) (B (H 3 0 0 0 43) (B
          (H 3 0 0 0 39) (B (H 3 0 0 0 55) (B (H 4 0 0 0 43) (H 7 4 0 0 70))))))) (S (B (S (B (H 4 0 0 0 73) (H 5 14 0 0 84))) (B
          (H 3 0 10 0 53) (B (H 4 0 12 0 70) (B (H 3 0 11 0 66) (B (H 4 0 10 0 64) (H 7 4 12 0 82))))))))) (B (S (B (H 3 0 0 0 45) (B
          (H 4 0 0 0 44) (H 5 14 0 0 79)))) (S (B (H 3 0 8 0 53) (H 5 14 9 0 74)))))) (B (R (D (B (S (B (H 3 0 0 0 42) (B (H 3 0 0 0 37) (B
          (H 4 0 0 0 44) (B (H 4 0 0 0 48) (B (H 3 0 0 0 52) (B (H 4 0 0 0 41) (H 7 4 0 0 67)))))))) (B (S (B (H 4 0 0 0 42) (B (H 3 0 0 0 47)
          (B (H 5 0 0 0 72) (B (H 3 0 0 0 45) (B (H 3 0 0 0 63) (B (H 4 0 0 0 49) (H 7 4 0 0 79)))))))) (S (B (S (B (H 4 0 0 0 79)
          (H 7 12 0 0 79))) (B (H 3 0 10 0 57) (B (H 5 0 20 0 122) (B (H 4 0 12 0 79) (B (H 3 0 11 0 74) (B (H 4 0 13 0 93)
          (H 7 4 12 0 91)))))))))) (S (B (H 3 0 8 0 50) (B (H 4 0 6 0 48) (B (H 5 0 11 0 98) (H 7 12 8 0 87))))))) (R (R (B (H 3 0 5 8 47) (B
          (H 6 0 2 3 20) (H 7 3 4 6 42)))))))))))) (B (S (B (R (R (B (H 3 0 0 0 6) (H 3 2 0 0 12)))) (B (R (R (B (H 3 0 0 0 16) (B
          (H 4 0 0 0 20) (B (H 3 0 0 0 27) (B (H 4 0 0 0 30) (H 6 4 0 0 43))))))) (B (R (R (B (H 4 0 0 0 13) (B (H 3 0 0 0 34) (B
          (H 4 0 0 0 27) (H 5 4 0 0 46)))))) (B (R (R (B (H 3 0 0 0 41) (B (H 4 0 0 0 34) (B (H 3 0 0 0 45) (H 4 4 0 0 54)))))) (R (R (B
          (H 3 0 8 0 49) (B (H 4 0 6 0 40) (H 7 3 6 0 42)))))))))) (S (B (R (R (B (H 3 0 0 1 7) (H 3 2 0 2 14)))) (B (R (R (B (H 3 0 0 2 18) (B
          (H 4 0 0 2 22) (H 4 4 0 3 35))))) (B (S (B (R (R (B (H 3 0 0 0 27) (B (H 3 0 0 0 37) (B (H 4 0 0 0 29) (H 7 4 0 0 49)))))) (B (R (R
          (B (H 4 0 0 0 15) (B (H 3 0 0 0 33) (B (H 4 0 0 0 31) (H 4 4 0 0 52)))))) (R (R (B (H 4 0 1 0 16) (B (H 3 0 3 0 43) (B (H 4 0 2 0 33)
          (H 7 4 3 0 55))))))))) (B (R (R (B (H 3 0 0 3 44) (B (H 4 0 0 4 61) (B (H 3 0 0 3 48) (H 7 3 0 2 40)))))) (R (R (B (H 3 0 8 3 52) (B
          (H 6 0 3 1 21) (H 7 3 6 2 44))))))))))))))))))
        decide +kernel
      have d3 : start 2 2 5 3 := by
        apply certified 2 2 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 5 4 := by
        apply certified 2 2 5 4
          (B (S (B (R (R (B (H 5 0 0 0 13) (H 3 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 4) (B (H 4 0 0 0 15) (H 5 0 0 0 5))))) (H 3 0 0 0 3)))) (B
          (S (B (R (R (B (H 3 0 0 0 8) (H 2 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 7) (H 7 0 0 0 5)))) (H 6 0 0 0 4)))) (S (B (S (B (R (R (B
          (H 4 0 0 0 6) (B (H 3 0 0 0 6) (B (H 2 0 0 0 8) (B (H 4 0 0 0 25) (H 3 1 0 0 17))))))) (B (R (R (B (H 3 0 0 0 11) (B (H 3 0 0 0 7) (B
          (H 3 0 0 0 11) (B (H 2 0 0 0 10) (H 7 0 0 0 9))))))) (B (R (R (B (H 3 0 0 0 13) (B (H 3 0 0 0 8) (B (H 3 0 0 0 13) (B (H 3 0 0 0 13)
          (H 7 0 0 0 10))))))) (R (R (B (H 3 0 2 0 15) (B (H 3 0 1 0 9) (B (H 3 0 2 0 15) (B (H 3 0 2 0 15) (H 7 0 1 0 11))))))))))) (B
          (H 7 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 2 5 5 := by
        apply certified 2 2 5 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 2 5 6 := by
        apply certified 2 2 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 5 8 := by
        apply certified 2 2 5 8
          (B (S (B (H 5 0 0 0 2) (H 5 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 5 9 := by
        apply certified 2 2 5 9
          (B (H 3 0 0 0 1) (B (S (B (R (R (B (H 4 0 0 0 10) (H 5 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 9) (H 3 0 0 0 5)))) (H 3 0 0 0 4))))
          (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 2 6 d := by
      have d1 : start 2 2 6 1 := by
        apply certified 2 2 6 1
          (D (B (S (B (R (R (B (H 4 0 0 0 8) (H 5 0 0 0 3)))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 5) (H 5 0 0 0 5)))) (B (H 2 0 0 0 5)
          (B (H 6 0 0 0 6) (H 3 0 0 0 6))))) (S (B (R (R (B (H 3 0 0 2 7) (H 5 0 0 2 7)))) (B (H 2 0 2 0 7) (B (H 3 0 2 0 8)
          (H 7 0 2 0 8))))))) (S (R (D (R (R (B (H 3 0 1 0 3) (B (S (B (R (R (B (H 3 0 0 0 13) (H 7 0 0 0 6)))) (R (R (B (H 3 0 2 0 11)
          (H 3 2 5 0 23)))))) (R (R (B (H 5 0 2 2 9) (B (H 2 0 2 2 9) (B (H 3 0 2 2 10) (H 7 0 2 2 10)))))))))) (R (R (B (H 2 0 2 2 7) (R (R (B
          (R (R (B (H 7 0 0 2 8) (H 3 3 0 4 18)))) (H 3 2 3 2 13)))))))))))
        decide +kernel
      have d2 : start 2 2 6 2 := by
        apply certified 2 2 6 2
          (B (S (B (H 3 0 0 0 2) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 5) (H 3 2 0 0 14))))) (B (H 3 0 0 0 4) (H 4 0 0 0 4))))) (S (B (R (D
          (S (B (S (B (H 5 0 0 0 14) (B (H 6 0 0 0 12) (H 6 3 0 0 15)))) (B (H 2 0 2 0 6) (H 2 0 2 0 5)))) (H 2 2 2 0 7))) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 2 6 3 := by
        apply certified 2 2 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 6 4 := by
        apply certified 2 2 6 4
          (B (S (B (H 3 0 0 0 2) (H 6 0 0 0 2))) (B (S (B (R (R (B (H 4 0 0 0 5) (H 6 0 0 0 4)))) (B (H 6 0 0 0 4) (B (R (R (B (H 2 0 0 0 6)
          (H 5 0 0 0 6)))) (H 4 0 0 0 5))))) (B (S (B (R (R (B (H 2 0 0 0 6) (H 6 0 0 0 5)))) (B (H 4 0 0 0 5) (B (H 5 0 0 0 6)
          (H 4 0 0 0 6))))) (S (B (H 7 0 1 0 5) (B (H 4 0 1 0 6) (B (H 5 0 1 0 7) (H 5 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 2 6 5 := by
        apply certified 2 2 6 5
          (B (S (B (R (R (B (H 5 0 0 0 6) (B (H 2 0 0 0 4) (H 2 0 0 0 4))))) (B (R (R (B (H 3 0 0 0 11) (B (H 3 0 0 0 9) (B (H 5 0 0 0 10)
          (H 3 2 0 0 16)))))) (B (H 3 0 0 0 4) (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 4 0 0 0 8) (B (H 2 0 0 0 5) (H 2 0 0 0 5))))) (B
          (H 5 0 0 0 4) (H 5 0 0 0 4)))) (S (B (S (B (R (R (B (H 2 0 0 0 7) (B (H 4 0 0 0 15) (H 6 0 0 0 6))))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))) (B (H 5 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d6 : start 2 2 6 6 := by
        apply certified 2 2 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 6 8 := by
        apply certified 2 2 6 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 6 9 := by
        apply certified 2 2 6 9
          (B (S (B (R (R (B (H 5 0 0 0 6) (B (H 3 0 0 0 9) (H 2 0 0 0 4))))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 5)
          (H 5 0 0 0 5))))) (H 6 0 0 0 3))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 2 8 d := by
      have d1 : start 2 2 8 1 := by
        apply certified 2 2 8 1
          (D (S (R (D (R (S (D (B (R (R (B (R (R (B (H 3 0 0 0 6) (H 6 0 0 0 3)))) (H 6 2 0 0 5)))) (B (R (R (B (H 3 0 0 0 3) (H 3 3 0 0 7))))
          (S (B (R (R (B (H 4 0 0 0 2) (H 7 19 0 12 63)))) (H 4 2 5 9 23))))) (B (H 2 0 2 4 6) (B (R (R (B (H 4 0 0 0 2) (R (R (B (H 3 0 3 0 8)
          (H 6 10 16 0 55))))))) (S (B (R (R (B (H 3 0 0 2 13) (B (H 6 0 0 6 51) (H 4 4 0 1 17))))) (B (H 2 0 1 3 8) (B (R (R (B (H 3 0 0 2 15)
          (B (R (R (B (H 4 0 0 0 29) (H 4 1 0 0 19)))) (H 4 4 0 1 19))))) (H 4 4 3 8 31)))))))))) (B (R (R (B (H 2 0 0 4 8) (B (R (R (B
          (H 3 0 0 0 11) (H 3 3 0 0 10)))) (R (R (B (S (B (H 3 0 0 0 7) (H 5 3 0 0 27))) (B (H 3 0 2 0 23) (H 4 8 3 0 38))))))))) (B (R (R (B
          (R (R (B (H 3 0 0 0 12) (H 6 2 0 0 9)))) (R (R (B (H 3 0 2 0 17) (B (H 3 0 2 0 26) (B (S (B (H 3 0 0 0 16) (B (H 3 0 0 0 12) (B
          (H 3 0 0 0 16) (H 4 1 0 0 27))))) (B (S (B (H 3 0 0 0 19) (B (H 3 0 0 0 14) (B (H 3 0 0 0 19) (B (H 4 0 0 0 24) (H 4 1 0 0 29))))))
          (H 4 8 3 0 59)))))))))) (R (R (B (R (R (B (H 3 0 0 4 17) (H 6 2 0 2 11)))) (B (H 3 0 3 3 13) (B (H 3 0 2 2 10) (R (R (B
          (H 4 0 3 7 39) (B (H 3 0 1 4 25) (H 4 6 2 5 41))))))))))))))) (S (R (D (R (S (D (R (R (B (S (B (R (R (B (H 4 0 0 0 6) (B
          (H 4 0 0 0 7) (B (H 4 0 0 0 11) (H 2 0 0 0 6)))))) (R (R (B (H 4 0 3 0 9) (B (H 5 0 13 0 36) (B (H 2 0 3 0 9) (H 4 0 3 0 9)))))))) (S
          (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 4 0 0 0 8) (H 6 5 0 0 44))))) (R (R (B (H 2 0 2 0 10) (H 6 5 11 0 50)))))) (B (R (R (B
          (H 3 0 0 4 19) (B (H 3 0 0 4 20) (H 3 0 0 2 10))))) (R (R (B (H 4 0 9 6 38) (B (S (B (H 4 0 0 5 34) (H 6 15 0 10 83))) (B
          (H 2 0 3 2 14) (H 7 0 3 2 14)))))))))))) (R (R (B (R (R (B (H 3 0 0 3 9) (H 4 3 0 3 12)))) (R (R (B (H 6 0 2 2 9)
          (H 7 3 2 3 14)))))))))) (R (R (B (R (R (B (H 4 0 0 4 20) (H 2 2 0 2 10)))) (B (H 3 0 2 2 10) (R (R (B (S (B (H 6 0 0 6 51)
          (H 4 7 0 4 38))) (H 7 2 3 2 16))))))))))))
        decide +kernel
      have d2 : start 2 2 8 2 := by
        apply certified 2 2 8 2
          (D (S (R (D (R (S (D (B (R (R (B (H 3 0 0 0 2) (H 2 2 0 0 5)))) (B (R (R (B (H 2 0 0 0 2) (H 4 2 0 0 5)))) (S (B (R (R (B
          (H 2 0 0 0 2) (B (H 6 0 0 0 5) (H 7 19 0 12 82))))) (H 4 2 5 9 23))))) (B (H 2 0 2 4 6) (B (R (R (B (H 2 0 0 0 2) (B (H 6 0 0 0 5)
          (H 6 16 0 10 61))))) (S (B (R (R (B (H 2 0 0 0 2) (H 3 4 0 1 12)))) (B (H 3 0 2 5 14) (B (R (R (B (H 2 0 0 0 2) (B (H 4 0 0 0 8)
          (H 4 4 0 1 18))))) (H 4 4 3 8 31)))))))))) (B (R (R (B (H 2 0 0 4 8) (B (H 4 0 0 2 5) (B (R (R (B (H 3 0 0 0 7) (H 3 2 0 0 8)))) (R
          (R (B (H 4 0 2 0 20) (B (H 3 0 2 0 25) (H 4 8 3 0 40)))))))))) (B (R (R (B (R (R (B (H 4 0 0 0 19) (H 2 2 0 0 9)))) (R (R (B (S (B
          (H 4 0 0 0 7) (H 5 4 0 0 39))) (B (H 3 0 2 0 26) (B (S (B (H 4 0 0 0 11) (B (H 3 0 0 0 12) (B (H 3 0 0 0 17) (H 4 3 0 0 48))))) (B (S
          (B (H 4 0 0 0 13) (H 4 3 0 0 55))) (H 4 8 3 0 59)))))))))) (R (R (B (R (R (B (H 3 0 0 4 19) (H 2 2 0 2 11)))) (B (H 4 0 2 2 9) (B
          (H 3 0 2 2 10) (R (R (B (H 4 0 1 4 21) (H 4 4 1 4 24)))))))))))))) (S (R (D (R (S (D (B (H 6 0 0 1 3) (B (S (B (H 5 0 0 2 8) (B
          (H 4 0 0 2 8) (B (H 6 0 0 10 47) (B (H 4 0 0 5 23) (H 7 5 0 12 65)))))) (S (B (R (R (B (H 4 0 0 3 13) (H 4 2 0 3 14)))) (B
          (H 3 0 4 3 16) (B (H 3 0 5 3 19) (B (R (R (B (H 3 0 0 3 13) (H 4 3 0 4 19)))) (H 4 2 9 6 41)))))))) (R (R (B (R (R (B (H 2 0 0 2 7)
          (H 7 2 0 2 8)))) (B (S (B (R (R (B (H 2 0 0 0 9) (B (H 3 0 0 0 16) (H 7 19 0 0 91))))) (R (R (B (H 2 0 2 0 11) (B (H 4 0 2 0 13)
          (H 4 4 4 0 27))))))) (R (R (B (H 2 0 2 2 11) (H 4 3 2 3 17))))))))))) (R (R (B (H 6 0 1 1 4) (B (R (R (B (H 2 0 0 2 12) (B
          (H 3 0 0 2 14) (H 7 2 0 2 16))))) (R (R (B (R (R (B (H 4 0 0 6 28) (H 4 1 0 2 11)))) (B (H 6 0 2 1 11) (H 4 2 3 2 19)))))))))))))
        decide +kernel
      have d3 : start 2 2 8 3 := by
        apply certified 2 2 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 8 4 := by
        apply certified 2 2 8 4
          (B (S (B (R (R (B (H 4 0 0 0 12) (B (H 4 0 0 0 5) (H 5 4 0 0 22))))) (H 3 0 0 0 2))) (B (S (B (H 4 0 0 0 3) (B (H 3 0 0 0 4) (B (R (R
          (B (H 3 0 0 0 13) (B (H 2 0 0 0 10) (B (H 3 0 0 0 9) (H 4 2 0 0 26)))))) (H 3 0 0 0 5))))) (B (S (B (R (R (B (H 3 0 0 0 10) (B
          (H 3 0 0 0 13) (B (H 3 0 0 0 13) (H 4 0 0 0 7)))))) (B (H 7 0 0 0 5) (B (H 6 0 0 0 6) (B (H 5 0 0 0 7) (H 5 0 0 0 7)))))) (S (B (R (R
          (B (H 4 0 0 4 24) (B (H 2 0 0 2 10) (H 4 0 0 1 7))))) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 2 8 5 := by
        apply certified 2 2 8 5
          (B (S (B (R (R (B (H 4 0 0 0 12) (B (H 4 0 0 0 6) (H 3 1 0 0 8))))) (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (R (R (B (H 4 0 0 0 6)
          (B (H 4 0 0 0 6) (H 5 0 0 0 5))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))) (B (S (B (H 7 0 0 0 4) (H 7 0 0 0 4))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 2 8 6 := by
        apply certified 2 2 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 8 8 := by
        apply certified 2 2 8 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 8 9 := by
        apply certified 2 2 8 9
          (B (S (B (H 6 0 0 0 2) (B (R (R (B (H 2 0 0 0 6) (H 6 0 0 0 4)))) (H 2 0 0 0 3)))) (B (S (B (R (R (B (H 4 0 0 0 5) (B (H 4 0 0 0 17)
          (H 3 2 0 0 14))))) (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 9) (B (H 2 0 0 0 8) (H 3 2 0 0 18)))))) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 2 9 d := by
      have d1 : start 2 2 9 1 := by
        apply certified 2 2 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 2 9 2 := by
        apply certified 2 2 9 2
          (B (S (B (H 6 0 0 0 2) (B (R (R (B (H 3 0 0 0 11) (H 2 0 0 0 4)))) (B (H 4 0 0 0 4) (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 3 0 0 0 5)
          (B (H 3 0 0 0 9) (B (H 3 0 0 0 13) (H 6 5 0 0 38)))))) (B (H 5 0 0 0 4) (H 3 0 0 0 4)))) (S (B (R (D (S (B (S (B (H 3 0 0 0 5)
          (H 6 2 0 0 9))) (B (H 3 0 2 0 7) (B (S (B (H 4 0 0 0 10) (H 7 3 0 0 15))) (B (H 3 0 4 0 17) (B (H 3 0 3 0 14) (H 5 3 8 0 39))))))) (S
          (B (H 3 0 1 0 6) (B (H 3 0 3 0 19) (H 5 2 2 0 15)))))) (B (H 5 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 2 9 3 := by
        apply certified 2 2 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 2 9 4 := by
        apply certified 2 2 9 4
          (B (S (B (R (R (B (H 3 0 0 0 7) (H 7 0 0 0 3)))) (B (R (R (B (H 3 0 0 0 7) (B (H 4 0 0 0 14) (H 4 0 0 0 5))))) (R (R (B (S (B
          (H 4 0 0 0 11) (H 4 0 0 0 4))) (H 2 0 1 0 5))))))) (S (B (S (B (R (R (B (H 4 0 0 0 7) (B (H 2 0 0 0 7) (B (H 3 0 0 0 8)
          (H 6 5 0 0 38)))))) (B (R (R (B (H 4 0 0 0 20) (B (H 2 0 0 0 6) (H 5 0 0 0 6))))) (H 6 1 0 0 5)))) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 2 9 5 := by
        apply certified 2 2 9 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 2 9 6 := by
        apply certified 2 2 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 2 9 8 := by
        apply certified 2 2 9 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 2 9 9 := by
        apply certified 2 2 9 9
          (B (S (B (R (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 5) (H 6 5 0 0 28))))) (B (H 6 0 0 0 3) (B (H 4 0 0 0 4) (H 3 0 0 0 4))))) (B (S (B (R
          (R (B (H 4 0 0 0 16) (H 3 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 7) (H 2 0 0 0 6))))) (B (H 7 0 0 0 5) (B (H 3 0 0 0 6)
          (B (R (R (B (H 3 0 0 0 15) (B (H 2 0 0 0 10) (H 3 0 0 0 9))))) (B (R (R (B (H 4 0 0 0 9) (B (H 2 0 0 0 11) (H 5 0 0 0 10)))))
          (H 3 0 0 0 8)))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 2 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b3 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 3 c d := by
    have c1 : ∀ d, Allowed d → start 2 3 1 d := by
      have d1 : start 2 3 1 1 := by
        apply certified 2 3 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 3 1 2 := by
        apply certified 2 3 1 2
          (S (B (S (B (R (R (B (H 4 0 0 0 4) (H 2 0 0 0 3)))) (H 3 1 0 0 3))) (B (S (B (H 3 0 0 0 2) (B (H 6 0 0 0 4) (H 6 1 0 0 5)))) (R (R (B
          (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 1 3 := by
        apply certified 2 3 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 1 4 := by
        apply certified 2 3 1 4
          (S (B (S (B (H 6 0 0 0 2) (R (R (B (S (B (H 2 0 0 0 5) (H 4 4 0 0 18))) (H 3 2 3 0 13)))))) (B (R (R (B (R (R (B (H 3 0 0 0 2) (B
          (H 2 0 0 0 6) (B (H 4 0 0 0 14) (H 6 1 0 0 7)))))) (B (H 6 0 0 6 31) (B (R (R (B (H 3 0 0 0 2) (H 3 3 0 0 16)))) (H 6 5 0 6 39))))))
          (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 1 5 := by
        apply certified 2 3 1 5
          (B (H 3 0 0 0 1) (S (B (R (R (B (R (R (B (H 4 0 0 0 7) (H 4 4 0 0 18)))) (H 3 2 0 3 13)))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 3 1 6 := by
        apply certified 2 3 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 1 8 := by
        apply certified 2 3 1 8
          (S (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 3 1 0 0 5)))) (R (R (B
          (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 1 9 := by
        apply certified 2 3 1 9
          (S (B (S (B (H 2 0 0 0 2) (R (R (B (S (B (H 4 0 0 0 6) (H 3 0 0 0 2))) (H 3 2 3 0 13)))))) (B (S (B (H 6 0 0 0 3) (B (R (R (B
          (H 4 0 0 0 6) (B (H 3 0 0 0 13) (B (H 5 0 0 0 20) (H 3 0 0 0 7)))))) (H 3 0 0 0 2)))) (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 3 2 d := by
      have d1 : start 2 3 2 1 := by
        apply certified 2 3 2 1
          (S (B (R (D (B (S (B (H 2 0 0 0 3) (H 4 0 0 0 3))) (S (B (S (B (H 4 0 0 0 15) (H 4 3 0 0 11))) (H 3 0 2 0 5)))) (H 3 2 2 0 5))) (B (S
          (B (R (R (B (H 3 0 0 0 6) (H 3 0 0 0 4)))) (R (R (B (S (B (H 4 0 0 0 11) (H 3 3 0 0 14))) (B (H 2 0 2 0 8) (B (S (B (H 3 0 0 0 10) (B
          (H 3 0 0 0 16) (H 3 3 0 0 20)))) (B (S (B (H 3 0 0 0 11) (H 5 5 0 0 39))) (H 6 5 6 0 50))))))))) (R (R (B (H 4 0 4 4 20) (B
          (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 2 2 := by
        apply certified 2 3 2 2
          (S (B (R (D (B (S (B (H 4 0 0 0 10) (H 5 0 0 0 3))) (B (H 3 0 0 0 4) (S (B (S (B (H 4 0 0 0 6) (H 5 6 0 0 29))) (H 4 0 2 0 7))))) (B
          (S (B (H 3 0 0 0 5) (B (H 4 0 0 0 24) (H 4 4 0 0 19)))) (S (B (H 3 0 1 0 5) (H 6 2 2 0 10)))))) (B (S (B (R (R (B (H 3 0 0 0 6) (B
          (H 2 0 0 0 6) (H 6 0 0 0 5))))) (B (H 7 0 0 0 2) (B (R (R (B (H 3 0 0 0 14) (H 3 0 0 0 6)))) (R (R (B (H 3 0 1 0 7)
          (H 6 0 1 0 7)))))))) (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 2 3 := by
        apply certified 2 3 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 2 4 := by
        apply certified 2 3 2 4
          (S (B (S (B (H 2 0 0 0 1) (B (H 5 0 0 0 3) (B (R (R (B (H 3 0 0 0 12) (B (H 4 0 0 0 10) (B (H 4 0 0 0 10) (B (H 4 0 0 0 9) (B
          (H 2 0 0 0 9) (H 6 5 0 0 52)))))))) (R (R (B (H 3 0 3 0 15) (B (H 3 0 1 0 7) (H 7 0 1 0 7))))))))) (B (S (B (H 2 0 0 0 1) (B
          (H 4 0 0 0 4) (B (R (R (B (H 4 0 0 0 7) (B (H 2 0 0 0 10) (H 7 0 0 0 7))))) (R (R (B (H 3 0 3 0 17) (H 4 0 1 0 7)))))))) (R (R (B
          (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 2 5 := by
        apply certified 2 3 2 5
          (S (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 7) (H 7 0 0 0 4))))) (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 4)))) (B (H 7 0 0 0 4) (B
          (H 7 0 0 0 4) (H 7 0 0 0 4)))))) (B (S (B (R (R (B (H 3 0 0 0 8) (B (H 4 0 0 0 6) (B (H 4 0 0 0 6) (H 4 0 0 0 6)))))) (B
          (H 5 0 0 0 4) (H 5 1 0 0 5)))) (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d6 : start 2 3 2 6 := by
        apply certified 2 3 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 2 8 := by
        apply certified 2 3 2 8
          (S (B (S (B (H 6 0 0 0 2) (B (H 4 0 0 0 3) (H 5 0 0 0 2)))) (B (S (B (H 2 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B
          (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 2 9 := by
        apply certified 2 3 2 9
          (S (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 4) (B (H 2 0 0 0 5) (H 7 5 0 0 35)))))) (H 2 1 0 0 3))) (B (S (B (H 7 0 0 0 3) (B
          (H 4 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 3 3 d := by
      have d1 : start 2 3 3 1 := by
        apply certified 2 3 3 1
          (S (B (S (B (H 4 0 0 0 2) (R (R (B (H 4 0 4 0 14) (B (H 4 0 4 0 20) (B (S (B (H 3 0 0 0 4) (H 7 7 0 0 45))) (H 7 6 7 0 46)))))))) (B
          (R (R (B (H 5 0 0 5 19) (B (H 6 0 0 6 31) (B (H 4 0 0 4 21) (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 16) (H 5 5 0 0 39)))))
          (H 7 6 0 7 51))))))) (R (R (B (H 4 0 4 4 20) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 3 2 := by
        apply certified 2 3 3 2
          (B (H 4 0 0 0 1) (S (B (S (B (R (R (B (H 4 0 0 0 11) (H 3 0 0 0 4)))) (R (R (B (H 3 0 1 0 5) (H 7 0 1 0 5)))))) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 3 3 3 := by
        apply certified 2 3 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 3 4 := by
        apply certified 2 3 3 4
          (S (B (S (B (H 3 0 0 0 2) (B (R (R (B (H 2 0 0 0 4) (H 6 0 0 0 4)))) (R (R (B (H 4 0 4 0 18) (H 6 0 1 0 5))))))) (B (S (B (R (R (B
          (H 3 0 0 0 6) (H 5 0 0 0 4)))) (B (H 4 0 0 0 3) (B (R (R (B (H 2 0 0 0 6) (H 5 0 0 0 6)))) (R (R (B (H 3 0 2 0 10)
          (H 4 0 1 0 7)))))))) (R (R (B (R (R (B (H 3 0 0 1 6) (H 4 4 0 4 24)))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 3 5 := by
        apply certified 2 3 3 5
          (S (B (S (B (H 3 0 0 0 1) (H 3 1 0 0 3))) (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 8) (B (H 4 0 0 0 11) (H 5 0 0 0 6)))))
          (H 3 1 0 0 5)))) (R (R (B (R (R (B (H 3 0 0 0 1) (H 4 4 0 4 24)))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d6 : start 2 3 3 6 := by
        apply certified 2 3 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 3 8 := by
        apply certified 2 3 3 8
          (S (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (S (B (H 3 0 0 0 1) (B (H 2 0 0 0 4) (H 3 1 0 0 4)))) (R (R (B (R (R
          (B (H 2 0 0 1 6) (H 4 4 0 4 24)))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 3 9 := by
        apply certified 2 3 3 9
          (S (B (S (B (H 7 0 0 0 1) (B (R (R (B (H 5 0 0 0 16) (B (H 4 0 0 0 6) (H 3 2 0 0 14))))) (H 3 0 0 0 2)))) (B (S (B (H 6 0 0 0 2) (B
          (R (R (B (H 4 0 0 0 14) (H 3 0 0 0 5)))) (H 3 0 0 0 2)))) (R (R (B (R (R (B (H 2 0 0 1 6) (H 4 4 0 4 24)))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 3 4 d := by
      have d1 : start 2 3 4 1 := by
        apply certified 2 3 4 1
          (S (B (S (B (H 5 0 0 0 2) (H 5 1 0 0 3))) (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 4 4 0 0 18)))) (B (H 3 0 0 3 13) (H 4 3 0 4 21)))))
          (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 4 2 := by
        apply certified 2 3 4 2
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 2 0 0 2 5) (H 5 4 0 5 23))))) (B (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 5)
          (H 4 1 0 0 5))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 4 3 := by
        apply certified 2 3 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 4 4 := by
        apply certified 2 3 4 4
          (S (B (S (B (R (R (B (H 3 0 0 0 5) (H 3 0 0 0 3)))) (H 2 1 0 0 3))) (B (R (R (B (R (R (B (H 4 0 0 0 4) (B (H 3 0 0 0 4)
          (H 4 4 0 0 22))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 4 5 := by
        apply certified 2 3 4 5
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 5 4 0 5 23))))) (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 8)
          (H 4 4 0 0 22))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      have d6 : start 2 3 4 6 := by
        apply certified 2 3 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 4 8 := by
        apply certified 2 3 4 8
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 5 4 0 5 23))))) (B (R (R (B (R (R (B (H 4 0 0 0 4) (B (H 2 0 0 0 6)
          (H 4 4 0 0 22))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 4 9 := by
        apply certified 2 3 4 9
          (B (S (B (H 5 0 0 0 2) (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 13) (H 3 0 0 0 5))))) (H 3 0 0 0 3)))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 3 5 d := by
      have d1 : start 2 3 5 1 := by
        apply certified 2 3 5 1
          (S (B (S (B (H 5 0 0 0 2) (H 2 1 0 0 3))) (B (R (R (B (R (R (B (H 4 0 0 0 3) (B (H 2 0 0 0 5) (H 6 6 0 0 33))))) (B (H 3 0 0 3 13)
          (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 5 2 := by
        apply certified 2 3 5 2
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 28))))) (B (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 4)
          (H 4 1 0 0 5))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28)
          (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 5 3 := by
        apply certified 2 3 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 5 4 := by
        apply certified 2 3 5 4
          (S (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 4 0 0 0 16) (B (H 2 0 0 0 5) (H 3 1 0 0 11)))))) (R (R (B (H 5 0 5 0 21) (B (H 3 0 3 0 12)
          (H 6 5 6 0 34))))))) (B (R (R (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 12) (H 6 6 0 0 34))))) (B (H 3 0 0 3 13) (H 4 3 0 4 21))))) (R
          (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 5 5 := by
        apply certified 2 3 5 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 4 0 0 0 11) (B (H 3 0 0 0 7) (H 3 1 0 0 11))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 3 5 6 := by
        apply certified 2 3 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 5 8 := by
        apply certified 2 3 5 8
          (S (B (S (B (H 3 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (S (B (H 5 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (S (B
          (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 5 9 := by
        apply certified 2 3 5 9
          (S (B (S (B (H 3 0 0 0 1) (B (H 7 0 0 0 3) (H 3 0 0 0 2)))) (B (S (B (H 2 0 0 0 3) (B (R (R (B (H 3 0 0 0 5) (H 2 0 0 0 5))))
          (H 3 0 0 0 2)))) (R (R (B (S (B (H 3 0 0 3 13) (H 3 3 0 3 15))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 3 6 d := by
      have d1 : start 2 3 6 1 := by
        apply certified 2 3 6 1
          (S (B (S (B (R (R (B (H 2 0 0 0 4) (H 5 0 0 0 3)))) (H 2 1 0 0 3))) (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 2 2 0 0 7)))) (B
          (H 3 0 0 3 13) (H 3 2 0 3 14))))) (R (R (B (R (R (B (H 2 0 0 0 2) (H 2 2 0 1 8)))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 6 2 := by
        apply certified 2 3 6 2
          (B (S (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 3)))) (R (R (B (S (B (H 3 0 0 0 4) (B (H 3 0 0 0 13) (H 3 3 0 0 15)))) (H 2 0 1 0 4))))))
          (S (B (R (D (B (S (B (H 2 0 0 0 6) (H 2 0 0 0 4))) (S (B (H 4 0 3 0 11) (B (H 2 0 2 0 7) (H 3 0 2 0 7))))) (H 3 2 2 0 7)))
          (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 3 6 3 := by
        apply certified 2 3 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 6 4 := by
        apply certified 2 3 6 4
          (S (B (S (B (H 7 0 0 0 2) (B (R (R (B (H 2 0 0 0 6) (H 7 0 0 0 4)))) (R (R (B (H 5 0 5 0 26) (H 3 0 1 0 5))))))) (B (R (R (B (R (R (B
          (H 4 0 0 0 10) (H 2 2 0 0 7)))) (B (H 3 0 0 3 13) (H 7 6 0 7 40))))) (R (R (B (R (R (B (H 4 0 0 0 3) (H 2 2 0 1 8)))) (B
          (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 6 5 := by
        apply certified 2 3 6 5
          (S (B (S (B (R (R (B (H 3 0 0 0 3) (H 3 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 6) (H 3 0 0 0 4)))) (R (R (B (H 3 0 1 0 5)
          (H 3 0 1 0 5))))))) (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 2 2 0 0 7)))) (B (H 3 0 0 3 13) (H 7 6 0 7 40))))) (R (R (B (S (B
          (H 3 0 0 3 13) (H 4 4 0 4 24))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d6 : start 2 3 6 6 := by
        apply certified 2 3 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 6 8 := by
        apply certified 2 3 6 8
          (S (B (S (B (H 4 0 0 0 1) (H 2 1 0 0 3))) (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 3 1 0 0 5)))) (R (R (B (R (R (B (H 3 0 0 2 11)
          (H 2 2 0 1 8)))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 6 9 := by
        apply certified 2 3 6 9
          (S (B (S (B (R (R (B (H 5 0 0 0 8) (H 4 0 0 0 3)))) (B (H 5 0 0 0 3) (H 3 0 0 0 2)))) (B (S (B (H 2 0 0 0 2) (B (H 6 0 0 0 3)
          (H 3 0 0 0 2)))) (R (R (B (S (B (H 3 0 0 3 13) (H 4 4 0 4 24))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 3 8 d := by
      have d1 : start 2 3 8 1 := by
        apply certified 2 3 8 1
          (S (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 4 0 0 0 7) (H 3 1 0 0 9))))) (H 2 1 0 0 3))) (B (S (B (H 4 0 0 0 2) (R (R (B (H 4 0 4 0 18)
          (B (H 3 0 3 0 16) (B (H 3 0 3 0 18) (B (S (B (H 2 0 0 0 5) (H 5 5 0 0 39))) (H 7 6 7 0 59))))))))) (R (R (B (S (B (H 3 0 0 3 13)
          (H 4 4 0 4 24))) (B (H 5 0 5 5 28) (H 6 5 6 6 40))))))))
        decide +kernel
      have d2 : start 2 3 8 2 := by
        apply certified 2 3 8 2
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 29))))) (B (S (B (H 2 0 0 0 2) (B (H 7 0 0 0 4) (B (R (R (B (H 2 0 0 0 7)
          (H 3 0 0 0 6)))) (R (R (B (H 3 0 1 0 7) (H 7 0 1 0 7)))))))) (R (R (B (S (B (H 5 0 0 5 23) (H 4 4 0 4 24))) (B (R (R (B (H 2 0 0 0 2)
          (H 5 5 0 5 33)))) (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 8 3 := by
        apply certified 2 3 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 8 4 := by
        apply certified 2 3 8 4
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 29))))) (B (S (B (H 3 0 0 0 2) (B (H 7 0 0 0 4) (H 3 1 0 0 5)))) (R (R (B
          (S (B (R (R (B (H 2 0 0 0 3) (H 3 3 0 0 14)))) (H 4 4 0 4 24))) (B (R (R (B (H 2 0 0 0 3) (H 5 5 0 5 33)))) (H 6 5 6 6 40))))))))
        decide +kernel
      have d5 : start 2 3 8 5 := by
        apply certified 2 3 8 5
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 29))))) (B (S (B (H 2 0 0 0 3) (B (R (R (B (H 2 0 0 0 7) (B (H 3 0 0 0 16)
          (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))) (R (R (B (S (B (R (R (B (H 2 0 0 0 3) (H 3 3 0 0 14))))
          (H 4 4 0 4 24))) (B (R (R (B (H 2 0 0 0 3) (H 5 5 0 5 33)))) (H 6 5 6 6 40))))))))
        decide +kernel
      have d6 : start 2 3 8 6 := by
        apply certified 2 3 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 8 8 := by
        apply certified 2 3 8 8
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 29))))) (B (S (B (H 2 0 0 0 2) (B (H 3 0 0 0 4) (H 4 1 0 0 5)))) (R (R (B
          (S (B (R (R (B (H 2 0 0 0 2) (H 3 3 0 0 16)))) (H 4 4 0 4 24))) (B (R (R (B (H 2 0 0 0 2) (H 5 5 0 5 33)))) (H 6 5 6 6 40))))))))
        decide +kernel
      have d9 : start 2 3 8 9 := by
        apply certified 2 3 8 9
          (S (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 16) (H 6 5 0 6 29))))) (B (S (B (R (R (B (H 3 0 0 0 8) (H 3 2 0 0 13)))) (B (R (R (B
          (H 2 0 0 0 5) (H 3 0 0 0 5)))) (H 3 0 0 0 2)))) (R (R (B (S (B (R (R (B (H 2 0 0 0 3) (H 3 3 0 0 16)))) (H 4 4 0 4 24))) (B (R (R (B
          (H 2 0 0 0 3) (H 5 5 0 5 33)))) (H 6 5 6 6 40))))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 3 9 d := by
      have d1 : start 2 3 9 1 := by
        apply certified 2 3 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 3 9 2 := by
        apply certified 2 3 9 2
          (S (B (S (B (R (R (B (H 2 0 0 0 5) (H 3 2 0 0 10)))) (H 7 1 0 0 3))) (B (R (R (B (R (R (B (H 3 0 0 0 5) (B (H 2 0 0 0 5)
          (H 3 1 0 0 5))))) (H 3 2 0 3 13)))) (R (R (B (S (B (R (R (B (H 5 0 0 0 8) (B (H 3 0 0 0 4) (H 4 4 0 0 25))))) (H 4 4 0 4 24))) (B (S
          (B (R (R (B (H 2 0 0 0 7) (H 5 5 0 0 31)))) (H 5 5 0 5 33))) (H 6 5 6 6 40))))))))
        decide +kernel
      have d3 : start 2 3 9 3 := by
        apply certified 2 3 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 3 9 4 := by
        apply certified 2 3 9 4
          (B (S (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 7) (H 2 1 0 0 6))))) (B (R (R (B (H 3 0 0 0 8) (H 2 0 0 0 4)))) (B (H 3 0 0 0 4)
          (H 4 0 0 0 4))))) (S (B (H 3 0 1 0 3) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 3 9 5 := by
        apply certified 2 3 9 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 2 0 0 0 7) (B (H 2 0 0 0 6) (H 6 5 0 0 35))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 3 9 6 := by
        apply certified 2 3 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 3 9 8 := by
        apply certified 2 3 9 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 3 9 9 := by
        apply certified 2 3 9 9
          (B (S (B (H 7 0 0 0 2) (B (H 4 0 0 0 3) (B (R (R (B (H 3 0 0 0 11) (B (H 4 0 0 0 17) (B (H 3 0 0 0 16) (H 6 5 0 0 45))))))
          (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 2 0 0 0 7) (B (H 2 0 0 0 7) (H 6 5 0 0 35))))) (B (H 3 0 0 0 4) (R (R (B (S (B (H 4 0 0 0 6)
          (H 4 4 0 0 28))) (B (S (B (H 3 0 0 0 11) (H 3 2 0 0 16))) (H 6 5 6 0 46)))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 3 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b4 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 4 c d := by
    have c1 : ∀ d, Allowed d → start 2 4 1 d := by
      have d1 : start 2 4 1 1 := by
        apply certified 2 4 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 4 1 2 := by
        apply certified 2 4 1 2
          (R (R (B (R (R (B (H 7 0 0 7 22) (H 2 2 0 2 7)))) (B (H 4 0 4 4 16) (H 6 5 6 6 29)))))
        decide +kernel
      have d3 : start 2 4 1 3 := by
        apply certified 2 4 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 1 4 := by
        apply certified 2 4 1 4
          (R (R (B (R (R (B (H 7 0 0 7 22) (H 2 2 0 2 7)))) (B (H 4 0 4 4 16) (H 6 5 6 6 29)))))
        decide +kernel
      have d5 : start 2 4 1 5 := by
        apply certified 2 4 1 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 4 1 6 := by
        apply certified 2 4 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 1 8 := by
        apply certified 2 4 1 8
          (S (B (S (B (H 2 0 0 0 2) (H 3 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 1 9 := by
        apply certified 2 4 1 9
          (S (B (S (B (H 4 0 0 0 2) (B (H 3 0 0 0 3) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 4 2 d := by
      have d1 : start 2 4 2 1 := by
        apply certified 2 4 2 1
          (S (B (R (D (S (B (S (B (H 5 0 0 0 9) (H 3 4 0 0 11))) (B (S (B (H 2 0 0 0 3) (H 3 4 0 0 12))) (H 2 0 2 0 4)))) (S (B (H 3 0 3 0 10)
          (H 2 2 2 0 8))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 2 2 := by
        apply certified 2 4 2 2
          (S (B (R (D (S (B (S (B (H 3 0 0 0 6) (B (H 3 0 0 0 7) (H 4 2 0 0 7)))) (B (S (B (H 2 0 0 0 6) (H 5 8 0 0 25))) (H 2 0 2 0 4)))) (S
          (B (H 3 0 3 0 10) (H 2 2 2 0 8))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d3 : start 2 4 2 3 := by
        apply certified 2 4 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 2 4 := by
        apply certified 2 4 2 4
          (S (B (S (B (H 2 0 0 0 1) (B (H 5 0 0 0 3) (R (R (B (H 3 0 2 0 8) (H 4 0 1 0 5))))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 2 5 := by
        apply certified 2 4 2 5
          (S (B (S (B (R (R (B (H 4 0 0 0 8) (H 2 1 0 0 6)))) (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 6) (H 6 0 0 0 5))))) (B (R (R (B
          (H 3 0 0 0 7) (B (H 2 0 0 0 8) (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d6 : start 2 4 2 6 := by
        apply certified 2 4 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 2 8 := by
        apply certified 2 4 2 8
          (S (B (S (B (H 3 0 0 0 2) (H 2 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 2 9 := by
        apply certified 2 4 2 9
          (S (B (S (B (R (R (B (H 6 0 0 0 5) (H 2 1 0 0 6)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 4 3 d := by
      have d1 : start 2 4 3 1 := by
        apply certified 2 4 3 1
          (S (B (S (B (H 2 0 0 0 2) (H 4 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 3 2 := by
        apply certified 2 4 3 2
          (B (H 4 0 0 0 1) (S (B (H 2 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 4 3 3 := by
        apply certified 2 4 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 3 4 := by
        apply certified 2 4 3 4
          (S (B (R (R (B (R (R (B (H 4 0 0 0 2) (H 5 5 0 0 19)))) (H 2 1 0 2 6)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 3 5 := by
        apply certified 2 4 3 5
          (S (B (R (R (B (R (R (B (H 3 0 0 0 1) (B (H 2 0 0 0 5) (H 3 2 0 0 8))))) (H 2 1 0 2 6)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d6 : start 2 4 3 6 := by
        apply certified 2 4 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 3 8 := by
        apply certified 2 4 3 8
          (S (B (R (R (B (R (R (B (H 3 0 0 0 1) (B (H 2 0 0 0 4) (H 5 0 0 0 2))))) (H 2 1 0 2 6)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 3 9 := by
        apply certified 2 4 3 9
          (S (B (S (B (H 2 0 0 0 2) (H 2 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 4 4 d := by
      have d1 : start 2 4 4 1 := by
        apply certified 2 4 4 1
          (S (B (S (B (R (R (B (H 4 0 0 0 3) (H 2 1 0 0 6)))) (H 4 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 4 2 := by
        apply certified 2 4 4 2
          (S (B (S (B (R (R (B (H 4 0 0 0 8) (H 2 1 0 0 6)))) (H 2 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d3 : start 2 4 4 3 := by
        apply certified 2 4 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 4 4 := by
        apply certified 2 4 4 4
          (S (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 5 0 0 0 12) (H 3 1 0 0 5))))) (H 2 1 0 2 6)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 4 5 := by
        apply certified 2 4 4 5
          (S (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 8) (B (H 3 0 0 0 9) (H 7 1 0 0 7)))))) (H 2 1 0 2 6)))) (R (R (B (H 2 0 2 2 7) (B
          (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d6 : start 2 4 4 6 := by
        apply certified 2 4 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 4 8 := by
        apply certified 2 4 4 8
          (S (B (S (B (H 2 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 4 9 := by
        apply certified 2 4 4 9
          (B (S (B (R (R (B (H 2 0 0 0 3) (H 5 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 7) (B (H 3 0 0 0 11) (H 6 5 0 0 35))))) (H 3 0 0 0 3)))) (B
          (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 4 5 d := by
      have d1 : start 2 4 5 1 := by
        apply certified 2 4 5 1
          (S (B (S (B (R (R (B (H 2 0 0 0 3) (H 5 0 0 0 3)))) (H 6 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 5 2 := by
        apply certified 2 4 5 2
          (S (B (R (D (B (H 7 0 0 0 2) (B (S (B (H 4 0 0 0 14) (B (H 3 0 0 0 7) (B (H 3 0 0 0 10) (H 4 1 0 0 15))))) (B (S (B (H 3 0 0 0 9) (B
          (H 4 0 0 0 14) (B (H 3 0 0 0 13) (H 3 0 0 0 9))))) (S (B (H 4 0 5 0 25) (B (H 4 0 4 0 21) (B (H 3 0 3 0 16) (H 4 1 4 0 23)))))))) (B
          (H 3 0 2 0 5) (B (S (B (H 3 0 0 0 14) (B (H 4 0 0 0 28) (B (H 4 0 0 0 29) (B (H 4 0 0 0 30) (H 5 5 0 0 38)))))) (B (S (B
          (H 3 0 0 0 17) (B (H 3 0 0 0 16) (H 4 4 0 0 24)))) (B (S (B (H 3 0 0 0 20) (B (H 4 0 0 0 36) (B (H 4 0 0 0 26) (B (H 4 0 0 0 29)
          (H 4 4 0 0 38)))))) (S (B (H 3 0 3 0 23) (B (H 4 0 3 0 27) (H 4 4 3 0 31)))))))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d3 : start 2 4 5 3 := by
        apply certified 2 4 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 5 4 := by
        apply certified 2 4 5 4
          (S (B (S (B (H 7 0 0 0 2) (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 6) (H 5 0 0 0 5))))) (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 10)
          (H 5 0 0 0 6))))) (R (R (B (H 3 0 1 0 6) (B (H 4 0 4 0 28) (H 5 0 1 0 7))))))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 5 5 := by
        apply certified 2 4 5 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 4 5 6 := by
        apply certified 2 4 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 5 8 := by
        apply certified 2 4 5 8
          (S (B (S (B (H 2 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 5 9 := by
        apply certified 2 4 5 9
          (S (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 10) (B (H 3 0 0 0 10) (H 7 0 0 0 6)))))) (H 3 0 0 0 2)))) (R (R (B
          (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 4 6 d := by
      have d1 : start 2 4 6 1 := by
        apply certified 2 4 6 1
          (S (B (S (B (H 6 0 0 0 2) (H 6 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 6 2 := by
        apply certified 2 4 6 2
          (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 9) (B (H 4 0 0 0 5) (H 4 3 0 0 20)))))) (R (R (B (H 2 0 1 0 4) (B (H 4 0 4 0 20)
          (H 6 5 6 0 35))))))) (S (B (H 4 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 4 6 3 := by
        apply certified 2 4 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 6 4 := by
        apply certified 2 4 6 4
          (S (B (S (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 3)))) (H 4 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 6 5 := by
        apply certified 2 4 6 5
          (S (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 7) (H 5 4 0 0 23))))) (B (R (R (B (H 5 0 0 0 4) (H 5 0 0 0 4)))) (R (R (B
          (H 3 0 2 0 8) (H 5 0 1 0 5))))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d6 : start 2 4 6 6 := by
        apply certified 2 4 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 6 8 := by
        apply certified 2 4 6 8
          (S (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 6 9 := by
        apply certified 2 4 6 9
          (S (B (S (B (H 3 0 0 0 2) (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 6) (H 4 3 0 0 21))))) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (B
          (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 4 8 d := by
      have d1 : start 2 4 8 1 := by
        apply certified 2 4 8 1
          (S (B (R (R (B (H 4 0 0 4 12) (B (H 4 0 0 4 16) (H 3 2 0 3 12))))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d2 : start 2 4 8 2 := by
        apply certified 2 4 8 2
          (S (B (S (B (H 4 0 0 0 1) (H 3 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d3 : start 2 4 8 3 := by
        apply certified 2 4 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 8 4 := by
        apply certified 2 4 8 4
          (S (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 5) (H 3 0 0 0 4))))) (R (R (B (H 4 0 4 0 16) (B (H 4 0 4 0 20) (H 3 2 3 0 15)))))))
          (R (R (B (R (R (B (H 3 0 0 0 2) (H 2 2 0 2 9)))) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d5 : start 2 4 8 5 := by
        apply certified 2 4 8 5
          (S (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 6) (H 7 0 0 0 4))))) (R (R (B (H 4 0 4 0 16) (B (H 4 0 4 0 20) (H 3 2 3 0 15)))))))
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (H 2 2 0 2 9)))) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d6 : start 2 4 8 6 := by
        apply certified 2 4 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 8 8 := by
        apply certified 2 4 8 8
          (S (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (R (R (B (H 2 0 0 0 2) (H 2 2 0 2 9)))) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 8 9 := by
        apply certified 2 4 8 9
          (S (B (S (B (R (R (B (H 4 0 0 0 10) (B (H 2 0 0 0 5) (B (H 4 0 0 0 17) (H 4 2 0 0 17)))))) (B (H 3 0 0 0 3) (H 3 0 0 0 2)))) (R (R (B
          (R (R (B (H 2 0 0 1 4) (H 2 2 0 2 9)))) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 4 9 d := by
      have d1 : start 2 4 9 1 := by
        apply certified 2 4 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 4 9 2 := by
        apply certified 2 4 9 2
          (S (B (R (D (B (S (B (H 3 0 0 0 4) (H 5 0 0 0 3))) (B (S (B (H 3 0 0 0 10) (B (H 3 0 0 0 6) (B (H 4 0 0 0 16) (H 3 1 0 0 12))))) (B
          (S (B (H 4 0 0 0 15) (B (H 4 0 0 0 18) (H 3 1 0 0 15)))) (S (B (H 5 0 3 0 14) (H 7 0 2 0 9)))))) (S (B (H 5 0 5 0 19) (B
          (H 4 0 4 0 24) (H 4 2 2 0 11)))))) (R (R (B (S (B (H 7 0 0 7 29) (H 2 2 0 2 9))) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      have d3 : start 2 4 9 3 := by
        apply certified 2 4 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 4 9 4 := by
        apply certified 2 4 9 4
          (B (S (B (H 3 0 0 0 2) (R (R (B (S (B (H 3 0 0 0 9) (H 2 2 0 0 9))) (B (H 4 0 4 0 20) (H 2 0 1 0 5))))))) (S (B (S (B (R (R (B
          (H 4 0 0 0 10) (H 5 0 0 0 4)))) (R (R (B (H 4 0 1 0 5) (H 5 0 1 0 5)))))) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 4 9 5 := by
        apply certified 2 4 9 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 4 9 6 := by
        apply certified 2 4 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 4 9 8 := by
        apply certified 2 4 9 8
          (S (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (S (B (H 7 0 0 7 29) (H 2 2 0 2 9))) (B (H 4 0 4 4 20)
          (H 6 5 6 6 35)))))))
        decide +kernel
      have d9 : start 2 4 9 9 := by
        apply certified 2 4 9 9
          (S (B (S (B (R (R (B (H 3 0 0 0 3) (H 6 0 0 0 3)))) (B (R (R (B (H 4 0 0 0 4) (B (H 2 0 0 0 6) (H 4 3 0 0 21))))) (H 3 0 0 0 2)))) (R
          (R (B (S (B (H 7 0 0 7 29) (H 2 2 0 2 9))) (B (H 4 0 4 4 20) (H 6 5 6 6 35)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 4 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b5 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 5 c d := by
    have c1 : ∀ d, Allowed d → start 2 5 1 d := by
      have d1 : start 2 5 1 1 := by
        apply certified 2 5 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 5 1 2 := by
        apply certified 2 5 1 2
          (D (B (S (B (H 3 0 0 0 2) (H 3 0 0 0 2))) (S (B (R (D (B (S (B (H 5 0 0 0 17) (B (H 4 0 0 0 24) (B (H 3 0 0 0 16) (H 6 0 0 0 7)))))
          (B (S (B (H 3 0 0 0 12) (B (H 4 0 0 0 12) (B (H 3 0 0 0 23) (B (H 3 0 0 0 12) (B (H 3 0 0 0 25) (H 7 0 0 0 12))))))) (S (B
          (H 3 0 4 0 16) (B (H 4 0 4 0 16) (B (H 3 0 7 0 30) (B (H 3 0 5 0 21) (H 7 5 18 0 89)))))))) (S (B (H 3 0 5 0 16) (B (H 3 0 4 0 18)
          (H 4 4 4 0 22)))))) (B (H 7 0 2 0 5) (H 7 0 2 0 5))))) (S (R (D (B (R (S (D (B (S (B (H 3 0 0 0 9) (H 6 0 0 0 4))) (S (B
          (H 3 0 3 0 9) (B (H 3 0 7 0 19) (B (H 3 0 4 0 12) (H 3 0 3 0 9)))))) (S (B (H 3 0 5 0 14) (H 3 3 3 0 12)))))) (B (R (S (D (B
          (H 6 0 0 0 5) (B (S (B (H 3 0 0 0 16) (B (H 4 0 0 0 19) (B (H 3 0 0 0 16) (B (H 3 0 0 0 13) (H 3 1 0 0 21)))))) (S (B (H 3 0 5 0 21)
          (B (H 3 0 5 0 23) (B (H 3 0 5 0 22) (B (H 3 0 5 0 22) (H 7 0 3 0 15)))))))) (S (B (H 4 0 8 0 32) (H 7 3 3 0 15)))))) (R (R (B
          (H 6 0 1 0 6) (R (R (B (S (B (H 7 0 0 2 14) (H 7 3 0 2 17))) (B (S (B (H 3 0 0 3 17) (H 7 3 0 2 17))) (H 7 0 2 2 11)))))))))) (R (R
          (B (R (R (B (H 7 0 0 7 35) (H 6 1 0 1 6)))) (B (R (R (B (H 3 0 0 3 17) (B (H 4 0 0 4 36) (H 7 2 0 2 16))))) (R (R (B (H 3 0 5 3 22)
          (B (H 3 0 5 3 25) (H 7 2 3 2 19)))))))))))))
        decide +kernel
      have d3 : start 2 5 1 3 := by
        apply certified 2 5 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 1 4 := by
        apply certified 2 5 1 4
          (B (S (B (H 3 0 0 0 2) (H 3 0 0 0 2))) (B (S (B (R (R (B (H 4 0 0 0 10) (B (H 2 0 0 0 6) (H 6 0 0 0 5))))) (B (R (R (B (H 4 0 0 0 12)
          (H 4 0 0 0 5)))) (B (R (R (B (H 4 0 0 0 8) (B (H 4 0 0 0 16) (B (H 2 0 0 0 8) (B (H 3 0 0 0 17) (H 7 0 0 0 9))))))) (B (H 7 0 0 0 6)
          (H 7 0 0 0 6)))))) (B (R (D (B (S (B (H 3 0 0 0 9) (B (H 2 0 0 0 6) (B (H 2 0 0 0 8) (H 6 5 0 0 45))))) (B (S (B (H 4 0 0 0 9) (B
          (H 3 0 0 0 14) (B (H 2 0 0 0 9) (B (H 3 0 0 0 10) (H 7 5 0 0 65)))))) (S (B (S (B (H 3 0 0 0 9) (H 7 12 0 0 72))) (B (H 3 0 2 0 14)
          (B (H 6 0 10 0 57) (B (H 4 0 4 0 29) (H 7 5 11 0 76)))))))) (S (B (H 5 0 5 0 30) (B (H 3 0 2 0 16) (B (H 4 0 2 0 20) (B
          (H 2 0 1 0 12) (H 3 2 2 0 22)))))))) (S (B (H 7 0 1 0 5) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 5 1 5 := by
        apply certified 2 5 1 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 8) (B (H 4 0 0 0 14) (B (H 6 0 0 0 18) (B (H 3 0 0 0 11) (H 5 0 0 0 7)))))))
          (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 5 1 6 := by
        apply certified 2 5 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 1 8 := by
        apply certified 2 5 1 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 1 9 := by
        apply certified 2 5 1 9
          (B (S (B (R (R (B (H 6 0 0 0 8) (B (H 4 0 0 0 11) (H 2 1 0 0 6))))) (H 7 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 5)
          (H 4 0 0 0 5))))) (B (R (R (B (H 4 0 0 0 7) (B (H 4 0 0 0 7) (B (H 2 0 0 0 7) (B (H 3 0 0 0 9) (H 5 3 0 0 34))))))) (R (R (B
          (H 5 0 5 0 30) (B (H 4 0 4 0 28) (B (H 2 0 1 0 8) (B (S (B (H 3 0 0 0 5) (B (H 4 0 0 0 8) (B (H 4 0 0 0 24) (B (H 4 0 0 0 26)
          (H 3 1 0 0 17)))))) (H 3 0 1 0 9)))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 5 2 d := by
      have d1 : start 2 5 2 1 := by
        apply certified 2 5 2 1
          (D (R (D (R (S (D (D (B (S (B (R (R (B (H 3 0 0 0 2) (H 3 4 0 0 12)))) (B (R (R (B (H 3 0 0 0 2) (H 4 6 0 0 19)))) (B (R (R (B
          (H 2 0 0 0 4) (H 3 3 0 0 11)))) (H 4 3 0 6 19))))) (R (R (B (H 3 0 2 0 4) (B (S (B (R (R (B (H 4 0 0 0 15) (H 6 0 0 0 9)))) (R (R (B
          (H 4 0 4 0 15) (B (H 3 0 4 0 14) (H 6 0 4 0 14))))))) (R (R (B (R (R (B (H 5 0 0 6 36) (H 3 4 0 2 17)))) (B (H 3 0 2 5 15) (B
          (H 3 0 3 6 20) (H 3 0 2 4 13))))))))))) (R (R (B (H 3 0 2 2 4) (B (R (R (B (H 3 0 0 5 13) (H 6 4 0 4 14)))) (S (B (S (B (R (R (B
          (H 3 0 0 0 15) (B (H 5 0 0 0 22) (H 3 4 0 0 21))))) (R (R (B (H 3 0 2 0 17) (H 7 22 11 0 91)))))) (S (B (S (B (H 7 0 0 4 14) (R (R (B
          (H 3 0 5 0 25) (H 6 4 4 0 24)))))) (R (R (B (H 3 0 2 5 22) (H 7 22 11 17 108))))))))))))) (R (R (B (H 3 0 2 2 4) (B (R (R (B
          (H 4 0 0 8 28) (H 4 4 0 4 15)))) (R (R (B (R (S (D (B (S (B (H 3 0 0 0 16) (H 3 2 0 0 14))) (S (B (H 3 0 7 0 23) (B (H 4 0 10 0 36)
          (H 5 2 7 0 27))))) (S (B (H 7 0 14 0 72) (B (H 7 0 14 0 97) (H 7 25 14 0 122))))))) (H 3 4 2 4 17))))))))))) (R (R (B (S (B (R (R (B
          (H 4 0 0 0 7) (B (H 3 0 0 0 11) (H 3 3 0 0 15))))) (R (R (B (H 3 0 1 0 5) (H 3 2 2 0 11)))))) (S (B (R (D (D (B (S (B (H 3 0 0 0 14)
          (B (H 4 0 0 0 18) (B (H 3 0 0 0 18) (B (H 4 0 0 0 22) (H 4 4 0 0 36)))))) (B (S (B (H 4 0 0 0 23) (B (H 3 0 0 0 25) (B (H 4 0 0 0 22)
          (B (H 3 0 0 0 36) (B (H 5 0 0 0 21) (H 6 6 0 0 78))))))) (S (B (S (B (H 3 0 0 0 32) (B (H 4 0 0 0 34) (H 6 12 0 0 65)))) (B
          (H 4 0 16 0 56) (B (H 6 0 12 0 47) (B (H 3 0 12 0 48) (B (H 5 0 6 0 27) (H 6 6 21 0 99))))))))) (S (B (H 3 0 9 0 24) (B
          (H 4 0 7 0 30) (B (H 3 0 7 0 39) (B (H 4 0 6 0 40) (H 6 12 9 0 74))))))) (B (S (B (H 3 0 0 0 8) (B (H 4 0 0 0 30) (H 4 4 0 0 20))))
          (B (S (B (H 3 0 0 0 10) (B (H 4 0 0 0 40) (B (H 5 0 0 0 54) (H 5 12 0 0 72))))) (S (B (H 3 0 2 0 12) (B (H 4 0 6 0 46) (B
          (H 5 0 8 0 74) (H 5 13 8 0 87))))))))) (R (R (B (H 3 0 2 4 13) (H 3 2 2 4 15))))))))))) (S (R (D (R (S (D (D (R (R (B (R (R (B (R (R
          (B (H 4 0 0 0 9) (H 7 2 0 0 6)))) (H 7 0 0 2 4)))) (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 2 0 0 0 8) (B (H 3 0 0 0 8)
          (H 2 0 0 0 8)))))) (B (R (R (B (H 4 0 0 0 23) (B (H 3 0 0 0 19) (B (H 3 0 0 0 17) (B (H 3 0 0 0 20) (H 7 5 0 0 80))))))) (R (R (B
          (H 3 0 4 0 17) (B (H 3 0 4 0 17) (B (H 3 0 5 0 22) (B (H 3 0 6 0 26) (H 3 0 4 0 17)))))))))) (S (B (R (R (B (H 2 0 0 2 10) (B
          (H 2 0 0 2 10) (B (H 3 0 0 2 10) (H 2 0 0 2 10)))))) (B (S (B (R (R (B (H 3 0 0 0 21) (B (H 4 0 0 0 15) (B (H 3 0 0 0 20) (B
          (H 3 0 0 0 23) (H 4 0 0 0 15))))))) (R (R (B (H 3 0 2 0 17) (B (H 3 0 2 0 17) (B (H 3 0 3 0 23) (B (H 3 0 3 0 26)
          (H 3 0 2 0 17))))))))) (R (R (B (S (B (H 3 0 0 3 26) (B (R (R (B (H 3 0 0 0 23) (H 7 11 0 0 125)))) (B (H 7 0 0 10 119)
          (H 7 22 0 11 157))))) (B (S (B (R (R (B (H 4 0 0 0 28) (H 7 11 0 0 108)))) (B (H 7 0 0 10 104) (H 7 22 0 11 140)))) (B (H 3 0 5 3 25)
          (B (H 3 0 6 3 29) (B (R (R (B (H 7 0 0 20 103) (H 7 11 0 22 123)))) (H 7 5 22 11 116))))))))))))))) (R (R (B (H 7 0 2 2 6) (B (R (R
          (B (R (R (B (H 3 0 0 0 9) (H 3 6 0 0 24)))) (H 3 4 0 4 17)))) (R (R (B (S (B (H 4 0 0 10 39) (B (R (R (B (H 3 0 0 0 13) (B
          (H 4 0 0 0 21) (H 4 8 0 0 54))))) (B (H 7 0 0 19 97) (R (R (B (H 3 0 2 0 17) (B (H 3 0 2 0 25) (H 7 17 11 0 131))))))))) (B (S (B
          (H 4 0 0 5 26) (H 7 11 0 17 97))) (B (H 3 0 3 5 31) (B (S (B (H 3 0 0 4 27) (R (R (B (H 7 0 11 0 142) (H 7 17 11 0 159)))))) (B (S (B
          (H 3 0 0 4 31) (B (H 3 0 0 4 33) (H 7 3 0 4 43)))) (H 7 22 11 17 174))))))))))))) (R (R (D (B (R (R (B (H 3 0 0 4 11)
          (H 3 4 0 4 15)))) (H 3 6 4 4 17)) (S (R (D (B (H 3 0 7 10 21) (B (H 7 0 19 26 85) (S (B (R (R (B (H 4 0 0 8 32) (H 7 10 0 10 51))))
          (H 3 4 6 6 29))))) (B (S (B (H 6 0 0 4 11) (H 4 6 0 6 21))) (H 3 2 6 6 17))))))))))) (R (S (D (B (S (B (H 3 0 0 1 5) (H 2 2 0 2 10)))
          (S (B (H 3 0 8 3 20) (B (H 6 0 6 2 17) (H 3 2 6 2 19))))) (R (R (D (S (B (S (B (R (R (B (H 3 0 0 0 7) (H 3 9 0 0 27)))) (B (R (R (B
          (H 3 0 0 0 10) (B (H 3 0 0 0 29) (H 4 12 0 0 60))))) (B (R (R (B (H 3 0 0 0 13) (B (H 3 0 0 0 45) (B (H 3 0 0 0 43)
          (H 6 12 0 0 84)))))) (R (R (B (H 3 0 3 0 16) (B (H 4 0 9 0 57) (B (H 6 0 10 0 76) (H 7 10 9 0 79)))))))))) (R (R (B (H 3 0 2 3 9)
          (H 3 6 4 6 23)))))) (B (R (R (B (H 3 0 0 3 8) (H 4 6 0 6 21)))) (R (R (B (H 3 0 1 3 9) (H 3 6 2 6 23)))))))))))))))
        decide +kernel
      have d2 : start 2 5 2 2 := by
        apply certified 2 5 2 2
          (D (R (D (R (S (D (D (R (S (D (R (S (D (B (R (R (B (R (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 4) (H 2 0 0 0 4))))) (B (H 3 0 0 0 4)
          (H 3 1 0 0 7))))) (B (H 7 0 0 0 2) (B (R (R (B (H 5 0 0 0 8) (B (H 5 0 0 0 13) (B (H 5 0 0 0 16) (B (H 4 0 0 0 20) (R (R (B
          (H 7 0 10 0 94) (B (H 4 0 4 0 42) (B (H 3 0 3 0 31) (H 6 2 8 0 83)))))))))))) (B (R (R (B (H 5 0 0 0 10) (B (H 7 0 0 5 116) (B
          (H 5 0 0 0 17) (B (H 5 0 0 0 21) (R (R (B (H 5 0 9 0 99) (B (H 4 0 4 0 50) (B (H 3 0 3 0 37) (H 6 2 8 0 98)))))))))))) (R (R (B
          (H 4 0 12 2 57) (B (H 7 0 24 4 129) (B (S (B (R (R (B (H 3 0 0 0 30) (B (H 4 0 0 0 50) (B (H 3 0 0 0 37) (H 6 0 0 0 31)))))) (B (R (R
          (B (H 3 0 0 0 35) (B (H 4 0 0 0 58) (B (H 3 0 0 0 43) (B (H 4 0 0 0 74) (B (H 5 0 0 0 72) (H 6 2 0 0 116)))))))) (B (H 7 0 0 0 37)
          (H 7 4 0 0 39))))) (B (R (R (B (H 5 0 0 10 65) (B (H 4 0 0 5 34) (B (H 3 0 0 6 40) (B (H 6 0 0 10 67) (H 6 2 0 15 107))))))) (R (R (B
          (H 7 0 13 23 162) (B (H 4 0 4 8 58) (B (H 3 0 3 6 43) (H 6 2 8 15 113)))))))))))))))) (B (R (R (B (R (R (B (H 3 0 0 0 14)
          (H 5 2 0 0 8)))) (B (R (R (B (H 3 0 0 0 15) (B (H 4 0 0 0 17) (B (H 4 0 0 0 21) (H 6 5 0 0 27)))))) (R (R (B (H 3 0 3 0 18) (B (S (B
          (H 4 0 0 0 30) (H 7 13 0 0 99))) (H 7 23 13 0 109))))))))) (R (R (B (H 5 0 2 2 8) (B (R (R (B (H 3 0 0 6 21) (B (H 4 0 0 8 38) (B
          (H 4 0 0 4 25) (H 7 23 0 19 138)))))) (B (R (R (B (H 3 0 0 6 24) (B (H 4 0 0 7 37) (H 7 23 0 19 128))))) (R (R (B (H 3 0 3 6 27)
          (H 7 23 13 19 118))))))))))))) (R (R (B (R (R (B (H 3 0 0 4 12) (H 3 1 0 1 7)))) (B (H 7 0 0 0 2) (B (R (R (B (H 3 0 0 3 21) (B
          (H 3 0 0 2 17) (B (H 6 0 0 6 62) (B (H 4 0 0 2 23) (H 7 13 0 9 117))))))) (R (R (B (H 3 0 6 3 27) (B (H 3 0 4 2 21) (B
          (H 6 0 13 6 75) (B (H 4 0 7 3 43) (H 7 13 19 9 136))))))))))))))) (S (B (H 3 0 7 4 15) (B (H 7 0 19 12 64) (B (H 4 0 10 6 47) (B (R
          (R (B (H 4 0 0 5 29) (H 4 4 0 8 50)))) (B (H 7 0 18 11 128) (H 7 22 18 11 150)))))))) (S (R (D (D (B (S (B (R (R (B (H 4 0 0 0 7)
          (H 3 6 0 0 18)))) (B (H 3 0 0 5 13) (B (R (R (B (H 4 0 0 0 14) (H 6 14 0 0 58)))) (H 3 3 0 6 21))))) (B (S (B (H 3 0 0 5 20) (B
          (H 5 0 0 11 50) (B (H 4 0 0 8 40) (H 4 4 0 8 44))))) (B (S (B (H 5 0 0 11 66) (B (H 3 0 0 6 39) (B (H 5 0 0 11 80) (B (H 6 0 0 13 99)
          (B (H 4 0 0 9 76) (B (H 5 0 0 10 86) (H 6 8 0 14 133)))))))) (B (S (B (H 5 0 0 12 93) (B (H 3 0 0 6 51) (B (H 5 0 0 11 102) (B
          (H 6 0 0 12 113) (B (H 4 0 0 9 94) (B (H 6 0 0 12 129) (H 6 8 0 14 161)))))))) (S (B (H 6 0 28 14 141) (B (H 3 0 12 6 63) (B
          (H 5 0 22 11 124) (B (H 6 0 23 12 136) (B (H 4 0 18 9 112) (B (H 6 0 21 11 134) (H 6 8 28 14 189)))))))))))) (S (B (S (B (R (R (B
          (H 4 0 0 0 15) (H 4 6 0 0 26)))) (B (H 4 0 0 3 14) (R (R (B (H 5 0 4 0 21) (H 4 5 6 0 34))))))) (B (H 3 0 7 5 27) (B (S (B
          (H 6 0 0 14 102) (H 6 19 0 14 121))) (B (H 5 0 16 12 109) (H 6 28 20 14 161))))))) (S (R (D (B (R (R (B (R (R (B (H 3 0 0 0 17)
          (H 4 4 0 0 16)))) (B (H 4 0 0 3 13) (B (H 7 0 0 3 16) (B (H 4 0 0 3 20) (B (H 5 0 0 6 48) (B (R (R (B (H 3 0 0 0 63) (B
          (H 4 0 0 0 58) (B (H 4 0 0 0 86) (B (H 4 0 0 0 120) (H 6 8 0 0 113))))))) (H 7 5 0 4 41))))))))) (B (R (R (B (R (R (B (H 3 0 0 0 30)
          (H 4 5 0 0 28)))) (B (H 4 0 0 4 24) (B (H 4 0 0 3 22) (R (R (B (H 3 0 9 0 57) (B (H 4 0 10 0 72) (B (H 6 0 15 0 118)
          (H 6 8 11 0 98))))))))))) (B (R (R (B (H 4 0 0 5 32) (B (H 7 0 0 4 30) (B (H 4 0 0 4 36) (B (H 4 0 0 3 31) (R (R (B (H 3 0 9 0 78) (B
          (H 5 0 16 0 151) (H 6 8 11 0 116))))))))))) (R (R (B (H 4 0 9 5 41) (B (H 7 0 7 4 37) (B (H 7 0 8 4 51) (B (H 7 0 7 4 47) (B (S (B
          (H 4 0 0 3 40) (H 7 7 0 4 59))) (R (R (B (H 3 0 9 12 99) (H 6 9 12 17 149)))))))))))))) (R (R (B (R (R (B (H 3 0 0 5 22) (B
          (H 4 0 0 3 20) (H 4 9 0 4 36))))) (B (R (R (B (H 4 0 0 5 30) (B (H 4 0 0 5 40) (H 7 7 0 3 33))))) (B (R (R (B (H 7 0 0 14 114)
          (H 7 7 0 3 31)))) (B (R (R (B (H 7 0 0 14 139) (H 7 32 0 14 171)))) (H 7 25 14 32 164)))))))))))))))) (D (R (S (D (D (B (S (B (R (R
          (B (H 5 0 0 0 6) (H 6 0 0 0 4)))) (H 7 0 0 0 3))) (B (H 7 0 0 0 2) (B (R (R (B (H 3 0 0 2 23) (B (H 4 0 0 2 29) (B (H 5 0 0 2 36)
          (H 6 7 0 4 66)))))) (B (R (R (B (H 3 0 0 2 31) (R (R (B (H 3 0 6 0 51) (B (H 5 0 11 0 102) (H 6 6 10 0 104)))))))) (S (B
          (H 3 0 12 6 57) (B (H 5 0 22 11 113) (H 6 6 21 10 115)))))))) (B (S (B (H 7 0 0 0 2) (B (R (R (B (H 3 0 0 0 21) (H 6 13 0 0 79)))) (B
          (H 4 0 0 9 65) (H 6 26 0 13 118))))) (B (R (R (B (H 3 0 0 8 19) (B (R (R (B (H 4 0 0 0 25) (H 7 4 0 0 18)))) (B (H 4 0 0 7 23) (R (R
          (B (H 4 0 6 0 48) (B (H 6 0 10 0 98) (H 6 21 10 0 121)))))))))) (B (R (R (B (H 3 0 0 8 25) (B (H 4 0 0 4 16) (B (H 4 0 0 4 17) (B
          (H 4 0 0 7 31) (R (R (B (H 5 0 11 0 111) (H 6 21 10 0 125)))))))))) (R (R (B (H 3 0 6 8 31) (B (R (R (B (H 4 0 0 12 70) (B
          (H 5 0 0 6 42) (H 7 9 0 7 59))))) (B (S (B (H 7 0 0 4 22) (R (R (B (H 4 0 12 0 91) (H 7 9 7 0 60)))))) (B (R (R (B (H 5 0 0 16 116)
          (B (H 6 0 0 12 101) (H 6 16 0 12 117))))) (R (R (B (H 5 0 11 16 127) (H 6 21 10 15 140)))))))))))))) (R (R (B (R (R (B (H 3 0 0 5 14)
          (H 3 6 0 4 17)))) (B (R (R (B (H 4 0 0 8 36) (B (H 7 0 0 14 86) (B (H 4 0 0 6 42) (H 7 25 0 14 136)))))) (B (R (R (B (H 7 0 0 14 79)
          (B (H 7 0 0 14 104) (H 7 25 0 14 129))))) (B (R (R (B (H 7 0 0 14 97) (H 7 25 0 14 122)))) (H 7 18 14 25 115)))))))))) (S (B
          (H 5 0 5 10 25) (B (H 4 0 4 8 32) (B (H 7 0 7 14 72) (B (H 7 0 7 14 90) (H 7 18 7 14 108))))))))) (S (R (D (R (S (D (R (S (D (R (S (D
          (D (R (R (B (S (B (H 7 0 0 0 2) (B (R (R (B (H 4 0 0 0 10) (B (H 3 0 0 0 11) (B (H 3 0 0 0 17) (H 6 0 0 0 11)))))) (B (R (R (B
          (H 3 0 0 0 15) (H 6 0 0 0 14)))) (H 6 3 0 0 17))))) (B (H 4 0 2 0 6) (B (S (B (R (R (B (H 4 0 0 0 13) (H 2 0 0 0 10)))) (B
          (H 7 0 0 5 87) (H 7 27 0 5 114)))) (S (B (H 2 0 2 0 12) (S (B (S (B (R (R (B (H 3 0 0 0 25) (B (H 4 0 0 0 20) (H 4 0 0 0 19))))) (B
          (R (R (B (H 3 0 0 0 31) (B (H 4 0 0 0 40) (B (H 5 0 0 0 30) (H 7 4 0 0 124)))))) (R (R (B (H 3 0 6 0 37) (B (H 7 0 23 0 138) (B
          (H 6 0 18 0 111) (H 7 4 23 0 147))))))))) (S (B (S (B (R (R (B (H 6 0 0 0 22) (B (H 4 0 0 0 23) (H 7 4 0 0 111))))) (R (R (B
          (H 7 0 3 0 25) (H 7 4 14 0 121)))))) (S (B (S (B (H 4 0 0 0 25) (R (R (B (H 7 0 23 0 148) (B (H 6 0 18 0 119) (H 7 4 23 0 157)))))))
          (S (B (R (R (B (H 6 0 0 12 117) (H 7 4 0 14 144)))) (R (R (B (R (R (B (H 6 0 0 18 127) (H 7 14 0 23 177))))
          (H 7 4 23 14 167))))))))))))))))))) (R (R (D (B (R (R (B (R (R (B (H 3 0 0 0 16) (B (H 3 0 0 0 20) (H 3 4 0 0 20))))) (B
          (H 3 0 0 4 16) (H 6 3 0 3 17))))) (B (H 4 0 2 2 10) (B (H 7 0 22 27 126) (B (R (R (B (H 6 0 0 6 50) (B (H 4 0 0 4 35)
          (H 7 23 0 19 188))))) (R (R (B (S (B (H 4 0 0 4 37) (H 7 33 0 19 208))) (H 7 23 33 19 198)))))))) (B (S (B (H 4 0 0 2 8) (B
          (H 7 0 0 27 104) (B (R (R (B (H 5 0 0 0 60) (B (H 4 0 0 0 31) (H 7 23 0 0 169))))) (R (R (B (S (B (H 4 0 0 0 33) (H 7 10 0 0 62)))
          (H 7 23 33 0 179)))))))) (B (S (B (R (R (B (H 3 0 0 0 29) (H 7 27 0 0 109)))) (B (R (R (B (H 3 0 0 0 21) (B (H 4 0 0 0 27)
          (H 7 23 0 0 150))))) (R (R (B (S (B (H 4 0 0 0 29) (H 7 12 0 0 65))) (H 7 23 33 0 160))))))) (B (S (B (R (R (B (H 4 0 0 0 19) (B
          (H 4 0 0 0 23) (H 4 8 0 0 50))))) (R (R (B (S (B (H 4 0 0 0 46) (H 4 12 0 0 58))) (H 4 8 12 0 54)))))) (B (H 3 0 9 6 28) (B (R (R (B
          (R (R (B (H 4 0 0 0 25) (H 6 22 0 0 98)))) (H 7 23 0 33 135)))) (B (R (R (B (R (R (B (H 4 0 0 0 28) (H 6 26 0 0 125))))
          (H 6 18 0 26 117)))) (S (B (R (R (B (H 4 0 0 3 31) (B (H 4 0 0 3 35) (H 7 23 0 14 187))))) (R (R (B (S (B (H 6 0 0 6 82)
          (H 7 33 0 14 207))) (H 7 23 33 14 197)))))))))))))))) (R (R (D (B (R (R (B (H 3 0 0 7 18) (B (H 4 0 0 8 31) (B (H 3 0 0 5 25)
          (H 3 4 0 4 24)))))) (B (H 4 0 2 2 10) (B (R (R (B (H 7 0 0 4 26) (H 7 22 0 18 135)))) (B (S (B (R (R (B (H 4 0 0 0 36)
          (H 6 10 0 0 83)))) (H 7 18 0 22 164))) (S (B (S (B (H 5 0 0 14 116) (H 7 29 0 19 184))) (B (S (B (H 6 0 0 10 98) (H 7 29 0 19 199)))
          (R (R (B (H 4 0 4 8 52) (B (H 4 0 3 6 43) (H 6 9 8 14 114)))))))))))) (S (R (D (B (R (R (B (H 4 0 0 2 8) (B (H 7 0 0 22 94)
          (H 4 12 0 8 48))))) (B (H 3 0 6 9 27) (B (H 3 0 8 12 49) (B (H 6 0 6 10 54) (B (H 4 0 4 6 39) (H 7 33 19 29 218)))))) (S (R (D (B (S
          (B (R (R (B (H 5 0 0 0 24) (B (H 3 0 0 0 41) (B (H 3 0 0 0 27) (B (H 4 0 0 0 35) (H 7 12 0 0 76))))))) (R (R (B (H 3 0 9 0 30) (B
          (H 3 0 12 0 53) (B (H 3 0 6 0 33) (B (H 4 0 6 0 41) (H 7 12 11 0 87))))))))) (B (S (B (R (R (B (H 3 0 0 0 23) (B (H 4 0 0 0 31) (B
          (H 4 0 0 0 66) (H 7 33 0 0 209)))))) (R (R (B (H 3 0 6 0 29) (B (H 4 0 6 0 37) (B (H 4 0 11 0 77) (H 7 33 29 0 238)))))))) (B (S (B
          (R (R (B (H 5 0 0 0 45) (B (H 4 0 0 0 40) (H 7 33 0 0 219))))) (R (R (B (H 5 0 8 0 53) (B (H 4 0 6 0 46) (H 7 33 29 0 248))))))) (S
          (B (R (R (B (R (R (B (H 4 0 0 0 41) (H 4 12 0 0 68)))) (H 7 33 0 43 229)))) (R (R (B (R (R (B (H 4 0 0 6 47) (H 4 12 0 8 76))))
          (H 7 33 29 43 258))))))))) (B (S (B (R (R (B (H 3 0 0 0 17) (B (H 4 0 0 0 25) (B (H 4 0 0 0 55) (H 7 33 0 0 180)))))) (B (R (R (B
          (H 5 0 0 0 37) (B (H 4 0 0 0 34) (H 7 33 0 0 190))))) (R (R (B (S (B (H 4 0 0 0 35) (H 4 12 0 0 60))) (H 7 33 43 0 200))))))) (B (S
          (B (R (R (B (H 5 0 0 0 29) (B (H 4 0 0 0 28) (H 4 12 0 0 62))))) (R (R (B (S (B (H 4 0 0 0 29) (H 4 12 0 0 52)))
          (H 4 12 16 0 66)))))) (B (H 3 0 12 9 31) (S (B (S (B (R (R (B (H 4 0 0 0 50) (H 6 22 0 0 105)))) (B (R (R (B (H 4 0 0 0 48)
          (H 6 26 0 0 133)))) (R (R (B (H 4 0 4 0 44) (B (H 4 0 3 0 40) (H 7 33 14 0 217)))))))) (B (R (R (B (H 7 0 0 5 67) (B (H 4 0 0 3 43)
          (H 6 22 0 9 158))))) (R (R (B (S (B (H 6 0 0 6 100) (H 6 20 0 6 120))) (H 6 22 29 9 165)))))))))))))))))))))) (R (S (D (D (B (S (B
          (H 2 0 0 2 8) (B (H 2 0 0 2 10) (B (H 4 0 0 2 14) (H 2 2 0 2 14))))) (B (R (R (B (R (R (B (H 4 0 0 0 19) (B (H 3 0 0 0 19) (B
          (H 4 0 0 0 33) (B (H 3 0 0 0 34) (H 7 13 0 0 124))))))) (B (R (R (B (H 4 0 0 0 39) (B (H 3 0 0 0 21) (B (H 6 0 0 0 44)
          (H 5 4 0 0 41)))))) (R (R (B (H 4 0 4 0 42) (B (H 3 0 2 0 23) (B (H 6 0 4 0 48) (B (H 3 0 3 0 40) (B (H 4 0 4 0 62)
          (H 7 13 9 0 153)))))))))))) (B (S (B (H 3 0 0 2 25) (B (H 5 0 0 5 65) (B (H 4 0 0 2 31) (B (H 3 0 0 3 46) (B (H 4 0 0 4 64)
          (H 6 9 0 7 130))))))) (B (S (B (H 5 0 0 5 80) (B (H 4 0 0 2 37) (B (H 4 0 0 4 74) (B (H 3 0 0 3 58) (H 6 9 0 7 150)))))) (S (B (S (B
          (H 4 0 0 2 43) (H 7 43 0 10 249))) (B (H 7 0 43 10 220) (B (H 4 0 16 4 90) (B (H 3 0 12 3 70) (H 6 9 29 7 179)))))))))) (S (B (R (R
          (B (R (R (B (H 3 0 0 0 20) (B (H 5 0 0 0 33) (H 5 12 0 0 53))))) (B (H 4 0 0 6 19) (B (R (R (B (H 3 0 0 0 26) (H 4 12 0 0 49)))) (B
          (H 4 0 0 12 43) (H 7 11 0 33 117))))))) (B (H 3 0 9 3 33) (B (H 3 0 6 2 31) (B (H 6 0 20 7 133) (B (H 4 0 6 2 49)
          (H 7 43 29 10 278)))))))) (S (B (R (R (B (H 4 0 0 2 8) (R (R (B (H 4 0 2 0 12) (B (H 6 0 3 0 23) (H 6 4 3 0 27)))))))) (B
          (H 3 0 5 3 25) (B (H 7 0 4 3 31) (B (H 5 0 3 2 28) (B (R (S (D (B (S (B (H 4 0 0 0 90) (B (H 4 0 0 0 76) (H 6 6 0 0 79)))) (B (S (B
          (H 4 0 0 0 104) (H 6 6 0 0 83))) (H 6 10 6 0 87))) (B (H 5 0 8 0 54) (H 7 11 29 0 212))))) (H 7 8 4 3 54))))))))))))) (R (R (D (S (B
          (R (R (B (R (R (B (H 3 0 0 0 12) (H 3 9 0 0 24)))) (H 3 6 0 9 21)))) (R (R (B (R (R (B (H 3 0 0 4 16) (B (H 3 0 0 3 18) (B
          (H 6 0 0 4 33) (H 7 7 0 4 39)))))) (B (H 4 0 2 4 12) (B (R (R (B (H 3 0 0 4 24) (R (R (B (H 3 0 8 0 37) (H 4 4 8 0 40))))))) (B (S (B
          (R (R (B (H 3 0 0 0 28) (H 5 14 0 0 74)))) (B (H 3 0 0 8 39) (B (R (R (B (H 3 0 0 0 36) (H 7 8 0 0 52)))) (B (H 7 0 0 8 48)
          (H 7 4 0 8 52)))))) (H 7 4 3 6 29))))))))) (B (H 3 0 10 7 21) (B (R (R (B (H 3 0 0 6 16) (H 7 19 0 26 85)))) (B (H 4 0 14 10 43) (B
          (S (B (R (R (B (H 4 0 0 0 35) (B (H 4 0 0 0 18) (H 4 8 0 0 58))))) (R (R (B (H 7 0 6 0 28) (H 4 8 12 0 62)))))) (R (R (B (R (R (B
          (H 5 0 0 5 45) (B (H 7 0 0 3 36) (H 7 7 0 3 43))))) (B (H 4 0 2 4 20) (B (H 7 0 3 7 37) (B (H 7 0 3 7 42)
          (H 7 4 3 6 41))))))))))))))))) (R (S (D (R (R (B (S (B (R (R (B (H 3 0 0 0 6) (H 2 2 0 0 10)))) (H 7 4 0 2 11))) (S (B (R (R (B
          (H 4 0 0 4 21) (H 2 2 0 2 12)))) (R (R (B (H 3 0 8 3 23) (B (S (B (H 6 0 0 6 64) (H 7 26 0 7 106))) (B (H 4 0 14 4 51) (B (S (B
          (H 4 0 0 4 50) (B (H 4 0 0 4 62) (H 4 12 0 4 74)))) (H 7 3 6 2 29)))))))))))) (R (R (B (R (R (B (H 3 0 0 2 8) (H 7 4 0 2 13)))) (S (B
          (R (R (B (H 4 0 0 4 29) (H 3 9 0 3 30)))) (R (R (B (H 3 0 5 3 26) (B (H 4 0 8 4 56) (B (H 7 0 14 7 121) (H 7 6 3 2 35))))))))))))))))))
        decide +kernel
      have d3 : start 2 5 2 3 := by
        apply certified 2 5 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 2 4 := by
        apply certified 2 5 2 4
          (B (H 2 0 0 0 1) (B (H 7 0 0 0 2) (B (S (B (R (R (B (H 3 0 0 0 10) (B (H 2 0 0 0 8) (H 4 0 0 0 6))))) (B (R (R (B (H 4 0 0 0 12) (B
          (H 3 0 0 0 14) (H 3 0 0 0 7))))) (B (R (R (B (H 3 0 0 0 15) (B (H 3 0 0 0 9) (B (H 3 0 0 0 22) (B (H 3 0 0 0 17) (B (H 4 0 0 0 26) (B
          (H 4 0 0 0 18) (H 6 0 0 0 12))))))))) (B (H 6 0 0 0 7) (H 6 0 0 0 7)))))) (S (B (R (D (S (B (S (B (H 4 0 0 0 12) (H 2 2 0 0 12))) (B
          (H 2 0 2 0 10) (B (H 2 0 2 0 10) (B (H 3 0 4 0 19) (B (H 4 0 2 0 10) (H 2 0 2 0 10))))))) (S (B (H 4 0 4 0 25) (H 2 2 2 0 14))))) (B
          (R (D (S (B (S (B (H 3 0 0 0 15) (H 3 2 0 0 10))) (B (H 6 0 2 0 11) (B (H 4 0 2 0 11) (B (S (B (H 4 0 0 0 18) (H 4 3 0 0 19))) (B
          (H 4 0 6 0 34) (B (H 3 0 3 0 18) (B (H 4 0 4 0 24) (B (H 4 0 5 0 35) (H 6 5 10 0 77)))))))))) (B (S (B (H 3 0 0 0 17) (B
          (H 3 0 0 0 23) (B (H 5 0 0 0 21) (H 4 4 0 0 35))))) (B (H 6 0 2 0 13) (S (B (H 4 0 4 0 37) (B (H 3 0 3 0 29) (H 7 2 1 0 17)))))))) (B
          (H 7 0 1 0 7) (H 7 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 5 2 5 := by
        apply certified 2 5 2 5
          (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 2 0 0 0 4) (H 2 0 0 0 4))))) (B (R (R (B (H 3 0 0 0 10) (B (H 3 0 0 0 9) (B (H 4 0 0 0 11)
          (H 6 0 0 0 6)))))) (R (R (B (H 3 0 1 0 5) (H 3 0 1 0 5))))))) (B (S (B (R (R (B (H 4 0 0 0 9) (B (H 4 0 0 0 16) (B (H 2 0 0 0 6)
          (H 2 0 0 0 6)))))) (B (H 5 0 0 0 4) (B (H 6 0 0 0 5) (H 6 0 0 0 5))))) (B (S (B (H 7 0 0 0 4) (B (H 5 0 0 0 5) (B (H 6 0 0 0 6)
          (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 5 2 6 := by
        apply certified 2 5 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 2 8 := by
        apply certified 2 5 2 8
          (B (S (B (H 2 0 0 0 2) (H 2 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 2 9 := by
        apply certified 2 5 2 9
          (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 8) (H 2 0 0 0 4))))) (B (H 4 0 0 0 3) (H 4 0 0 0 3)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 5 3 d := by
      have d1 : start 2 5 3 1 := by
        apply certified 2 5 3 1
          (S (D (R (D (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 7 0 0 0 3)))) (R (R (B (H 3 0 3 0 7) (H 4 0 2 0 5))))))) (B (R (S (D (B
          (H 7 0 0 0 3) (S (B (H 3 0 4 0 12) (B (H 2 0 3 0 9) (B (S (B (H 3 0 0 0 15) (H 3 4 0 0 17))) (H 6 5 16 0 59)))))) (B (H 2 0 4 0 10)
          (B (S (B (H 4 0 0 0 23) (H 4 4 0 0 18))) (H 6 4 4 0 19)))))) (H 3 2 0 2 6))) (B (S (B (R (R (B (H 3 0 0 0 6) (B (H 5 0 0 0 26)
          (H 3 3 0 0 13))))) (H 6 2 0 2 6))) (H 3 2 2 2 6)))) (H 3 0 2 0 2)))
        decide +kernel
      have d2 : start 2 5 3 2 := by
        apply certified 2 5 3 2
          (B (H 4 0 0 0 1) (S (B (H 6 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 5 3 3 := by
        apply certified 2 5 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 3 4 := by
        apply certified 2 5 3 4
          (B (S (B (R (R (B (H 3 0 0 0 7) (H 4 3 0 0 15)))) (B (R (R (B (H 2 0 0 0 5) (H 3 0 0 0 4)))) (R (R (B (H 2 0 1 0 6) (B (H 4 0 4 0 24)
          (B (S (B (H 4 0 0 0 24) (B (H 5 0 0 0 10) (H 5 1 0 0 11)))) (H 3 0 1 0 7))))))))) (B (S (B (H 4 0 0 0 3) (H 4 0 0 0 3))) (S (B (S (B
          (R (R (B (H 4 0 0 0 5) (B (H 4 0 0 0 20) (H 4 0 0 0 6))))) (R (R (B (H 4 0 1 0 6) (B (H 3 0 2 0 10) (H 5 0 1 0 7))))))) (B
          (H 4 0 1 0 5) (H 4 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 5 3 5 := by
        apply certified 2 5 3 5
          (B (H 3 0 0 0 1) (B (S (B (H 3 0 0 0 3) (B (R (R (B (H 3 0 0 0 6) (B (H 2 0 0 0 8) (B (H 2 0 0 0 8) (H 4 0 0 0 7))))))
          (H 3 0 0 0 4)))) (S (B (H 3 0 1 0 4) (H 5 0 1 0 4)))))
        decide +kernel
      have d6 : start 2 5 3 6 := by
        apply certified 2 5 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 3 8 := by
        apply certified 2 5 3 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 3 9 := by
        apply certified 2 5 3 9
          (B (H 7 0 0 0 1) (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 5) (H 3 0 0 0 5))))) (B (R (R (B (H 4 0 0 0 8) (H 7 0 0 0 5)))) (B (R
          (R (B (H 3 0 0 0 6) (B (H 3 0 0 0 12) (H 4 0 0 0 7))))) (B (R (R (B (H 3 0 0 0 16) (B (H 3 0 0 0 11) (B (H 3 0 0 0 14) (B
          (H 2 0 0 0 12) (B (H 3 0 0 0 19) (H 4 2 0 0 34)))))))) (B (H 3 0 0 0 7) (B (R (R (B (H 3 0 0 0 9) (H 4 0 0 0 9)))) (B (R (R (B
          (H 3 0 0 0 10) (B (H 3 0 0 0 14) (B (H 3 0 0 0 16) (B (H 3 0 0 0 17) (H 4 0 0 0 13))))))) (H 5 0 0 0 9))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 5 4 d := by
      have d1 : start 2 5 4 1 := by
        apply certified 2 5 4 1
          (R (D (B (R (R (B (H 4 0 0 0 2) (H 5 1 0 0 3)))) (B (S (B (H 4 0 0 4 18) (B (H 6 0 0 6 34) (B (R (R (B (H 3 0 0 0 14) (B
          (H 4 0 0 0 6) (B (H 2 0 0 0 6) (B (H 4 0 0 0 19) (H 4 4 0 0 35))))))) (H 6 5 0 6 43))))) (S (B (H 4 0 6 4 24) (B (R (R (B
          (H 4 0 0 0 2) (H 7 7 0 12 57)))) (B (R (S (D (B (H 3 0 3 0 14) (H 4 9 5 0 33)) (B (H 4 0 9 0 28) (B (H 3 0 3 0 11) (B (H 2 0 2 0 8)
          (B (H 4 0 4 0 18) (H 4 4 9 0 44)))))))) (H 6 5 10 6 53))))))) (D (R (R (B (H 4 0 0 0 2) (S (B (R (R (B (H 2 0 0 2 8) (B
          (H 4 0 0 4 28) (B (H 5 0 0 5 39) (H 6 10 0 6 59)))))) (B (R (R (B (H 3 0 0 3 19) (B (H 6 0 0 6 54) (B (H 5 0 0 5 51)
          (H 6 10 0 6 74)))))) (R (R (B (H 3 0 6 3 25) (B (H 6 0 15 6 69) (B (H 5 0 12 5 63) (H 6 10 15 6 89)))))))))))) (S (B (H 5 0 5 5 25)
          (B (H 4 0 4 4 32) (B (H 7 0 7 7 72) (B (H 7 0 7 7 90) (H 7 18 7 7 108)))))))))
        decide +kernel
      have d2 : start 2 5 4 2 := by
        apply certified 2 5 4 2
          (B (S (B (H 2 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 4 0 0 0 9) (H 4 3 0 0 19)))) (B (H 6 0 0 0 4) (H 6 0 0 0 4)))) (S (B (R
          (R (B (H 3 0 0 3 12) (H 4 0 0 1 5)))) (B (H 6 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 5 4 3 := by
        apply certified 2 5 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 4 4 := by
        apply certified 2 5 4 4
          (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 6) (H 2 1 0 0 6))))) (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 5) (H 7 0 0 0 5))))) (B (R
          (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 11) (H 7 0 0 0 6))))) (B (H 4 0 0 0 5) (H 4 0 0 0 5)))))) (B (S (B (R (R (B (H 3 0 0 0 6)
          (H 3 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 8) (H 7 0 0 0 5)))) (B (R (R (B (H 3 0 0 0 13) (H 4 0 0 0 6)))) (B (R (R (B (H 3 0 0 0 15) (B
          (H 3 0 0 0 9) (H 5 0 0 0 8))))) (R (R (B (H 3 0 2 0 17) (B (H 3 0 1 0 10) (B (H 3 0 1 0 12) (B (S (B (H 3 0 0 0 15) (B (H 3 0 0 0 16)
          (H 3 1 0 0 17)))) (B (S (B (H 3 0 0 0 21) (B (H 3 0 0 0 17) (H 4 1 0 0 17)))) (H 4 0 1 0 12))))))))))))) (B (S (B (R (R (B
          (H 3 0 0 0 12) (H 4 3 0 0 23)))) (B (H 7 0 0 0 5) (H 7 0 0 0 5)))) (S (B (H 6 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 5 4 5 := by
        apply certified 2 5 4 5
          (B (S (B (R (R (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 11) (B (H 4 0 0 0 7) (H 3 1 0 0 12)))))) (B
          (H 5 0 0 0 4) (B (H 6 0 0 0 5) (H 6 0 0 0 5)))))) (B (S (B (R (R (B (H 3 0 0 0 8) (H 5 0 0 0 4)))) (B (H 7 0 0 0 4) (B (H 5 0 0 0 5)
          (B (H 6 0 0 0 6) (H 6 0 0 0 6)))))) (B (S (B (R (R (B (H 3 0 0 0 8) (H 4 3 0 0 23)))) (H 7 0 0 0 4))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 5 4 6 := by
        apply certified 2 5 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 4 8 := by
        apply certified 2 5 4 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 4 9 := by
        apply certified 2 5 4 9
          (B (S (B (H 5 0 0 0 2) (B (H 6 0 0 0 3) (H 3 0 0 0 3)))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 5 5 d := by
      have d1 : start 2 5 5 1 := by
        apply certified 2 5 5 1
          (D (B (S (B (H 5 0 0 0 2) (B (H 3 0 0 0 3) (H 6 0 0 0 3)))) (S (B (R (R (B (H 2 0 0 2 5) (H 4 0 0 2 5)))) (B (H 6 0 2 0 5)
          (H 3 0 2 0 5))))) (S (R (D (R (R (B (H 5 0 1 0 3) (R (R (B (R (R (B (R (R (B (H 2 0 0 0 10) (H 3 5 0 0 19)))) (H 6 2 0 2 8)))) (B (R
          (R (B (H 4 0 0 8 28) (R (R (B (S (B (H 3 0 0 0 23) (H 4 3 0 0 17))) (H 3 4 3 0 19))))))) (H 3 0 2 2 7)))))))) (R (R (B (H 3 0 2 2 7)
          (H 3 2 2 2 9))))))))
        decide +kernel
      have d2 : start 2 5 5 2 := by
        apply certified 2 5 5 2
          (D (S (R (D (S (R (D (B (S (B (H 2 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 14) (B (H 3 0 0 0 18) (B
          (H 3 0 0 0 12) (H 3 0 0 0 10))))))) (R (R (B (H 4 0 4 0 32) (B (S (B (H 2 0 0 0 12) (H 3 2 0 0 17))) (B (S (B (H 3 0 0 0 13)
          (H 4 1 0 0 12))) (B (S (B (H 3 0 0 0 18) (B (H 3 0 0 0 8) (B (H 2 0 0 0 16) (H 3 2 0 0 21))))) (H 3 0 1 0 11))))))))) (B (R (R (B (R
          (R (B (H 3 0 0 0 26) (H 7 7 0 0 79)))) (B (H 3 0 0 1 15) (B (H 3 0 0 1 13) (B (R (R (B (H 3 0 0 0 20) (B (H 3 0 0 0 19) (B
          (H 2 0 0 0 20) (H 3 2 0 0 26)))))) (B (R (R (B (H 3 0 0 0 19) (B (H 3 0 0 0 22) (B (H 3 0 0 0 11) (B (H 2 0 0 0 22)
          (H 3 2 0 0 28))))))) (H 3 0 0 1 15)))))))) (B (R (R (B (R (R (B (H 3 0 0 0 35) (H 7 7 0 0 104)))) (B (H 3 0 0 1 20) (B (H 3 0 0 1 17)
          (B (H 3 0 0 1 19) (B (R (R (B (H 3 0 0 0 27) (B (H 3 0 0 0 25) (B (H 2 0 0 0 26) (H 3 2 0 0 33)))))) (B (R (R (B (H 3 0 0 0 27) (B
          (H 3 0 0 0 29) (B (H 3 0 0 0 14) (B (H 2 0 0 0 28) (H 3 2 0 0 35))))))) (H 3 0 0 1 20))))))))) (S (B (S (B (R (R (B (H 3 0 0 0 44)
          (H 7 0 0 0 19)))) (H 7 3 0 0 22))) (B (H 7 0 3 0 19) (B (H 3 0 3 0 17) (B (H 4 0 3 0 18) (B (R (R (B (H 4 0 0 6 35) (H 6 0 0 4 23))))
          (B (H 6 0 4 0 23) (H 7 0 3 0 19)))))))))))) (S (B (S (B (R (R (B (H 4 0 0 0 7) (H 3 0 0 0 6)))) (H 4 2 0 0 8))) (B (H 3 0 2 0 8) (B
          (R (D (S (B (S (B (H 4 0 0 0 15) (B (H 2 0 0 0 24) (H 3 4 0 0 27)))) (B (S (B (H 2 0 0 0 20) (H 3 4 0 0 23))) (B (H 3 0 4 0 19) (B
          (H 3 0 4 0 18) (B (H 3 0 5 0 25) (B (H 3 0 5 0 24) (H 3 0 4 0 19)))))))) (S (B (H 4 0 3 0 18) (B (H 2 0 4 0 28) (H 3 4 4 0 31))))))
          (B (R (R (B (H 4 0 0 5 30) (B (H 3 0 0 4 24) (H 7 0 0 3 19))))) (B (R (R (B (H 4 0 0 5 36) (H 7 0 0 3 22)))) (H 7 3 3 0 25))))))))))
          (B (R (R (B (H 2 0 0 4 8) (R (R (B (H 5 0 5 0 30) (H 3 4 1 0 13))))))) (R (R (B (R (R (B (H 5 0 0 10 35) (H 3 5 0 4 19)))) (B (R (R
          (B (H 3 0 0 4 14) (H 3 2 0 2 10)))) (R (R (B (H 3 0 1 4 15) (H 3 4 1 4 19)))))))))))) (S (R (D (R (S (D (R (S (D (R (S (D (R (R (B (R
          (R (B (R (R (B (H 3 0 0 0 7) (H 2 2 0 0 6)))) (H 2 0 0 2 4)))) (S (B (H 4 0 1 0 5) (R (R (B (R (R (B (R (R (B (H 3 0 0 0 14)
          (H 3 4 0 0 19)))) (H 3 3 0 4 18)))) (B (H 3 0 4 3 15) (B (R (R (B (H 3 0 0 5 17) (H 3 3 0 4 18)))) (B (H 3 0 5 3 17) (B (S (B
          (H 7 0 0 17 87) (H 3 5 0 3 22))) (H 3 0 4 3 15))))))))))))) (R (R (B (H 2 0 2 2 6) (B (R (R (B (R (R (B (H 3 0 0 0 13)
          (H 4 9 0 0 40)))) (B (H 3 0 0 4 19) (H 3 4 0 4 23))))) (B (R (R (B (H 3 0 0 4 18) (H 3 4 0 4 22)))) (H 3 3 4 4 21))))))))) (R (R (B
          (H 4 0 1 1 5) (R (R (B (S (B (H 7 0 0 2 10) (H 3 5 0 3 21))) (B (R (S (D (B (S (B (H 4 0 0 0 13) (B (H 3 0 0 0 19) (H 4 6 0 0 36))))
          (B (S (B (H 4 0 0 0 29) (B (H 3 0 0 0 25) (H 6 6 0 0 50)))) (S (B (H 4 0 8 0 37) (B (H 3 0 6 0 31) (H 6 6 10 0 60)))))) (S (B
          (H 4 0 2 0 15) (H 4 9 4 0 37)))))) (B (H 3 0 4 3 21) (H 3 3 4 3 24)))))))))))) (R (R (B (R (R (B (R (R (B (H 2 0 0 0 10)
          (H 3 3 0 0 13)))) (H 2 2 0 2 8)))) (R (R (B (H 3 0 2 2 9) (B (H 3 0 3 4 19) (H 3 4 3 4 23))))))))))) (D (B (R (R (B (R (R (B
          (H 3 0 0 0 11) (H 4 1 0 0 6)))) (B (R (R (B (H 2 0 0 0 12) (B (H 4 0 0 0 26) (H 7 2 0 0 16))))) (R (R (B (H 3 0 5 0 22)
          (H 3 3 4 0 21)))))))) (R (R (B (H 4 0 2 1 7) (R (R (B (R (S (D (S (B (H 3 0 8 0 17) (B (H 2 0 8 0 20) (H 3 5 11 0 33)))) (B
          (H 3 0 9 0 24) (H 3 6 11 0 35))))) (B (R (S (D (S (B (H 3 0 13 0 32) (B (H 3 0 8 0 23) (B (H 2 0 8 0 26) (H 3 5 11 0 41))))) (S (B
          (H 4 0 6 0 30) (H 3 11 6 0 43)))))) (H 3 3 4 6 27))))))))) (R (R (B (R (R (B (H 5 0 0 5 30) (H 4 2 0 1 8)))) (R (R (B (S (B
          (H 2 0 0 2 14) (H 3 4 0 3 22))) (H 3 6 4 3 24))))))))))))
        decide +kernel
      have d3 : start 2 5 5 3 := by
        apply certified 2 5 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 5 4 := by
        apply certified 2 5 5 4
          (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 4 0 0 0 13) (H 4 3 0 0 18))))) (B (H 3 0 0 0 3) (H 3 0 0 0 3)))) (B (S (B (R (R (B
          (H 3 0 0 0 7) (B (H 3 0 0 0 6) (H 4 3 0 0 22))))) (B (H 6 0 0 0 4) (H 6 0 0 0 4)))) (S (B (R (R (B (H 5 0 0 5 25) (B (H 3 0 0 3 16)
          (H 4 3 0 4 26))))) (B (H 6 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 5 5 5 := by
        apply certified 2 5 5 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 4 0 0 0 9) (B (H 3 0 0 0 13) (H 4 3 0 0 22))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 5 5 6 := by
        apply certified 2 5 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 5 8 := by
        apply certified 2 5 5 8
          (B (S (B (H 5 0 0 0 2) (H 5 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 5 9 := by
        apply certified 2 5 5 9
          (B (H 3 0 0 0 1) (B (S (B (H 3 0 0 0 3) (B (R (R (B (H 2 0 0 0 5) (H 4 0 0 0 5)))) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 5 6 d := by
      have d1 : start 2 5 6 1 := by
        apply certified 2 5 6 1
          (D (B (S (B (H 2 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 6) (H 6 0 0 0 5)))) (B (R (R (B (H 3 0 0 0 13) (B
          (H 2 0 0 0 10) (H 7 0 0 0 7))))) (B (R (R (B (H 5 0 0 0 11) (B (H 3 0 0 0 12) (B (H 2 0 0 0 12) (B (H 3 0 0 0 10)
          (H 5 0 0 0 10))))))) (H 3 0 0 0 6))))) (S (B (R (R (B (H 3 0 0 4 13) (H 6 0 0 2 7)))) (B (R (D (S (B (S (B (H 4 0 0 0 20)
          (H 3 4 0 0 16))) (B (H 3 0 4 0 13) (B (H 2 0 4 0 14) (B (H 4 0 8 0 31) (B (H 3 0 6 0 23) (H 3 2 7 0 30))))))) (S (B (H 4 0 5 0 25)
          (H 3 4 3 0 19))))) (B (R (D (S (B (H 4 0 3 0 10) (B (H 3 0 3 0 10) (B (H 3 0 6 0 23) (B (H 2 0 4 0 16) (B (H 3 0 3 0 13) (B
          (H 3 0 6 0 26) (H 3 2 7 0 34)))))))) (S (B (H 3 0 2 0 11) (H 3 4 3 0 20))))) (H 7 0 2 0 8))))))) (S (R (D (R (R (B (S (B (R (R (B
          (H 3 0 0 0 10) (H 2 0 0 0 4)))) (R (R (B (H 5 0 2 0 7) (H 3 2 5 0 18)))))) (B (S (B (R (R (B (H 3 0 0 0 14) (H 2 0 0 0 6)))) (R (R (B
          (H 5 0 2 0 9) (H 6 5 11 0 52)))))) (R (R (B (H 5 0 2 2 9) (B (H 2 0 2 2 9) (B (H 3 0 2 2 10) (H 7 0 2 2 10)))))))))) (R (R (B (R (R
          (B (H 3 0 0 1 5) (B (H 2 0 0 2 11) (H 3 5 0 3 24))))) (B (H 7 0 2 2 10) (H 7 2 2 2 12)))))))))
        decide +kernel
      have d2 : start 2 5 6 2 := by
        apply certified 2 5 6 2
          (B (S (B (R (R (B (H 6 0 0 0 5) (B (H 2 0 0 0 5) (H 3 2 0 0 12))))) (B (R (R (B (H 3 0 0 0 11) (B (H 4 0 0 0 5) (H 6 5 0 0 34))))) (B
          (H 4 0 0 0 4) (H 4 0 0 0 4))))) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 5 6 3 := by
        apply certified 2 5 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 6 4 := by
        apply certified 2 5 6 4
          (B (S (B (H 6 0 0 0 2) (H 6 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 11) (B (H 2 0 0 0 7) (H 3 2 0 0 15))))) (B (R (R (B
          (H 3 0 0 0 14) (H 2 0 0 0 5)))) (B (H 4 0 0 0 5) (H 4 0 0 0 5))))) (B (S (B (R (R (B (H 3 0 0 0 13) (B (H 2 0 0 0 9)
          (H 3 2 0 0 18))))) (B (R (R (B (H 3 0 0 0 10) (H 5 0 0 0 6)))) (B (H 4 0 0 0 6) (H 4 0 0 0 6))))) (S (B (R (R (B (H 3 0 0 3 15) (B
          (H 2 0 0 2 11) (H 3 2 0 3 21))))) (B (R (R (B (H 3 0 0 3 16) (H 5 0 0 1 7)))) (B (H 5 0 1 0 7) (H 5 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 5 6 5 := by
        apply certified 2 5 6 5
          (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 9) (H 3 2 0 0 12))))) (B (R (R (B (H 3 0 0 0 9) (B (H 3 0 0 0 7) (H 6 5 0 0 34))))) (B
          (R (R (B (H 3 0 0 0 12) (B (H 2 0 0 0 8) (B (H 3 0 0 0 11) (B (H 4 0 0 0 14) (H 3 2 0 0 20))))))) (H 3 0 0 0 4))))) (B (S (B (R (R (B
          (H 3 0 0 0 9) (H 7 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 11) (H 6 0 0 0 5)))) (H 5 0 0 0 4)))) (S (B (R (R (B (H 3 0 0 3 13) (B
          (H 2 0 0 2 9) (H 3 2 0 3 18))))) (B (S (B (R (R (B (H 3 0 0 0 6) (H 3 0 0 0 6)))) (H 7 1 0 0 6))) (H 5 0 1 0 5))))))
        decide +kernel
      have d6 : start 2 5 6 6 := by
        apply certified 2 5 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 6 8 := by
        apply certified 2 5 6 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 6 9 := by
        apply certified 2 5 6 9
          (B (S (B (H 2 0 0 0 2) (H 2 0 0 0 2))) (B (S (B (H 5 0 0 0 3) (H 6 0 0 0 3))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 5 8 d := by
      have d1 : start 2 5 8 1 := by
        apply certified 2 5 8 1
          (D (R (D (R (S (D (B (R (R (B (H 4 0 0 0 2) (H 4 0 0 0 2)))) (B (R (R (B (H 2 0 0 0 5) (B (R (R (B (H 2 0 0 0 10) (H 7 0 0 0 8)))) (B
          (H 4 0 0 0 7) (B (H 5 0 0 0 7) (B (H 5 0 0 0 11) (B (H 5 0 0 0 11) (H 4 1 0 0 17))))))))) (R (R (B (H 2 0 2 0 7) (R (R (B
          (H 2 0 2 4 14) (B (S (B (H 4 0 0 5 19) (H 7 11 0 18 83))) (B (H 3 0 4 7 29) (B (R (R (B (R (R (B (H 3 0 0 0 14) (H 6 7 0 0 63)))) (R
          (R (B (H 3 0 4 0 19) (B (S (B (H 5 0 0 0 20) (H 4 7 0 0 47))) (H 3 2 4 0 23)))))))) (H 7 5 11 18 87)))))))))))) (B (R (R (B
          (H 3 0 0 2 4) (B (H 3 0 0 3 7) (B (R (R (B (H 3 0 0 0 20) (H 5 10 0 0 40)))) (H 7 12 0 19 72)))))) (R (R (B (H 3 0 2 2 6) (B
          (H 7 0 3 3 11) (B (S (B (H 4 0 0 4 15) (B (H 3 0 0 3 13) (R (R (B (H 4 0 6 0 39) (H 4 7 6 0 47))))))) (R (R (B (R (S (D (B (S (B
          (H 3 0 0 0 9) (H 4 2 0 0 24))) (S (B (H 3 0 3 0 12) (B (H 4 0 13 0 61) (H 7 11 24 0 125))))) (B (H 4 0 6 0 25) (H 4 6 9 0 42)))))
          (H 3 4 2 4 23))))))))))))) (R (R (B (H 4 0 0 0 2) (S (B (R (D (B (S (B (H 4 0 0 0 12) (B (H 4 0 0 0 7) (B (H 4 0 0 0 10) (B
          (H 3 0 0 0 26) (B (H 3 0 0 0 16) (H 4 4 0 0 41))))))) (S (B (S (B (H 3 0 0 0 10) (H 4 12 0 0 44))) (B (H 3 0 3 0 9) (B (H 4 0 5 0 18)
          (B (H 3 0 9 0 35) (B (H 4 0 13 0 57) (H 7 11 24 0 118)))))))) (S (B (H 5 0 10 0 40) (B (H 4 0 8 0 48) (B (H 7 0 14 0 107) (B
          (H 7 0 14 0 132) (H 7 25 14 0 157)))))))) (B (R (D (B (S (B (H 4 0 0 0 8) (B (H 4 0 0 0 19) (B (H 4 0 0 0 14) (H 4 4 0 0 33))))) (S
          (B (H 3 0 3 0 9) (B (H 4 0 4 0 13) (B (H 4 0 5 0 19) (H 4 4 10 0 43)))))) (B (S (B (H 5 0 0 0 20) (B (H 3 0 0 0 13) (H 4 6 0 0 30))))
          (S (B (H 3 0 2 0 11) (B (H 4 0 4 0 26) (H 4 10 6 0 53))))))) (R (R (B (H 3 0 2 4 15) (H 3 2 2 4 17)))))))))))) (S (R (D (R (S (D (B
          (H 3 0 0 1 3) (B (R (R (B (H 7 0 0 0 6) (R (R (B (H 3 0 3 0 15) (H 6 5 11 0 57))))))) (B (R (R (B (H 7 0 0 0 8) (B (R (R (B
          (H 3 0 0 0 12) (B (H 3 0 0 0 18) (B (H 4 0 0 0 29) (B (H 3 0 0 0 16) (B (H 4 0 0 0 24) (B (H 3 0 0 0 26) (B (H 3 0 0 0 18)
          (H 5 0 0 0 18)))))))))) (B (R (R (B (H 3 0 0 0 14) (B (H 3 0 0 0 18) (B (H 3 0 0 0 18) (B (H 3 0 0 0 18) (B (H 4 0 0 0 48)
          (H 3 0 0 0 18)))))))) (B (R (R (B (H 3 0 0 0 16) (B (H 4 0 0 0 38) (B (H 4 0 0 0 26) (B (H 4 0 0 0 36) (B (H 5 0 0 0 35) (B
          (H 3 0 0 0 32) (H 6 0 0 0 21))))))))) (R (R (B (H 3 0 2 0 18) (B (H 3 0 2 0 23) (B (H 3 0 2 0 23) (B (H 3 0 2 0 23) (B (H 5 0 5 0 53)
          (B (H 3 0 3 0 35) (H 3 0 2 0 23))))))))))))))) (S (B (R (R (B (H 2 0 0 4 18) (B (H 3 0 0 4 23) (B (H 3 0 0 7 41) (H 4 4 0 6 42))))))
          (B (R (R (B (H 4 0 0 4 19) (H 7 3 0 4 23)))) (B (H 5 0 12 8 62) (B (R (R (B (H 3 0 0 4 19) (B (R (R (B (H 4 0 0 0 21)
          (H 3 4 0 0 25)))) (B (H 6 0 0 4 28) (H 6 3 0 4 31)))))) (H 7 5 18 12 101))))))))) (R (R (D (B (R (R (B (H 6 0 0 2 7) (H 7 2 0 2 8))))
          (S (B (R (R (B (H 4 0 0 6 17) (H 3 6 0 9 31)))) (R (R (B (H 6 0 2 4 13) (H 3 4 4 6 25))))))) (B (H 2 0 6 4 12) (B (S (B (R (R (B
          (H 3 0 0 0 14) (B (H 3 0 0 0 18) (H 7 18 0 0 100))))) (R (R (B (H 6 0 4 0 15) (H 7 18 25 0 107)))))) (B (H 3 0 10 7 30) (B (S (B (R
          (R (B (H 3 0 0 0 18) (B (H 3 0 0 0 23) (B (H 3 0 0 0 20) (H 4 7 0 0 58)))))) (B (R (R (B (H 3 0 0 0 25) (B (H 3 0 0 0 29)
          (H 5 11 0 0 91))))) (B (R (R (B (H 3 0 0 0 31) (B (H 3 0 0 0 35) (H 6 14 0 0 135))))) (R (R (B (H 3 0 6 0 37)
          (H 6 14 20 0 141)))))))) (S (B (R (R (B (H 3 0 0 2 20) (B (H 3 0 0 2 25) (H 7 18 0 12 136))))) (R (R (B (H 3 0 6 2 27)
          (H 7 18 25 12 143)))))))))))))))) (R (S (D (B (H 3 0 1 1 4) (S (B (H 2 0 6 2 14) (B (H 4 0 6 2 17) (H 3 2 6 2 19))))) (R (R (B (S (B
          (R (R (B (H 3 0 0 0 7) (H 4 6 0 0 18)))) (R (R (B (H 3 0 2 0 9) (H 4 6 3 0 21)))))) (S (B (R (R (B (H 3 0 0 1 8) (B (H 4 0 0 3 27)
          (H 3 9 0 3 40))))) (R (R (B (H 3 0 2 1 10) (B (H 4 0 4 3 31) (H 7 6 3 2 29)))))))))))))))))
        decide +kernel
      have d2 : start 2 5 8 2 := by
        apply certified 2 5 8 2
          (D (S (R (D (S (R (D (B (H 4 0 0 0 1) (B (S (B (H 4 0 0 0 6) (H 6 0 0 0 5))) (S (B (S (B (H 7 0 0 0 9) (B (H 6 0 0 0 12) (R (R (B
          (H 3 0 7 0 35) (B (H 3 0 4 0 21) (B (H 4 0 6 0 32) (B (H 5 0 4 0 23) (B (H 4 0 5 0 27) (H 6 0 4 0 23))))))))))) (B (H 3 0 3 0 10) (B
          (S (B (H 4 0 0 0 9) (R (R (B (H 3 0 7 0 32) (B (H 3 0 4 0 19) (H 6 0 4 0 18))))))) (B (H 7 0 3 0 11) (H 7 0 3 0 11)))))))) (S (B (S
          (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 11) (H 6 5 0 0 45))))) (B (R (R (B (H 2 0 0 0 12) (H 4 0 0 0 9)))) (R (R (B (H 2 0 4 0 16) (B
          (H 3 0 6 0 27) (B (H 3 0 7 0 32) (B (H 4 0 5 0 23) (H 7 5 18 0 94)))))))))) (B (S (B (R (R (B (H 3 0 0 0 19) (B (H 2 0 0 0 14) (B
          (H 5 0 0 0 34) (B (H 3 0 0 0 29) (B (H 3 0 0 0 15) (H 7 0 0 0 14)))))))) (B (R (R (B (H 3 0 0 0 24) (B (H 2 0 0 0 18) (B
          (H 4 0 0 0 15) (B (H 3 0 0 0 36) (H 6 0 0 0 16))))))) (R (R (B (H 3 0 5 0 29) (B (H 2 0 4 0 22) (B (H 4 0 3 0 18) (B (H 3 0 7 0 43)
          (H 6 0 3 0 19)))))))))) (B (H 4 0 2 0 11) (H 7 3 3 0 17)))))))) (R (R (B (S (B (R (R (B (H 3 0 0 0 9) (B (H 4 0 0 0 15)
          (H 3 6 0 0 25))))) (B (R (R (B (H 4 0 0 0 15) (B (H 4 0 0 0 19) (B (H 4 0 0 0 19) (H 4 5 0 0 31)))))) (R (R (B (H 4 0 4 0 19)
          (H 4 4 4 0 21))))))) (B (R (R (B (H 5 0 0 10 30) (B (H 3 0 0 3 12) (B (R (R (B (H 3 0 0 0 18) (H 6 3 0 0 19)))) (H 6 3 0 3 19))))))
          (B (S (B (R (R (B (H 3 0 0 0 14) (H 3 3 0 0 11)))) (R (R (B (H 3 0 4 0 18) (H 4 2 2 0 11)))))) (B (S (B (R (R (B (H 3 0 0 0 16)
          (H 3 4 0 0 16)))) (B (R (R (B (H 3 0 0 0 20) (H 3 3 0 0 14)))) (R (R (B (H 3 0 4 0 24) (H 6 2 2 0 14))))))) (R (R (B (H 5 0 5 10 45)
          (B (H 4 0 4 8 48) (B (H 7 0 7 14 100) (H 4 4 1 4 27))))))))))))))) (S (R (D (R (S (D (B (R (R (B (R (R (B (H 2 0 0 0 5)
          (H 7 0 0 0 4)))) (R (R (B (H 2 0 2 0 7) (B (H 4 0 2 0 7) (B (H 4 0 5 0 20) (H 4 0 2 0 8))))))))) (B (R (R (B (H 6 0 0 0 6)
          (H 6 1 0 0 7)))) (B (S (B (H 3 0 0 2 10) (B (R (R (B (H 3 0 0 0 15) (B (H 3 0 0 0 15) (H 3 3 0 0 26))))) (B (H 3 0 0 4 25) (B
          (H 6 0 0 10 66) (B (H 3 0 0 3 20) (B (H 3 0 0 3 21) (B (H 4 0 0 6 49) (B (H 3 0 0 3 21) (B (H 7 0 0 11 94) (H 4 2 0 5 44)))))))))))
          (S (B (R (R (B (H 2 0 0 4 18) (B (H 3 0 0 4 21) (H 3 3 0 4 26))))) (B (R (R (B (H 3 0 0 4 19) (B (H 3 0 0 3 18) (H 3 3 0 5 31))))) (B
          (H 3 0 6 4 31) (B (H 6 0 15 10 81) (H 7 5 18 12 101))))))))) (R (R (B (R (R (B (H 2 0 0 2 7) (B (H 3 0 0 4 16) (H 3 4 0 4 20))))) (B
          (R (R (B (H 2 0 0 2 9) (H 4 2 0 2 10)))) (S (B (R (R (B (H 2 0 0 2 11) (B (H 4 0 0 2 13) (H 7 3 0 2 20))))) (R (R (B (H 2 0 2 2 13)
          (H 7 3 3 2 20))))))))))))) (R (R (B (R (R (B (H 3 0 0 3 13) (H 4 2 0 2 10)))) (B (R (R (B (H 3 0 0 3 19) (H 6 1 0 1 8)))) (B (S (B (R
          (R (B (H 3 0 0 0 10) (B (H 4 0 0 0 17) (H 3 3 0 0 25))))) (B (R (R (B (H 4 0 0 0 31) (H 3 3 0 0 23)))) (R (R (B (H 5 0 5 0 55) (B
          (H 4 0 2 0 21) (B (H 2 0 2 0 24) (B (H 3 0 2 0 27) (H 4 3 2 0 32)))))))))) (R (R (B (H 5 0 10 5 55) (B (H 4 0 3 2 20)
          (H 7 2 3 2 22))))))))))))))
        decide +kernel
      have d3 : start 2 5 8 3 := by
        apply certified 2 5 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 8 4 := by
        apply certified 2 5 8 4
          (B (S (B (H 3 0 0 0 2) (H 3 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 12) (H 7 0 0 0 4)))) (B (R (R (B (H 3 0 0 0 5) (H 6 0 0 0 5))))
          (B (H 3 0 0 0 5) (H 3 0 0 0 5))))) (B (S (B (R (R (B (H 3 0 0 0 8) (H 3 0 0 0 5)))) (B (R (R (B (H 3 0 0 0 16) (B (H 2 0 0 0 10)
          (H 4 0 0 0 7))))) (B (R (R (B (H 5 0 0 0 7) (H 5 0 0 0 7)))) (B (H 5 0 0 0 7) (H 5 0 0 0 7)))))) (S (B (H 7 0 1 0 5) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 5 8 5 := by
        apply certified 2 5 8 5
          (B (S (B (R (R (B (H 3 0 0 0 7) (H 3 2 0 0 11)))) (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (R (R (B (H 3 0 0 0 12) (B
          (H 3 0 0 0 12) (H 6 0 0 0 5))))) (B (R (R (B (H 3 0 0 0 13) (H 5 0 0 0 5)))) (H 7 0 0 0 4)))) (B (S (B (R (R (B (H 3 0 0 0 7) (B
          (H 3 0 0 0 17) (H 6 0 0 0 6))))) (H 7 0 0 0 4))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 5 8 6 := by
        apply certified 2 5 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 8 8 := by
        apply certified 2 5 8 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 8 9 := by
        apply certified 2 5 8 9
          (B (S (B (R (R (B (H 2 0 0 0 5) (H 3 2 0 0 11)))) (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (H 7 0 0 0 3) (B (H 4 0 0 0 4)
          (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 5 9 d := by
      have d1 : start 2 5 9 1 := by
        apply certified 2 5 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 5 9 2 := by
        apply certified 2 5 9 2
          (B (S (B (R (R (B (H 2 0 0 0 5) (H 3 2 0 0 11)))) (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 5) (H 3 0 0 0 5))))) (B (H 3 0 0 0 4)
          (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 2 0 0 0 7) (H 3 2 0 0 14)))) (B (H 3 0 0 0 4) (H 3 0 0 0 4)))) (S (B (R (R (B (H 2 0 0 2 9)
          (H 3 0 0 1 5)))) (B (H 5 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 5 9 3 := by
        apply certified 2 5 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 5 9 4 := by
        apply certified 2 5 9 4
          (B (S (B (R (R (B (H 2 0 0 0 5) (H 3 2 0 0 11)))) (B (R (R (B (H 2 0 0 0 5) (H 3 0 0 0 4)))) (B (H 4 0 0 0 4) (H 4 0 0 0 4))))) (S (B
          (H 2 0 1 0 3) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 5 9 5 := by
        apply certified 2 5 9 5
          (B (H 3 0 0 0 1) (S (B (R (R (B (H 2 0 0 2 7) (H 3 2 0 3 14)))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 5 9 6 := by
        apply certified 2 5 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 5 9 8 := by
        apply certified 2 5 9 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 5 9 9 := by
        apply certified 2 5 9 9
          (B (S (B (H 3 0 0 0 2) (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 12) (B (H 3 0 0 0 7) (H 6 5 0 0 39)))))) (B (R (R (B (H 3 0 0 0 5) (B
          (H 3 0 0 0 6) (B (H 4 0 0 0 7) (H 3 0 0 0 7)))))) (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 3 2 0 0 14)))) (B (R (R (B
          (H 3 0 0 0 9) (H 2 0 0 0 5)))) (B (R (R (B (H 3 0 0 0 9) (B (H 2 0 0 0 9) (H 3 0 0 0 7))))) (B (R (R (B (H 3 0 0 0 10) (B
          (H 2 0 0 0 10) (B (H 3 0 0 0 18) (B (H 3 0 0 0 14) (H 4 0 0 0 10))))))) (B (H 5 0 0 0 7) (B (H 4 0 0 0 8) (H 3 0 0 0 8))))))))
          (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 5 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b6 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 6 c d := by
    have c1 : ∀ d, Allowed d → start 2 6 1 d := by
      have d1 : start 2 6 1 1 := by
        apply certified 2 6 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 6 1 2 := by
        apply certified 2 6 1 2
          (R (R (B (H 3 0 3 3 9) (H 3 2 3 3 11))))
        decide +kernel
      have d3 : start 2 6 1 3 := by
        apply certified 2 6 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 1 4 := by
        apply certified 2 6 1 4
          (R (R (B (H 3 0 3 3 9) (H 3 2 3 3 11))))
        decide +kernel
      have d5 : start 2 6 1 5 := by
        apply certified 2 6 1 5
          (R (R (B (H 3 0 3 3 9) (H 3 2 3 3 11))))
        decide +kernel
      have d6 : start 2 6 1 6 := by
        apply certified 2 6 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 1 8 := by
        apply certified 2 6 1 8
          (R (R (B (H 3 0 3 3 9) (H 3 2 3 3 11))))
        decide +kernel
      have d9 : start 2 6 1 9 := by
        apply certified 2 6 1 9
          (R (R (B (H 3 0 3 3 9) (H 3 2 3 3 11))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 6 2 d := by
      have d1 : start 2 6 2 1 := by
        apply certified 2 6 2 1
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d2 : start 2 6 2 2 := by
        apply certified 2 6 2 2
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d3 : start 2 6 2 3 := by
        apply certified 2 6 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 2 4 := by
        apply certified 2 6 2 4
          (R (R (B (S (B (H 2 0 0 0 1) (H 3 3 0 3 12))) (H 3 2 3 3 11))))
        decide +kernel
      have d5 : start 2 6 2 5 := by
        apply certified 2 6 2 5
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d6 : start 2 6 2 6 := by
        apply certified 2 6 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 2 8 := by
        apply certified 2 6 2 8
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d9 : start 2 6 2 9 := by
        apply certified 2 6 2 9
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 6 3 d := by
      have d1 : start 2 6 3 1 := by
        apply certified 2 6 3 1
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d2 : start 2 6 3 2 := by
        apply certified 2 6 3 2
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d3 : start 2 6 3 3 := by
        apply certified 2 6 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 3 4 := by
        apply certified 2 6 3 4
          (R (R (B (R (R (B (H 7 0 0 7 22) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d5 : start 2 6 3 5 := by
        apply certified 2 6 3 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 4 4 0 0 16)))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d6 : start 2 6 3 6 := by
        apply certified 2 6 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 3 8 := by
        apply certified 2 6 3 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 4 4 0 0 16)))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d9 : start 2 6 3 9 := by
        apply certified 2 6 3 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 4 4 0 0 16)))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 6 4 d := by
      have d1 : start 2 6 4 1 := by
        apply certified 2 6 4 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 2 0 0 0 6) (H 3 1 0 0 5))))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d2 : start 2 6 4 2 := by
        apply certified 2 6 4 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 11) (H 7 1 0 0 3)))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d3 : start 2 6 4 3 := by
        apply certified 2 6 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 4 4 := by
        apply certified 2 6 4 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 3 1 0 0 3)))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d5 : start 2 6 4 5 := by
        apply certified 2 6 4 5
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 9) (B (H 2 0 0 0 6) (H 4 4 0 0 18))))) (H 2 2 0 2 7)))) (H 3 2 3 3 11))))
        decide +kernel
      have d6 : start 2 6 4 6 := by
        apply certified 2 6 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 4 8 := by
        apply certified 2 6 4 8
          (S (B (S (B (H 3 0 0 0 2) (B (H 5 0 0 0 2) (H 4 1 0 0 4)))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d9 : start 2 6 4 9 := by
        apply certified 2 6 4 9
          (S (B (S (B (R (R (B (H 2 0 0 0 3) (H 7 0 0 0 3)))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 6 5 d := by
      have d1 : start 2 6 5 1 := by
        apply certified 2 6 5 1
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d2 : start 2 6 5 2 := by
        apply certified 2 6 5 2
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d3 : start 2 6 5 3 := by
        apply certified 2 6 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 5 4 := by
        apply certified 2 6 5 4
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d5 : start 2 6 5 5 := by
        apply certified 2 6 5 5
          (S (B (S (B (H 3 0 0 0 1) (H 3 1 0 0 3))) (S (B (H 3 0 0 0 1) (H 3 1 0 0 3)))))
        decide +kernel
      have d6 : start 2 6 5 6 := by
        apply certified 2 6 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 5 8 := by
        apply certified 2 6 5 8
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d9 : start 2 6 5 9 := by
        apply certified 2 6 5 9
          (S (B (S (B (H 3 0 0 0 1) (H 2 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 6 6 d := by
      have d1 : start 2 6 6 1 := by
        apply certified 2 6 6 1
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d2 : start 2 6 6 2 := by
        apply certified 2 6 6 2
          (S (B (S (B (H 6 0 0 0 2) (H 6 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d3 : start 2 6 6 3 := by
        apply certified 2 6 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 6 4 := by
        apply certified 2 6 6 4
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 3 2 0 3 13))))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d5 : start 2 6 6 5 := by
        apply certified 2 6 6 5
          (S (B (S (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 6) (H 3 0 0 0 4))))) (R (R (B (H 2 0 2 0 6) (B (H 5 0 5 0 25) (H 3 2 3 0 16)))))))
          (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d6 : start 2 6 6 6 := by
        apply certified 2 6 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 6 8 := by
        apply certified 2 6 6 8
          (S (B (S (B (H 4 0 0 0 1) (H 3 1 0 0 3))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      have d9 : start 2 6 6 9 := by
        apply certified 2 6 6 9
          (S (B (S (B (H 4 0 0 0 2) (B (H 7 0 0 0 3) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 2 7) (H 3 2 3 3 14))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 6 8 d := by
      have d1 : start 2 6 8 1 := by
        apply certified 2 6 8 1
          (S (B (S (B (H 2 0 0 0 2) (H 4 1 0 0 3))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d2 : start 2 6 8 2 := by
        apply certified 2 6 8 2
          (S (B (S (B (H 4 0 0 0 1) (H 2 1 0 0 3))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d3 : start 2 6 8 3 := by
        apply certified 2 6 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 8 4 := by
        apply certified 2 6 8 4
          (S (B (R (R (B (H 2 0 0 2 6) (H 2 1 0 2 6)))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d5 : start 2 6 8 5 := by
        apply certified 2 6 8 5
          (S (B (R (R (B (H 2 0 0 2 6) (H 2 1 0 2 6)))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d6 : start 2 6 8 6 := by
        apply certified 2 6 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 8 8 := by
        apply certified 2 6 8 8
          (S (B (R (R (B (H 2 0 0 2 6) (H 2 1 0 2 6)))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d9 : start 2 6 8 9 := by
        apply certified 2 6 8 9
          (S (B (S (B (H 2 0 0 0 2) (R (R (B (H 2 0 2 0 8) (H 2 1 2 0 8)))))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 6 9 d := by
      have d1 : start 2 6 9 1 := by
        apply certified 2 6 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 6 9 2 := by
        apply certified 2 6 9 2
          (S (B (S (B (R (R (B (H 2 0 0 0 6) (B (H 4 0 0 0 4) (H 2 0 0 0 4))))) (H 2 1 0 0 3))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d3 : start 2 6 9 3 := by
        apply certified 2 6 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 6 9 4 := by
        apply certified 2 6 9 4
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 2 1 0 2 7))))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d5 : start 2 6 9 5 := by
        apply certified 2 6 9 5
          (S (B (S (B (H 3 0 0 0 1) (H 3 1 0 0 3))) (S (B (H 3 0 0 0 1) (H 3 1 0 0 3)))))
        decide +kernel
      have d6 : start 2 6 9 6 := by
        apply certified 2 6 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 6 9 8 := by
        apply certified 2 6 9 8
          (S (B (R (R (B (H 2 0 0 2 6) (B (H 5 0 0 5 20) (H 2 1 0 2 7))))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      have d9 : start 2 6 9 9 := by
        apply certified 2 6 9 9
          (S (B (S (B (R (R (B (H 2 0 0 0 6) (H 4 0 0 0 3)))) (B (H 3 0 0 0 3) (H 3 0 0 0 2)))) (R (R (B (H 3 0 3 3 12) (H 3 2 3 3 14))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 6 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b8 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 8 c d := by
    have c1 : ∀ d, Allowed d → start 2 8 1 d := by
      have d1 : start 2 8 1 1 := by
        apply certified 2 8 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 8 1 2 := by
        apply certified 2 8 1 2
          (D (B (S (B (R (R (B (H 2 0 0 0 3) (H 3 0 0 0 3)))) (H 3 0 0 0 2))) (S (B (R (R (B (H 2 0 0 4 10) (H 6 0 0 2 5)))) (B (R (D (B (S (B
          (H 2 0 0 0 7) (B (H 4 0 0 0 12) (H 3 0 0 0 7)))) (B (S (B (H 4 0 0 0 27) (B (H 3 0 0 0 23) (H 6 0 0 0 10)))) (S (B (H 4 0 4 0 16) (B
          (H 5 0 8 0 36) (B (H 4 0 5 0 22) (B (H 3 0 6 0 28) (B (H 3 0 4 0 20) (B (H 5 0 5 0 24) (H 7 5 18 0 105)))))))))) (B (S (B
          (H 2 0 0 0 16) (H 7 4 0 0 18))) (S (B (H 2 0 4 0 20) (B (H 3 0 5 0 29) (H 4 5 4 0 30))))))) (H 7 0 2 0 5))))) (S (R (D (B (R (S (D (B
          (H 3 0 0 0 3) (B (H 6 0 0 0 5) (S (B (H 3 0 5 0 18) (B (H 3 0 6 0 23) (B (H 3 0 5 0 20) (B (H 4 0 9 0 39) (H 7 5 18 0 83)))))))) (S
          (B (H 2 0 4 0 12) (B (H 4 0 8 0 35) (H 5 4 4 0 20))))))) (B (R (R (B (H 3 0 0 0 4) (R (R (B (H 4 0 4 0 15) (H 7 0 2 0 8))))))) (R (R
          (B (H 3 0 1 0 5) (R (R (B (S (B (H 6 0 0 1 7) (H 7 3 0 2 17))) (B (S (B (H 6 0 0 1 7) (H 4 4 0 3 22))) (H 7 0 2 2 11)))))))))) (R (R
          (B (H 3 0 1 1 4) (B (H 6 0 1 1 6) (R (R (B (H 2 0 4 2 18) (B (H 3 0 5 3 26) (H 7 2 3 2 19)))))))))))))
        decide +kernel
      have d3 : start 2 8 1 3 := by
        apply certified 2 8 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 1 4 := by
        apply certified 2 8 1 4
          (B (S (B (H 6 0 0 0 2) (H 3 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 8) (H 2 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 10) (B (H 4 0 0 0 12)
          (B (H 2 0 0 0 7) (H 4 0 0 0 7)))))) (B (H 4 0 0 0 5) (B (R (R (B (H 2 0 0 0 14) (H 6 0 0 0 7)))) (H 7 0 0 0 6)))))) (B (S (B (R (R (B
          (H 2 0 0 0 10) (H 4 0 0 0 5)))) (B (R (R (B (H 2 0 0 0 12) (H 2 0 0 0 6)))) (B (R (R (B (H 2 0 0 0 14) (B (H 2 0 0 0 9) (B
          (H 4 0 0 0 16) (B (H 2 0 0 0 10) (H 6 0 0 0 10))))))) (B (H 4 0 0 0 7) (B (R (R (B (H 2 0 0 0 18) (B (H 2 0 0 0 11) (B (H 3 0 0 0 15)
          (B (H 2 0 0 0 12) (B (H 3 0 0 0 13) (H 7 0 0 0 13)))))))) (B (H 7 0 0 0 9) (B (R (R (B (H 2 0 0 0 22) (H 7 0 0 0 11)))) (R (R (B
          (H 2 0 2 0 24) (B (H 2 0 1 0 14) (B (H 3 0 1 0 18) (B (H 2 0 1 0 15) (B (H 3 0 1 0 16) (B (H 4 0 1 0 17) (B (H 4 0 1 0 20) (B
          (H 4 0 2 0 31) (H 6 0 1 0 19))))))))))))))))))) (S (B (R (R (B (H 2 0 0 2 12) (H 4 0 0 1 6)))) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 8 1 5 := by
        apply certified 2 8 1 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 8 1 6 := by
        apply certified 2 8 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 1 8 := by
        apply certified 2 8 1 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 1 9 := by
        apply certified 2 8 1 9
          (B (S (B (H 2 0 0 0 2) (H 7 0 0 0 2))) (B (R (R (B (H 2 0 0 2 8) (B (H 4 0 0 4 19) (H 2 0 0 1 5))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 8 2 d := by
      have d1 : start 2 8 2 1 := by
        apply certified 2 8 2 1
          (D (S (R (D (R (S (D (R (R (B (S (B (R (R (B (H 2 0 0 0 6) (H 3 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 5) (B (H 4 0 0 0 8)
          (H 7 0 0 0 6))))) (B (H 4 0 0 0 5) (B (H 6 0 0 0 7) (H 5 1 0 0 10)))))) (S (B (S (B (R (R (B (H 2 0 0 0 9) (B (H 2 0 0 0 7) (B
          (H 3 0 0 0 16) (H 4 2 0 0 25)))))) (R (R (B (H 2 0 4 0 13) (B (H 2 0 3 0 10) (B (H 3 0 3 0 11) (H 4 2 9 0 35)))))))) (R (R (B
          (H 2 0 2 4 11) (B (H 5 0 8 13 39) (B (H 3 0 4 7 22) (H 4 2 5 9 31))))))))))) (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 2 0 0 0 6)
          (B (H 3 0 0 0 18) (H 4 5 0 0 29)))))) (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 7) (H 6 0 0 0 5))))) (R (R (B (H 2 0 1 0 6)
          (H 6 0 0 0 5))))))) (B (S (B (R (R (B (H 3 0 0 0 16) (B (H 2 0 0 0 9) (H 4 4 0 0 27))))) (B (R (R (B (H 3 0 0 0 12) (B (H 2 0 0 0 10)
          (B (H 4 0 0 0 14) (H 4 5 0 0 40)))))) (R (R (B (H 4 0 2 0 20) (B (H 2 0 1 0 11) (H 4 4 3 0 33)))))))) (S (B (S (B (R (R (B
          (H 4 0 0 0 14) (B (H 2 0 0 0 12) (B (H 4 0 0 0 32) (H 4 5 0 0 47)))))) (B (R (R (B (H 4 0 0 0 18) (H 4 4 0 0 38)))) (R (R (B
          (H 4 0 4 0 22) (H 7 12 19 0 114))))))) (R (R (B (R (D (S (B (H 3 0 9 0 26) (B (H 5 0 13 0 47) (H 4 5 7 0 31)))) (H 4 2 7 0 23))) (B
          (H 2 0 1 3 13) (H 4 4 3 8 39)))))))))))))) (B (R (S (D (B (S (B (H 2 0 0 0 10) (B (H 3 0 0 0 17) (H 4 4 0 0 18)))) (B (H 3 0 3 0 10)
          (H 7 4 3 0 15))) (B (S (B (H 2 0 0 0 12) (H 7 4 0 0 12))) (S (B (H 2 0 2 0 14) (B (H 3 0 2 0 20) (H 4 12 3 0 47)))))))) (B (S (B
          (H 2 0 0 2 14) (B (H 4 0 0 4 37) (B (H 4 0 0 4 49) (H 4 8 0 3 47))))) (R (R (B (R (R (B (H 2 0 0 4 18) (B (H 4 0 0 8 44)
          (H 4 4 0 4 26))))) (R (R (B (H 2 0 2 4 20) (B (H 4 0 4 8 48) (H 4 6 2 5 37))))))))))))) (S (R (D (R (S (D (R (R (B (S (B
          (H 7 0 0 0 3) (H 4 2 0 0 6))) (S (B (H 7 0 1 0 4) (R (R (B (H 7 0 3 2 11) (B (R (R (B (H 3 0 0 7 24) (R (R (B (H 7 0 3 0 19) (B
          (H 6 0 10 0 78) (H 6 15 10 0 93)))))))) (B (H 2 0 3 2 11) (H 7 0 3 2 11))))))))))) (R (R (B (R (R (B (H 2 0 0 4 12) (H 3 3 0 3 12))))
          (H 7 2 3 3 11))))))) (R (R (B (H 3 0 2 2 7) (R (R (B (H 2 0 4 2 14) (H 7 2 3 2 13)))))))))))
        decide +kernel
      have d2 : start 2 8 2 2 := by
        apply certified 2 8 2 2
          (D (S (R (D (R (S (D (R (R (B (S (B (R (R (B (H 2 0 0 0 6) (H 4 0 0 0 3)))) (B (H 4 0 0 0 4) (H 4 1 0 0 6)))) (S (B (S (B
          (H 7 0 0 0 2) (H 7 2 0 0 7))) (R (R (B (H 2 0 2 4 11) (B (H 5 0 8 13 39) (B (H 5 0 7 12 39) (H 4 2 5 9 31))))))))))) (R (R (B (R (R
          (B (H 2 0 0 2 8) (H 7 0 0 0 3)))) (B (H 7 0 0 0 2) (S (B (S (B (H 3 0 0 2 16) (B (R (R (B (H 3 0 0 0 23) (B (H 3 0 0 0 19)
          (H 7 12 0 0 107))))) (R (R (B (H 3 0 5 0 28) (H 7 12 19 0 114))))))) (R (R (B (H 3 0 2 5 20) (B (H 3 0 1 4 16)
          (H 4 4 3 8 39)))))))))))))) (R (R (B (R (R (B (H 2 0 0 4 10) (H 7 2 0 2 7)))) (B (R (R (B (H 2 0 0 4 12) (H 5 2 0 2 8)))) (B (S (B (R
          (R (B (H 2 0 0 0 14) (B (H 3 0 0 0 9) (H 4 3 0 0 15))))) (R (R (B (H 2 0 4 0 18) (B (H 4 0 8 0 44) (H 4 3 3 0 19))))))) (R (R (B
          (H 2 0 2 4 16) (B (H 4 0 4 8 40) (H 4 4 1 4 21))))))))))))) (S (R (D (R (S (D (B (R (R (B (H 7 0 0 0 2) (H 6 1 0 0 5)))) (B (R (R (B
          (H 2 0 0 0 6) (B (R (R (B (H 3 0 0 0 13) (H 6 0 0 0 9)))) (R (R (B (H 4 0 2 0 13) (B (H 3 0 3 0 19) (B (H 3 0 3 0 18) (B
          (H 2 0 2 0 15) (B (H 5 0 7 0 51) (B (H 3 0 3 0 23) (H 4 2 5 0 43))))))))))))) (S (B (R (R (B (H 2 0 0 2 8) (H 4 2 0 3 14)))) (B (R (R
          (B (H 2 0 0 2 8) (H 3 3 0 5 22)))) (B (R (R (B (H 2 0 0 2 8) (H 3 3 0 4 19)))) (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 16)
          (H 4 5 0 0 45))))) (H 4 8 0 5 40))) (H 4 2 9 6 41)))))))) (R (R (B (R (R (B (H 2 0 0 4 12) (H 2 2 0 2 8)))) (B (R (R (B
          (H 4 0 0 8 31) (B (H 4 0 0 2 12) (H 4 3 0 3 19))))) (S (B (R (R (B (H 4 0 0 3 19) (H 4 3 0 2 17)))) (H 4 3 2 3 17)))))))))) (R (R (B
          (R (R (B (H 2 0 0 2 10) (H 2 2 0 2 10)))) (B (S (B (R (R (B (H 2 0 0 0 14) (B (H 2 0 0 0 15) (H 7 2 0 0 12))))) (B (R (R (B
          (H 2 0 0 0 16) (B (H 2 0 0 0 17) (B (H 3 0 0 0 25) (H 4 3 0 0 27)))))) (B (R (R (B (H 2 0 0 0 18) (H 3 3 0 0 21)))) (B (R (R (B
          (H 2 0 0 0 20) (B (H 2 0 0 0 21) (B (H 4 0 0 0 26) (H 4 3 0 0 31)))))) (R (R (B (H 2 0 2 0 22) (B (H 2 0 2 0 23)
          (H 4 3 2 0 29)))))))))) (R (R (B (H 2 0 4 2 18) (B (H 4 0 8 4 43) (H 4 2 3 2 19)))))))))))))
        decide +kernel
      have d3 : start 2 8 2 3 := by
        apply certified 2 8 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 2 4 := by
        apply certified 2 8 2 4
          (B (H 2 0 0 0 1) (B (H 7 0 0 0 2) (B (S (B (R (R (B (H 2 0 0 0 10) (B (H 2 0 0 0 8) (H 7 0 0 0 6))))) (B (R (R (B (H 2 0 0 0 12)
          (H 6 0 0 0 6)))) (B (R (R (B (H 2 0 0 0 14) (B (H 3 0 0 0 13) (B (H 2 0 0 0 13) (B (H 3 0 0 0 21) (H 5 0 0 0 10))))))) (B (R (R (B
          (H 2 0 0 0 16) (B (H 3 0 0 0 9) (B (H 3 0 0 0 14) (B (H 2 0 0 0 15) (B (H 3 0 0 0 16) (B (H 3 0 0 0 14) (H 4 2 0 0 40)))))))))
          (H 6 0 0 0 7)))))) (S (B (R (R (B (H 2 0 0 2 12) (B (H 2 0 0 2 10) (B (H 2 0 0 2 10) (H 6 5 0 6 51)))))) (B (R (R (B (H 2 0 0 2 14)
          (H 6 0 0 1 7)))) (B (R (D (B (S (B (H 2 0 0 0 16) (B (H 2 0 0 0 9) (H 6 0 0 0 9)))) (S (B (H 4 0 2 0 14) (B (H 4 0 2 0 13) (B (S (B
          (H 4 0 0 0 19) (H 5 2 0 0 17))) (B (S (B (H 3 0 0 0 31) (H 3 3 0 0 26))) (B (H 3 0 4 0 28) (H 4 0 2 0 14)))))))) (S (B (H 2 0 2 0 18)
          (H 4 2 2 0 16))))) (H 7 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 8 2 5 := by
        apply certified 2 8 2 5
          (B (S (B (R (R (B (H 2 0 0 0 6) (B (H 4 0 0 0 13) (B (H 4 0 0 0 8) (B (H 5 0 0 0 9) (H 7 5 0 0 41))))))) (B (R (R (B (H 2 0 0 0 8) (B
          (H 2 0 0 0 7) (H 5 0 0 0 5))))) (B (R (R (B (H 2 0 0 0 10) (H 5 0 0 0 5)))) (B (H 5 0 0 0 5) (H 5 0 0 0 5)))))) (B (S (B (R (R (B
          (H 2 0 0 0 8) (B (H 4 0 0 0 9) (H 6 0 0 0 5))))) (B (R (R (B (H 2 0 0 0 10) (H 6 0 0 0 5)))) (B (H 6 0 0 0 5) (H 6 0 0 0 5))))) (B (S
          (B (R (R (B (H 2 0 0 0 10) (B (H 2 0 0 0 8) (H 6 0 0 0 6))))) (B (R (R (B (H 2 0 0 0 12) (H 6 0 0 0 6)))) (B (H 6 0 0 0 6)
          (H 6 0 0 0 6))))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 8 2 6 := by
        apply certified 2 8 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 2 8 := by
        apply certified 2 8 2 8
          (B (S (B (H 6 0 0 0 2) (H 2 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 2 9 := by
        apply certified 2 8 2 9
          (B (S (B (H 3 0 0 0 2) (B (R (R (B (H 2 0 0 0 8) (H 6 0 0 0 4)))) (H 4 0 0 0 3)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 8 3 d := by
      have d1 : start 2 8 3 1 := by
        apply certified 2 8 3 1
          (S (D (R (D (B (R (S (D (B (H 4 0 0 0 2) (S (B (H 2 0 4 0 9) (B (H 3 0 7 0 17) (H 3 0 3 0 7))))) (S (B (H 2 0 4 0 10)
          (H 3 3 3 0 10)))))) (B (H 4 0 0 2 4) (H 3 2 0 2 6))) (B (S (B (R (R (B (H 3 0 0 0 5) (H 2 4 0 0 12)))) (H 6 2 0 2 6)))
          (H 3 2 2 2 6)))) (H 3 0 2 0 2)))
        decide +kernel
      have d2 : start 2 8 3 2 := by
        apply certified 2 8 3 2
          (B (H 4 0 0 0 1) (S (B (R (R (B (R (R (B (H 3 0 0 0 4) (H 6 6 0 0 29)))) (B (H 7 0 0 7 36) (H 7 6 0 7 41))))) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 8 3 3 := by
        apply certified 2 8 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 3 4 := by
        apply certified 2 8 3 4
          (B (S (B (H 3 0 0 0 2) (R (R (B (H 2 0 2 0 8) (B (H 4 0 4 0 19) (H 3 0 1 0 5))))))) (B (S (B (R (R (B (H 3 0 0 0 8) (H 3 0 0 0 4))))
          (H 4 0 0 0 3))) (S (B (R (R (B (H 6 0 0 1 5) (H 7 0 0 1 5)))) (B (S (B (R (R (B (H 2 0 0 0 12) (H 5 0 0 0 6)))) (R (R (B
          (H 2 0 2 0 14) (H 5 0 1 0 7)))))) (H 4 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 8 3 5 := by
        apply certified 2 8 3 5
          (B (H 3 0 0 0 1) (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 4)))) (B (H 3 0 0 0 4) (H 3 0 0 0 4)))) (S (B (H 5 0 1 0 4)
          (H 5 0 1 0 4)))))
        decide +kernel
      have d6 : start 2 8 3 6 := by
        apply certified 2 8 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 3 8 := by
        apply certified 2 8 3 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 3 9 := by
        apply certified 2 8 3 9
          (B (H 7 0 0 0 1) (B (S (B (H 3 0 0 0 3) (B (H 7 0 0 0 4) (B (R (R (B (H 2 0 0 0 8) (B (H 4 0 0 0 11) (B (H 2 0 0 0 11)
          (H 4 0 0 0 8)))))) (B (R (R (B (H 2 0 0 0 9) (H 3 0 0 0 7)))) (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 16) (H 6 0 0 0 9))))) (B (R (R
          (B (H 2 0 0 0 11) (B (H 3 0 0 0 18) (B (H 3 0 0 0 11) (B (H 4 0 0 0 34) (B (H 3 0 0 0 28) (H 6 0 0 0 13)))))))) (B (H 4 0 0 0 9)
          (H 5 0 0 0 9))))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 8 4 d := by
      have d1 : start 2 8 4 1 := by
        apply certified 2 8 4 1
          (R (D (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 3)))) (H 4 0 0 0 2))) (S (B (R (R (B (H 5 0 0 5 19) (B (H 7 0 0 7 34)
          (H 5 4 0 5 28))))) (B (R (R (B (H 4 0 0 4 23) (B (R (R (B (H 3 0 0 0 5) (H 6 6 0 0 43)))) (H 4 3 0 4 28))))) (R (R (B (R (S (D (B (S
          (B (H 2 0 0 0 5) (B (H 3 0 0 0 18) (B (H 4 0 0 0 7) (H 6 9 0 0 69))))) (S (B (H 2 0 2 0 7) (B (H 3 0 3 0 13) (H 4 4 7 0 35))))) (S (B
          (H 4 0 4 0 33) (H 6 15 6 0 63)))))) (B (R (D (S (B (H 2 0 2 0 5) (S (B (H 5 0 5 0 42) (H 5 12 5 0 54))))) (H 3 2 4 0 13))) (B
          (H 5 0 8 5 43) (H 6 5 10 6 59)))))))))))) (D (B (R (R (B (H 4 0 0 0 2) (R (R (B (H 2 0 2 0 10) (B (H 4 0 4 0 27) (B (H 4 0 4 0 33) (B
          (H 6 0 6 0 62) (B (H 6 0 6 0 68) (H 7 12 7 0 93))))))))))) (B (S (B (H 4 0 0 4 25) (B (H 4 0 0 4 33) (H 4 6 0 4 36)))) (S (B (R (D (S
          (D (B (S (B (H 3 0 0 0 15) (H 4 9 0 0 31))) (B (H 3 0 7 0 27) (B (H 4 0 7 0 36) (H 3 10 7 0 47)))) (B (S (B (H 3 0 0 0 20) (B
          (H 4 0 0 0 29) (H 3 10 0 0 40)))) (B (S (B (H 4 0 0 0 18) (H 3 10 0 0 33))) (B (H 6 0 6 0 15) (B (H 2 0 4 0 11) (H 3 3 10 0 32)))))))
          (H 3 4 7 0 21))) (B (R (R (B (H 3 0 0 4 17) (B (H 4 0 0 6 30) (H 4 4 0 9 45))))) (B (R (R (B (H 3 0 0 4 19) (B (H 3 0 0 4 24)
          (H 6 6 0 15 83))))) (B (R (R (B (H 3 0 0 4 21) (B (H 3 0 0 4 26) (H 7 7 0 18 112))))) (H 6 10 15 6 93)))))))) (B (R (S (D (B
          (H 4 0 0 0 2) (S (B (H 4 0 3 0 7) (B (H 3 0 7 0 22) (H 4 4 7 0 25))))) (S (B (H 2 0 2 0 12) (B (H 3 0 3 0 24) (B (H 4 0 4 0 53)
          (H 5 16 5 0 75)))))))) (S (B (H 2 0 2 2 12) (B (H 4 0 4 4 32) (B (H 4 0 4 4 45) (B (H 6 0 6 6 86) (H 7 18 7 7 113))))))))))
        decide +kernel
      have d2 : start 2 8 4 2 := by
        apply certified 2 8 4 2
          (B (S (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 3)))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 5 0 0 0 4)))) (B (R (R (B
          (H 2 0 0 0 10) (B (H 2 0 0 0 7) (B (H 3 0 0 0 14) (H 4 3 0 0 28)))))) (H 6 0 0 0 4)))) (S (B (R (R (B (H 4 0 0 2 8) (H 5 0 0 1 5))))
          (B (H 4 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 8 4 3 := by
        apply certified 2 8 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 4 4 := by
        apply certified 2 8 4 4
          (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 2 0 0 0 4) (H 4 0 0 0 4))))) (R (R (B (H 2 0 2 0 8) (B (H 4 0 4 0 19) (H 2 0 1 0 5))))))) (B (S
          (B (H 2 0 0 0 3) (B (H 3 0 0 0 4) (R (R (B (H 2 0 2 0 12) (B (H 4 0 4 0 27) (B (H 4 0 4 0 29) (H 3 0 1 0 8))))))))) (B (S (B
          (H 2 0 0 0 4) (B (H 6 0 0 0 5) (H 7 0 0 0 5)))) (S (B (H 2 0 1 0 5) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 8 4 5 := by
        apply certified 2 8 4 5
          (B (S (B (R (R (B (H 3 0 0 0 6) (B (H 3 0 0 0 9) (H 4 3 0 0 18))))) (R (R (B (H 2 0 2 0 8) (B (H 2 0 1 0 5) (H 2 0 1 0 5))))))) (B (S
          (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 7) (H 5 4 0 0 28))))) (B (R (R (B (H 2 0 0 0 10) (B (H 4 0 0 0 23) (H 6 0 0 0 6))))) (B (R (R
          (B (H 2 0 0 0 12) (H 6 0 0 0 6)))) (B (H 6 0 0 0 6) (H 6 0 0 0 6)))))) (B (S (B (H 7 0 0 0 4) (H 7 0 0 0 4))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 8 4 6 := by
        apply certified 2 8 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 4 8 := by
        apply certified 2 8 4 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 4 9 := by
        apply certified 2 8 4 9
          (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 8) (H 4 3 0 0 18))))) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 10) (H 2 0 0 0 5)))))
          (H 3 0 0 0 3)))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 8 5 d := by
      have d1 : start 2 8 5 1 := by
        apply certified 2 8 5 1
          (D (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 2 0 0 0 5) (H 4 3 0 0 18))))) (B (H 4 0 0 0 3) (H 6 0 0 0 3)))) (S (B (R (D (B (S (B
          (H 2 0 0 0 10) (B (H 3 0 0 0 7) (B (H 4 0 0 0 17) (H 4 3 0 0 28))))) (S (B (S (B (H 4 0 0 0 21) (H 3 4 0 0 18))) (B (H 3 0 3 0 10) (B
          (H 4 0 5 0 17) (B (H 3 0 4 0 14) (H 6 0 3 0 11))))))) (S (B (H 2 0 4 0 14) (B (H 4 0 8 0 37) (H 3 4 4 0 22)))))) (B (H 4 0 2 0 5)
          (H 3 0 2 0 5))))) (S (R (D (R (R (B (H 2 0 1 0 3) (R (R (B (R (R (B (H 2 0 0 4 12) (H 6 2 0 2 8)))) (B (R (R (B (H 3 0 0 2 6) (B (R
          (R (B (H 3 0 0 0 17) (H 3 3 0 0 15)))) (R (R (B (H 3 0 3 0 17) (H 7 4 3 0 23)))))))) (H 3 0 2 2 7)))))))) (R (R (B (H 2 0 1 1 4)
          (H 3 2 2 2 9))))))))
        decide +kernel
      have d2 : start 2 8 5 2 := by
        apply certified 2 8 5 2
          (D (D (B (S (B (R (R (B (H 3 0 0 0 6) (H 4 0 0 0 3)))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 12) (B (H 3 0 0 0 7) (B
          (H 3 0 0 0 9) (H 4 0 0 0 8)))))) (B (R (R (B (H 2 0 0 0 14) (B (H 3 0 0 0 14) (H 4 0 0 0 8))))) (B (R (R (B (H 2 0 0 0 16) (B
          (H 3 0 0 0 13) (B (H 3 0 0 0 11) (B (H 3 0 0 0 17) (B (H 4 0 0 0 24) (B (H 3 0 0 0 14) (B (H 2 0 0 0 15) (B (H 4 0 0 0 20) (B
          (H 3 0 0 0 16) (H 4 2 0 0 43)))))))))))) (B (H 3 0 0 0 8) (B (R (R (B (H 2 0 0 0 20) (B (H 3 0 0 0 15) (B (H 3 0 0 0 13) (B
          (H 4 0 0 0 39) (H 5 0 0 0 13))))))) (B (R (R (B (H 2 0 0 0 22) (B (H 3 0 0 0 16) (B (H 3 0 0 0 14) (B (H 3 0 0 0 31) (B
          (H 4 0 0 0 24) (H 7 0 0 0 15)))))))) (H 6 0 0 0 10)))))))) (B (S (B (H 3 0 0 0 8) (B (R (R (B (H 2 0 0 0 20) (B (H 4 0 0 0 26) (B
          (H 3 0 0 0 17) (B (H 3 0 0 0 14) (B (H 3 0 0 0 22) (H 6 0 0 0 14)))))))) (B (R (R (B (H 2 0 0 0 22) (B (H 4 0 0 0 22) (B
          (H 3 0 0 0 18) (B (H 3 0 0 0 15) (H 7 0 0 0 14))))))) (B (H 3 0 0 0 11) (B (R (R (B (H 2 0 0 0 26) (B (H 4 0 0 0 15) (B
          (H 3 0 0 0 20) (B (H 3 0 0 0 17) (B (H 4 0 0 0 36) (H 6 0 0 0 17)))))))) (B (R (R (B (H 2 0 0 0 28) (B (H 4 0 0 0 15)
          (H 5 0 0 0 15))))) (H 7 0 0 0 13)))))))) (B (S (B (R (R (B (H 2 0 0 0 24) (B (H 3 0 0 0 13) (B (H 3 0 0 0 27) (B (H 3 0 0 0 21) (B
          (H 3 0 0 0 17) (H 4 0 0 0 16)))))))) (B (R (R (B (H 2 0 0 0 26) (B (H 4 0 0 0 15) (B (H 3 0 0 0 29) (B (H 3 0 0 0 22)
          (H 7 0 0 0 16))))))) (B (R (R (B (H 2 0 0 0 28) (B (H 4 0 0 0 15) (B (H 3 0 0 0 31) (B (H 3 0 0 0 23) (B (H 3 0 0 0 19) (B
          (H 4 0 0 0 46) (B (H 3 0 0 0 41) (B (H 3 0 0 0 31) (H 7 0 0 0 21))))))))))) (B (H 3 0 0 0 14) (B (H 4 0 0 0 15) (B (R (R (B
          (H 2 0 0 0 34) (B (H 4 0 0 0 19) (B (H 3 0 0 0 37) (B (H 3 0 0 0 26) (H 7 0 0 0 20))))))) (H 7 0 0 0 16)))))))) (S (B (S (B (R (R (B
          (H 2 0 0 0 30) (B (H 3 0 0 0 16) (B (H 4 0 0 0 18) (B (H 3 0 0 0 34) (B (H 3 0 0 0 26) (H 7 0 0 0 19)))))))) (R (R (B (H 2 0 6 0 36)
          (B (H 3 0 3 0 19) (B (H 4 0 3 0 21) (B (H 4 0 4 0 24) (B (H 4 0 4 0 24) (H 7 0 3 0 22)))))))))) (B (R (R (B (H 2 0 0 6 32) (B
          (H 4 0 0 3 18) (B (H 4 0 0 6 34) (B (H 5 0 0 5 28) (H 7 0 0 3 19))))))) (B (R (D (S (B (S (B (H 2 0 0 0 34) (B (H 4 0 0 0 21)
          (H 4 10 0 0 70)))) (B (S (B (H 4 0 0 0 18) (H 4 10 0 0 61))) (B (H 4 0 6 0 32) (B (H 3 0 7 0 38) (B (H 3 0 5 0 28) (B (H 3 0 4 0 23)
          (B (H 4 0 10 0 56) (B (H 4 0 7 0 41) (H 5 0 4 0 24)))))))))) (S (B (H 2 0 6 0 40) (B (H 4 0 3 0 24) (H 4 10 9 0 79)))))) (B
          (H 3 0 3 0 17) (B (H 4 0 3 0 18) (B (R (D (S (B (H 7 0 4 0 24) (B (H 5 0 4 0 23) (B (H 4 0 4 0 23) (B (H 3 0 7 0 44)
          (H 6 0 4 0 23)))))) (H 6 4 4 0 27))) (H 7 0 3 0 19)))))))))))) (S (R (D (R (R (B (H 2 0 2 0 4) (B (S (B (R (R (B (H 2 0 0 0 16) (B
          (H 3 0 0 0 22) (B (H 3 0 0 0 17) (B (H 3 0 0 0 12) (B (H 4 0 0 0 36) (H 7 0 0 0 12)))))))) (R (R (B (H 3 0 3 0 12) (B (H 3 0 5 0 21)
          (B (H 3 0 5 0 22) (B (H 3 0 3 0 15) (B (H 4 0 9 0 45) (H 7 0 3 0 15)))))))))) (B (H 3 0 2 0 10) (B (R (D (B (S (B (H 2 0 0 0 28) (B
          (H 4 0 0 0 33) (B (H 4 0 0 0 28) (B (H 3 0 0 0 32) (B (H 3 0 0 0 25) (B (H 3 0 0 0 20) (B (H 3 0 0 0 32) (B (H 4 0 0 0 35) (B
          (H 4 0 0 0 23) (B (H 4 0 0 0 34) (H 6 0 0 0 23)))))))))))) (B (S (B (H 4 0 0 0 32) (B (H 4 0 0 0 39) (B (H 3 0 0 0 37) (B
          (H 3 0 0 0 29) (B (H 3 0 0 0 23) (B (H 3 0 0 0 37) (B (H 4 0 0 0 40) (B (H 4 0 0 0 42) (B (H 4 0 0 0 27) (B (H 4 0 0 0 39)
          (H 6 0 0 0 27)))))))))))) (B (S (B (H 3 0 0 0 52) (B (H 3 0 0 0 42) (B (H 3 0 0 0 33) (B (H 3 0 0 0 26) (B (H 3 0 0 0 42) (B
          (H 4 0 0 0 45) (B (H 4 0 0 0 47) (B (H 4 0 0 0 44) (B (H 4 0 0 0 31) (H 7 5 0 0 181))))))))))) (B (S (B (H 3 0 0 0 47) (B
          (H 3 0 0 0 37) (B (H 3 0 0 0 29) (B (H 3 0 0 0 47) (B (H 4 0 0 0 50) (B (H 4 0 0 0 52) (B (H 4 0 0 0 49) (B (H 4 0 0 0 49)
          (H 7 5 0 0 199)))))))))) (B (S (B (H 3 0 0 0 41) (B (H 3 0 0 0 32) (B (H 3 0 0 0 52) (B (H 4 0 0 0 55) (B (H 4 0 0 0 57) (B
          (H 4 0 0 0 54) (B (H 4 0 0 0 54) (H 7 5 0 0 217))))))))) (B (S (B (H 3 0 0 0 35) (B (H 3 0 0 0 57) (B (H 4 0 0 0 60) (B
          (H 4 0 0 0 62) (B (H 4 0 0 0 59) (B (H 4 0 0 0 59) (H 7 5 0 0 235)))))))) (B (S (B (H 3 0 0 0 62) (B (H 4 0 0 0 65) (B (H 4 0 0 0 67)
          (B (H 4 0 0 0 64) (B (H 4 0 0 0 64) (H 7 5 0 0 253))))))) (B (S (B (H 4 0 0 0 70) (B (H 4 0 0 0 72) (B (H 4 0 0 0 69) (B
          (H 4 0 0 0 69) (H 7 5 0 0 271)))))) (B (S (B (H 4 0 0 0 77) (B (H 4 0 0 0 74) (B (H 4 0 0 0 74) (H 7 5 0 0 289))))) (B (S (B
          (H 4 0 0 0 79) (B (H 4 0 0 0 79) (H 7 5 0 0 307)))) (S (B (H 4 0 6 0 89) (H 7 5 23 0 325))))))))))))) (B (S (B (H 3 0 0 0 18) (B
          (H 4 0 0 0 40) (B (H 4 0 0 0 49) (B (H 3 0 0 0 52) (B (H 3 0 0 0 45) (H 6 4 0 0 47))))))) (S (B (H 3 0 3 0 21) (B (H 4 0 5 0 45) (B
          (H 4 0 5 0 54) (B (H 3 0 5 0 57) (H 7 6 6 0 68))))))))) (B (R (R (B (H 7 0 0 3 22) (B (H 5 0 0 4 27) (B (H 7 0 0 3 22) (B
          (H 4 0 0 3 21) (B (H 3 0 0 5 39) (B (H 3 0 0 4 30) (H 7 0 0 3 22))))))))) (R (R (B (H 7 0 3 3 25) (B (H 5 0 4 4 31) (B (H 7 0 3 3 25)
          (B (H 4 0 3 3 24) (B (H 4 0 6 5 44) (B (H 6 0 4 4 31) (H 7 0 3 3 25)))))))))))))))) (B (R (R (B (H 2 0 0 2 6) (B (R (R (B
          (H 2 0 0 0 20) (B (H 4 0 0 0 13) (H 3 5 0 0 29))))) (R (R (B (H 2 0 6 0 26) (B (H 4 0 10 0 52) (H 4 5 6 0 37))))))))) (R (R (B
          (H 2 0 2 2 8) (B (R (R (B (H 2 0 0 4 24) (B (H 4 0 0 2 15) (H 3 5 0 4 33))))) (R (R (B (H 2 0 6 4 30) (B (H 4 0 10 7 59)
          (H 4 5 6 4 41)))))))))))))) (S (R (D (R (S (D (B (R (R (B (R (R (B (H 4 0 0 0 10) (H 4 0 0 0 4)))) (H 4 1 0 0 5)))) (B (H 4 0 0 1 5)
          (B (R (R (B (R (R (B (H 3 0 0 0 13) (B (H 3 0 0 0 13) (H 7 0 0 0 11))))) (R (R (B (H 4 0 2 0 13) (B (H 3 0 3 0 20) (B (H 3 0 4 0 29)
          (H 7 0 2 0 14))))))))) (S (B (R (R (B (H 3 0 0 3 16) (B (H 3 0 0 5 27) (H 3 3 0 5 30))))) (B (H 3 0 4 3 21) (B (H 3 0 6 4 31) (B
          (H 6 0 15 10 81) (H 7 5 18 12 101))))))))) (R (R (B (R (R (B (H 2 0 0 4 12) (B (H 3 0 0 3 13) (H 3 3 0 3 16))))) (B (R (R (B
          (H 3 0 0 2 9) (H 7 3 0 3 15)))) (R (R (B (H 3 0 2 2 11) (H 7 3 2 3 17))))))))))) (R (R (B (R (R (B (H 4 0 0 4 18) (H 4 1 0 1 6)))) (B
          (H 4 0 1 1 6) (R (R (B (H 2 0 4 2 18) (B (H 4 0 8 4 43) (H 7 2 3 2 19)))))))))))))
        decide +kernel
      have d3 : start 2 8 5 3 := by
        apply certified 2 8 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 5 4 := by
        apply certified 2 8 5 4
          (B (S (B (R (R (B (H 3 0 0 0 5) (H 4 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 5) (H 7 0 0 0 5))))) (H 3 0 0 0 3)))) (B (S
          (B (R (R (B (H 2 0 0 0 4) (H 4 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 6) (B (H 3 0 0 0 10) (H 4 3 0 0 28))))))
          (H 6 0 0 0 4)))) (S (B (R (R (B (H 3 0 0 2 8) (H 4 0 0 1 5)))) (B (R (R (B (H 2 0 0 2 12) (B (H 4 0 0 4 24) (B (R (R (B
          (H 4 0 0 0 25) (B (H 3 0 0 0 11) (H 3 2 0 0 14))))) (H 4 3 0 4 32)))))) (H 6 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 8 5 5 := by
        apply certified 2 8 5 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 8 5 6 := by
        apply certified 2 8 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 5 8 := by
        apply certified 2 8 5 8
          (B (S (B (H 3 0 0 0 2) (H 5 0 0 0 2))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 5 9 := by
        apply certified 2 8 5 9
          (B (H 3 0 0 0 1) (B (S (B (R (R (B (H 2 0 0 0 5) (H 7 0 0 0 4)))) (B (R (R (B (H 2 0 0 0 10) (B (H 2 0 0 0 6) (B (H 3 0 0 0 7)
          (H 4 3 0 0 28)))))) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 8 6 d := by
      have d1 : start 2 8 6 1 := by
        apply certified 2 8 6 1
          (D (B (S (B (R (R (B (H 4 0 0 0 4) (H 3 0 0 0 3)))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 11) (B
          (H 3 0 0 0 18) (H 3 2 0 0 19)))))) (B (R (R (B (H 2 0 0 0 12) (H 5 0 0 0 6)))) (B (R (R (B (H 2 0 0 0 14) (H 6 0 0 0 7))))
          (H 3 0 0 0 6))))) (S (B (R (D (S (B (S (B (H 2 0 0 0 14) (H 3 4 0 0 15))) (B (H 7 0 3 0 10) (B (H 4 0 10 0 32) (B (H 3 0 4 0 13)
          (H 3 2 7 0 26)))))) (S (B (H 2 0 4 0 18) (H 3 4 3 0 18))))) (B (R (R (B (H 2 0 0 4 16) (H 5 0 0 2 8)))) (B (R (D (S (B (H 4 0 3 0 10)
          (B (H 3 0 3 0 10) (B (H 3 0 6 0 24) (B (H 3 0 4 0 16) (B (H 3 0 4 0 17) (B (H 3 0 6 0 25) (H 3 2 7 0 34)))))))) (S (B (H 2 0 4 0 22)
          (H 3 4 3 0 20))))) (H 7 0 2 0 8))))))) (S (R (D (R (R (B (H 2 0 1 0 3) (B (S (B (R (R (B (H 2 0 0 0 10) (H 2 0 0 0 6)))) (B (R (R (B
          (H 3 0 0 0 20) (B (H 2 0 0 0 9) (H 3 2 0 0 25))))) (R (R (B (H 4 0 2 0 13) (H 3 2 5 0 28))))))) (R (R (B (H 5 0 2 2 9) (B
          (H 2 0 2 2 9) (B (H 3 0 2 2 10) (H 7 0 2 2 10)))))))))) (R (R (B (H 2 0 1 1 4) (R (R (B (H 2 0 4 2 14) (H 4 2 3 2 13)))))))))))
        decide +kernel
      have d2 : start 2 8 6 2 := by
        apply certified 2 8 6 2
          (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 10) (H 4 3 0 0 18))))) (B (R (R (B (H 2 0 0 0 4) (H 4 0 0 0 4)))) (B (R (R (B
          (H 2 0 0 0 5) (H 3 0 0 0 5)))) (H 4 0 0 0 4))))) (S (B (S (B (R (R (B (H 2 0 0 0 4) (H 7 0 0 0 4)))) (R (R (B (H 2 0 2 0 8)
          (H 4 0 1 0 5)))))) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 8 6 3 := by
        apply certified 2 8 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 6 4 := by
        apply certified 2 8 6 4
          (B (S (B (H 7 0 0 0 2) (H 6 0 0 0 2))) (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 12) (H 4 3 0 0 22))))) (B (R (R (B (H 2 0 0 0 8)
          (B (H 3 0 0 0 7) (H 2 0 0 0 6))))) (B (H 2 0 0 0 5) (H 4 0 0 0 5))))) (B (S (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 10)
          (H 4 3 0 0 26))))) (B (R (R (B (H 2 0 0 0 10) (B (H 3 0 0 0 17) (H 3 0 0 0 7))))) (B (H 5 0 0 0 6) (H 4 0 0 0 6))))) (S (B (R (R (B
          (H 2 0 0 2 10) (H 7 0 0 1 6)))) (B (R (R (B (H 2 0 0 2 12) (B (H 3 0 0 3 20) (B (H 3 0 0 3 24) (H 3 2 0 3 25)))))) (B (H 5 0 1 0 7)
          (H 5 0 1 0 7))))))))
        decide +kernel
      have d5 : start 2 8 6 5 := by
        apply certified 2 8 6 5
          (B (S (B (R (R (B (H 4 0 0 0 6) (B (H 3 0 0 0 5) (H 4 3 0 0 18))))) (B (R (R (B (H 2 0 0 0 6) (H 3 0 0 0 4)))) (B (H 3 0 0 0 4)
          (H 3 0 0 0 4))))) (B (S (B (R (R (B (H 3 0 0 0 6) (H 5 0 0 0 4)))) (B (H 5 0 0 0 4) (H 5 0 0 0 4)))) (S (B (R (R (B (H 2 0 0 2 8)
          (H 5 0 0 1 5)))) (B (H 5 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d6 : start 2 8 6 6 := by
        apply certified 2 8 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 6 8 := by
        apply certified 2 8 6 8
          (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 6 9 := by
        apply certified 2 8 6 9
          (B (S (B (R (R (B (H 4 0 0 0 3) (B (H 3 0 0 0 8) (H 4 3 0 0 18))))) (H 2 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 7 0 0 0 4))))
          (H 6 0 0 0 3))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 8 8 d := by
      have d1 : start 2 8 8 1 := by
        apply certified 2 8 8 1
          (D (S (R (D (R (S (D (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 3 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 8) (B (H 3 0 0 0 8)
          (H 3 1 0 0 15))))) (R (R (B (H 4 0 10 0 32) (B (H 4 0 6 0 20) (B (H 3 0 6 0 21) (H 3 1 6 0 23)))))))))) (B (R (R (B (H 4 0 0 0 2) (B
          (R (R (B (H 4 0 0 0 11) (B (H 4 0 0 0 13) (H 3 1 0 0 19))))) (H 4 2 0 0 8))))) (S (B (H 5 0 8 13 31) (B (R (R (B (H 3 0 0 1 7)
          (H 6 16 0 10 58)))) (H 3 1 3 6 16)))))) (B (R (R (B (H 4 0 0 0 2) (H 2 4 0 2 10)))) (B (R (R (B (H 4 0 0 0 2) (B (R (R (B
          (H 3 0 0 0 6) (H 3 2 0 0 15)))) (B (R (R (B (H 3 0 0 0 25) (B (H 4 0 0 0 26) (H 4 5 0 0 44))))) (R (R (B (H 4 0 4 0 19)
          (H 6 10 16 0 87))))))))) (S (B (R (R (B (H 2 0 0 2 12) (B (H 4 0 0 4 32) (H 3 6 0 2 26))))) (B (R (R (B (H 4 0 0 0 2) (B
          (H 4 0 0 1 13) (H 4 6 0 2 29))))) (B (R (R (B (H 3 0 0 2 19) (B (H 4 0 0 1 15) (H 4 6 0 2 32))))) (H 3 3 2 6 23)))))))))) (R (R (B (R
          (R (B (H 2 0 0 4 10) (B (H 3 0 0 4 14) (H 3 4 0 4 18))))) (B (R (R (B (H 2 0 0 4 12) (H 4 2 0 2 8)))) (R (R (B (H 2 0 2 4 14) (B
          (H 4 0 4 8 36) (H 3 6 2 5 29)))))))))))) (S (R (D (R (S (D (B (H 2 0 0 1 3) (B (R (R (B (H 4 0 0 0 6) (B (R (R (B (H 3 0 0 0 12) (B
          (H 3 0 0 0 12) (B (H 3 0 0 0 18) (H 3 1 0 0 23)))))) (R (R (B (H 3 0 4 0 24) (B (H 3 0 3 0 17) (H 4 2 6 0 38))))))))) (S (B (R (R (B
          (H 4 0 0 2 8) (B (H 6 0 0 16 66) (H 3 4 0 6 31))))) (B (R (R (B (H 3 0 0 5 19) (H 3 4 0 6 28)))) (B (R (R (B (H 4 0 0 2 8) (B
          (H 4 0 0 6 28) (R (R (B (H 4 0 4 0 32) (H 4 6 4 0 39)))))))) (H 4 2 9 6 38))))))) (R (R (B (R (R (B (H 2 0 0 4 12) (H 4 2 0 2 8))))
          (B (S (B (R (R (B (H 2 0 0 0 12) (H 4 10 0 0 40)))) (B (H 2 0 0 4 16) (R (R (B (H 4 0 3 0 18) (H 3 4 4 0 26))))))) (R (R (B
          (H 6 0 2 2 11) (H 4 3 2 3 17))))))))))) (R (R (B (H 2 0 1 1 4) (B (R (R (B (H 2 0 0 2 14) (H 4 2 0 2 13)))) (R (R (B (H 2 0 4 2 18)
          (B (H 4 0 8 4 43) (H 4 2 3 2 19)))))))))))))
        decide +kernel
      have d2 : start 2 8 8 2 := by
        apply certified 2 8 8 2
          (D (S (R (D (B (H 4 0 0 0 1) (B (R (R (B (H 7 0 0 0 4) (B (H 6 0 0 0 6) (H 6 0 0 0 5))))) (R (R (B (H 4 0 2 0 8) (B (H 6 0 2 0 8) (R
          (R (B (H 3 0 1 3 13) (B (R (S (D (S (B (S (B (H 2 0 0 0 16) (H 3 6 0 0 24))) (B (S (B (H 3 0 0 0 15) (H 4 4 0 0 19))) (B
          (H 3 0 3 0 10) (H 4 1 4 0 16))))) (S (B (H 2 0 4 0 20) (H 4 10 7 0 47)))))) (B (S (B (H 3 0 0 3 12) (H 3 1 0 4 17)))
          (H 3 0 1 3 13)))))))))))) (R (R (B (R (R (B (H 2 0 0 2 5) (B (H 4 0 0 8 31) (H 4 2 0 2 10))))) (B (R (R (B (H 2 0 0 4 12)
          (H 6 2 0 2 8)))) (R (R (B (H 2 0 2 4 14) (B (H 4 0 4 8 36) (H 3 3 1 3 16)))))))))))) (S (R (D (R (S (D (B (R (R (B (R (R (B
          (H 5 0 0 0 6) (H 2 0 0 0 4)))) (R (R (B (H 2 0 2 0 8) (H 5 4 9 0 34))))))) (B (S (B (H 5 0 0 2 8) (B (R (R (B (H 2 0 0 0 6)
          (H 4 6 0 0 32)))) (H 4 0 0 2 8)))) (S (B (R (R (B (H 2 0 0 2 8) (H 3 2 0 3 14)))) (B (H 3 0 4 3 17) (B (H 4 0 9 6 37)
          (H 4 2 9 6 38))))))) (R (R (B (R (R (B (H 2 0 0 2 7) (H 2 2 0 2 8)))) (R (R (B (H 2 0 2 2 9) (H 4 3 2 3 14)))))))))) (R (R (B (R (R
          (B (H 4 0 0 4 19) (H 2 2 0 2 10)))) (B (H 4 0 2 2 10) (R (R (B (H 2 0 4 2 18) (H 4 2 3 2 16))))))))))))
        decide +kernel
      have d3 : start 2 8 8 3 := by
        apply certified 2 8 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 8 4 := by
        apply certified 2 8 8 4
          (B (S (B (R (R (B (H 2 0 0 0 3) (H 3 0 0 0 3)))) (H 3 0 0 0 2))) (B (S (B (R (R (B (H 2 0 0 0 4) (H 6 0 0 0 4)))) (B (H 7 0 0 0 4) (B
          (H 6 0 0 0 5) (H 3 0 0 0 5))))) (B (S (B (H 6 0 0 0 4) (B (H 3 0 0 0 5) (B (R (R (B (H 2 0 0 0 14) (B (H 2 0 0 0 8) (B (H 4 0 0 0 32)
          (H 7 0 0 0 9)))))) (B (H 5 0 0 0 7) (H 5 0 0 0 7)))))) (S (B (H 6 0 1 0 5) (H 7 0 1 0 5))))))
        decide +kernel
      have d5 : start 2 8 8 5 := by
        apply certified 2 8 8 5
          (B (S (B (R (R (B (H 4 0 0 0 7) (B (H 4 0 0 0 7) (H 5 4 0 0 24))))) (B (H 2 0 0 0 3) (H 2 0 0 0 3)))) (B (S (B (R (R (B (H 2 0 0 0 5)
          (H 7 0 0 0 4)))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))) (B (S (B (H 7 0 0 0 4) (H 7 0 0 0 4))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))
        decide +kernel
      have d6 : start 2 8 8 6 := by
        apply certified 2 8 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 8 8 := by
        apply certified 2 8 8 8
          (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 8 9 := by
        apply certified 2 8 8 9
          (B (S (B (R (R (B (H 4 0 0 0 7) (H 7 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 8) (B (H 4 0 0 0 16) (H 3 2 0 0 15))))) (H 2 0 0 0 3)))) (B
          (S (B (H 4 0 0 0 3) (B (H 7 0 0 0 4) (H 3 0 0 0 4)))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 8 9 d := by
      have d1 : start 2 8 9 1 := by
        apply certified 2 8 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 8 9 2 := by
        apply certified 2 8 9 2
          (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 2 0 0 0 4) (H 3 2 0 0 12))))) (B (H 6 0 0 0 3) (R (R (B (H 2 0 2 0 10) (H 2 0 1 0 5))))))) (B
          (S (B (H 7 0 0 0 3) (B (H 5 0 0 0 4) (H 3 0 0 0 4)))) (S (B (H 7 0 1 0 4) (B (H 3 0 1 0 5) (H 5 0 1 0 5))))))
        decide +kernel
      have d3 : start 2 8 9 3 := by
        apply certified 2 8 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 8 9 4 := by
        apply certified 2 8 9 4
          (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 4) (H 3 2 0 0 12))))) (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 9) (H 3 2 0 0 15))))) (B
          (H 3 0 0 0 4) (H 4 0 0 0 4))))) (S (B (H 3 0 1 0 3) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 8 9 5 := by
        apply certified 2 8 9 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 8 9 6 := by
        apply certified 2 8 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 8 9 8 := by
        apply certified 2 8 9 8
          (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))
        decide +kernel
      have d9 : start 2 8 9 9 := by
        apply certified 2 8 9 9
          (B (S (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 5) (H 3 0 0 0 4))))) (B (H 4 0 0 0 3) (B (R (R (B (H 2 0 0 0 10) (H 4 0 0 0 5))))
          (H 3 0 0 0 4))))) (B (S (B (H 7 0 0 0 3) (B (H 4 0 0 0 4) (B (H 6 0 0 0 5) (B (H 6 0 0 0 6) (B (H 6 0 0 0 7) (B (H 7 0 0 0 8)
          (H 3 0 0 0 8)))))))) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 8 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b9 : ∀ c, Allowed c → ∀ d, Allowed d → start 2 9 c d := by
    have c1 : ∀ d, Allowed d → start 2 9 1 d := by
      have d1 : start 2 9 1 1 := by
        apply certified 2 9 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 2 9 1 2 := by
        apply certified 2 9 1 2
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d3 : start 2 9 1 3 := by
        apply certified 2 9 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 1 4 := by
        apply certified 2 9 1 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 1 5 := by
        apply certified 2 9 1 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 8) (H 5 4 0 0 29))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 9 1 6 := by
        apply certified 2 9 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 1 8 := by
        apply certified 2 9 1 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 1 9 := by
        apply certified 2 9 1 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 2 9 2 d := by
      have d1 : start 2 9 2 1 := by
        apply certified 2 9 2 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 2 2 := by
        apply certified 2 9 2 2
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d3 : start 2 9 2 3 := by
        apply certified 2 9 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 2 4 := by
        apply certified 2 9 2 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 2 5 := by
        apply certified 2 9 2 5
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d6 : start 2 9 2 6 := by
        apply certified 2 9 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 2 8 := by
        apply certified 2 9 2 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 2 9 := by
        apply certified 2 9 2 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 2 9 3 d := by
      have d1 : start 2 9 3 1 := by
        apply certified 2 9 3 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 3 2 := by
        apply certified 2 9 3 2
          (B (H 4 0 0 0 1) (S (B (H 2 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 2 9 3 3 := by
        apply certified 2 9 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 3 4 := by
        apply certified 2 9 3 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 3 5 := by
        apply certified 2 9 3 5
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d6 : start 2 9 3 6 := by
        apply certified 2 9 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 3 8 := by
        apply certified 2 9 3 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 3 9 := by
        apply certified 2 9 3 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 2 9 4 d := by
      have d1 : start 2 9 4 1 := by
        apply certified 2 9 4 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 4 2 := by
        apply certified 2 9 4 2
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d3 : start 2 9 4 3 := by
        apply certified 2 9 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 4 4 := by
        apply certified 2 9 4 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 4 5 := by
        apply certified 2 9 4 5
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d6 : start 2 9 4 6 := by
        apply certified 2 9 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 4 8 := by
        apply certified 2 9 4 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 4 9 := by
        apply certified 2 9 4 9
          (B (R (R (B (H 4 0 0 4 13) (B (H 7 0 0 7 29) (H 5 4 0 5 24))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 2 9 5 d := by
      have d1 : start 2 9 5 1 := by
        apply certified 2 9 5 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 5 2 := by
        apply certified 2 9 5 2
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d3 : start 2 9 5 3 := by
        apply certified 2 9 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 5 4 := by
        apply certified 2 9 5 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 5 5 := by
        apply certified 2 9 5 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 2 0 0 0 7) (B (H 3 0 0 0 8) (H 5 4 0 0 29))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 9 5 6 := by
        apply certified 2 9 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 5 8 := by
        apply certified 2 9 5 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 5 9 := by
        apply certified 2 9 5 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 2 9 6 d := by
      have d1 : start 2 9 6 1 := by
        apply certified 2 9 6 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 6 2 := by
        apply certified 2 9 6 2
          (B (R (R (B (H 4 0 0 4 13) (B (H 7 0 0 7 29) (H 5 4 0 5 24))))) (S (B (H 4 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 2 9 6 3 := by
        apply certified 2 9 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 6 4 := by
        apply certified 2 9 6 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 6 5 := by
        apply certified 2 9 6 5
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d6 : start 2 9 6 6 := by
        apply certified 2 9 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 6 8 := by
        apply certified 2 9 6 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 6 9 := by
        apply certified 2 9 6 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 2 9 8 d := by
      have d1 : start 2 9 8 1 := by
        apply certified 2 9 8 1
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d2 : start 2 9 8 2 := by
        apply certified 2 9 8 2
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d3 : start 2 9 8 3 := by
        apply certified 2 9 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 8 4 := by
        apply certified 2 9 8 4
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d5 : start 2 9 8 5 := by
        apply certified 2 9 8 5
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d6 : start 2 9 8 6 := by
        apply certified 2 9 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 8 8 := by
        apply certified 2 9 8 8
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      have d9 : start 2 9 8 9 := by
        apply certified 2 9 8 9
          (R (R (B (H 4 0 4 4 13) (B (H 7 0 7 7 29) (H 5 4 5 5 24)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 2 9 9 d := by
      have d1 : start 2 9 9 1 := by
        apply certified 2 9 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 2 9 9 2 := by
        apply certified 2 9 9 2
          (S (B (S (B (R (R (B (H 3 0 0 0 4) (H 5 0 0 0 3)))) (B (R (R (B (H 3 0 0 0 11) (H 3 0 0 0 4)))) (R (R (B (H 3 0 3 0 14) (B
          (H 3 0 3 0 15) (H 5 4 5 0 34)))))))) (R (R (B (H 4 0 4 4 17) (B (H 7 0 7 7 36) (H 5 4 5 5 29)))))))
        decide +kernel
      have d3 : start 2 9 9 3 := by
        apply certified 2 9 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 2 9 9 4 := by
        apply certified 2 9 9 4
          (B (S (B (H 3 0 0 0 2) (R (R (B (H 4 0 4 0 17) (B (H 7 0 7 0 36) (H 5 4 5 0 29))))))) (S (B (S (B (R (R (B (H 3 0 0 0 11)
          (H 5 0 0 0 4)))) (R (R (B (H 3 0 3 0 14) (H 2 0 1 0 5)))))) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 2 9 9 5 := by
        apply certified 2 9 9 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 11) (B (H 3 0 0 0 9) (B (H 2 0 0 0 8) (H 5 4 0 0 33)))))) (H 5 1 0 0 4)))
          (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 2 9 9 6 := by
        apply certified 2 9 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 2 9 9 8 := by
        apply certified 2 9 9 8
          (S (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (R (R (B (H 4 0 4 4 17) (B (H 7 0 7 7 36) (H 5 4 5 5 29)))))))
        decide +kernel
      have d9 : start 2 9 9 9 := by
        apply certified 2 9 9 9
          (S (B (S (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 6) (B (H 3 0 0 0 6) (H 5 4 0 0 28)))))) (B (R (R (B (H 3 0 0 0 11) (H 3 0 0 0 4))))
          (H 3 0 0 0 2)))) (R (R (B (H 4 0 4 4 17) (B (H 7 0 7 7 36) (H 5 4 5 5 29)))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 2 9 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  intro b h
  exact byDigits (P := fun b => ∀ c, Allowed c → ∀ d, Allowed d → start 2 b c d) b h b1 b2 b3 b4 b5 b6 b8 b9

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 8192 in
private theorem lead3 :
    ∀ b, Allowed b → ∀ c, Allowed c → ∀ d, Allowed d → start 3 b c d := by
  have b1 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 1 c d := by
    have c1 : ∀ d, Allowed d → start 3 1 1 d := by
      have d1 : start 3 1 1 1 := by
        apply certified 3 1 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 1 1 2 := by
        apply certified 3 1 1 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 3) (H 2 2 0 0 6)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 1 3 := by
        apply certified 3 1 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 1 4 := by
        apply certified 3 1 1 4
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 8) (H 2 2 0 0 6)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 1 5 := by
        apply certified 3 1 1 5
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 2 2 0 0 6)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 1 6 := by
        apply certified 3 1 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 1 8 := by
        apply certified 3 1 1 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 2 1 0 0 3)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 1 9 := by
        apply certified 3 1 1 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 2 2 0 0 6)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 1 2 d := by
      have d1 : start 3 1 2 1 := by
        apply certified 3 1 2 1
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 2 2 := by
        apply certified 3 1 2 2
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 2 3 := by
        apply certified 3 1 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 2 4 := by
        apply certified 3 1 2 4
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 2 5 := by
        apply certified 3 1 2 5
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 2 6 := by
        apply certified 3 1 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 2 8 := by
        apply certified 3 1 2 8
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 2 9 := by
        apply certified 3 1 2 9
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 1 3 d := by
      have d1 : start 3 1 3 1 := by
        apply certified 3 1 3 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 2 2 0 0 7)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 3 2 := by
        apply certified 3 1 3 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 8) (H 2 2 0 0 7)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 3 3 := by
        apply certified 3 1 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 3 4 := by
        apply certified 3 1 3 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 8) (H 2 2 0 0 7)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 3 5 := by
        apply certified 3 1 3 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 3 1 0 0 3)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 3 6 := by
        apply certified 3 1 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 3 8 := by
        apply certified 3 1 3 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 4) (H 2 2 0 0 9))))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 3 9 := by
        apply certified 3 1 3 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 8) (H 2 2 0 0 9))))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 1 4 d := by
      have d1 : start 3 1 4 1 := by
        apply certified 3 1 4 1
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 4 2 := by
        apply certified 3 1 4 2
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 4 3 := by
        apply certified 3 1 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 4 4 := by
        apply certified 3 1 4 4
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 4 5 := by
        apply certified 3 1 4 5
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 4 6 := by
        apply certified 3 1 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 4 8 := by
        apply certified 3 1 4 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (H 4 4 0 0 16)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 4 9 := by
        apply certified 3 1 4 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 4) (H 4 4 0 0 16)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 1 5 d := by
      have d1 : start 3 1 5 1 := by
        apply certified 3 1 5 1
          (R (R (B (R (R (B (H 6 0 0 6 19) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 5 2 := by
        apply certified 3 1 5 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 6 6 0 0 25)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 5 3 := by
        apply certified 3 1 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 5 4 := by
        apply certified 3 1 5 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 6 6 0 0 25)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 5 5 := by
        apply certified 3 1 5 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 6 6 0 0 25)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 5 6 := by
        apply certified 3 1 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 5 8 := by
        apply certified 3 1 5 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 6 6 0 0 25)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 5 9 := by
        apply certified 3 1 5 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 2 1 0 0 3)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 1 6 d := by
      have d1 : start 3 1 6 1 := by
        apply certified 3 1 6 1
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 4) (H 4 4 0 0 15)))) (H 2 1 0 2 5)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 6 2 := by
        apply certified 3 1 6 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 4 4 0 0 15)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 6 3 := by
        apply certified 3 1 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 6 4 := by
        apply certified 3 1 6 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (H 4 4 0 0 15)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 6 5 := by
        apply certified 3 1 6 5
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 4 4 0 0 15)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 6 6 := by
        apply certified 3 1 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 6 8 := by
        apply certified 3 1 6 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 3 1 0 0 3)))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 6 9 := by
        apply certified 3 1 6 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 5) (H 3 0 0 0 2))))) (H 7 7 0 7 30)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 1 8 d := by
      have d1 : start 3 1 8 1 := by
        apply certified 3 1 8 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 4 1 0 0 3)))) (B (R (R (B (H 3 0 0 0 5) (B (H 2 0 0 0 6) (H 7 1 0 0 5)))))
          (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 1 8 2 := by
        apply certified 3 1 8 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 1) (H 2 1 0 0 3)))) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 6) (H 6 1 0 0 5)))))
          (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 8 3 := by
        apply certified 3 1 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 8 4 := by
        apply certified 3 1 8 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 6 0 0 0 11) (H 6 1 0 0 5))))) (B (R (R (B (H 3 0 0 0 2) (B (H 5 0 0 0 6) (B
          (H 3 0 0 0 6) (H 4 2 0 0 11)))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 8 5 := by
        apply certified 3 1 8 5
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 14) (B (H 3 0 0 0 10) (H 5 1 0 0 5))))) (B (R (R (B (H 2 0 0 0 3) (B (H 2 0 0 0 5) (B
          (H 3 0 0 0 9) (H 7 1 0 0 7)))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 8 6 := by
        apply certified 3 1 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 8 8 := by
        apply certified 3 1 8 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (B (H 2 0 0 0 5) (H 5 0 0 0 2))))) (B (R (R (B (H 2 0 0 0 2) (B (H 4 0 0 0 12)
          (H 2 1 0 0 5))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 8 9 := by
        apply certified 3 1 8 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 8) (H 2 1 0 0 5))))) (B (R (R (B (H 3 0 0 0 3) (B (H 4 0 0 0 11)
          (H 3 0 0 0 2))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 1 9 d := by
      have d1 : start 3 1 9 1 := by
        apply certified 3 1 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 1 9 2 := by
        apply certified 3 1 9 2
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 5) (H 2 1 0 0 3)))) (B (R (R (B (H 2 0 0 0 5) (H 7 7 0 0 35)))) (H 7 7 0 7 37)))))
          (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 1 9 3 := by
        apply certified 3 1 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 1 9 4 := by
        apply certified 3 1 9 4
          (R (R (B (S (B (R (R (B (H 4 0 0 0 4) (B (H 3 0 0 0 4) (H 7 7 0 0 37))))) (R (R (B (H 2 0 2 0 6) (H 2 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 1 9 5 := by
        apply certified 3 1 9 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 2 0 2 0 6) (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 1 9 6 := by
        apply certified 3 1 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 1 9 8 := by
        apply certified 3 1 9 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 5) (H 2 2 0 0 8))))) (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 5)
          (H 2 1 0 0 5))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 1 9 9 := by
        apply certified 3 1 9 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 6) (B (H 4 0 0 0 7) (H 2 1 0 0 5))))) (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 15)
          (H 3 0 0 0 2))))) (H 7 7 0 7 37))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 1 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b2 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 2 c d := by
    have c1 : ∀ d, Allowed d → start 3 2 1 d := by
      have d1 : start 3 2 1 1 := by
        apply certified 3 2 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 2 1 2 := by
        apply certified 3 2 1 2
          (R (R (B (R (R (B (R (R (B (H 6 0 0 0 9) (H 4 1 0 0 3)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 1 3 := by
        apply certified 3 2 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 1 4 := by
        apply certified 3 2 1 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 4 1 0 0 3)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 1 5 := by
        apply certified 3 2 1 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 3 1 0 0 3)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 1 6 := by
        apply certified 3 2 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 1 8 := by
        apply certified 3 2 1 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 2) (H 3 3 0 0 13))))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 1 9 := by
        apply certified 3 2 1 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 5) (H 2 1 0 0 3)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 2 2 d := by
      have d1 : start 3 2 2 1 := by
        apply certified 3 2 2 1
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 2 2 := by
        apply certified 3 2 2 2
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 2 3 := by
        apply certified 3 2 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 2 4 := by
        apply certified 3 2 2 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 1) (H 2 1 0 0 3)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 2 5 := by
        apply certified 3 2 2 5
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 10) (H 4 4 0 0 16)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 2 6 := by
        apply certified 3 2 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 2 8 := by
        apply certified 3 2 2 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 4 4 0 0 16)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 2 9 := by
        apply certified 3 2 2 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 4 4 0 0 16)))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 2 3 d := by
      have d1 : start 3 2 3 1 := by
        apply certified 3 2 3 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 11) (H 3 2 0 0 6))))) (H 6 6 0 6 25)))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 3 2 := by
        apply certified 3 2 3 2
          (R (R (B (S (B (H 4 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 6 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 3 3 := by
        apply certified 3 2 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 3 4 := by
        apply certified 3 2 3 4
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 2 1 0 0 4)))) (R (R (B (S (B (H 3 0 0 0 8) (B (H 4 0 0 0 9) (H 5 5 0 0 28))))
          (H 6 6 6 0 31)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 3 5 := by
        apply certified 3 2 3 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (S (B (H 3 0 0 0 4) (H 5 1 0 0 4))) (H 6 6 6 0 31)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 3 6 := by
        apply certified 3 2 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 3 8 := by
        apply certified 3 2 3 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 3 9 := by
        apply certified 3 2 3 9
          (R (R (B (S (B (H 7 0 0 0 1) (R (R (B (S (B (H 2 0 0 0 4) (H 3 0 0 0 2))) (H 6 6 6 0 31)))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 2 4 d := by
      have d1 : start 3 2 4 1 := by
        apply certified 3 2 4 1
          (R (R (B (R (R (B (H 5 0 0 5 15) (B (H 5 0 0 5 20) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 4 2 := by
        apply certified 3 2 4 2
          (R (R (B (R (R (B (H 7 0 0 7 23) (B (H 5 0 0 5 20) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 4 3 := by
        apply certified 3 2 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 4 4 := by
        apply certified 3 2 4 4
          (R (R (B (R (R (B (H 7 0 0 7 23) (B (H 5 0 0 5 20) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 4 5 := by
        apply certified 3 2 4 5
          (R (R (B (R (R (B (H 7 0 0 7 23) (B (H 5 0 0 5 20) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 4 6 := by
        apply certified 3 2 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 4 8 := by
        apply certified 3 2 4 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 5 5 0 0 20)))) (B (R (R (B (H 2 0 0 0 4) (H 5 5 0 0 25)))) (H 3 3 0 3 14)))))
          (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 4 9 := by
        apply certified 3 2 4 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 2 0 0 0 6) (H 3 0 0 0 3))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 2 5 d := by
      have d1 : start 3 2 5 1 := by
        apply certified 3 2 5 1
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 8) (H 3 1 0 0 3)))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 5 2 := by
        apply certified 3 2 5 2
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 5 3 := by
        apply certified 3 2 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 5 4 := by
        apply certified 3 2 5 4
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 7) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 5 5 := by
        apply certified 3 2 5 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 5 6 := by
        apply certified 3 2 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 5 8 := by
        apply certified 3 2 5 8
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 2) (B (H 2 0 0 0 4) (H 5 0 0 0 2))))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 5 9 := by
        apply certified 3 2 5 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (B (H 4 0 0 0 4) (H 3 0 0 0 2))))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 2 6 d := by
      have d1 : start 3 2 6 1 := by
        apply certified 3 2 6 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 6) (H 3 1 0 0 3)))) (B (H 2 0 0 2 6) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 6 2 := by
        apply certified 3 2 6 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 2) (B (H 2 0 0 0 4) (H 3 3 0 0 14))))) (R (R (B (S (B (H 4 0 0 0 14) (H 2 2 0 0 7)))
          (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 6 3 := by
        apply certified 3 2 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 6 4 := by
        apply certified 3 2 6 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 8) (H 2 2 0 0 7))))) (B (R (R (B (H 3 0 0 0 4) (H 2 2 0 0 8))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 6 5 := by
        apply certified 3 2 6 5
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 6) (B (H 5 0 0 0 4) (H 2 2 0 0 7))))) (B (R (R (B (H 3 0 0 0 4) (H 2 2 0 0 8))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 6 6 := by
        apply certified 3 2 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 6 8 := by
        apply certified 3 2 6 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 2) (H 5 0 0 0 2))))) (B (R (R (B (H 3 0 0 0 9) (H 2 2 0 0 8))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 6 9 := by
        apply certified 3 2 6 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 7) (H 3 0 0 0 2))))) (B (R (R (B (H 2 0 0 0 2) (H 2 2 0 0 8))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 2 8 d := by
      have d1 : start 3 2 8 1 := by
        apply certified 3 2 8 1
          (R (R (B (R (R (B (H 2 0 0 2 5) (B (R (R (B (H 3 0 0 0 3) (H 5 5 0 0 24)))) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 2 8 2 := by
        apply certified 3 2 8 2
          (R (R (B (R (R (B (H 2 0 0 2 5) (B (R (R (B (H 2 0 0 0 2) (H 5 5 0 0 24)))) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 8 3 := by
        apply certified 3 2 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 8 4 := by
        apply certified 3 2 8 4
          (R (R (B (R (R (B (H 2 0 0 2 5) (B (R (R (B (H 3 0 0 0 2) (H 5 5 0 0 24)))) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 8 5 := by
        apply certified 3 2 8 5
          (R (R (B (R (R (B (H 2 0 0 2 5) (B (R (R (B (H 2 0 0 0 3) (H 5 5 0 0 24)))) (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 8 6 := by
        apply certified 3 2 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 8 8 := by
        apply certified 3 2 8 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 2 2 0 0 7)))) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 4) (H 5 0 0 0 2)))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 8 9 := by
        apply certified 3 2 8 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 2 2 0 0 7)))) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 12) (H 2 1 0 0 5)))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 2 9 d := by
      have d1 : start 3 2 9 1 := by
        apply certified 3 2 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 2 9 2 := by
        apply certified 3 2 9 2
          (R (R (B (S (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 6) (H 3 3 0 0 14))))) (R (R (B (H 4 0 4 0 16) (H 2 1 2 0 7)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 2 9 3 := by
        apply certified 3 2 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 2 9 4 := by
        apply certified 3 2 9 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 8) (B (H 3 0 0 0 6) (H 3 3 0 0 14))))) (R (R (B (H 4 0 4 0 16) (H 2 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 2 9 5 := by
        apply certified 3 2 9 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 2 9 6 := by
        apply certified 3 2 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 2 9 8 := by
        apply certified 3 2 9 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 4 4 0 0 16)))) (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 11) (H 2 2 0 0 9)))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 2 9 9 := by
        apply certified 3 2 9 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 6) (H 4 4 0 0 16)))) (B (R (R (B (H 3 0 0 0 10) (B (H 3 0 0 0 8) (H 2 1 0 0 5)))))
          (H 3 3 0 3 14))))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 2 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b3 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 3 c d := by
    have c1 : ∀ d, Allowed d → start 3 3 1 d := by
      have d1 : start 3 3 1 1 := by
        apply certified 3 3 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 3 1 2 := by
        apply certified 3 3 1 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 3 1 0 0 3)))) (B (H 4 0 0 4 15) (B (H 6 0 0 6 29) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 1 3 := by
        apply certified 3 3 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 1 4 := by
        apply certified 3 3 1 4
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 9) (H 5 5 0 0 20)))) (B (H 4 0 0 4 15) (B (H 6 0 0 6 29) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 1 5 := by
        apply certified 3 3 1 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 5 0 5 0 20) (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 1 6 := by
        apply certified 3 3 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 1 8 := by
        apply certified 3 3 1 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 3 1 9 := by
        apply certified 3 3 1 9
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 3 1 0 0 5)))) (B (R (R (B (H 4 0 0 0 12) (H 2 1 0 0 7)))) (H 3 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 3 2 d := by
      have d1 : start 3 3 2 1 := by
        apply certified 3 3 2 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 6) (B (H 3 0 0 0 7) (H 3 2 0 0 7))))) (B (R (R (B (H 4 0 0 0 8) (B (H 2 0 0 0 5)
          (H 6 6 0 0 34))))) (B (H 5 0 0 5 23) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 3 2 2 := by
        apply certified 3 3 2 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 3) (B (H 2 0 0 0 4) (H 6 1 0 0 5))))) (B (R (R (B (H 4 0 0 0 4) (B (H 4 0 0 0 14)
          (H 6 6 0 0 34))))) (B (R (R (B (H 3 0 0 0 4) (H 5 5 0 0 28)))) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 2 3 := by
        apply certified 3 3 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 2 4 := by
        apply certified 3 3 2 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 1) (B (H 3 0 0 0 4) (B (H 3 0 0 0 8) (B (H 4 0 0 0 16) (H 7 7 0 0 47))))))) (B (R (R (B
          (H 2 0 0 0 1) (B (H 4 0 0 0 4) (H 7 7 0 0 43))))) (B (R (R (B (H 2 0 0 0 1) (H 5 5 0 0 28)))) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 2 5 := by
        apply certified 3 3 2 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 8) (B (H 2 0 0 0 4) (B (H 2 0 0 0 6) (H 5 1 0 0 7)))))) (B (R (R (B (H 3 0 0 0 8) (B
          (H 4 0 0 0 8) (H 5 1 0 0 5))))) (B (R (R (B (H 3 0 0 0 5) (H 5 5 0 0 28)))) (H 3 3 0 3 15)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 2 6 := by
        apply certified 3 3 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 2 8 := by
        apply certified 3 3 2 8
          (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 2)))) (B (H 2 0 0 1 5) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 3 2 9 := by
        apply certified 3 3 2 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 5 0 0 0 4) (H 3 2 0 0 10))))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 3 3 d := by
      have d1 : start 3 3 3 1 := by
        apply certified 3 3 3 1
          (R (R (B (S (B (R (R (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (S (B (H 3 0 0 0 5) (H 3 2 0 0 6))) (B (S (B (H 2 0 0 0 5) (B
          (H 4 0 0 0 6) (H 3 2 0 0 8)))) (B (H 6 0 6 0 34) (H 3 3 3 0 18)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 3 3 2 := by
        apply certified 3 3 3 2
          (R (R (B (S (B (H 4 0 0 0 1) (R (R (B (S (B (H 3 0 0 0 5) (B (H 3 0 0 0 6) (H 7 2 0 0 11)))) (H 6 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 3 3 := by
        apply certified 3 3 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 3 4 := by
        apply certified 3 3 3 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 2) (B (H 5 0 0 0 4) (B (H 3 0 0 0 4) (H 3 2 0 0 11)))))) (B (R (R (B (H 3 0 0 0 4)
          (H 4 0 0 0 3)))) (R (R (B (H 7 0 1 0 5) (B (S (B (H 4 0 0 0 10) (H 3 2 0 0 10))) (H 4 0 1 0 5)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 3 5 := by
        apply certified 3 3 3 5
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 11) (H 3 0 0 0 4))))) (R (R (B (H 3 0 1 0 4) (H 5 0 1 0 4)))))))
          (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 3 6 := by
        apply certified 3 3 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 3 8 := by
        apply certified 3 3 3 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 3 3 9 := by
        apply certified 3 3 3 9
          (R (R (B (S (B (H 7 0 0 0 1) (B (R (R (B (H 5 0 0 0 7) (B (H 5 0 0 0 12) (B (H 3 0 0 0 10) (H 4 2 0 0 16)))))) (H 3 0 0 0 2))))
          (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 3 4 d := by
      have d1 : start 3 3 4 1 := by
        apply certified 3 3 4 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (B (H 5 0 0 5 19) (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 5) (H 6 6 0 0 39))))) (B (H 4 0 0 4 21)
          (H 3 3 0 3 18))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 3 4 2 := by
        apply certified 3 3 4 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (H 2 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 13) (H 6 0 0 0 4))))) (R (R (B
          (H 3 0 3 0 15) (B (H 3 0 3 0 15) (H 6 0 1 0 5)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 4 3 := by
        apply certified 3 3 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 4 4 := by
        apply certified 3 3 4 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 5) (H 3 2 0 0 10))))) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 4) (B
          (H 4 0 0 0 15) (H 4 3 0 0 22)))))) (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 15) (H 7 0 0 0 5))))) (R (R (B (H 2 0 1 0 5)
          (H 6 0 1 0 5)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 4 5 := by
        apply certified 3 3 4 5
          (R (R (B (S (B (R (R (B (H 3 0 0 0 6) (H 2 1 0 0 4)))) (B (R (R (B (H 3 0 0 0 10) (H 2 1 0 0 6)))) (B (R (R (B (H 3 0 0 0 9)
          (H 7 0 0 0 4)))) (B (H 7 0 0 0 4) (H 7 0 0 0 4)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 4 6 := by
        apply certified 3 3 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 4 8 := by
        apply certified 3 3 4 8
          (R (R (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 3 4 9 := by
        apply certified 3 3 4 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 9) (H 3 0 0 0 3))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 3 5 d := by
      have d1 : start 3 3 5 1 := by
        apply certified 3 3 5 1
          (R (R (B (S (B (R (R (B (H 3 0 0 0 9) (B (H 3 0 0 0 7) (H 3 1 0 0 7))))) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 5) (B (H 3 0 0 0 13)
          (H 3 0 0 0 5)))))) (B (R (R (B (H 2 0 0 0 4) (B (H 6 0 0 0 24) (B (H 3 0 0 0 7) (B (H 4 0 0 0 7) (H 3 0 0 0 7))))))) (R (R (B
          (H 2 0 1 0 5) (B (H 3 0 2 0 9) (B (H 3 0 3 0 18) (H 4 3 4 0 30)))))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 3 5 2 := by
        apply certified 3 3 5 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (H 2 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 12) (B (H 2 0 0 0 4) (B (H 4 0 0 0 18) (B
          (H 5 0 0 0 25) (H 3 3 0 0 21))))))) (B (R (R (B (H 3 0 0 0 15) (B (H 4 0 0 0 5) (B (H 2 0 0 0 6) (B (H 3 0 0 0 16)
          (H 3 1 0 0 15))))))) (R (R (B (H 3 0 3 0 18) (B (H 4 0 1 0 6) (B (S (B (H 3 0 0 0 14) (H 3 3 0 0 21))) (H 4 3 4 0 30))))))))))
          (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 5 3 := by
        apply certified 3 3 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 5 4 := by
        apply certified 3 3 5 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 8) (B (H 3 0 0 0 8) (H 3 0 0 0 3))))) (B (R (R (B (H 3 0 0 0 12) (B (H 5 0 0 0 8)
          (H 6 0 0 0 4))))) (R (R (B (H 3 0 2 0 8) (B (H 7 0 7 0 42) (H 6 0 1 0 5)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 5 5 := by
        apply certified 3 3 5 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 3 0 12) (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 5 6 := by
        apply certified 3 3 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 5 8 := by
        apply certified 3 3 5 8
          (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (H 5 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      have d9 : start 3 3 5 9 := by
        apply certified 3 3 5 9
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 12) (B (H 4 0 0 0 15) (H 3 0 0 0 4))))) (H 3 0 0 0 2)))) (H 3 3 3 3 12))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 3 6 d := by
      have d1 : start 3 3 6 1 := by
        apply certified 3 3 6 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 6) (B (H 3 0 0 0 6) (H 3 3 0 0 16)))))) (B (H 4 0 0 4 18) (B
          (R (R (B (H 2 0 0 0 2) (H 4 4 0 0 24)))) (H 3 3 0 3 18))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d2 : start 3 3 6 2 := by
        apply certified 3 3 6 2
          (R (R (B (S (B (R (R (B (H 4 0 0 0 11) (B (H 3 0 0 0 5) (B (H 3 0 0 0 5) (H 4 0 0 0 4)))))) (R (R (B (H 3 0 3 0 12)
          (H 3 0 1 0 3)))))) (H 3 3 3 3 12))))
        decide +kernel
      have d3 : start 3 3 6 3 := by
        apply certified 3 3 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 6 4 := by
        apply certified 3 3 6 4
          (R (R (B (S (B (R (R (B (H 4 0 0 0 5) (H 6 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 12) (B (H 4 0 0 0 9) (H 3 2 0 0 14))))) (B (R (R (B
          (H 3 0 0 0 8) (B (H 3 0 0 0 8) (B (H 3 0 0 0 10) (H 3 1 0 0 12)))))) (R (R (B (H 3 0 2 0 10) (B (H 5 0 2 0 11) (B (H 4 0 4 0 27)
          (H 5 0 1 0 7)))))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d5 : start 3 3 6 5 := by
        apply certified 3 3 6 5
          (R (R (B (S (B (R (R (B (H 6 0 0 0 6) (B (H 3 0 0 0 7) (B (H 4 0 0 0 9) (H 3 0 0 0 4)))))) (B (R (R (B (H 3 0 0 0 12) (B
          (H 4 0 0 0 10) (H 3 2 0 0 14))))) (R (R (B (H 3 0 3 0 15) (B (S (B (H 3 0 0 0 6) (H 3 1 0 0 7))) (H 5 0 1 0 5)))))))) (H 3 3 3 3 12))))
        decide +kernel
      have d6 : start 3 3 6 6 := by
        apply certified 3 3 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 6 8 := by
        apply certified 3 3 6 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 3 6 9 := by
        apply certified 3 3 6 9
          (R (R (B (S (B (R (R (B (H 4 0 0 0 5) (H 2 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 12) (H 6 0 0 0 3)))) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 3 8 d := by
      have d1 : start 3 3 8 1 := by
        apply certified 3 3 8 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 2 1 0 0 3)))) (B (H 4 0 0 4 15) (B (H 4 0 0 4 19) (B (R (R (B (H 4 0 0 0 2) (B
          (H 4 0 0 0 13) (H 7 7 0 0 53))))) (H 3 3 0 3 18))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 3 8 2 := by
        apply certified 3 3 8 2
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 2 0 0 0 4) (B (H 3 0 0 0 9) (H 5 1 0 0 7)))))) (B (H 4 0 0 4 15) (B (H 4 0 0 4 19) (B
          (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 8) (H 7 7 0 0 53))))) (H 3 3 0 3 18))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 3 8 3 := by
        apply certified 3 3 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 8 4 := by
        apply certified 3 3 8 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (H 3 0 0 0 2)))) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 7) (B (H 2 0 0 0 6) (H 3 0 0 0 5))))))
          (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 5) (B (H 4 0 0 0 13) (B (H 2 0 0 0 8) (H 3 3 0 0 24))))))) (R (R (B (H 2 0 1 0 6)
          (H 7 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 3 8 5 := by
        apply certified 3 3 8 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 8) (B (H 2 0 0 0 4) (B (H 2 0 0 0 6) (H 6 1 0 0 7)))))) (B (R (R (B (H 2 0 0 0 3)
          (H 4 4 0 0 19)))) (B (H 4 0 0 4 19) (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 19) (B (H 3 0 0 0 8) (H 7 7 0 0 60))))))
          (H 3 3 0 3 18))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 3 8 6 := by
        apply certified 3 3 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 8 8 := by
        apply certified 3 3 8 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 3 8 9 := by
        apply certified 3 3 8 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 6) (H 2 0 0 0 3))))) (B (R (R (B (H 4 0 0 0 3) (B (H 3 0 0 0 8) (H 3 0 0 0 4)))))
          (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 3 9 d := by
      have d1 : start 3 3 9 1 := by
        apply certified 3 3 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 3 9 2 := by
        apply certified 3 3 9 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 6) (B (H 3 0 0 0 5) (H 2 1 0 0 5))))) (B (R (R (B (H 4 0 0 0 9) (B (H 4 0 0 0 13)
          (H 3 0 0 0 4))))) (R (R (B (H 5 0 5 0 24) (B (H 3 0 1 0 5) (H 5 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 3 9 3 := by
        apply certified 3 3 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 3 9 4 := by
        apply certified 3 3 9 4
          (R (R (B (S (B (R (R (B (H 4 0 0 0 8) (B (H 3 0 0 0 7) (H 3 2 0 0 11))))) (R (R (B (H 3 0 1 0 3) (H 2 0 1 0 3)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 3 9 5 := by
        apply certified 3 3 9 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (S (B (H 3 0 0 0 10) (H 5 1 0 0 4))) (H 3 0 1 0 3)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 3 9 6 := by
        apply certified 3 3 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 3 9 8 := by
        apply certified 3 3 9 8
          (R (R (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 3 9 9 := by
        apply certified 3 3 9 9
          (R (R (B (S (B (R (R (B (H 4 0 0 0 10) (B (H 4 0 0 0 3) (B (H 4 0 0 0 5) (H 3 0 0 0 4)))))) (B (R (R (B (H 4 0 0 0 10) (B
          (H 2 0 0 0 5) (B (H 3 0 0 0 14) (H 3 2 0 0 14)))))) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 3 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b4 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 4 c d := by
    have c1 : ∀ d, Allowed d → start 3 4 1 d := by
      have d1 : start 3 4 1 1 := by
        apply certified 3 4 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 4 1 2 := by
        apply certified 3 4 1 2
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 3 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 8) (B (H 2 0 0 0 4) (H 3 2 0 0 12))))) (R (R (B
          (H 4 0 2 0 8) (B (H 4 0 4 0 23) (B (H 3 0 3 0 18) (H 4 3 4 0 27))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 1 3 := by
        apply certified 3 4 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 1 4 := by
        apply certified 3 4 1 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 8) (H 3 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 7) (H 2 1 0 0 5)))) (B (R (R (B (H 2 0 0 0 5) (B
          (H 3 0 0 0 7) (H 2 1 0 0 7))))) (R (R (B (H 2 0 1 0 6) (H 7 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 1 5 := by
        apply certified 3 4 1 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 3 0 1 0 3)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 1 6 := by
        apply certified 3 4 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 1 8 := by
        apply certified 3 4 1 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 1 9 := by
        apply certified 3 4 1 9
          (R (R (B (S (B (R (R (B (H 4 0 0 0 2) (H 7 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 3) (H 2 1 0 0 7)))) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 4 2 d := by
      have d1 : start 3 4 2 1 := by
        apply certified 3 4 2 1
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 6) (B (H 5 0 0 0 5) (H 3 2 0 0 14)))))) (B (R (R (B (H 2 0 0 0 5)
          (H 3 2 0 0 11)))) (B (R (R (B (H 4 0 0 0 8) (B (H 2 0 0 0 10) (B (H 2 0 0 0 7) (B (H 4 0 0 0 28) (H 4 2 0 0 21))))))) (B (R (R (B
          (H 3 0 0 0 14) (B (H 2 0 0 0 12) (B (H 3 0 0 0 17) (B (H 2 0 0 0 9) (H 4 2 0 0 25))))))) (R (R (B (H 4 0 2 0 12) (B (H 2 0 2 0 14) (B
          (H 5 0 1 0 9) (B (H 4 0 4 0 36) (B (H 5 0 5 0 50) (B (H 5 0 5 0 55) (H 7 6 7 0 83)))))))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 4 2 2 := by
        apply certified 3 4 2 2
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 6) (H 4 2 0 0 11))))) (B (H 2 0 0 1 5) (B (R (R (B (H 3 0 0 0 8) (B (H 2 0 0 0 6)
          (H 4 3 0 0 23))))) (B (R (R (B (H 3 0 0 0 10) (B (H 2 0 0 0 12) (B (H 2 0 0 0 8) (B (H 3 0 0 0 19) (B (H 3 0 0 0 19)
          (H 5 3 0 0 39)))))))) (R (R (B (H 3 0 2 0 12) (B (H 2 0 2 0 14) (B (H 5 0 5 0 42) (B (H 4 0 4 0 36) (B (H 5 0 5 0 50) (B
          (H 5 0 5 0 55) (H 7 6 7 0 83)))))))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 2 3 := by
        apply certified 3 4 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 2 4 := by
        apply certified 3 4 2 4
          (R (R (B (S (B (H 2 0 0 0 1) (B (H 7 0 0 0 2) (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 10) (H 2 1 0 0 7))))) (R (R (B (H 2 0 1 0 6) (B
          (H 2 0 1 0 7) (B (H 5 0 5 0 37) (H 7 0 1 0 7)))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 2 5 := by
        apply certified 3 4 2 5
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (H 2 1 0 0 5)))) (B (R (R (B (H 4 0 0 0 12) (B (H 2 0 0 0 8) (B (H 4 0 0 0 9)
          (H 3 2 0 0 17)))))) (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 10) (B (H 3 0 0 0 14) (H 6 0 0 0 6)))))) (B (H 7 0 0 0 4)
          (H 7 0 0 0 4)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 2 6 := by
        apply certified 3 4 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 2 8 := by
        apply certified 3 4 2 8
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (H 2 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 2 9 := by
        apply certified 3 4 2 9
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (H 2 1 0 0 4)))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 4 3 d := by
      have d1 : start 3 4 3 1 := by
        apply certified 3 4 3 1
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 2 0 2 0 7) (B (S (B (H 2 0 0 0 4) (B (H 3 0 0 0 6)
          (H 5 1 0 0 7)))) (B (S (B (H 3 0 0 0 4) (H 4 4 0 0 24))) (B (H 5 0 5 0 33) (H 4 3 4 0 27))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 4 3 2 := by
        apply certified 3 4 3 2
          (R (R (B (S (B (H 4 0 0 0 1) (R (R (B (H 2 0 1 0 3) (H 6 0 1 0 3)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 3 3 := by
        apply certified 3 4 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 3 4 := by
        apply certified 3 4 3 4
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (B (H 4 0 0 0 9) (H 3 1 0 0 7))))) (B (R (R (B (H 2 0 0 0 5) (H 4 0 0 0 3)))) (R (R (B
          (H 2 0 1 0 5) (B (S (B (H 3 0 0 0 7) (H 2 1 0 0 7))) (H 4 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 3 5 := by
        apply certified 3 4 3 5
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 2 0 0 0 7) (H 2 1 0 0 6)))) (R (R (B (H 2 0 2 0 9) (H 5 0 1 0 4))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 3 6 := by
        apply certified 3 4 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 3 8 := by
        apply certified 3 4 3 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 3 9 := by
        apply certified 3 4 3 9
          (R (R (B (S (B (H 7 0 0 0 1) (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 11) (H 3 2 0 0 14))))) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 4 4 d := by
      have d1 : start 3 4 4 1 := by
        apply certified 3 4 4 1
          (R (R (B (R (R (B (H 3 0 0 3 8) (H 2 1 0 2 5)))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 4 4 2 := by
        apply certified 3 4 4 2
          (R (R (B (S (B (R (R (B (H 2 0 0 0 3) (H 2 0 0 0 2)))) (R (R (B (H 2 0 1 0 3) (H 2 1 2 0 7)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 4 3 := by
        apply certified 3 4 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 4 4 := by
        apply certified 3 4 4 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 3) (H 3 1 0 0 7))))) (R (R (B (H 3 0 3 0 11) (H 2 1 2 0 7)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 4 5 := by
        apply certified 3 4 4 5
          (R (R (B (S (B (R (R (B (H 4 0 0 0 6) (B (H 4 0 0 0 6) (B (H 4 0 0 0 19) (H 4 3 0 0 19)))))) (R (R (B (H 3 0 3 0 11)
          (H 2 1 2 0 7)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 4 6 := by
        apply certified 3 4 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 4 8 := by
        apply certified 3 4 4 8
          (R (R (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 4 9 := by
        apply certified 3 4 4 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 6) (H 3 0 0 0 3))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 4 5 d := by
      have d1 : start 3 4 5 1 := by
        apply certified 3 4 5 1
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 4) (H 6 1 0 0 3)))) (B (H 5 0 0 5 19) (B (H 4 0 0 4 19) (H 3 2 0 3 14)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 4 5 2 := by
        apply certified 3 4 5 2
          (R (R (B (S (B (R (R (B (H 5 0 0 0 4) (H 2 0 0 0 2)))) (R (R (B (S (B (H 3 0 0 0 8) (H 5 5 0 0 24))) (B (H 3 0 3 0 13) (B
          (H 4 0 4 0 23) (H 3 2 3 0 17)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 5 3 := by
        apply certified 3 4 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 5 4 := by
        apply certified 3 4 5 4
          (R (R (B (S (B (R (R (B (H 4 0 0 0 4) (H 2 1 0 0 4)))) (B (R (R (B (H 3 0 0 0 9) (B (H 2 0 0 0 4) (H 2 1 0 0 6))))) (R (R (B
          (H 2 0 1 0 5) (B (H 3 0 3 0 15) (H 6 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 5 5 := by
        apply certified 3 4 5 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 3 0 1 0 3)))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 5 6 := by
        apply certified 3 4 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 5 8 := by
        apply certified 3 4 5 8
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 5 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 5 9 := by
        apply certified 3 4 5 9
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 2 0 0 0 4) (B (H 2 0 0 0 4) (H 3 0 0 0 4))))) (H 3 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 4 6 d := by
      have d1 : start 3 4 6 1 := by
        apply certified 3 4 6 1
          (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (H 2 0 0 0 2)))) (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 11) (B (H 2 0 0 0 6) (B (H 3 0 0 0 8)
          (H 3 0 0 0 6))))))) (B (R (R (B (H 2 0 0 0 8) (B (H 4 0 0 0 14) (B (H 4 0 0 0 23) (B (H 2 0 0 0 8) (H 3 1 0 0 15))))))) (B (R (R (B
          (H 2 0 0 0 10) (B (H 4 0 0 0 8) (B (H 4 0 0 0 14) (B (H 3 0 0 0 19) (B (H 2 0 0 0 10) (H 3 1 0 0 19)))))))) (R (R (B (H 2 0 2 0 12)
          (B (H 3 0 3 0 18) (B (H 4 0 4 0 33) (B (H 6 0 6 0 57) (B (H 6 0 6 0 61) (H 6 5 6 0 64))))))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d2 : start 3 4 6 2 := by
        apply certified 3 4 6 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 5 0 0 0 7) (B (H 4 0 0 0 19) (H 4 0 0 0 4)))))) (R (R (B (H 2 0 2 0 6) (H 3 0 1 0 3))))))
          (H 6 6 6 6 26))))
        decide +kernel
      have d3 : start 3 4 6 3 := by
        apply certified 3 4 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 6 4 := by
        apply certified 3 4 6 4
          (R (R (B (S (B (R (R (B (H 5 0 0 0 7) (H 6 0 0 0 2)))) (B (R (R (B (H 2 0 0 0 6) (B (H 4 0 0 0 5) (H 2 1 0 0 6))))) (B (R (R (B
          (H 2 0 0 0 5) (B (H 4 0 0 0 6) (B (H 4 0 0 0 16) (H 2 1 0 0 8)))))) (R (R (B (H 2 0 1 0 6) (B (H 2 0 1 0 7) (B (H 4 0 4 0 29)
          (H 5 0 1 0 7)))))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d5 : start 3 4 6 5 := by
        apply certified 3 4 6 5
          (R (R (B (S (B (R (R (B (H 4 0 0 0 5) (B (H 5 0 0 0 8) (B (H 3 0 0 0 4) (H 3 0 0 0 4)))))) (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 5)
          (H 5 0 0 0 4))))) (R (R (B (H 2 0 2 0 8) (B (H 5 0 1 0 5) (H 5 0 1 0 5)))))))) (H 6 6 6 6 26))))
        decide +kernel
      have d6 : start 3 4 6 6 := by
        apply certified 3 4 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 6 8 := by
        apply certified 3 4 6 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (H 6 6 6 6 26))))
        decide +kernel
      have d9 : start 3 4 6 9 := by
        apply certified 3 4 6 9
          (S (B (S (B (H 3 0 0 0 2) (R (R (B (H 2 0 2 0 6) (H 2 1 2 0 8)))))) (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 6 0 0 0 3)
          (H 3 0 0 0 2))))) (H 6 6 6 6 32))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 4 8 d := by
      have d1 : start 3 4 8 1 := by
        apply certified 3 4 8 1
          (S (B (R (R (B (H 6 0 0 6 19) (B (R (R (B (H 3 0 0 0 4) (H 5 5 0 0 23)))) (H 3 3 0 3 15))))) (R (R (B (R (R (B (H 4 0 0 0 2) (R (R (B
          (H 5 0 5 0 24) (H 3 2 3 0 14))))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d2 : start 3 4 8 2 := by
        apply certified 3 4 8 2
          (S (B (S (B (H 4 0 0 0 1) (H 3 1 0 0 3))) (R (R (B (R (R (B (H 2 0 0 0 2) (B (R (R (B (H 3 0 0 0 11) (B (H 4 0 0 0 20)
          (H 3 2 0 0 17))))) (R (R (B (H 5 0 5 0 29) (H 3 2 3 0 17)))))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d3 : start 3 4 8 3 := by
        apply certified 3 4 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 8 4 := by
        apply certified 3 4 8 4
          (S (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 2 0 0 0 4) (B (H 2 0 0 0 4) (H 5 5 0 0 28))))) (H 3 3 0 3 15))))) (R (R (B (R (R (B
          (H 2 0 0 1 5) (B (R (R (B (H 2 0 0 0 6) (H 2 1 0 0 6)))) (R (R (B (H 5 0 5 0 29) (H 3 2 3 0 17)))))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d5 : start 3 4 8 5 := by
        apply certified 3 4 8 5
          (S (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 3 0 0 0 8) (B (H 5 0 0 0 8) (H 5 5 0 0 28))))) (H 3 3 0 3 15))))) (R (R (B (R (R (B
          (H 2 0 0 1 5) (B (R (R (B (H 3 0 0 0 6) (H 2 1 0 0 7)))) (R (R (B (H 5 0 5 0 29) (H 3 2 3 0 17)))))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d6 : start 3 4 8 6 := by
        apply certified 3 4 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 8 8 := by
        apply certified 3 4 8 8
          (S (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 6 6 0 0 25)))) (B (R (R (B (H 3 0 0 0 1) (B (H 2 0 0 0 6) (H 2 1 0 0 5)))))
          (H 3 3 0 3 15))))) (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 5 0 0 0 2) (H 5 0 0 0 2))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d9 : start 3 4 8 9 := by
        apply certified 3 4 8 9
          (S (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 6 6 0 0 25)))) (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 3) (H 3 0 0 0 2)))))
          (H 3 3 0 3 15))))) (R (R (B (R (R (B (R (R (B (H 7 0 0 0 6) (H 2 0 0 0 3)))) (B (R (R (B (H 2 0 0 0 4) (H 3 0 0 0 4))))
          (H 3 0 0 0 2))))) (H 6 6 6 6 32))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 4 9 d := by
      have d1 : start 3 4 9 1 := by
        apply certified 3 4 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 4 9 2 := by
        apply certified 3 4 9 2
          (S (B (R (R (B (R (R (B (H 3 0 0 0 4) (H 5 5 0 0 20)))) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 5) (H 3 3 0 0 14)))))
          (H 3 3 0 3 15))))) (R (R (B (R (R (B (R (R (B (H 4 0 0 0 3) (B (H 4 0 0 0 6) (H 3 0 0 0 4))))) (B (R (R (B (H 2 0 0 0 4)
          (H 3 0 0 0 4)))) (R (R (B (H 5 0 1 0 5) (H 5 0 1 0 5)))))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d3 : start 3 4 9 3 := by
        apply certified 3 4 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 4 9 4 := by
        apply certified 3 4 9 4
          (S (B (R (R (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 5) (H 2 1 0 0 5))))) (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 5) (H 5 1 0 0 5)))))
          (H 3 3 0 3 15))))) (S (B (R (R (B (R (R (B (H 4 0 0 0 11) (B (H 4 0 0 0 7) (H 4 0 0 0 4))))) (H 6 6 0 6 32)))) (H 2 1 0 0 3)))))
        decide +kernel
      have d5 : start 3 4 9 5 := by
        apply certified 3 4 9 5
          (S (B (S (B (H 3 0 0 0 1) (H 3 1 0 0 3))) (S (B (H 3 0 0 0 1) (H 3 1 0 0 3)))))
        decide +kernel
      have d6 : start 3 4 9 6 := by
        apply certified 3 4 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 4 9 8 := by
        apply certified 3 4 9 8
          (S (B (R (R (B (R (R (B (H 4 0 0 0 8) (B (H 3 0 0 0 6) (H 4 1 0 0 5))))) (B (R (R (B (H 3 0 0 0 9) (B (H 3 0 0 0 5) (H 2 1 0 0 5)))))
          (H 3 3 0 3 15))))) (R (R (B (R (R (B (H 7 0 0 0 1) (B (H 4 0 0 0 3) (H 5 0 0 0 2))))) (H 6 6 6 6 32))))))
        decide +kernel
      have d9 : start 3 4 9 9 := by
        apply certified 3 4 9 9
          (S (B (R (R (B (R (R (B (H 4 0 0 0 7) (B (H 3 0 0 0 5) (H 3 0 0 0 2))))) (B (R (R (B (H 4 0 0 0 4) (B (H 3 0 0 0 8) (H 3 0 0 0 2)))))
          (H 3 3 0 3 15))))) (R (R (B (R (R (B (H 2 0 0 1 5) (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 6) (B (H 3 0 0 0 18) (B (H 3 0 0 0 7)
          (H 5 4 0 0 39))))))) (H 3 0 0 0 2))))) (H 6 6 6 6 32))))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 4 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b5 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 5 c d := by
    have c1 : ∀ d, Allowed d → start 3 5 1 d := by
      have d1 : start 3 5 1 1 := by
        apply certified 3 5 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 5 1 2 := by
        apply certified 3 5 1 2
          (R (R (B (S (B (R (R (B (H 3 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 6 0 6 0 25) (H 2 1 2 0 7)))))) (B (R (R (B (R (R (B (H 3 0 0 0 2)
          (B (H 2 0 0 0 6) (H 6 1 0 0 5))))) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 1 3 := by
        apply certified 3 5 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 1 4 := by
        apply certified 3 5 1 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 2) (H 3 0 0 0 2)))) (R (R (B (H 6 0 6 0 25) (H 2 1 2 0 7)))))) (B (R (R (B (R (R (B (H 3 0 0 0 2)
          (B (H 3 0 0 0 5) (B (H 4 0 0 0 6) (H 7 1 0 0 5)))))) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 1 5 := by
        apply certified 3 5 1 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 5) (B (H 3 0 0 0 9) (H 3 3 0 0 18))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 5 1 6 := by
        apply certified 3 5 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 1 8 := by
        apply certified 3 5 1 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (R (R (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 3 1 0 0 5)))))
          (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 1 9 := by
        apply certified 3 5 1 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (H 7 0 0 0 2)))) (R (R (B (H 6 0 6 0 25) (H 2 1 2 0 7)))))) (B (R (R (B (R (R (B (H 4 0 0 0 8)
          (B (H 3 0 0 0 6) (H 3 0 0 0 2))))) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 5 2 d := by
      have d1 : start 3 5 2 1 := by
        apply certified 3 5 2 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 9) (H 2 1 0 0 5))))) (B (H 5 0 0 5 19) (B (R (R (B (H 2 0 0 0 5) (B
          (H 2 0 0 0 6) (B (H 2 0 0 0 7) (B (H 3 0 0 0 15) (H 2 1 0 0 9))))))) (H 3 2 0 3 14)))))) (B (R (R (B (H 4 0 0 4 15) (H 3 3 0 3 13))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 2 2 := by
        apply certified 3 5 2 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 10) (B (H 6 0 0 0 11) (B (H 4 0 0 0 6) (H 6 1 0 0 7)))))) (B (R (R (B (H 5 0 0 0 10)
          (H 5 5 0 0 24)))) (B (R (R (B (H 4 0 0 0 6) (B (H 4 0 0 0 7) (B (H 3 0 0 0 13) (B (H 4 0 0 0 22) (H 7 7 0 0 59)))))))
          (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 15) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 2 3 := by
        apply certified 3 5 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 2 4 := by
        apply certified 3 5 2 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 1) (B (H 3 0 0 0 7) (B (H 4 0 0 0 7) (H 4 2 0 0 10)))))) (B (R (R (B (H 2 0 0 0 1)
          (H 5 5 0 0 24)))) (B (R (R (B (H 2 0 0 0 1) (B (H 3 0 0 0 7) (B (H 3 0 0 0 8) (H 7 1 0 0 7)))))) (H 3 3 0 3 16)))))) (B (R (R (B (R
          (R (B (H 2 0 0 0 1) (H 4 4 0 0 19)))) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 2 5 := by
        apply certified 3 5 2 5
          (R (R (B (R (R (B (R (R (B (H 6 0 0 0 9) (B (H 3 0 0 0 8) (B (H 2 0 0 0 6) (B (H 4 0 0 0 8) (H 4 1 0 0 9))))))) (B (R (R (B
          (H 2 0 0 0 5) (H 5 5 0 0 24)))) (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 7) (B (H 3 0 0 0 12) (H 6 1 0 0 7)))))) (H 3 3 0 3 16))))))
          (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 4 4 0 0 19)))) (H 3 3 0 3 13)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 5 2 6 := by
        apply certified 3 5 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 2 8 := by
        apply certified 3 5 2 8
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 2 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (S (B (R (R (B (H 2 0 0 0 2)
          (H 2 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 2 9 := by
        apply certified 3 5 2 9
          (R (R (B (S (B (R (R (B (H 5 0 0 0 15) (B (H 2 0 0 0 6) (H 4 0 0 0 3))))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (B (S (B (R (R (B
          (H 3 0 0 0 5) (B (H 3 0 0 0 11) (H 2 1 0 0 7))))) (B (H 4 0 0 0 2) (H 3 0 0 0 2)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 5 3 d := by
      have d1 : start 3 5 3 1 := by
        apply certified 3 5 3 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 7 1 0 0 3)))) (B (H 2 0 0 2 6) (B (H 7 0 0 7 35) (H 3 3 0 3 16)))))) (B (R (R (B
          (H 7 0 0 7 29) (B (H 4 0 0 4 18) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 3 2 := by
        apply certified 3 5 3 2
          (B (H 4 0 0 0 1) (S (B (H 6 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 3 5 3 3 := by
        apply certified 3 5 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 3 4 := by
        apply certified 3 5 3 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (B (H 2 0 0 0 6) (B (H 3 0 0 0 12) (H 3 3 0 0 16)))))) (B (R (R (B (H 2 0 0 0 4)
          (H 4 0 0 0 3)))) (R (R (B (S (B (H 3 0 0 0 10) (H 4 4 0 0 22))) (B (H 2 0 2 0 10) (H 4 0 1 0 5)))))))) (B (R (R (B (H 7 0 0 7 29) (B
          (H 4 0 0 4 18) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 3 5 := by
        apply certified 3 5 3 5
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 3) (B (H 2 0 0 0 8) (H 3 0 0 0 4))))) (R (R (B (H 3 0 1 0 4) (H 5 0 1 0 4)))))))
          (B (R (R (B (H 7 0 0 7 29) (B (H 4 0 0 4 18) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 5 3 6 := by
        apply certified 3 5 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 3 8 := by
        apply certified 3 5 3 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (H 7 0 0 7 29) (B (H 4 0 0 4 18) (H 3 3 0 3 16)))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 3 9 := by
        apply certified 3 5 3 9
          (R (R (B (S (B (H 7 0 0 0 1) (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 8) (B (H 3 0 0 0 11) (H 3 3 0 0 19)))))) (H 3 0 0 0 2)))) (B (R
          (R (B (H 7 0 0 7 29) (B (R (R (B (H 2 0 0 0 5) (H 4 4 0 0 22)))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 5 4 d := by
      have d1 : start 3 5 4 1 := by
        apply certified 3 5 4 1
          (R (R (B (S (B (R (R (B (H 4 0 0 0 2) (H 2 1 0 0 4)))) (R (R (B (H 4 0 4 0 16) (B (H 2 0 2 0 8) (H 3 2 3 0 14))))))) (B (R (R (B
          (H 7 0 0 7 29) (B (H 7 0 0 7 35) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 4 2 := by
        apply certified 3 5 4 2
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 2 0 0 0 2)))) (R (R (B (H 4 0 4 0 16) (B (H 2 0 2 0 8) (H 3 2 3 0 14))))))) (B (R (R (B
          (H 7 0 0 7 29) (B (H 7 0 0 7 35) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 4 3 := by
        apply certified 3 5 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 4 4 := by
        apply certified 3 5 4 4
          (R (R (B (S (B (R (R (B (H 4 0 0 0 11) (B (H 5 0 0 0 5) (H 3 2 0 0 10))))) (B (R (R (B (H 3 0 0 0 10) (B (H 2 0 0 0 8) (B
          (H 3 0 0 0 11) (H 3 1 0 0 9)))))) (B (R (R (B (H 3 0 0 0 9) (B (H 2 0 0 0 10) (H 3 2 0 0 17))))) (R (R (B (H 3 0 2 0 10)
          (H 6 0 1 0 5)))))))) (B (R (R (B (R (R (B (H 4 0 0 0 16) (H 7 7 0 0 36)))) (B (H 7 0 0 7 35) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 4 5 := by
        apply certified 3 5 4 5
          (R (R (B (S (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 5) (H 4 1 0 0 7))))) (B (R (R (B (H 4 0 0 0 5) (B (H 2 0 0 0 8) (B (H 3 0 0 0 10)
          (H 3 3 0 0 19)))))) (R (R (B (H 3 0 2 0 8) (B (H 2 0 2 0 10) (H 3 2 3 0 17)))))))) (B (R (R (B (R (R (B (H 2 0 0 0 3)
          (H 7 7 0 0 36)))) (B (H 7 0 0 7 35) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 5 4 6 := by
        apply certified 3 5 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 4 8 := by
        apply certified 3 5 4 8
          (R (R (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (R (R (B (H 3 0 0 0 8) (H 7 7 0 0 36)))) (B (H 7 0 0 7 35)
          (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 4 9 := by
        apply certified 3 5 4 9
          (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 6) (H 3 0 0 0 3))))) (B (R (R (B (H 4 0 0 0 16) (B (H 3 0 0 0 7) (H 3 0 0 0 3)))))
          (H 3 3 0 3 15))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 5 5 d := by
      have d1 : start 3 5 5 1 := by
        apply certified 3 5 5 1
          (R (R (B (R (R (B (H 3 0 0 3 8) (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 7) (B (H 4 0 0 0 14) (H 2 1 0 0 7)))))) (B (R (R (B
          (H 2 0 0 0 5) (B (H 2 0 0 0 6) (B (H 3 0 0 0 10) (H 3 3 0 0 18)))))) (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B
          (H 3 0 0 0 3) (H 6 6 0 0 35)))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 5 2 := by
        apply certified 3 5 5 2
          (R (R (B (R (R (B (H 7 0 0 7 24) (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 5) (B (H 4 0 0 0 8) (H 6 6 0 0 40)))))) (B (R (R (B
          (H 2 0 0 0 2) (B (H 4 0 0 0 9) (B (H 3 0 0 0 7) (H 3 3 0 0 19)))))) (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B
          (H 2 0 0 0 2) (B (H 3 0 0 0 10) (H 6 6 0 0 41))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 5 3 := by
        apply certified 3 5 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 5 4 := by
        apply certified 3 5 5 4
          (R (R (B (S (B (R (R (B (H 3 0 0 0 4) (H 2 1 0 0 5)))) (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 5) (H 3 1 0 0 9))))) (R (R (B
          (H 3 0 3 0 14) (B (H 6 0 1 0 5) (H 6 0 1 0 5)))))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 2 0 0 0 6) (B (H 2 0 0 0 7)
          (H 6 1 0 0 5))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 5 5 := by
        apply certified 3 5 5 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 8) (B (H 3 0 0 0 11) (H 3 3 0 0 18))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 5 5 6 := by
        apply certified 3 5 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 5 8 := by
        apply certified 3 5 5 8
          (R (R (B (S (B (R (R (B (H 3 0 0 0 3) (H 5 0 0 0 2)))) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B
          (H 4 0 0 0 6) (B (H 3 0 0 0 10) (H 5 0 0 0 2))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 5 9 := by
        apply certified 3 5 5 9
          (R (R (B (S (B (H 3 0 0 0 1) (B (R (R (B (H 3 0 0 0 3) (B (H 4 0 0 0 17) (H 3 0 0 0 4))))) (H 3 0 0 0 2)))) (B (R (R (B
          (H 4 0 0 4 16) (B (R (R (B (H 3 0 0 0 1) (B (H 4 0 0 0 5) (H 3 0 0 0 2))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 5 6 d := by
      have d1 : start 3 5 6 1 := by
        apply certified 3 5 6 1
          (R (R (B (R (R (B (H 5 0 0 5 16) (B (H 6 0 0 6 24) (B (H 3 0 0 3 12) (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B
          (H 2 0 0 0 2) (B (H 3 0 0 0 8) (H 3 3 0 0 16))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 6 2 := by
        apply certified 3 5 6 2
          (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 8) (H 3 2 0 0 11))))) (B (R (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 6) (H 2 1 0 0 7)))))
          (H 3 3 0 3 15))))) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 3 5 6 3 := by
        apply certified 3 5 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 6 4 := by
        apply certified 3 5 6 4
          (R (R (B (R (R (B (H 5 0 0 5 16) (B (R (R (B (H 4 0 0 0 3) (H 5 5 0 0 24)))) (B (R (R (B (H 4 0 0 0 3) (H 3 3 0 0 15))))
          (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 4 0 0 0 3) (B (H 2 0 0 0 5) (B (H 4 0 0 0 15) (H 3 3 0 0 19))))))
          (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 6 5 := by
        apply certified 3 5 6 5
          (R (R (B (S (B (R (R (B (H 2 0 0 0 5) (B (H 6 0 0 0 10) (B (H 4 0 0 0 11) (H 3 0 0 0 4)))))) (B (R (R (B (H 2 0 0 0 5) (B
          (H 3 0 0 0 6) (H 5 0 0 0 4))))) (R (R (B (H 2 0 2 0 8) (B (H 5 0 5 0 29) (H 5 0 1 0 5)))))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B
          (H 3 0 0 0 8) (B (H 4 0 0 0 12) (B (H 3 0 0 0 6) (H 3 1 0 0 7)))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 5 6 6 := by
        apply certified 3 5 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 6 8 := by
        apply certified 3 5 6 8
          (R (R (B (S (B (H 4 0 0 0 1) (B (H 3 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 2)
          (H 5 0 0 0 2))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 6 9 := by
        apply certified 3 5 6 9
          (R (R (B (S (B (R (R (B (H 2 0 0 0 2) (H 2 0 0 0 2)))) (B (R (R (B (H 3 0 0 0 4) (H 6 0 0 0 3)))) (H 3 0 0 0 2)))) (B (R (R (B
          (H 4 0 0 4 16) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 4) (H 3 0 0 0 2))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 5 8 d := by
      have d1 : start 3 5 8 1 := by
        apply certified 3 5 8 1
          (R (R (B (R (R (B (H 7 0 0 7 24) (B (R (R (B (H 2 0 0 0 4) (H 7 7 0 0 35)))) (B (R (R (B (H 2 0 0 0 5) (H 6 6 0 0 35))))
          (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 5 8 2 := by
        apply certified 3 5 8 2
          (R (R (B (R (R (B (H 7 0 0 7 24) (B (R (R (B (H 2 0 0 0 2) (H 7 7 0 0 35)))) (B (R (R (B (H 2 0 0 0 2) (H 6 6 0 0 35))))
          (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 8 3 := by
        apply certified 3 5 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 8 4 := by
        apply certified 3 5 8 4
          (R (R (B (R (R (B (H 7 0 0 7 24) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 13) (H 7 7 0 0 42))))) (B (R (R (B (H 2 0 0 0 3) (B
          (H 3 0 0 0 5) (H 6 6 0 0 41))))) (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 5 8 5 := by
        apply certified 3 5 8 5
          (R (R (B (R (R (B (H 7 0 0 7 24) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 6) (H 7 7 0 0 42))))) (B (R (R (B (H 2 0 0 0 3) (B
          (H 3 0 0 0 8) (H 6 6 0 0 41))))) (H 3 3 0 3 16)))))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 5 8 6 := by
        apply certified 3 5 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 8 8 := by
        apply certified 3 5 8 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16)))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 8 9 := by
        apply certified 3 5 8 9
          (R (R (B (S (B (R (R (B (H 5 0 0 0 4) (B (H 2 0 0 0 3) (H 2 0 0 0 3))))) (B (R (R (B (H 3 0 0 0 9) (B (H 3 0 0 0 13)
          (H 3 0 0 0 4))))) (H 3 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (H 2 0 0 2 7) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 5 9 d := by
      have d1 : start 3 5 9 1 := by
        apply certified 3 5 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 5 9 2 := by
        apply certified 3 5 9 2
          (R (R (B (S (B (R (R (B (H 4 0 0 0 4) (B (H 4 0 0 0 6) (H 3 1 0 0 6))))) (B (R (R (B (H 3 0 0 0 10) (B (H 3 0 0 0 4)
          (H 3 0 0 0 4))))) (R (R (B (H 5 0 1 0 5) (B (H 5 0 1 0 5) (H 5 0 1 0 5)))))))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 3 0 0 0 9)
          (H 3 3 0 0 15)))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 5 9 3 := by
        apply certified 3 5 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 5 9 4 := by
        apply certified 3 5 9 4
          (B (R (R (B (R (R (B (H 5 0 0 0 5) (B (H 3 0 0 0 7) (H 3 1 0 0 7))))) (B (R (R (B (H 3 0 0 0 8) (B (H 3 0 0 0 4) (H 2 1 0 0 7)))))
          (H 3 3 0 3 15))))) (S (B (H 2 0 1 0 3) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 3 5 9 5 := by
        apply certified 3 5 9 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 9) (B (H 2 0 0 0 6) (H 3 3 0 0 18))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 5 9 6 := by
        apply certified 3 5 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 5 9 8 := by
        apply certified 3 5 9 8
          (R (R (B (S (B (H 7 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 2 0 0 0 5) (H 3 3 0 0 15))))
          (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 5 9 9 := by
        apply certified 3 5 9 9
          (R (R (B (S (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 4) (B (H 3 0 0 0 8) (H 3 0 0 0 4)))))) (B (R (R (B (H 4 0 0 0 12) (B
          (H 2 0 0 0 6) (B (H 3 0 0 0 8) (H 3 1 0 0 11)))))) (H 3 0 0 0 2)))) (B (R (R (B (H 4 0 0 4 16) (B (R (R (B (H 5 0 0 0 19) (B
          (H 2 0 0 0 5) (H 2 2 0 0 11))))) (H 3 3 0 3 16))))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 5 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b6 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 6 c d := by
    have c1 : ∀ d, Allowed d → start 3 6 1 d := by
      have d1 : start 3 6 1 1 := by
        apply certified 3 6 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 6 1 2 := by
        apply certified 3 6 1 2
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 1 3 := by
        apply certified 3 6 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 1 4 := by
        apply certified 3 6 1 4
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 1 5 := by
        apply certified 3 6 1 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 6 1 6 := by
        apply certified 3 6 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 1 8 := by
        apply certified 3 6 1 8
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 1 9 := by
        apply certified 3 6 1 9
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 6 2 d := by
      have d1 : start 3 6 2 1 := by
        apply certified 3 6 2 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 2 2 := by
        apply certified 3 6 2 2
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 2 3 := by
        apply certified 3 6 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 2 4 := by
        apply certified 3 6 2 4
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 2 5 := by
        apply certified 3 6 2 5
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 6 2 6 := by
        apply certified 3 6 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 2 8 := by
        apply certified 3 6 2 8
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (H 4 0 4 4 16) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 2 9 := by
        apply certified 3 6 2 9
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 6 3 d := by
      have d1 : start 3 6 3 1 := by
        apply certified 3 6 3 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 3 2 := by
        apply certified 3 6 3 2
          (B (H 4 0 0 0 1) (S (B (R (R (B (H 2 0 0 2 6) (H 3 2 0 3 14)))) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 3 6 3 3 := by
        apply certified 3 6 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 3 4 := by
        apply certified 3 6 3 4
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 3 5 := by
        apply certified 3 6 3 5
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 6 3 6 := by
        apply certified 3 6 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 3 8 := by
        apply certified 3 6 3 8
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 3 9 := by
        apply certified 3 6 3 9
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 6 4 d := by
      have d1 : start 3 6 4 1 := by
        apply certified 3 6 4 1
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 4 2 := by
        apply certified 3 6 4 2
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 4 3 := by
        apply certified 3 6 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 4 4 := by
        apply certified 3 6 4 4
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 4 5 := by
        apply certified 3 6 4 5
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 6 4 6 := by
        apply certified 3 6 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 4 8 := by
        apply certified 3 6 4 8
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 4 9 := by
        apply certified 3 6 4 9
          (B (R (R (B (R (R (B (H 3 0 0 0 6) (H 7 7 0 0 31)))) (B (R (R (B (H 3 0 0 0 11) (H 4 4 0 0 20)))) (H 3 3 0 3 15))))) (B (H 7 0 0 0 2)
          (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 6 5 d := by
      have d1 : start 3 6 5 1 := by
        apply certified 3 6 5 1
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 5 2 := by
        apply certified 3 6 5 2
          (R (R (B (R (R (B (H 4 0 0 4 12) (H 7 7 0 7 31)))) (B (R (R (B (H 3 0 0 3 11) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 5 3 := by
        apply certified 3 6 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 5 4 := by
        apply certified 3 6 5 4
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 5 5 := by
        apply certified 3 6 5 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 6 5 6 := by
        apply certified 3 6 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 5 8 := by
        apply certified 3 6 5 8
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 5 9 := by
        apply certified 3 6 5 9
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 6 6 d := by
      have d1 : start 3 6 6 1 := by
        apply certified 3 6 6 1
          (R (R (B (R (R (B (H 4 0 0 4 13) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 6 2 := by
        apply certified 3 6 6 2
          (B (R (R (B (R (R (B (H 4 0 0 0 13) (H 7 7 0 0 31)))) (B (R (R (B (H 3 0 0 0 3) (H 4 4 0 0 20)))) (H 3 3 0 3 15))))) (S (B
          (H 6 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 3 6 6 3 := by
        apply certified 3 6 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 6 4 := by
        apply certified 3 6 6 4
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 9) (H 4 4 0 0 17)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 6 5 := by
        apply certified 3 6 6 5
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 7) (H 4 4 0 0 17)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 6 6 6 := by
        apply certified 3 6 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 6 8 := by
        apply certified 3 6 6 8
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 1) (H 3 1 0 0 3)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 6 9 := by
        apply certified 3 6 6 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 4 4 0 0 17)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 6 8 d := by
      have d1 : start 3 6 8 1 := by
        apply certified 3 6 8 1
          (R (R (B (R (R (B (H 5 0 0 5 16) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 6 8 2 := by
        apply certified 3 6 8 2
          (R (R (B (R (R (B (H 5 0 0 5 16) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 8 3 := by
        apply certified 3 6 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 8 4 := by
        apply certified 3 6 8 4
          (R (R (B (R (R (B (H 5 0 0 5 16) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 6 8 5 := by
        apply certified 3 6 8 5
          (R (R (B (R (R (B (H 5 0 0 5 16) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 6 8 6 := by
        apply certified 3 6 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 8 8 := by
        apply certified 3 6 8 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 5 5 0 0 21)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 8 9 := by
        apply certified 3 6 8 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 5 5 0 0 21)))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 6 9 d := by
      have d1 : start 3 6 9 1 := by
        apply certified 3 6 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 6 9 2 := by
        apply certified 3 6 9 2
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 10) (H 2 1 0 0 3)))) (H 7 7 0 7 31)))) (B (R (R (B (H 4 0 0 4 15) (H 4 4 0 4 20))))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 6 9 3 := by
        apply certified 3 6 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 6 9 4 := by
        apply certified 3 6 9 4
          (B (R (R (B (R (R (B (H 3 0 0 0 4) (H 2 1 0 0 5)))) (B (R (R (B (H 3 0 0 0 9) (H 4 4 0 0 20)))) (H 3 3 0 3 15))))) (S (B (R (R (B (R
          (R (B (H 3 0 0 0 8) (H 3 1 0 0 5)))) (B (H 4 0 0 4 19) (H 3 3 0 3 18))))) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 3 6 9 5 := by
        apply certified 3 6 9 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 6 9 6 := by
        apply certified 3 6 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 6 9 8 := by
        apply certified 3 6 9 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 5) (H 4 1 0 0 5))))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21)
          (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 6 9 9 := by
        apply certified 3 6 9 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 7) (B (H 2 0 0 0 4) (H 3 0 0 0 2))))) (H 7 7 0 7 31)))) (B (R (R (B (H 5 0 0 5 21)
          (H 4 4 0 4 20)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 6 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b8 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 8 c d := by
    have c1 : ∀ d, Allowed d → start 3 8 1 d := by
      have d1 : start 3 8 1 1 := by
        apply certified 3 8 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 8 1 2 := by
        apply certified 3 8 1 2
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 6) (H 3 1 0 0 3)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 20) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 1 3 := by
        apply certified 3 8 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 1 4 := by
        apply certified 3 8 1 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 8) (H 4 4 0 0 19))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 20) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 1 5 := by
        apply certified 3 8 1 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 8 1 6 := by
        apply certified 3 8 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 1 8 := by
        apply certified 3 8 1 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 2) (H 4 4 0 0 19))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 20) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 1 9 := by
        apply certified 3 8 1 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 5) (H 3 0 0 0 2))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 8 2 d := by
      have d1 : start 3 8 2 1 := by
        apply certified 3 8 2 1
          (R (R (B (R (R (B (H 3 0 0 3 8) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 2 2 := by
        apply certified 3 8 2 2
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 3 3 0 0 11)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 2 3 := by
        apply certified 3 8 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 2 4 := by
        apply certified 3 8 2 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 1) (H 3 3 0 0 11)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 2 5 := by
        apply certified 3 8 2 5
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 6) (H 3 3 0 0 11)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 8 2 6 := by
        apply certified 3 8 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 2 8 := by
        apply certified 3 8 2 8
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 9) (H 3 3 0 0 11)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 2 9 := by
        apply certified 3 8 2 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (H 2 1 0 0 3)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 8 3 d := by
      have d1 : start 3 8 3 1 := by
        apply certified 3 8 3 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 5) (H 2 1 0 0 5))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 3 2 := by
        apply certified 3 8 3 2
          (B (H 4 0 0 0 1) (S (B (R (R (B (R (R (B (H 2 0 0 0 6) (B (H 3 0 0 0 9) (H 4 4 0 0 22))))) (B (H 5 0 0 5 26) (H 3 3 0 3 18)))))
          (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 3 8 3 3 := by
        apply certified 3 8 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 3 4 := by
        apply certified 3 8 3 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (B (H 2 0 0 0 6) (B (H 3 0 0 0 9) (H 4 4 0 0 22)))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21)
          (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 3 5 := by
        apply certified 3 8 3 5
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 2 0 0 0 4) (H 3 1 0 0 5))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 8 3 6 := by
        apply certified 3 8 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 3 8 := by
        apply certified 3 8 3 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (B (H 2 0 0 0 6) (H 5 0 0 0 2))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 3 9 := by
        apply certified 3 8 3 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 2 0 0 0 4) (H 3 0 0 0 2))))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 8 4 d := by
      have d1 : start 3 8 4 1 := by
        apply certified 3 8 4 1
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 4 2 := by
        apply certified 3 8 4 2
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 4 3 := by
        apply certified 3 8 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 4 4 := by
        apply certified 3 8 4 4
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 4 5 := by
        apply certified 3 8 4 5
          (R (R (B (R (R (B (H 2 0 0 2 5) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 8 4 6 := by
        apply certified 3 8 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 4 8 := by
        apply certified 3 8 4 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 2 2 0 0 7)))) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 4 9 := by
        apply certified 3 8 4 9
          (B (R (R (B (R (R (B (H 3 0 0 0 9) (H 2 1 0 0 5)))) (B (H 5 0 0 5 21) (H 3 3 0 3 15))))) (B (H 7 0 0 0 2) (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 8 5 d := by
      have d1 : start 3 8 5 1 := by
        apply certified 3 8 5 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 5 2 := by
        apply certified 3 8 5 2
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 5 3 := by
        apply certified 3 8 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 5 4 := by
        apply certified 3 8 5 4
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 5 5 := by
        apply certified 3 8 5 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 8 5 6 := by
        apply certified 3 8 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 5 8 := by
        apply certified 3 8 5 8
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 5 9 := by
        apply certified 3 8 5 9
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 8 6 d := by
      have d1 : start 3 8 6 1 := by
        apply certified 3 8 6 1
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (H 5 0 5 5 21) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 6 2 := by
        apply certified 3 8 6 2
          (B (R (R (B (R (R (B (H 3 0 0 0 9) (H 2 1 0 0 5)))) (B (H 5 0 0 5 21) (H 3 3 0 3 15))))) (S (B (S (B (R (R (B (H 3 0 0 0 12)
          (H 7 0 0 0 4)))) (R (R (B (H 3 0 3 0 15) (H 4 0 1 0 5)))))) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 3 8 6 3 := by
        apply certified 3 8 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 6 4 := by
        apply certified 3 8 6 4
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (S (B (R (R (B (H 4 0 0 0 15) (H 5 5 0 0 25)))) (H 5 5 0 5 26)))
          (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 6 5 := by
        apply certified 3 8 6 5
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (S (B (R (R (B (H 3 0 0 0 6) (H 5 5 0 0 25)))) (H 5 5 0 5 26))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 8 6 6 := by
        apply certified 3 8 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 6 8 := by
        apply certified 3 8 6 8
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (S (B (H 4 0 0 0 1) (H 5 5 0 5 26))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 6 9 := by
        apply certified 3 8 6 9
          (R (R (B (R (R (B (H 3 0 0 3 9) (H 5 5 0 5 22)))) (B (S (B (R (R (B (H 3 0 0 0 5) (H 2 0 0 0 2)))) (H 5 5 0 5 26))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 8 8 d := by
      have d1 : start 3 8 8 1 := by
        apply certified 3 8 8 1
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 7) (H 2 1 0 0 3)))) (B (R (R (B (H 4 0 0 0 2) (H 4 4 0 0 18)))) (H 5 5 0 5 27))))) (B (R (R (B
          (H 6 0 0 6 24) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 8 8 2 := by
        apply certified 3 8 8 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 1) (H 5 5 0 0 21)))) (B (R (R (B (H 2 0 0 0 2) (H 4 4 0 0 18)))) (H 5 5 0 5 27))))) (B (R (R (B
          (H 6 0 0 6 24) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 8 3 := by
        apply certified 3 8 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 8 4 := by
        apply certified 3 8 8 4
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 3) (H 5 5 0 0 21)))) (B (R (R (B (H 3 0 0 0 2) (H 5 5 0 0 24)))) (H 5 5 0 5 27))))) (B (R (R (B
          (H 6 0 0 6 24) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 8 8 5 := by
        apply certified 3 8 8 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (H 5 5 0 0 21)))) (B (R (R (B (H 2 0 0 0 3) (H 5 5 0 0 24)))) (H 5 5 0 5 27))))) (B (R (R (B
          (H 6 0 0 6 24) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 8 8 6 := by
        apply certified 3 8 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 8 8 := by
        apply certified 3 8 8 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (B (H 3 0 0 0 9) (H 5 0 0 0 2))))) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 5)
          (H 4 1 0 0 5))))) (H 5 5 0 5 27))))) (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 6 6 0 0 30)))) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 8 9 := by
        apply certified 3 8 8 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 5) (B (H 3 0 0 0 8) (H 3 0 0 0 2))))) (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 6)
          (H 3 0 0 0 2))))) (H 5 5 0 5 27))))) (B (R (R (B (R (R (B (H 3 0 0 0 10) (H 6 6 0 0 30)))) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 8 9 d := by
      have d1 : start 3 8 9 1 := by
        apply certified 3 8 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 8 9 2 := by
        apply certified 3 8 9 2
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (H 7 1 0 0 3)))) (B (R (R (B (H 3 0 0 0 4) (B (H 3 0 0 0 10) (H 3 1 0 0 5)))))
          (H 5 5 0 5 27))))) (B (R (R (B (R (R (B (H 3 0 0 0 8) (H 3 3 0 0 13)))) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 8 9 3 := by
        apply certified 3 8 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 8 9 4 := by
        apply certified 3 8 9 4
          (B (R (R (B (R (R (B (H 4 0 0 0 8) (B (H 7 0 0 0 14) (H 2 1 0 0 7))))) (B (R (R (B (H 3 0 0 0 5) (H 5 5 0 0 25)))) (H 3 3 0 3 15)))))
          (S (B (H 3 0 1 0 3) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 3 8 9 5 := by
        apply certified 3 8 9 5
          (B (H 3 0 0 0 1) (S (B (H 3 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 8 9 6 := by
        apply certified 3 8 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 8 9 8 := by
        apply certified 3 8 9 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (B (H 4 0 0 0 11) (H 3 2 0 0 8))))) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 4)
          (H 5 0 0 0 2))))) (H 5 5 0 5 27))))) (B (R (R (B (R (R (B (H 3 0 0 0 2) (H 3 3 0 0 13)))) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 8 9 9 := by
        apply certified 3 8 9 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 8) (H 3 0 0 0 2))))) (B (R (R (B (H 4 0 0 0 3) (B (H 3 0 0 0 11)
          (H 3 0 0 0 2))))) (H 5 5 0 5 27))))) (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 3 3 0 0 13)))) (H 5 5 0 5 25)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 8 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  have b9 : ∀ c, Allowed c → ∀ d, Allowed d → start 3 9 c d := by
    have c1 : ∀ d, Allowed d → start 3 9 1 d := by
      have d1 : start 3 9 1 1 := by
        apply certified 3 9 1 1
          (H 7 1 0 0 1)
        decide +kernel
      have d2 : start 3 9 1 2 := by
        apply certified 3 9 1 2
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 3 3 0 0 11)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 1 3 := by
        apply certified 3 9 1 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 1 4 := by
        apply certified 3 9 1 4
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 11) (H 3 3 0 0 11)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 1 5 := by
        apply certified 3 9 1 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 3 0 0 0 11) (B (H 3 0 0 0 8) (H 3 3 0 0 18))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 9 1 6 := by
        apply certified 3 9 1 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 1 8 := by
        apply certified 3 9 1 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 3 1 0 0 3)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 1 9 := by
        apply certified 3 9 1 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 2) (H 6 6 0 0 25)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c2 : ∀ d, Allowed d → start 3 9 2 d := by
      have d1 : start 3 9 2 1 := by
        apply certified 3 9 2 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 3 1 0 0 3)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 2 2 := by
        apply certified 3 9 2 2
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 13) (B (H 2 0 0 0 5) (H 3 1 0 0 5))))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 2 3 := by
        apply certified 3 9 2 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 2 4 := by
        apply certified 3 9 2 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 1) (B (H 3 0 0 0 8) (H 5 1 0 0 5))))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 2 5 := by
        apply certified 3 9 2 5
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 2 0 0 0 6) (B (H 2 0 0 0 6) (B (H 4 0 0 0 21) (H 5 3 0 0 19))))))) (H 7 7 0 7 30))))
          (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 9 2 6 := by
        apply certified 3 9 2 6
          (B (H 2 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 2 8 := by
        apply certified 3 9 2 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 2) (H 2 1 0 0 3)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 2 9 := by
        apply certified 3 9 2 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 2 0 0 0 6) (H 3 0 0 0 2))))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c3 : ∀ d, Allowed d → start 3 9 3 d := by
      have d1 : start 3 9 3 1 := by
        apply certified 3 9 3 1
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (H 3 1 0 0 3)))) (H 7 7 0 7 30)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 3 2 := by
        apply certified 3 9 3 2
          (B (H 4 0 0 0 1) (S (B (H 2 0 1 0 3) (H 6 0 1 0 3))))
        decide +kernel
      have d3 : start 3 9 3 3 := by
        apply certified 3 9 3 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 3 4 := by
        apply certified 3 9 3 4
          (R (R (B (S (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 6) (H 7 7 0 0 37))))) (R (R (B (H 5 0 5 0 20) (H 7 7 7 0 37)))))) (B
          (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 3 5 := by
        apply certified 3 9 3 5
          (R (R (B (S (B (H 3 0 0 0 1) (R (R (B (H 3 0 1 0 3) (H 7 7 7 0 37)))))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 9 3 6 := by
        apply certified 3 9 3 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 3 8 := by
        apply certified 3 9 3 8
          (R (R (B (S (B (H 3 0 0 0 1) (B (H 5 0 0 0 2) (H 5 0 0 0 2)))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 3 9 := by
        apply certified 3 9 3 9
          (R (R (B (S (B (H 7 0 0 0 1) (R (R (B (H 2 0 1 0 3) (H 7 7 7 0 37)))))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c4 : ∀ d, Allowed d → start 3 9 4 d := by
      have d1 : start 3 9 4 1 := by
        apply certified 3 9 4 1
          (R (R (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 3 0 0 0 5) (B (H 4 0 0 0 17) (H 3 1 0 0 5))))) (H 7 7 0 7 37))))) (B (H 6 0 6 6 25)
          (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 4 2 := by
        apply certified 3 9 4 2
          (R (R (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 2 0 0 0 2) (B (H 2 0 0 0 5) (H 3 3 0 0 14))))) (H 7 7 0 7 37))))) (B (H 6 0 6 6 25)
          (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 4 3 := by
        apply certified 3 9 4 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 4 4 := by
        apply certified 3 9 4 4
          (R (R (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 3 0 0 0 3) (B (H 4 0 0 0 12) (B (H 2 0 0 0 6) (H 3 1 0 0 7)))))) (H 7 7 0 7 37)))))
          (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 4 5 := by
        apply certified 3 9 4 5
          (R (R (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 3 0 0 0 7) (B (H 3 0 0 0 7) (B (H 4 0 0 0 12) (H 3 3 0 0 17)))))) (H 7 7 0 7 37)))))
          (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 9 4 6 := by
        apply certified 3 9 4 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 4 8 := by
        apply certified 3 9 4 8
          (R (R (B (R (R (B (H 6 0 0 6 20) (B (R (R (B (H 2 0 0 0 5) (B (H 3 0 0 0 3) (H 5 0 0 0 2))))) (H 7 7 0 7 37))))) (B (H 6 0 6 6 25)
          (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 4 9 := by
        apply certified 3 9 4 9
          (B (R (R (B (R (R (B (H 3 0 0 0 4) (B (H 5 0 0 0 4) (H 3 0 0 0 3))))) (B (H 6 0 0 6 25) (H 3 3 0 3 15))))) (B (H 7 0 0 0 2)
          (H 3 0 0 0 2)))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c5 : ∀ d, Allowed d → start 3 9 5 d := by
      have d1 : start 3 9 5 1 := by
        apply certified 3 9 5 1
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 7) (H 5 1 0 0 3)))) (B (R (R (B (H 3 0 0 0 6) (H 3 3 0 0 12)))) (H 7 7 0 7 37))))) (B
          (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 5 2 := by
        apply certified 3 9 5 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (H 6 6 0 0 26)))) (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 7) (H 3 3 0 0 15)))))
          (H 7 7 0 7 37))))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 5 3 := by
        apply certified 3 9 5 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 5 4 := by
        apply certified 3 9 5 4
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 6) (B (H 5 0 0 0 10) (H 6 6 0 0 32))))) (B (R (R (B (H 3 0 0 0 8) (B (H 2 0 0 0 4)
          (H 3 3 0 0 15))))) (H 7 7 0 7 37))))) (B (H 6 0 6 6 25) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 5 5 := by
        apply certified 3 9 5 5
          (B (H 3 0 0 0 1) (S (B (R (R (B (R (R (B (H 3 0 0 0 5) (H 5 1 0 0 4)))) (H 2 1 0 2 8)))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 9 5 6 := by
        apply certified 3 9 5 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 5 8 := by
        apply certified 3 9 5 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 2) (B (H 3 0 0 0 9) (H 5 0 0 0 2))))) (B (R (R (B (H 2 0 0 0 3) (B (H 3 0 0 0 4)
          (H 3 1 0 0 5))))) (H 7 7 0 7 37))))) (B (R (R (B (H 7 0 0 7 30) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 5 9 := by
        apply certified 3 9 5 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (B (H 3 0 0 0 10) (H 3 0 0 0 2))))) (B (R (R (B (H 3 0 0 0 1) (B (H 2 0 0 0 4)
          (H 3 0 0 0 2))))) (H 7 7 0 7 37))))) (B (S (B (H 3 0 0 0 1) (H 6 6 0 6 31))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c6 : ∀ d, Allowed d → start 3 9 6 d := by
      have d1 : start 3 9 6 1 := by
        apply certified 3 9 6 1
          (R (R (B (R (R (B (H 5 0 0 5 16) (B (H 4 0 0 4 15) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 10) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 6 2 := by
        apply certified 3 9 6 2
          (B (R (R (B (R (R (B (H 2 0 0 0 3) (B (H 4 0 0 0 6) (H 3 1 0 0 6))))) (B (R (R (B (H 3 0 0 0 3) (H 6 6 0 0 31)))) (H 3 3 0 3 15)))))
          (S (B (H 4 0 1 0 3) (H 3 0 1 0 3))))
        decide +kernel
      have d3 : start 3 9 6 3 := by
        apply certified 3 9 6 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 6 4 := by
        apply certified 3 9 6 4
          (R (R (B (R (R (B (H 5 0 0 5 16) (B (R (R (B (H 4 0 0 0 6) (H 4 4 0 0 19)))) (H 7 7 0 7 37))))) (B (R (R (B (H 7 0 0 7 30)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 6 5 := by
        apply certified 3 9 6 5
          (R (R (B (R (R (B (H 5 0 0 5 16) (B (R (R (B (H 2 0 0 0 4) (H 4 4 0 0 19)))) (H 7 7 0 7 37))))) (B (R (R (B (H 7 0 0 7 30)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 9 6 6 := by
        apply certified 3 9 6 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 6 8 := by
        apply certified 3 9 6 8
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 5 5 0 0 21)))) (B (R (R (B (H 4 0 0 0 1) (H 4 4 0 0 19)))) (H 7 7 0 7 37))))) (B (R (R (B
          (H 7 0 0 7 30) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 6 9 := by
        apply certified 3 9 6 9
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 5) (H 5 5 0 0 21)))) (B (R (R (B (H 2 0 0 0 2) (H 4 4 0 0 19)))) (H 7 7 0 7 37))))) (B (R (R (B
          (H 7 0 0 7 30) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c8 : ∀ d, Allowed d → start 3 9 8 d := by
      have d1 : start 3 9 8 1 := by
        apply certified 3 9 8 1
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 10) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 11)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d2 : start 3 9 8 2 := by
        apply certified 3 9 8 2
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 1) (H 3 1 0 0 3)))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 11)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 8 3 := by
        apply certified 3 9 8 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 8 4 := by
        apply certified 3 9 8 4
          (R (R (B (R (R (B (R (R (B (H 2 0 0 0 4) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 11)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d5 : start 3 9 8 5 := by
        apply certified 3 9 8 5
          (R (R (B (R (R (B (R (R (B (H 5 0 0 0 5) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 11)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d6 : start 3 9 8 6 := by
        apply certified 3 9 8 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 8 8 := by
        apply certified 3 9 8 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 1) (H 6 6 0 0 25)))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B (H 3 0 0 3 11)
          (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 8 9 := by
        apply certified 3 9 8 9
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 7) (B (H 2 0 0 0 5) (H 3 0 0 0 2))))) (B (H 2 0 0 2 6) (H 7 7 0 7 37))))) (B (R (R (B
          (H 3 0 0 3 11) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    have c9 : ∀ d, Allowed d → start 3 9 9 d := by
      have d1 : start 3 9 9 1 := by
        apply certified 3 9 9 1
          (H 3 1 0 0 1)
        decide +kernel
      have d2 : start 3 9 9 2 := by
        apply certified 3 9 9 2
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (B (H 3 0 0 0 8) (H 3 1 0 0 5))))) (B (H 3 0 0 3 11) (H 2 1 0 2 7))))) (B (R (R (B
          (H 3 0 0 3 11) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d3 : start 3 9 9 3 := by
        apply certified 3 9 9 3
          (H 3 0 0 0 0)
        decide +kernel
      have d4 : start 3 9 9 4 := by
        apply certified 3 9 9 4
          (B (R (R (B (R (R (B (H 3 0 0 0 2) (B (H 3 0 0 0 11) (H 2 1 0 0 7))))) (B (R (R (B (H 3 0 0 0 2) (H 6 6 0 0 31)))) (H 3 3 0 3 15)))))
          (S (B (S (B (R (R (B (H 4 0 0 0 4) (H 5 0 0 0 4)))) (R (R (B (H 5 0 1 0 5) (H 2 0 1 0 5)))))) (H 2 0 1 0 3))))
        decide +kernel
      have d5 : start 3 9 9 5 := by
        apply certified 3 9 9 5
          (B (H 3 0 0 0 1) (S (B (S (B (R (R (B (H 4 0 0 0 14) (B (H 3 0 0 0 14) (H 3 3 0 0 18))))) (H 5 1 0 0 4))) (H 3 0 1 0 3))))
        decide +kernel
      have d6 : start 3 9 9 6 := by
        apply certified 3 9 9 6
          (B (H 5 0 0 0 1) (H 5 0 0 0 1))
        decide +kernel
      have d8 : start 3 9 9 8 := by
        apply certified 3 9 9 8
          (R (R (B (R (R (B (R (R (B (H 3 0 0 0 3) (B (H 5 0 0 0 2) (H 5 0 0 0 2))))) (B (H 3 0 0 3 11) (H 2 1 0 2 7))))) (B (R (R (B
          (H 3 0 0 3 11) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      have d9 : start 3 9 9 9 := by
        apply certified 3 9 9 9
          (R (R (B (R (R (B (R (R (B (H 4 0 0 0 11) (B (H 2 0 0 0 5) (H 3 0 0 0 2))))) (B (H 3 0 0 3 11) (H 2 1 0 2 7))))) (B (R (R (B
          (H 3 0 0 3 11) (H 6 6 0 6 31)))) (H 3 3 3 3 15)))))
        decide +kernel
      intro d h
      exact byDigits d h d1 d2 d3 d4 d5 d6 d8 d9
    intro c h
    exact byDigits (P := fun c => ∀ d, Allowed d → start 3 9 c d) c h c1 c2 c3 c4 c5 c6 c8 c9
  intro b h
  exact byDigits (P := fun b => ∀ c, Allowed c → ∀ d, Allowed d → start 3 b c d) b h b1 b2 b3 b4 b5 b6 b8 b9

private theorem conclude (p b c d x y z : ℕ) (h : start p b c d)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    Good (d + 10^x * (c + 10^y * (b + 10^z * p))) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hy
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hz
  have H := h u v t
  convert H using 1
  simp only [evalAt,val,pow_one,pow_zero,pow_add]
  ring

end SparseThree

open SparseThree in
theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R2.H2 := by
  intro p b c d x y z _ hb hc hd h2 h3 hx hy hz
  right
  apply conclude p b c d x y z _ hx hy hz
  interval_cases p
  · exact lead2 b hb c hc d hd
  · exact lead3 b hb c hc d hd
