import OMAStatements.S_mo_384366

open OMA.S_mo_384366

open OMA.S_mo_384366 renaming value → fv
open Int renaming toNat_of_nonneg → tn
open _root_ renaming sq_nonneg → sqN, mul_nonpos_of_nonneg_of_nonpos → mulNP,
  sq_pos_of_ne_zero → sqP, mul_nonneg → mN, mul_pos → mP

private def disc (f : Form) := 4*f.1*f.2.2 - f.2.1^2

private lemma discEq {f g : Form} (h : proper f g) : disc f = disc g := by
  obtain ⟨p,q,r,s,hd,h1,h2,h3⟩ := h
  unfold disc
  rw [h1,h2,h3]
  unfold fv
  linear_combination -(4*f.1*f.2.2-f.2.1^2)*(p*s-q*r+1)*hd

private def mvF (n : ℕ) [NeZero n] (f : Form) (x y : ZMod n) : ZMod n :=
  (f.1 : ZMod n)*x^2 + (f.2.1 : ZMod n)*x*y + (f.2.2 : ZMod n)*y^2

private lemma excF {a m c d : ℤ} {f : Form} {n : ℕ} [NeZero n] {R : List (ZMod n)}
    (hr : ∀ x y, mvF n f x y ∈ R)
    (va : ∃ x y, a = fv f x y) (vb : ∃ x y, a*c = fv f x y)
    (he : 4*a^2 = m^2*c+d) {D : ℤ} (pu : c*d = D) (hc : 0 < c)
    (u v : ℤ) (e : c.toNat = u.toNat) (hu : 0 < u := by decide)
    (hp : u * v = D := by decide)
    (h : ∀ a ∈ R, a*(u : ZMod n) ∈ R → ∀ m : ZMod n,
      4*a^2 ≠ m^2*(u : ZMod n)+(v : ZMod n) := by decide) : False := by
  have ec : c = u := by omega
  subst c
  have ed : d = v := mul_left_cancel₀ hu.ne' (pu.trans hp.symm)
  subst d
  obtain ⟨x,y,ha⟩ := va
  obtain ⟨y₁,y₂,hac⟩ := vb
  have mem (x y : ℤ) : ((fv f x y : ℤ) : ZMod n) ∈ R := by
    simpa [mvF, fv] using hr (x : ZMod n) (y : ZMod n)
  have h' := h (a : ZMod n) (ha ▸ mem x y) (by simpa using (hac ▸ mem y₁ y₂ : ((a*u : ℤ) : ZMod n) ∈ R)) (m : ZMod n)
  exact h' (by exact_mod_cast congrArg (λ t : ℤ => (t : ZMod n)) he)

private lemma pellR (a : ℤ) (h : (2*a)%3=2) : (a : ZMod 3) = 1 := by
  have he : (2 : ZMod 3) * (a : ZMod 3) = 2 := by
    have eq : ((2*a : ℤ) : ZMod 3) = ((2:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show (2*a)%3 = (2:ℤ)%3 from h)
    simpa using eq
  exact (by decide : ∀ u : ZMod 3, 2*u=2 → u=1) _ he

private lemma gapF {X a : ℤ} (k : ℤ) (hx : 0 < X) (he : X^2 - a = 4)
    (hk : 0 ≤ k := by decide) (lo : k^2 < a+4 := by decide) (hi : a+4 < (k+1)^2 := by decide) : False := by
  by_cases h : X ≤ k
  · nlinarith only [he, lo, mN (show 0 ≤ k-X by omega) (show 0 ≤ k+X by omega)]
  · nlinarith only [he, hi, mN (show 0 ≤ X-(k+1) by omega) (show 0 ≤ X+(k+1) by omega)]

private lemma pell14 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-390*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 8
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · exact (gapF 19 hx he).elim
      · exact (gapF 39 hx he).elim
      · exact (gapF 59 hx he).elim
      · exact (gapF 79 hx he).elim
      · exact (gapF 98 hx he).elim
      · exact (gapF 118 hx he).elim
      · exact (gapF 138 hx he).elim
    · let Y : ℤ := n
      let Z := 79*Y-4*X
      let W := 79*X-1560*Y
      have hy : 8 ≤ Y := by dsimp [Y]; omega
      change X^2 - 390*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mP (show 0 < 4*X-79*Y by omega) (show 0 < 4*X+79*Y by omega), mN (show 0 ≤ Y-8 by omega) (show 0 ≤ Y+8 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mN (show 0 ≤ (79-1)*Y-4*X by linarith) (show 0 ≤ (79-1)*Y+4*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mN (show 0 ≤ 1560*Y-79*X by linarith) (show 0 ≤ 1560*Y+79*X by linarith)]
      have he' : W^2 - 390*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [tn hz] using he')
      dsimp [W] at hh
      omega

private def vals14_3 : List (ZMod 3) := [0,2]
private lemma fa3 : ∀ x y, mvF 3 (14,8,29) x y ∈ vals14_3 := by decide
private lemma fa4 : ∀ x y, mvF 4 (14,8,29) x y ∈ [0,1,2,3] := by decide
private lemma fa5 : ∀ x y, mvF 5 (14,8,29) x y ∈ [0,1,4] := by decide
private lemma fa9 : ∀ x y, mvF 9 (14,8,29) x y ∈ [0,2,5,6,8] := by decide
private lemma fa13 : ∀ x y, mvF 13 (14,8,29) x y ∈ [0,1,3,4,9,10,12] := by decide
private lemma fa16 : ∀ x y, mvF 16 (14,8,29) x y ∈ [0,2,3,4,5,8,11,12,13,14] := by decide
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private lemma not_nice14 : ¬ nice (14,8,29) := by
  rintro ⟨a,m,c,he⟩
  have hd := discEq he
  change 4*14*29-8^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have va : ∃ x y, a = fv (14,8,29) x y := ⟨p,r,hp⟩
  have vb : ∃ x y, a*c = fv (14,8,29) x y := ⟨q,s,hq⟩
  change a = 14*p^2+8*p*r+29*r^2 at hp
  change a*c = 14*q^2+8*q*s+29*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sqN (p+r),sqN p,sqN r,sqP hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mulNP ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sqN (q+s),sqN q,sqN s,sqP hn]
  let d := 4*a^2-m^2*c
  have ea : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have pu : c*d = 1560 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mulNP hc.le h]
  have dv : c.toNat ∣ 1560 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (1560 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [tn hc.le,tn dpos.le] using pu.symm)
  have hdiv : c.toNat ∈ (1560 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (1560 : ℕ).divisors = {1,2,3,4,5,6,8,10,12,13,15,20,24,26,30,39,40,52,60,65,78,104,120,130,156,195,260,312,390,520,780,1560} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  have ae3 := @excF _ _ _ _ _ _ _ _ fa3 va vb ea _ pu hc
  have ae4 := @excF _ _ _ _ _ _ _ _ fa4 va vb ea _ pu hc
  have ae5 := @excF _ _ _ _ _ _ _ _ fa5 va vb ea _ pu hc
  have ae9 := @excF _ _ _ _ _ _ _ _ fa9 va vb ea _ pu hc
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact excF fa16 va vb ea pu hc 1 1560 h
  · exact ae9 2 780 h
  · exact excF fa16 va vb ea pu hc 3 520 h
  · exact ae4 4 390 h
  · exact ae5 5 312 h
  · exact ae3 6 260 h
  · exact ae4 8 195 h
  · exact ae5 10 156 h
  · exact ae4 12 130 h
  · exact excF fa13 va vb ea pu hc 13 120 h
  · exact ae3 15 104 h
  · exact ae4 20 78 h
  · exact ae3 24 65 h
  · exact ae9 26 60 h
  · exact ae5 30 52 h
  · exact excF fa13 va vb ea pu hc 39 40 h
  · exact ae4 40 39 h
  · exact ae4 52 30 h
  · exact ae3 60 26 h
  · exact ae9 65 24 h
  · exact ae3 78 20 h
  · exact ae4 104 15 h
  · exact ae4 120 13 h
  · exact ae5 130 12 h
  · exact ae4 156 10 h
  · exact ae3 195 8 h
  · exact ae4 260 6 h
  · exact ae3 312 5 h
  · have ec : c = 390 := by omega
    subst c
    have ed : d = 4 := by linarith only [pu]
    rw [ed] at ea
    have h := pell14 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [ea])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((fv (14,8,29) p r : ℤ) : ZMod 3) ∈ vals14_3 := by
        simpa [fv, mvF] using fa3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = fv (14,8,29) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals14_3) v
    apply hm
    exact pellR a h
  · exact ae4 520 3 h
  · exact ae3 780 2 h
  · exact ae4 1560 1 h
private lemma pell9 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-90*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · exact (gapF 9 hx he).elim
      · exact (gapF 19 hx he).elim
      · exact (gapF 28 hx he).elim
    · let Y : ℤ := n
      let Z := 19*Y-2*X
      let W := 19*X-180*Y
      have hy : 4 ≤ Y := by dsimp [Y]; omega
      change X^2 - 90*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mP (show 0 < 2*X-19*Y by omega) (show 0 < 2*X+19*Y by omega), mN (show 0 ≤ Y-4 by omega) (show 0 ≤ Y+4 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mN (show 0 ≤ (19-1)*Y-2*X by linarith) (show 0 ≤ (19-1)*Y+2*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mN (show 0 ≤ 180*Y-19*X by linarith) (show 0 ≤ 180*Y+19*X by linarith)]
      have he' : W^2 - 90*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [tn hz] using he')
      dsimp [W] at hh
      omega

private def vals9_3 : List (ZMod 3) := [0,2]
private lemma fb3 : ∀ x y, mvF 3 (9,6,11) x y ∈ vals9_3 := by decide
private lemma fb4 : ∀ x y, mvF 4 (9,6,11) x y ∈ [0,1,2,3] := by decide
private lemma fb5 : ∀ x y, mvF 5 (9,6,11) x y ∈ [0,1,4] := by decide
private lemma fb9 : ∀ x y, mvF 9 (9,6,11) x y ∈ [0,2,5,8] := by decide
private lemma fb16 : ∀ x y, mvF 16 (9,6,11) x y ∈ [0,1,3,4,8,9,10,11,12,14] := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
private lemma not_nice9 : ¬ nice (9,6,11) := by
  rintro ⟨a,m,c,he⟩
  have hd := discEq he
  change 4*9*11-6^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have va : ∃ x y, a = fv (9,6,11) x y := ⟨p,r,hp⟩
  have vb : ∃ x y, a*c = fv (9,6,11) x y := ⟨q,s,hq⟩
  change a = 9*p^2+6*p*r+11*r^2 at hp
  change a*c = 9*q^2+6*q*s+11*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sqN (p+r),sqN p,sqN r,sqP hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mulNP ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sqN (q+s),sqN q,sqN s,sqP hn]
  let d := 4*a^2-m^2*c
  have ea : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have pu : c*d = 360 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mulNP hc.le h]
  have dv : c.toNat ∣ 360 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (360 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [tn hc.le,tn dpos.le] using pu.symm)
  have hdiv : c.toNat ∈ (360 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (360 : ℕ).divisors = {1,2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40,45,60,72,90,120,180,360} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  have be16 := @excF _ _ _ _ _ _ _ _ fb16 va vb ea _ pu hc
  have be3 := @excF _ _ _ _ _ _ _ _ fb3 va vb ea _ pu hc
  have be4 := @excF _ _ _ _ _ _ _ _ fb4 va vb ea _ pu hc
  have be5 := @excF _ _ _ _ _ _ _ _ fb5 va vb ea _ pu hc
  have be9 := @excF _ _ _ _ _ _ _ _ fb9 va vb ea _ pu hc
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact be16 1 360 h
  · exact be16 2 180 h
  · exact be9 3 120 h
  · exact be4 4 90 h
  · exact be5 5 72 h
  · exact be9 6 60 h
  · exact be4 8 45 h
  · exact be16 9 40 h
  · exact be5 10 36 h
  · exact be4 12 30 h
  · exact be9 15 24 h
  · exact be3 18 20 h
  · exact be4 20 18 h
  · exact be4 24 15 h
  · exact be5 30 12 h
  · exact be4 36 10 h
  · exact be4 40 9 h
  · exact be3 45 8 h
  · exact be4 60 6 h
  · exact be3 72 5 h
  · have ec : c = 90 := by omega
    subst c
    have ed : d = 4 := by linarith only [pu]
    rw [ed] at ea
    have h := pell9 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [ea])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((fv (9,6,11) p r : ℤ) : ZMod 3) ∈ vals9_3 := by
        simpa [fv, mvF] using fb3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = fv (9,6,11) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals9_3) v
    apply hm
    exact pellR a h
  · exact be4 120 3 h
  · exact be3 180 2 h
  · exact be4 360 1 h


private lemma four14 : orderFour (14,8,29) := by
  refine ⟨29, 514, 79, ⟨195, -11, by norm_num⟩,
    ⟨0,-1,1,9, by norm_num [fv]⟩,
    ⟨13,-4,-42,13, by norm_num [fv]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (7 : ℤ)*x+(2)*y
  let Y := (3 : ℤ)*x+(1)*y
  have eq : 10*X^2+39*Y^2=1 := by
    dsimp [X,Y]
    change (29:ℤ)^2*x^2+(514:ℤ)*x*y+79*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sqP hn,sqN Y]


private lemma four9 : orderFour (9,6,11) := by
  refine ⟨11, -94, 19, ⟨-17, -2, by norm_num⟩,
    ⟨0,-1,1,-4, by norm_num [fv]⟩,
    ⟨5,2,12,5, by norm_num [fv]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (3 : ℤ)*x+(-1)*y
  let Y := (-2 : ℤ)*x+(1)*y
  have eq : 9*X^2+10*Y^2=1 := by
    dsimp [X,Y]
    change (11:ℤ)^2*x^2+(-94:ℤ)*x*y+19*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sqP hn,sqN Y]

theorem OMA.solution : type_of% @OMA.S_mo_384366.main := by
  refine ⟨four14, not_nice14, (9,6,11), ?_, four9, ?_, not_nice9⟩
  · intro x y h
    change 0 < 9*x^2+6*x*y+11*y^2
    rcases h with h | h <;> nlinarith [sqN (x+y), sqN x, sqN y, sqP h]
  intro he
  have hd := discEq he
  norm_num [disc] at hd
