import OMAReductions.R_oeis_a381464_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a381464.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran (statement)
-- Source: https://oeis.org/A381464
-- Credit: @MBimrose (R2 and R2.H2.R1), R2 reuses the R1 history lemmas
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1c1e049e02f088dd6de29e8b7737f5d219c19046/reductions/oeis-a381464.R2.lean
-- Credit: @walterreade (parent)
-- Source: https://lefttosolve.com/r/173564
-- Credit: GPT-6 (skipped-position bounds and finite exclusion)

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R2
namespace FreeChoice381464

-- At a free choice, every skipped x came from an earlier forced j.
-- Its predecessor s determines x and satisfies s² < x.
private theorem skipped {u w x : ℕ} (hu : 2 ≤ u) (free : st (u-2) u = 0)
    (au : a u = w) (hx : u < x) (hw : x < w) :
    ∃ s : ℕ, 2 ≤ s ∧ s < a s ∧ s * a s = x := by
  obtain ⟨t, _, _, pick, least⟩ := choice_free_spec free
  rw [choice_eq_a hu, au] at pick
  have blocked := least (x-u) (by omega) (by omega)
  rw [Nat.add_sub_of_le hx.le] at blocked
  obtain ⟨j, hj, hj', hit, _⟩ := pre_history hu hx.le blocked
  obtain ⟨s, hs, sj, e, val⟩ :=
    forced_value hj (distant_target_forced hj hj' hx free hit)
  exact ⟨s, hs, by rwa [e], by rw [e, ← val, hit]⟩

private theorem free_gap {u w : ℕ} (hu : 2 ≤ u) (free : st (u-2) u = 0)
    (au : a u = w) : (w-u-1)^2 < w := by
  have lt := choice_gt hu
  rw [choice_eq_a hu, au] at lt
  let k := w-u-1
  by_contra! h
  have kp : 0 < k := by
    by_contra! hz
    have he : w-u-1 = 0 := Nat.eq_zero_of_le_zero hz
    rw [he] at h
    simp at h
    omega
  let S := Finset.Ico 1 k
  have sub : Finset.Ioo u w ⊆ S.image (fun s => s * a s) := by
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_Ioo.mp hx
    obtain ⟨s, hs, hsa, eq⟩ := skipped hu free au h₁ h₂
    have sk : s < k := by
      by_contra! hks
      have hle : k * k ≤ s * a s := Nat.mul_le_mul hks (hks.trans hsa.le)
      rw [eq] at hle
      rw [sq] at h
      exact (not_lt_of_ge (h.trans hle)) h₂
    exact Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨by omega, sk⟩, eq⟩
  have hh := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [S, Nat.card_Ioo, Nat.card_Ico] at hh
  omega

private def gap (x y : ℕ) : Bool := Nat.blt ((y-x-1)^2) y
private def forced (x y : ℕ) : Bool := y % x == 0 && Nat.blt (y/x) x
private def possible (x y : ℕ) : Bool := forced x y || gap x y

private theorem forced_ok {x y : ℕ} (hx : 2 ≤ x) (a₁ : a x = y)
    (h : st (x-2) x ≠ 0) : forced x y = true := by
  obtain ⟨s, _, hs, _, e⟩ := forced_value hx h
  rw [← a₁, e]
  simp [forced, Nat.mul_div_cancel _ (show 0 < x by omega), hs]

private theorem possible_ok {x y : ℕ} (hx : 2 ≤ x) (a₁ : a x = y) :
    possible x y = true := by
  rw [possible, Bool.or_eq_true]
  by_cases h : st (x-2) x = 0
  · right
    simpa only [gap, Nat.blt_eq] using free_gap hx h a₁
  exact Or.inl (forced_ok hx a₁ h)

private def hasFactor (n : ℕ) : Bool :=
  (List.range' 2 1199).any fun s =>
    n % s == 0 && Nat.blt s (n/s) && possible s (n/s)

private def freePick (x y : ℕ) : Bool :=
  gap x y && (y == x+1 || hasFactor (x+1))

private theorem freePick_ok {x y : ℕ} (hx : 2 ≤ x) (by' : y ≤ 1200^2)
    (h : st (x-2) x = 0) (a₁ : a x = y) : freePick x y = true := by
  rw [freePick, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨by simpa only [gap, Nat.blt_eq] using free_gap hx h a₁, ?_⟩
  have hxy := choice_gt hx
  rw [choice_eq_a hx, a₁] at hxy
  by_cases he : y = x+1
  · exact Or.inl (by simp [he])
  obtain ⟨s, hs, hsa, es⟩ := skipped hx h a₁ (show x < x+1 by omega) (by omega)
  have small : s < 1200 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (hh.trans hsa.le)
    rw [es] at this
    omega
  right
  apply List.any_eq_true.mpr
  refine ⟨s, List.mem_range'.mpr ⟨s-2, by omega, by omega⟩, ?_⟩
  rw [← es, Nat.mul_div_cancel_left _ (show 0 < s by omega)]
  simp [possible_ok hs (rfl : a s = a s), hsa]

-- Search for a counterexample in a finite interval [lo, lo+len).
private def finds (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | len+1, lo => f lo || finds f len (lo+1)

private theorem found {f : ℕ → Bool} {len lo a : ℕ}
    (hlo : lo ≤ a) (hhi : a < lo+len) (ha : f a = true) :
    finds f len lo = true := by
  induction len generalizing lo with
  | zero => omega
  | succ k ih =>
    rw [finds, Bool.or_eq_true]
    rcases hlo.eq_or_lt with rfl | h
    · exact Or.inl ha
    exact Or.inr (ih h (by omega))

-- Write t = i*v, R = r/gcd(r,t), T = t/gcd(r,t), and q = d*T².
-- For fixed v,R,T we only need the i for which q < r ≤ q+1200.
private def candidate (v R T q i : ℕ) : Bool :=
  let z := i*v*R
  let r := z/T
  Nat.blt i v && z % T == 0 && Nat.blt q r && gap q r &&
    possible i v && (forced i v || freePick i v) && freePick q r

private def inner (v R T : ℕ) : Bool :=
  let q := v/(R*R) * (T*T)
  let a := q*T/(v*R) + 1
  let b := (q+1200)*T/(v*R) + 1
  finds (candidate v R T q) (b-a) a

private def outer (v R : ℕ) : Bool :=
  v % (R*R) == 0 && finds (inner v R) (10*R) (R+1)

private def bad (v : ℕ) : Bool :=
  finds (outer v) 34 1

private theorem detected {i v q r R T d : ℕ}
    (hv : 600 < v) (vhi : v ≤ 1200) (hi : 2 ≤ i) (iv : i < v)
    (ai : a i = v) (hq : 2 ≤ q) (qr : q < r) (rt : r < i*v)
    (aq : a q = r) (free : st (q-2) q = 0) (hd : 0 < d)
    (vR : v = d*R^2) (qT : q = d*T^2) (hr : 0 < R) (hT : R < T)
    (ratio : i*v*R = r*T) : bad v = true := by
  have Tpos : 0 < T := by omega
  have den : 0 < v * R := Nat.mul_pos (by omega) hr
  have rh : r < 1200^2 := by
    rw [sq]
    exact rt.trans_le (Nat.mul_le_mul (iv.le.trans vhi) vhi)
  have g : (r-q-1)^2 < r := free_gap hq free aq
  have gapBound : r ≤ q+1200 := by
    by_contra! h
    have := Nat.pow_le_pow_left (by omega : 1200 ≤ r-q-1) 2
    omega
  have Rsmall : R < 35 := by
    have uv := Nat.mul_le_mul_right (R^2) (show 1 ≤ d from hd)
    rw [one_mul, ← vR] at uv
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have Tsmall : T < 11*R := by
    by_contra! hb
    have l : 1331 * (v*R) ≤ q*T := by
      calc
        1331 * (v*R) = d * (11*R)^3 := by rw [vR]; ring
        _ ≤ d*T^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
        _ = q*T := by rw [qT]; ring
    have u := Nat.mul_lt_mul_of_pos_right qr Tpos
    rw [← ratio, mul_assoc i v R] at u
    have := Nat.mul_le_mul_right (v*R) (by omega : i ≤ 1200)
    omega
  have rel : r*T = i*(v*R) := by rw [← ratio, mul_assoc]
  have lb : q*T/(v*R) < i := (Nat.div_lt_iff_lt_mul den).mpr
    (rel ▸ Nat.mul_lt_mul_of_pos_right qr Tpos)
  have ub : i ≤ (q+1200)*T/(v*R) := (Nat.le_div_iff_mul_le den).mpr
    (rel ▸ Nat.mul_le_mul_right _ gapBound)
  have full : (forced i v || freePick i v) = true := by
    rw [Bool.or_eq_true]
    by_cases h : st (i-2) i = 0
    · exact Or.inr (freePick_ok hi (by omega) h ai)
    exact Or.inl (forced_ok hi ai h)
  have htest : candidate v R T q i = true := by
    dsimp only [candidate]
    rw [ratio, Nat.mul_div_cancel _ Tpos]
    have hf := freePick_ok hq rh.le free aq
    have hg : gap q r = true := by simpa only [gap, Nat.blt_eq] using g
    have hl : Nat.blt i v = true := by simpa only [Nat.blt_eq] using iv
    have hq' : Nat.blt q r = true := by simpa only [Nat.blt_eq] using qr
    rw [hl, Nat.mul_mod_left, hq', hg, possible_ok hi ai, full, hf]
    rfl
  have dvd : R*R ∣ v := ⟨d, by rw [vR, sq, Nat.mul_comm d]⟩
  have eq : v/(R*R) * (T*T) = q := by
    rw [vR, sq, Nat.mul_div_cancel _ (Nat.mul_pos hr hr), ← sq, ← qT]
  unfold bad
  refine found (a := R) hr (by omega) ?_
  rw [outer, Bool.and_eq_true]
  refine ⟨by simp [Nat.mod_eq_zero_of_dvd dvd], found (a := T) hT (by omega) ?_⟩
  unfold inner
  rw [eq]
  exact found lb (by omega) htest

private def Clean (a b : ℕ) : Prop := ∀ x, a ≤ x → x < b → bad x ≠ true

private theorem clean_ok (a b : ℕ) (test : finds bad (b-a) a = false) : Clean a b := by
  intro v ha hb hv
  have eq := found (len := b-a) ha (by omega) hv
  rw [test] at eq
  contradiction

private theorem combine {a b c : ℕ} (l : Clean a b) (r : Clean b c) : Clean a c := by
  intro x hx hx2
  rcases lt_or_ge x b with h | h
  · exact l x hx h
  exact r x h hx2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 14000000 in
private theorem checkRange : Clean 601 1201 := by
  have h601 := clean_ok 601 625 (by decide +kernel)
  have h625 := clean_ok 625 649 (by decide +kernel)
  have h649 := clean_ok 649 673 (by decide +kernel)
  have h673 := clean_ok 673 697 (by decide +kernel)
  have h697 := clean_ok 697 721 (by decide +kernel)
  have h721 := clean_ok 721 745 (by decide +kernel)
  have h745 := clean_ok 745 769 (by decide +kernel)
  have h769 := clean_ok 769 793 (by decide +kernel)
  have h793 := clean_ok 793 817 (by decide +kernel)
  have h817 := clean_ok 817 841 (by decide +kernel)
  have h841 := clean_ok 841 865 (by decide +kernel)
  have h865 := clean_ok 865 889 (by decide +kernel)
  have h889 := clean_ok 889 913 (by decide +kernel)
  have h913 := clean_ok 913 937 (by decide +kernel)
  have h937 := clean_ok 937 961 (by decide +kernel)
  have h961 := clean_ok 961 985 (by decide +kernel)
  have h985 := clean_ok 985 1009 (by decide +kernel)
  have h1009 := clean_ok 1009 1033 (by decide +kernel)
  have h1033 := clean_ok 1033 1057 (by decide +kernel)
  have h1057 := clean_ok 1057 1081 (by decide +kernel)
  have h1081 := clean_ok 1081 1105 (by decide +kernel)
  have h1105 := clean_ok 1105 1129 (by decide +kernel)
  have h1129 := clean_ok 1129 1153 (by decide +kernel)
  have h1153 := clean_ok 1153 1177 (by decide +kernel)
  have h1177 := clean_ok 1177 1201 (by decide +kernel)
  exact (combine (combine (combine (combine h601 (combine h625 h649)) (combine h673 (combine h697 h721))) (combine (combine h745 (combine h769 h793)) (combine h817 (combine h841 h865)))) (combine (combine (combine h889 (combine h913 h937)) (combine h961 (combine h985 h1009))) (combine (combine h1033 (combine h1057 h1081)) (combine (combine h1105 h1129) (combine h1153 h1177)))))

end FreeChoice381464

theorem OMA.solution : OMA.R_oeis_a381464_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v q r t d hv hv' hq qr rt hv₂ _ aq _ av _ _ hd qeq _ force free veq
  obtain ⟨i, hi, iv, ai, e⟩ := forced_value hv₂ force
  have ti : t = i*v := av.symm.trans e
  let R := r / r.gcd t
  let T := t / r.gcd t
  have rEq : R * r.gcd t = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have tEq : T * r.gcd t = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have rpos : 0 < R := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at rEq
    omega
  have hlt : R < T := by
    by_contra! hle
    have := Nat.mul_le_mul_right (r.gcd t) hle
    rw [rEq, tEq] at this
    omega
  have ratio : i*v*R = r*T := by
    rw [← ti]
    calc
      t*R = (T*r.gcd t)*R := congrArg (· * R) tEq.symm
      _ = (R*r.gcd t)*T := by ring
      _ = r*T := by rw [rEq]
  have h := FreeChoice381464.detected hv hv' hi iv ai hq qr (show r < i*v by omega)
      aq free hd veq qeq rpos hlt ratio
  exact FreeChoice381464.checkRange v hv (by omega) h
