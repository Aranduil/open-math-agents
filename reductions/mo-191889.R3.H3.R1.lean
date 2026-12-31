import OMAReductions.R_mo_191889_R3
import Mathlib

/-!
格点判据。斜率和根提升的引理改编自 @bigdegenenergy 在
reductions/mo-191889.R1.H3.R1.H2.R1.H4.R1.lean 的证明。
平方剩余位表的检查沿用 proofs/mo-191889.R1.H2.lean。
-/
namespace OMA.R_mo_191889_R3_H3_R1
/-- A divisor M of x^4 + y^4 for coprime x, y yields a slope t mod M with M | t^4 + 1. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0 < M) (cop : x.Coprime y) (div : M ∣ x ^ 4 + y ^ 4) :
    ∃ t : ℕ, t < M ∧ M ∣ t ^ 4 + 1 ∧ x ≡ t * y [MOD M] := by
  have : NeZero M := ⟨pos.ne'⟩
  have yc : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hy hM
    have hsum : p ∣ x ^ 4 + y ^ 4 := hM.trans div
    have hxp : p ∣ x ^ 4 := (Nat.dvd_add_iff_left (dvd_pow hy (by decide : 4 ≠ 0))).mpr hsum
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow hxp) hy) cop
  let v := (x : ZMod M) * (y : ZMod M)⁻¹
  have hi : (y : ZMod M) * (y : ZMod M)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y yc
  have hv : v * (y : ZMod M) = x := by
    dsimp only [v]
    rw [mul_assoc, mul_comm _ (y : ZMod M), hi, mul_one]
  have hz : (x : ZMod M) ^ 4 + (y : ZMod M) ^ 4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have hzero : v ^ 4 + 1 = 0 := by
    have e := congrArg (fun t : ZMod M => t * ((y : ZMod M)⁻¹) ^ 4) hz
    rw [add_mul, ← mul_pow, ← mul_pow, hi, one_pow, zero_mul] at e
    exact e
  refine ⟨v.val, ZMod.val_lt v, (ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val] using hzero
  · simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using hv.symm

/-- In any field, all fourth roots of -1 are r, -r, r^3, -r^3. -/
theorem four_roots_field {F : Type*} [Field F] {u r : F} (ur : u ^ 4 = -1) (rr : r ^ 4 = -1) :
    u = r ∨ u = -r ∨ u = r ^ 3 ∨ u = -(r ^ 3) := by
  have hprod : (u - r) * (u + r) * (u - r ^ 3) * (u + r ^ 3) = 0 := by
    have hr8 : r ^ 8 = 1 := by rw [show 8 = 4 * 2 by decide, pow_mul, rr]; norm_num
    have hcalc : (u - r) * (u + r) * (u - r ^ 3) * (u + r ^ 3) = u ^ 4 - r ^ 2 * (r ^ 4 + 1) * u ^ 2 + r ^ 8 := by
      ring
    rw [hcalc, ur, rr, hr8]
    ring
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
  tauto

/-- Hensel uniqueness for x^4 = y^4 (mod p^e) when p is odd and p does not divide y. -/
theorem lift_unique_pow {p e x y : ℕ} (prime : p.Prime) (odd : p ≠ 2) (unit : ¬ p ∣ y)
    (agree : x ≡ y [MOD p]) (four : x ^ 4 ≡ y ^ 4 [MOD p ^ e]) : x ≡ y [MOD p ^ e] := by
  let c := (x + y) * (x ^ 2 + y ^ 2)
  have hcon : c ≡ (y + y) * (y ^ 2 + y ^ 2) [MOD p] :=
    (agree.add Nat.ModEq.rfl).mul ((agree.pow 2).add Nat.ModEq.rfl)
  have h4y : ¬ p ∣ (y + y) * (y ^ 2 + y ^ 2) := by
    intro hd
    have h4 : (y + y) * (y ^ 2 + y ^ 2) = 4 * y ^ 3 := by ring
    rw [h4] at hd
    rcases prime.dvd_mul.mp hd with h2 | hy3
    · have := prime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h2)
      have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp this
      exact odd this
    · exact unit (prime.dvd_of_dvd_pow hy3)
  have hcop : (p ^ e).Coprime c := by
    apply (prime.coprime_iff_not_dvd.mpr ?_).pow_left e
    intro hpc
    exact h4y (Nat.dvd_of_mod_eq_zero ((hcon.symm).trans (Nat.modEq_zero_iff_dvd.mpr hpc)))
  apply Nat.ModEq.cancel_left_of_coprime hcop
  convert four.add_right (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3) using 1 <;> dsimp [c] <;> ring
private def roots4 (m r : ℕ) : List ℕ :=
  let r3 := (r * r % m) * r % m
  [r, m - r, r3, m - r3]

private theorem root_lift_mem {p r T : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hr_lt : r < p ^ 3) (hr4 : (r ^ 4 + 1) % p ^ 3 = 0)
    (hT4 : p ^ 3 ∣ T ^ 4 + 1) :
    ∃ s ∈ roots4 (p ^ 3) r, T ≡ s [MOD p ^ 3] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < p ^ 3 := pow_pos hp.pos 3
  have hr4_dvd : p ^ 3 ∣ r ^ 4 + 1 := Nat.dvd_of_mod_eq_zero hr4
  have hr_p : p ∣ r ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hr4_dvd
  have hT_p : p ∣ T ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hT4
  have hr_z : (r : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) p).mpr hr_p
    push_cast at h; linear_combination h
  have hT_z : (T : ZMod p) ^ 4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (T ^ 4 + 1) p).mpr hT_p
    push_cast at h; linear_combination h
  have hr3_def : ((r * r % p ^ 3) * r % p ^ 3) ≡ r ^ 3 [MOD p ^ 3] := by
    change ((r * r % p ^ 3) * r % p ^ 3) % p ^ 3 = r ^ 3 % p ^ 3
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show r * r * r = r ^ 3 by ring]
  have hlift (s : ℕ) (hs4 : p ^ 3 ∣ s ^ 4 + 1)
      (hagree : (T : ZMod p) = (s : ZMod p)) : T ≡ s [MOD p ^ 3] := by
    have hns : ¬ p ∣ s := by
      intro hps
      have hp1 : p ∣ s ^ 4 + 1 := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hs4
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hps (by decide : 4 ≠ 0))).mpr hp1)
    have hfour : T ^ 4 ≡ s ^ 4 [MOD p ^ 3] :=
      Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hT4).trans (Nat.modEq_zero_iff_dvd.mpr hs4).symm)
    exact lift_unique_pow hp hodd hns ((ZMod.natCast_eq_natCast_iff T s p).mp hagree) hfour
  have hneg_dvd (s : ℕ) (hs_le : s ≤ p ^ 3) (hs4 : p ^ 3 ∣ s ^ 4 + 1) :
      p ^ 3 ∣ (p ^ 3 - s) ^ 4 + 1 := by
    have hcast : ((p ^ 3 - s : ℕ) : ZMod (p ^ 3)) = -(s : ZMod (p ^ 3)) := by
      rw [Nat.cast_sub hs_le, ZMod.natCast_self, zero_sub]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast [hcast]
    have hs_z : (s : ZMod (p ^ 3)) ^ 4 + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (s ^ 4 + 1) (p ^ 3)).mpr hs4
    linear_combination hs_z
  set r3 := (r * r % p ^ 3) * r % p ^ 3
  have hr3_lt : r3 < p ^ 3 := Nat.mod_lt _ hm_pos
  have hr3_dvd : p ^ 3 ∣ r3 ^ 4 + 1 := by
    have h1 : r3 ^ 4 + 1 ≡ (r ^ 3) ^ 4 + 1 [MOD p ^ 3] := (hr3_def.pow 4).add_right 1
    apply Nat.modEq_zero_iff_dvd.mp
    apply h1.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    have hz : ((r ^ 3) ^ 4 + 1 : ZMod (p ^ 3)) = 0 := by
      have h : (r : ZMod (p ^ 3)) ^ 4 = -1 := by
        have h0 := (ZMod.natCast_eq_zero_iff (r ^ 4 + 1) (p ^ 3)).mpr hr4_dvd
        push_cast at h0; linear_combination h0
      rw [← pow_mul, show 3 * 4 = 4 * 3 by decide, pow_mul, h]; norm_num
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have hneg_cast (s : ℕ) (hs_le : s ≤ p ^ 3) : ((p ^ 3 - s : ℕ) : ZMod p) = -(s : ZMod p) := by
    rw [Nat.cast_sub hs_le]
    have hp0 : ((p ^ 3 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p (by decide : 3 ≠ 0))
    rw [hp0, zero_sub]
  have hr3_cast : (r3 : ZMod p) = (r : ZMod p) ^ 3 := by
    have hmodp : r3 ≡ r ^ 3 [MOD p] := hr3_def.of_dvd (dvd_pow_self p (by decide : 3 ≠ 0))
    have := (ZMod.natCast_eq_natCast_iff r3 (r ^ 3) p).mpr hmodp
    simpa using this
  rcases four_roots_field hT_z hr_z with h | h | h | h
  · exact ⟨r, by simp [roots4], hlift r hr4_dvd h⟩
  · refine ⟨p ^ 3 - r, by simp [roots4], hlift (p ^ 3 - r) (hneg_dvd r hr_lt.le hr4_dvd) ?_⟩
    rw [hneg_cast r hr_lt.le]; exact h
  · exact ⟨r3, by simp [roots4, r3], hlift r3 hr3_dvd (h.trans hr3_cast.symm)⟩
  · refine ⟨p ^ 3 - r3, by simp [roots4, r3], hlift (p ^ 3 - r3) (hneg_dvd r3 hr3_lt.le hr3_dvd) ?_⟩
    rw [hneg_cast r3 hr3_lt.le, hr3_cast]; exact h

private def bound : ℕ := 1325648472
private def limit : ℕ := 3088257489493360278725196965477359217
private structure Good (b : ℕ) (x y : ℤ) : Prop where
  px : 0 < x.natAbs
  py : 0 < y.natAbs
  bx : x.natAbs ≤ bound
  by' : y.natAbs ≤ bound
  primitive : x.natAbs.Coprime y.natAbs
  small : x.natAbs^4 + y.natAbs^4 < limit
  value : ∃ z : ℕ, x^4+y^4 = (b:ℤ)*z^2

private def squareTables : List (ℕ × ℕ) := [
  (31, 0x121d47b7),(53, 0x12dd703303aed3),(7, 0x17),(17, 0x1a317),
  (97, 0x1eb628b476067981b8b451b5f),
  (173, 0x1299e1f15fb456f22411973a620913da8b7ea3e1e653),
  (191, 0x112160d566905e7236839d71463e93b185f69954f97b77f),
  (283, 0x348a7e33d517a5a05c99a980229c33be9c1a7c68233c6bbfe6a66c5fa5a17543381aed3),
  (109, 0x1752639f4e85b003685cbe7192bb),
  (397, 0x161ea45ddf2e70303516dd4f16bec2fad633a64824772c02e619d00d3b890499731ad7d0df5a3caeda2b03039d3eee895e1b),
  (311, 0x105305665a11762d2c278d57033b385ca34df04d3ac5e3233f154e1bcb4b9177a5995f35f7ff),
  (227, 0x26876a8197663bac38809297a071371fa16b6fee3ca2399167ea91e9b),
  (71, 0x1164729716b1d977f)]

private def squareTableTest (t : ℕ × ℕ) : Bool :=
  decide (0<t.1) && (List.range t.1).all (fun z => t.2.testBit (z^2%t.1))

set_option maxRecDepth 8000 in
private theorem squareTablesOK : squareTables.all squareTableTest = true := by decide +kernel

private def possibleSquare (n : ℕ) : Bool :=
  squareTables.all (fun t => t.2.testBit (n%t.1))

private theorem actualSquare (z : ℕ) : possibleSquare (z^2) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have ok := List.all_eq_true.mp squareTablesOK t ht
  simp only [squareTableTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hit := List.all_eq_true.mp ok.2 (z%t.1) (List.mem_range.mpr (Nat.mod_lt _ ok.1))
  have eq := (Nat.mod_modEq z t.1).pow 2
  change (z%t.1)^2%t.1=z^2%t.1 at eq
  simpa only [eq] using hit

private theorem good_swap {b : ℕ} {x y : ℤ} (h : Good b x y) : Good b y x := by
  refine ⟨h.py,h.px,h.by',h.bx,h.primitive.symm,?_,?_⟩
  · simpa only [add_comm] using h.small
  · simpa only [add_comm] using h.value

private theorem good_neg {b : ℕ} {x y : ℤ} (h : Good b x y) : Good b (-x) y := by
  have he : (-x)^4=x^4 := by ring
  exact ⟨by simpa using h.px,h.py,by simpa using h.bx,h.by',by simpa using h.primitive,
    by simpa only [Int.natAbs_neg] using h.small,by simpa only [he] using h.value⟩

private def Safe (b M r : ℕ) : Prop :=
  ∀ x y : ℤ, Good b x y → (M : ℤ) ∣ x - (r : ℤ)*y → False

private theorem testPoint {b : ℕ} {x y : ℤ} (h : Good b x y) :
    possibleSquare (b*(x.natAbs^4+y.natAbs^4)) = true := by
  obtain ⟨z,hz⟩ := h.value
  have abs4 (v : ℤ) : (v.natAbs:ℤ)^4=v^4 := by
    rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (by positivity)]
  have hcast : (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4=(b:ℤ)*z^2 := by
    rw [abs4,abs4]; exact hz
  have hn : x.natAbs^4+y.natAbs^4=b*z^2 := by exact_mod_cast hcast
  rw [hn,show b*(b*z^2)=(b*z)^2 by ring]
  exact actualSquare _

/-- 短向量与解的行列式是 M 的倍数。严格的高度界迫使它为零，
从而取该向量的本原部分就得到唯一需要检查的有序对。 -/
private theorem determinant {b M r A : ℕ} {V : ℤ} (x y : ℤ)
    (h : Good b x y) (hm : (M : ℤ) ∣ x - (r : ℤ)*y)
    (hv : (M : ℤ) ∣ (A : ℤ) - (r : ℤ)*V)
    (ha : 0 < A) (size : bound * (A + V.natAbs) < M) :
    A = x.natAbs * Nat.gcd A V.natAbs ∧ V.natAbs = y.natAbs * Nat.gcd A V.natAbs := by
  have d : (M : ℤ) ∣ (A:ℤ)*y - x*V := by
    rw [show (A:ℤ)*y - x*V = ((A:ℤ)-r*V)*y - (x-r*y)*V by ring]
    exact dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hm _)
  have lt : ((A:ℤ)*y - x*V).natAbs < M := calc
    _ ≤ ((A:ℤ)*y).natAbs + (x*V).natAbs := Int.natAbs_sub_le ..
    _ ≤ bound * (A + V.natAbs) := by
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,mul_comm A, mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h.by') (Nat.mul_le_mul_right _ h.bx)
    _ < M := size
  have he : (A:ℤ)*y=x*V := by
    by_contra hne
    have pos := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hd := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
    exact lt.not_ge (Nat.le_of_dvd pos hd)
  have ae : A*y.natAbs = x.natAbs*V.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs he
  have hd : x.natAbs ∣ A := h.primitive.dvd_of_dvd_mul_right (by rw [ae];exact dvd_mul_right ..)
  obtain ⟨g, rfl⟩ := hd
  have ve : V.natAbs = y.natAbs*g := by
    apply Nat.eq_of_mul_eq_mul_left h.px
    rw [← ae];ring
  rw [ve,Nat.gcd_mul_right,h.primitive.gcd_eq_one,one_mul]
  exact ⟨rfl,rfl⟩

private def lastRem (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ y => y)
      (fun _ ih x y => if y < t then y else ih y (Nat.mod x y))

private def shortTest (b M r : ℕ) :=
  let a := lastRem (M/(2*bound)) 64 M r
  let c := a*r^3 % M
  let v := min c (M-c)
  let g := Nat.gcd a v
  0 < a && bound*(a+v)<M &&
    (bound*g < a || bound*g < v ||
      !(possibleSquare (b*((a/g)^4+(v/g)^4))))

private theorem shortTest_sound {b M r : ℕ} (pos : 0 < M) (root : M ∣ r^4+1)
    (ok : shortTest b M r = true) : Safe b M r := by
  intro x y h hm
  let a := lastRem (M/(2*bound)) 64 M r
  let c := a*r^3 % M
  let v := min c (M-c)
  let g := Nat.gcd a v
  have hc : (M:ℤ) ∣ (a:ℤ)+r*c := by
    have hr : (M:ℤ) ∣ (r:ℤ)^4+1 := by exact_mod_cast root
    have he : (M:ℤ) ∣ (a:ℤ)*(r:ℤ)^3-c := by
      simpa only [Nat.cast_mul, Nat.cast_pow] using (Int.natCast_modEq_iff.mpr
        (show c ≡ a*r^3 [MOD M] from Nat.mod_modEq _ _)).dvd
    rw [show (a:ℤ)+r*c = a*((r:ℤ)^4+1)-r*((a:ℤ)*r^3-c) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right he _)
  obtain ⟨V,ev,hv⟩ : ∃ V : ℤ, V.natAbs=v ∧ (M:ℤ) ∣ (a:ℤ)-r*V := by
    rcases le_total c (M-c) with hle|hle
    · exact ⟨-(c:ℤ),by simp [v,min_eq_left hle],by simpa using hc⟩
    · refine ⟨(M:ℤ)-c,?_,?_⟩
      · have := (Nat.mod_lt (a*r^3) pos).le
        unfold v; rw [← Nat.cast_sub (show c ≤ M from this), Int.natAbs_natCast,min_eq_right hle]
      · rw [show (a:ℤ)-r*((M:ℤ)-c)=((a:ℤ)+r*c)-r*M by ring]
        exact dvd_sub hc (dvd_mul_left ..)
  change ((decide (0 < a) && decide (bound*(a+v)<M)) &&
    ((decide (bound*g < a) || decide (bound*g < v)) ||
      !(possibleSquare (b*((a/g)^4+(v/g)^4))))) = true at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨ha,hs⟩,bad⟩ := ok
  have e := determinant x y h hm hv ha (by rwa [ev])
  rw [ev] at e
  change a = x.natAbs*g ∧ v = y.natAbs*g at e
  have gp : 0 < g := Nat.gcd_pos_of_pos_left v ha
  rcases bad with (h1 | h2) | h3
  · exact h1.not_ge (e.1.symm ▸ Nat.mul_le_mul_right g h.bx)
  · exact h2.not_ge (e.2.symm ▸ Nat.mul_le_mul_right g h.by')
  · rw [e.1,e.2,Nat.mul_div_cancel _ gp,Nat.mul_div_cancel _ gp,testPoint h] at h3
    contradiction


private theorem normalize_prime {p b r : ℕ} {x y : ℤ}
    (hp : p.Prime) (ho : p ≠ 2) (rr : r < p^3) (hr : (r^4+1)%p^3=0)
    (h : Good b x y) (dv : (p:ℤ)^3 ∣ x^4+y^4) :
    ∃ X Y : ℤ, Good b X Y ∧ (p:ℤ)^3 ∣ X - (r:ℤ)*Y ∧ X^4+Y^4=x^4+y^4 := by
  have abs4 (v : ℤ) : (v.natAbs:ℤ)^4=v^4 := by
    rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (by positivity)]
  have dv' : p^3 ∣ x.natAbs^4+y.natAbs^4 := by
    have : (p:ℤ)^3 ∣ (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4 := by rwa [abs4,abs4]
    exact_mod_cast this
  obtain ⟨t, -, rt, ct⟩ := fourth_root_slope (pow_pos hp.pos 3) h.primitive dv'
  obtain ⟨s,hs,st⟩ := root_lift_mem hp ho rr hr rt
  let X : ℤ := x.natAbs
  let Y : ℤ := y.natAbs
  have val : X^4+Y^4=x^4+y^4 := by dsimp [X,Y];rw [abs4,abs4]
  have G : Good b X Y := by
    refine ⟨h.px,h.py,h.bx,h.by',h.primitive,h.small,?_⟩
    rw [val]; exact h.value
  have c : (p:ℤ)^3 ∣ X-(s:ℤ)*Y := by
    simpa only [Nat.cast_pow,Nat.cast_mul] using (Int.natCast_modEq_iff.mpr (ct.trans (st.mul_right _))).symm.dvd
  let M := (p:ℤ)^3
  have flip (u : ℕ) (hu : u ≤ p^3) (dd : M ∣ X - ((p^3-u : ℕ):ℤ)*Y) : M ∣ -X-(u:ℤ)*Y := by
    rw [Nat.cast_sub hu,Nat.cast_pow] at dd
    rw [show -X-(u:ℤ)*Y = -(X-(M-u)*Y)-M*Y by ring]
    exact dvd_sub (dvd_neg.mpr dd) (dvd_mul_right M Y)
  let w := (r*r%p^3)*r%p^3
  have rot (U : ℤ) (dd : M ∣ U-(w:ℤ)*Y) : M ∣ -Y-(r:ℤ)*U := by
    have wh : w ≡ r^3 [MOD p^3] := by
      rw [show r^3 = r*r*r by ring]
      exact (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul_right _)
    have ew : M ∣ (r:ℤ)^3-w := by
      simpa only [M,Nat.cast_pow] using (Int.natCast_modEq_iff.mpr wh).dvd
    have rw4 : M ∣ (r:ℤ)^4+1 := by dsimp [M]; exact_mod_cast Nat.dvd_of_mod_eq_zero hr
    have e : -Y-(r:ℤ)*U = (r:ℤ)*((r:ℤ)^3-w)*Y-((r:ℤ)^4+1)*Y-r*(U-w*Y) := by ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ew _) _)
      (dvd_mul_of_dvd_left rw4 _)) (dvd_mul_of_dvd_right dd _)
  change s ∈ [r,p^3-r,w,p^3-w] at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact ⟨X,Y,G,c,val⟩
  · exact ⟨-X,Y,good_neg G,flip r rr.le c,by rw [← val];ring⟩
  · exact ⟨-Y,X,good_neg (good_swap G),rot X c,by rw [← val];ring⟩
  · have dd := rot (-X) (flip w (Nat.mod_lt _ (pow_pos hp.pos 3)).le c)
    exact ⟨-Y,-X,good_neg (good_swap (good_neg G)),dd,by rw [← val];ring⟩

private def wheel : ℕ := 0x395f9d582274cc8e725aef96b0f3f6cf09a92a5819442641b68d667de47ef4734181717a946cb9b7921be18df3883d0dc6d5c6a527b82fd295e64a72df41104a0292fee70e546c2722bf09166178664fd620dc1822d22eef14eb2bfcd84cfa09d21ad9447e26d12253903a1dd999e3a687b0a4bc3ce8a22814868a1d48d78663a9bfddd461c76ce5aff9c0c9547448c3755f3cff46d6f8a9e33fe86ed8aa3e93894a017f5a465579d79d25e0b213fab41ab6054d57279a7742a2dac020da9470fc34458ab309a7d0aa6d457be103bd3863fb79e634d833969b5d14ac9ac526c51c38af70965ad1fd18899de5d8003587037a2d9b0bb1cedfcefec0db7d59d81c0770b84a8a784d3bcdea2b39d33c5b7254d38419a6006206a55d6f713dbccc93b9bc116865832bfd1eba1ec0c6cf39f295c10b9b6cc83a4d8cf352fc792599e6d5b6afea92bee627c121315ac1d390b11faf0a11b0454c820bc99e5b0c1a4999545400aed287b257c444d9cd791eb6360fbb47a45233086e54970fca2f38000a01f4233a0a8e4ab5f80262061a889e3d2680633ff649a54d844e012a82ffa84bc7468c3d0df89fd03dfb34e4778702273d598b26cc2ff45d9c3f790dcc65541274f204fa9ba5fac7817a0c39ade5a368861ac3ed8065fa231e87de6c54b63f63e5fe1b2abaab7214321ea334011043ded5ad7504bdce4b99964e9cbbd825bf35c1ec934928dbe30844c7967984e9d28acbf202cbde69d5f94b25d2931fbb2143f5135adfaa8ffb6ab94bb54c34007a6b6c39a7073ac224ddc5061d8a0f38fd80c9215da49cdbe152cf418a15060c03897e84e13ff68b9bf6c0fb5e92a92352b56b0cccf89c0d0de7733e2b3184279c518e1d0a8ba825b14e1a6f53d1fc3b2f60a8cb954ff71ec41c229abc44a775d24b83155e6c1fa15e92ae968c54c34a672a6e3a94c25e302ed84a8a5be71e57aa42d15e50ac29e24d3c680cf16abb5cbf69e2ba9fab955d9bc26685f5a39348498abd1a036265829c054193d5bf07a90331f60adcc33361bfec53cee6574c5c1d4ea4af9699a5fb832dca2d3884d7f3d46c59b39d9a87ea217e51b2685ae55cd45e9e4ea20f33b379486cd4471c5c065a50ccfb2d4ae8187632087e31a35aca8e45044574ed64c0f163c9e36da9692899d55dbbb7750126b037e5da9e786e664013ce50093a0c7f7c574b3a3009bb98cb7433d5f849754e901feeae79ee67d6318e2cc0b5494e05d46ca855e272f0d4652d8806e8fffd1e3c0ec951477f14b412fdb23c1f9f63f4fd19949744d99ef394ee05c934e25de702e7df58193450111015333bdcfb21293ec7d53c7677195b59cb357103a06a2131c7b68fb15482a1b159f222e17bf56cb23c47a9b8d23b0971136a7d58b35e5d57ee66014c138c036179a0f90c8b79808fa389a599162a989fdf5a526aa21227853172ba4071093097591ca453669e29f326cfa9ceea3ba57e41f241aecd57331f8e951f59aa03bb8f00b36b1b511dfa6239ef24127a9df9ecd7ad147ce88b9678ba8827076fcf424cf3eb875a1fe852b382afda38f2c94032e09ccded8d365ae28fd8ef6ac65f385060ec4f9d9e845d50ae517b17258959c2c4e13e28cc6a8e5e59c7f65e80e94bf1786f0759f388f90f1406c37ff75958d57ededabccbb69e335fe9501844a1775791d6a3028e3fd305c87939e67982527f3a35b3173a9db05630d6cedfdb2535175e06a25e33c69e4c142d5f7eb6f93d775568cb1ac9b38e8df136c785229e5f5028ac65105853449be8cd74a175476e1bdb402696678536ae01903be9dacfc3b2bc432b8528156aa3ca56495d5a9156cacd6ef87141132dcfee8898d688d2fb85f496ff7d0a1ca37270d83190cedb90c08e0bbcf237cae47b1d8b42b743c66bb4f41f6633660b348b660ac1300768c4b9f2844c4058bc5728fb4066116c42e4727807b700eaa302519f9039e607e9192554486eea064fdf679ec4cc0b806387dc047a4ab86f57d58ece37d91c6427465e650c26e59e2167285ec26fc23eb174ceb98857048b6a1da032639b94bd3ab846a9cdb0372bfbb836b25a26a8a85f9e228fc784489c03ac979d2703ea4d7d67b4f19452e5e74c042089da7de2ab7ea9fdf7a8c4bbaf15a7428da251128c7bd15fe0ad2c8c79e24a14b4befb775ddd907a2d81ce2ca4782deb3907fc72fe439a5016ded1107b9c0b1695480de7b02b6e71eb02ec1b8cc4a9c5f6279c98f87f12679f55103deec1786a9a6a690031b9fc25bf5519fc795f64b2a8304c82e6a8ca25bb5581bdcb397ca3f46b4d6e1e9b5f7ffcc7383031b79f683ae6e16bea5ad364f13207b308a55f074fc5451c7b5b8b000055e8bd74201d70da4951cb48c97fff280f82cff61e196473683cbf52e935648b78230cfe06fcb3f9710cd64fc43c5da2be63c1d10ec2c3140eab61e1221efd0cd4385277df0d2e32436fc3b98755aa79a94f6337d9713501b48167b565e5ac79f60d1ddc6f35e1b235b92e43b3ba80c8467783ee26e64b06d22ff36d3e92e1421ac1f360ef5179666aba3fb50a0fda39dc7484243f5de8bc182451471ce6e3cbd0c5e1e1f678b171172e21ab5b03efa2365a7c555824c42ee004a6d3aac3a2d993fc81b0b6c1de7251edb40afc7bc72c003ad2f182a5bb66b84f9b24adc6cd04f6470bb1ace72bac83e687fc15954321427478a40339c48b572255e6fb512e989a01abfddc50f14b4646008a7c28dfe6990e464a607876cda1d36b84552fd3c471a95b2d0d3c0cb7c8d390b0e52453feeeabd40e5cbe4fcb11be52217b4dd8f2461cdb79959eb901be025c5beef9960518a999bfe14fbea9f94b188cb8cec37da75ac562fcb5fdcb54c87e64e83c71265059f6a28f1c0047be0eed650c622a8aa5eee42b36299e788e1fe2108d87fd0da1b11e45d76ea8f1b694a9c14bbc80e72bc0fc44e86e2bfaad9c736162b70e8b1b9e196eb58c7dc6c4d9813f3b94b59e6647b04b3e91aaaaa1f309fc7a8730eff81a44b925d027a4101f71481f9929127fad6473ebdfa95d7f71633dcf4d49804835447a7a8e31d9c6871c2d5edbcdeba4dafb38dbb31f27407ba45f52d0e1b167aba90eb6da6519b93d580c4dbd9bae313baf1bbe2c55e7d644f29c97eb359752e4fd1ac1fe42037c9890360d8f05f0b286ae8f72cd89b1ce8bb92464f4b32fff09542b6402138266afe8fb5f711023b74d33a55c771f336d3aa019565cae7ccd97054a774dbb2d936557fb36dc82a22932b639170da19f50dd548f9fa9a68517272bebca1fbba2c0695577b1b49a39efaeea0e5016cb792a0a0e53c7e673527f62bb863fe1d4304b9eb1d69aa1a8bf7c2b2adf81976dc00e3ed5ff98f9e8d27f7d6826ff705e662433da6eb0fa8b6d621b58a45396a673273f4516a303ed3b9101d9a9220804c0693b5c3c712fcd6d34552d68c4587b5f9e536b29f37662e4d0bf0f4ce4a55f57e4029c40b3b5f7e386f62b176fba0e28e6b211f9dcc6f66887422858ddfac377d40e3449bef767bcf2bb9db00158bc5e
private def parts : List ℕ := [0x2,
0x3,
0x5,
0x7,
0xb,
0xd,
0x11,
0x13,
0x17,
0x1d,
0x1f,
0x25,
0x29,
0x2b,
0x2f,
0x35,
0x3b,
0x3d,
0x43,
0x47,
0x49,
0x4f,
0x53,
0x59,
0x61,
0x65,
0x67,
0x6b,
0x6d,
0x71,
0x7f,
0x83,
0x89,
0x8b,
0x95,
0x97,
0x9d,
0xa3,
0xa7,
0xad,
0xb3,
0xb5,
0xbf,
0xc1,
0xc5,
0xc7,
0xd3,
0xdf,
0xe3,
0xe5,
0xe9,
0xef,
0xf1,
0xfb,
0x101,
0x107,
0x10d,
0x10f,
0x115,
0x119,
0x11b,
0x125,
0x133,
0x137,
0x139,
0x13d,
0x14b,
0x151,
0x15b,
0x15d,
0x161,
0x167,
0x16f,
0x175,
0x17b,
0x17f,
0x185,
0x18d,
0x191,
0x199,
0x1a3,
0x1a5,
0x1af,
0x1b1,
0x1b7,
0x1bb,
0x1c1,
0x1c9,
0x1cd,
0x1cf,
0x1d3,
0x1df,
0x1e7,
0x1eb,
0x1f3,
0x1f7,
0x1fd,
0x209,
0x20b,
0x21d,
0x223,
0x22d,
0x233,
0x239,
0x23b,
0x241,
0x24b,
0x251,
0x257,
0x259,
0x25f,
0x265,
0x269,
0x26b,
0x277,
0x281,
0x283,
0x287,
0x28d,
0x293,
0x295,
0x2a1,
0x2a5,
0x2ab,
0x2b3,
0x2bd,
0x2c5,
0x2cf,
0x2d7,
0x2dd,
0x2e3,
0x2e7,
0x2ef,
0x2f5,
0x2f9,
0x301,
0x305,
0x313,
0x31d,
0x329,
0x32b,
0x335,
0x337,
0x33b,
0x33d,
0x347,
0x355,
0x359,
0x35b,
0x35f,
0x36d,
0x371,
0x373,
0x377,
0x38b,
0x38f,
0x397,
0x3a1,
0x3a9,
0x3ad,
0x3b3,
0x3b9,
0x3c7,
0x3cb,
0x3d1,
0x3d7,
0x3df,
0x3e5,
0x3f1,
0x3f5,
0x3fb,
0x3fd,
0x407,
0x409,
0x40f,
0x419,
0x41b,
0x425,
0x427,
0x42d,
0x43f,
0x443,
0x445,
0x449,
0x44f,
0x455,
0x45d,
0x463,
0x469,
0x47f,
0x481,
0x48b,
0x493,
0x49d,
0x4a3,
0x4a9,
0x4b1,
0x4bd,
0x4c1,
0x4c7,
0x4cd,
0x4cf,
0x4d5,
0x4e1,
0x4eb,
0x4fd,
0x4ff,
0x503,
0x509,
0x50b,
0x511,
0x515,
0x517,
0x51b,
0x527,
0x529,
0x52f,
0x551,
0x557,
0x55d,
0x565,
0x577,
0x581,
0x58f,
0x593,
0x595,
0x599,
0x59f,
0x5a7,
0x5ab,
0x5ad,
0x5b3,
0x5bf,
0x5c9,
0x5cb,
0x5cf,
0x5d1,
0x5d5,
0x5db,
0x5e7,
0x5f3,
0x5fb,
0x607,
0x60d,
0x611,
0x617,
0x61f,
0x623,
0x62b,
0x62f,
0x63d,
0x641,
0x647,
0x649,
0x64d,
0x653,
0x655,
0x65b,
0x665,
0x679,
0x67f,
0x683,
0x685,
0x69d,
0x6a1,
0x6a3,
0x6ad,
0x6b9,
0x6bb,
0x6c5,
0x6cd,
0x6d3,
0x6d9,
0x6df,
0x6f1,
0x6f7,
0x6fb,
0x6fd,
0x709,
0x713,
0x71f,
0x727,
0x737,
0x745,
0x74b,
0x74f,
0x751,
0x755,
0x757,
0x761,
0x76d,
0x773,
0x779,
0x78b,
0x78d,
0x79d,
0x79f,
0x7b5,
0x7bb,
0x7c3,
0x7c9,
0x7cd,
0x7cf,
0x7d3,
0x7db,
0x7e1,
0x7eb,
0x7ed,
0x7f7,
0x805,
0x80f,
0x815,
0x821,
0x823,
0x827,
0x829,
0x833,
0x83f,
0x841,
0x851,
0x853,
0x859,
0x85d,
0x85f,
0x869,
0x871,
0x883,
0x89b,
0x89f,
0x8a5,
0x8ad,
0x8bd,
0x8bf,
0x8c3,
0x8cb,
0x8db,
0x8dd,
0x8e1,
0x8e9,
0x8ef,
0x8f5,
0x8f9,
0x905,
0x907,
0x91d,
0x923,
0x925,
0x92b,
0x92f,
0x935,
0x943,
0x949,
0x94d,
0x94f,
0x955,
0x959,
0x95f,
0x96b,
0x971,
0x977,
0x985,
0x989,
0x98f,
0x99b,
0x9a3,
0x9a9,
0x9ad,
0x9c7,
0x9d9,
0x9e3,
0x9eb,
0x9ef,
0x9f5,
0x9f7,
0x9fd,
0xa13,
0xa1f,
0xa21,
0xa31,
0xa39,
0xa3d,
0xa49,
0xa57,
0xa61,
0xa63,
0xa67,
0xa6f,
0xa75,
0xa7b,
0xa7f,
0xa81,
0xa85,
0xa8b,
0xa93,
0xa97,
0xa99,
0xa9f,
0xaa9,
0xaab,
0xab5,
0xabd,
0xac1,
0xacf,
0xad9,
0xae5,
0xae7,
0xaed,
0xaf1,
0xaf3,
0xb03,
0xb11,
0xb15,
0xb1b,
0xb23,
0xb29,
0xb2d,
0xb3f,
0xb47,
0xb51,
0xb57,
0xb5d,
0xb65,
0xb6f,
0xb7b,
0xb89,
0xb8d,
0xb93,
0xb99,
0xb9b,
0xbb7,
0xbb9,
0xbc3,
0xbcb,
0xbcf,
0xbdd,
0xbe1,
0xbe9,
0xbf5,
0xbfb,
0xc07,
0xc0b,
0xc11,
0xc25,
0xc2f,
0xc31,
0xc41,
0xc5b,
0xc5f,
0xc61,
0xc6d,
0xc73,
0xc77,
0xc83,
0xc89,
0xc91,
0xc95,
0xc9d,
0xcb3,
0xcb5,
0xcb9,
0xcbb,
0xcc7,
0xce3,
0xce5,
0xceb,
0xcf1,
0xcf7,
0xcfb,
0xd01,
0xd03,
0xd0f,
0xd13,
0xd1f,
0xd21,
0xd2b,
0xd2d,
0xd3d,
0xd3f,
0xd4f,
0xd55,
0xd69,
0xd79,
0xd81,
0xd85,
0xd87,
0xd8b,
0xd8d,
0xda3,
0xdab,
0xdb7,
0xdbd,
0xdc7,
0xdc9,
0xdcd,
0xdd3,
0xdd5,
0xddb,
0xde5,
0xde7,
0xdf3,
0xdfd,
0xdff,
0xe09,
0xe17,
0xe1d,
0xe21,
0xe27,
0xe2f,
0xe35,
0xe3b,
0xe4b,
0xe57,
0xe59,
0xe5d,
0xe6b,
0xe71,
0xe75,
0xe7d,
0xe87,
0xe8f,
0xe95,
0xe9b,
0xeb1,
0xeb7,
0xeb9,
0xec3,
0xed1,
0xed5,
0xedb,
0xeed,
0xeef,
0xef9,
0xf07,
0xf0b,
0xf0d,
0xf17,
0xf25,
0xf29,
0xf31,
0xf43,
0xf47,
0xf4d,
0xf4f,
0xf53,
0xf59,
0xf5b,
0xf67,
0xf6b,
0xf7f,
0xf95,
0xfa1,
0xfa3,
0xfa7,
0xfad,
0xfb3,
0xfb5,
0xfbb,
0xfd1,
0xfd3,
0xfd9,
0xfe9,
0xfef,
0xffb,
0xffd,
0x1003,
0x100f,
0x101f,
0x1021,
0x1025,
0x102b,
0x1039,
0x103d,
0x103f,
0x1051,
0x1069,
0x1073,
0x1079,
0x107b,
0x1085,
0x1087,
0x1091,
0x1093,
0x109d,
0x10a3,
0x10a5,
0x10af,
0x10b1,
0x10bb,
0x10c1,
0x10c9,
0x10e7,
0x10f1,
0x10f3,
0x10fd,
0x1105,
0x110b,
0x1115,
0x1127,
0x112d,
0x1139,
0x1145,
0x1147,
0x1159,
0x115f,
0x1163,
0x1169,
0x116f,
0x1181,
0x1183,
0x118d,
0x119b,
0x11a1,
0x11a5,
0x11a7,
0x11ab,
0x11c3,
0x11c5,
0x11d1,
0x11d7,
0x11e7,
0x11ef,
0x11f5,
0x11fb,
0x120d,
0x121d,
0x121f,
0x1223,
0x1229,
0x122b,
0x1231,
0x1237,
0x1241,
0x1247,
0x1253,
0x125f,
0x1271,
0x1273,
0x1279,
0x127d,
0x128f,
0x1297,
0x12af,
0x12b3,
0x12b5,
0x12b9,
0x12bf,
0x12c1,
0x12cd,
0x12d1,
0x12df,
0x12fd,
0x1307,
0x130d,
0x1319,
0x1327,
0x132d,
0x1337,
0x1343,
0x1345,
0x1349,
0x134f,
0x1357,
0x135d,
0x1367,
0x1369,
0x136d,
0x137b,
0x1381,
0x1387,
0x138b,
0x1391,
0x1393,
0x139d,
0x139f,
0x13af,
0x13bb,
0x13c3,
0x13d5,
0x13d9,
0x13df,
0x13eb,
0x13ed,
0x13f3,
0x13f9,
0x13ff,
0x141b,
0x1421,
0x142f,
0x1433,
0x143b,
0x1445,
0x144d,
0x1459,
0x146b,
0x146f,
0x1471,
0x1475,
0x148d,
0x1499,
0x149f,
0x14a1,
0x14b1,
0x14b7,
0x14bd,
0x14cb,
0x14d5,
0x14e3,
0x14e7,
0x1505,
0x150b,
0x1511,
0x1517,
0x151f,
0x1525,
0x1529,
0x152b,
0x1537,
0x153d,
0x1541,
0x1543,
0x1549,
0x155f,
0x1565,
0x1567,
0x156b,
0x157d,
0x157f,
0x1583,
0x158f,
0x1591,
0x1597,
0x159b,
0x15b5,
0x15bb,
0x15c1,
0x15c5,
0x15cd,
0x15d7,
0x15f7,
0x1607,
0x1609,
0x160f,
0x1613,
0x1615,
0x1619,
0x161b,
0x1625,
0x1633,
0x1639,
0x163d,
0x1645,
0x164f,
0x1655,
0x1669,
0x166d,
0x166f,
0x1675,
0x1693,
0x1697,
0x169f,
0x16a9,
0x16af,
0x16b5,
0x16bd,
0x16c3,
0x16cf,
0x16d3,
0x16d9,
0x16db,
0x16e1,
0x16e5,
0x16eb,
0x16ed,
0x16f7,
0x16f9,
0x1709,
0x170f,
0x1723,
0x1727,
0x1733,
0x1741,
0x175d,
0x1763,
0x1777,
0x177b,
0x178d,
0x1795,
0x179b,
0x179f,
0x17a5,
0x17b3,
0x17b9,
0x17bf,
0x17c9,
0x17cb,
0x17d5,
0x17e1,
0x17e9,
0x17f3,
0x17f5,
0x17ff,
0x1807,
0x1813,
0x181d,
0x1835,
0x1837,
0x183b,
0x1843,
0x1849,
0x184d,
0x1855,
0x1867,
0x1871,
0x1877,
0x187d,
0x187f,
0x1885,
0x188f,
0x189b,
0x189d,
0x18a7,
0x18ad,
0x18b3,
0x18b9,
0x18c1,
0x18c7,
0x18d1,
0x18d7,
0x18d9,
0x18df,
0x18e5,
0x18eb,
0x18f5,
0x18fd,
0x1915,
0x191b,
0x1931,
0x1933,
0x1945,
0x1949,
0x1951,
0x195b,
0x1979,
0x1981,
0x1993,
0x1997,
0x1999,
0x19a3,
0x19a9,
0x19ab,
0x19b1,
0x19b5,
0x19c7,
0x19cf,
0x19db,
0x19ed,
0x19fd,
0x1a03,
0x1a05,
0x1a11,
0x1a17,
0x1a21,
0x1a23,
0x1a2d,
0x1a2f,
0x1a35,
0x1a3f,
0x1a4d,
0x1a51,
0x1a69,
0x1a6b,
0x1a7b,
0x1a7d,
0x1a87,
0x1a89,
0x1a93,
0x1aa7,
0x1aab,
0x1aad,
0x1ab1,
0x1ab9,
0x1ac9,
0x1acf,
0x1ad5,
0x1ad7,
0x1ae3,
0x1af3,
0x1afb,
0x1aff,
0x1b05,
0x1b23,
0x1b25,
0x1b2f,
0x1b31,
0x1b37,
0x1b3b,
0x1b41,
0x1b47,
0x1b4f,
0x1b55,
0x1b59,
0x1b65,
0x1b6b,
0x1b73,
0x1b7f,
0x1b83,
0x1b91,
0x1b9d,
0x1ba7,
0x1bbf,
0x1bc5,
0x1bd1,
0x1bd7,
0x1bd9,
0x1bef,
0x1bf7,
0x1c09,
0x1c13,
0x1c19,
0x1c27,
0x1c2b,
0x1c2d,
0x1c33,
0x1c3d,
0x1c45,
0x1c4b,
0x1c4f,
0x1c55,
0x1c73,
0x1c81,
0x1c8b,
0x1c8d,
0x1c99,
0x1ca3,
0x1ca5,
0x1cb5,
0x1cb7,
0x1cc9,
0x1ce1,
0x1cf3,
0x1cf9,
0x1d09,
0x1d1b,
0x1d21,
0x1d23,
0x1d35,
0x1d39,
0x1d3f,
0x1d41,
0x1d4b,
0x1d53,
0x1d5d,
0x1d63,
0x1d69,
0x1d71,
0x1d75,
0x1d7b,
0x1d7d,
0x1d87,
0x1d89,
0x1d95,
0x1d99,
0x1d9f,
0x1da5,
0x1da7,
0x1db3,
0x1db7,
0x1dc5,
0x1dd7,
0x1ddb,
0x1de1,
0x1df5,
0x1df9,
0x1e01,
0x1e07,
0x1e0b,
0x1e13,
0x1e17,
0x1e25,
0x1e2b,
0x1e2f,
0x1e3d,
0x1e49,
0x1e4d,
0x1e4f,
0x1e6d,
0x1e71,
0x1e89,
0x1e8f,
0x1e95,
0x1ea1,
0x1ead,
0x1ebb,
0x1ec1,
0x1ec5,
0x1ec7,
0x1ecb,
0x1edd,
0x1ee3,
0x1eef,
0x1ef7,
0x1efd,
0x1f01,
0x1f0d,
0x1f0f,
0x1f1b,
0x1f39,
0x1f49,
0x1f4b,
0x1f51,
0x1f67,
0x1f75,
0x1f7b,
0x1f85,
0x1f91,
0x1f97,
0x1f99,
0x1f9d,
0x1fa5,
0x1faf,
0x1fb5,
0x1fbb,
0x1fd3,
0x1fe1,
0x1fe7,
0x1feb,
0x1ff3,
0x1fff,
0x2011,
0x201b,
0x201d,
0x2027,
0x2029,
0x202d,
0x2033,
0x2047,
0x204d,
0x2051,
0x205f,
0x2063,
0x2065,
0x2069,
0x2077,
0x207d,
0x2089,
0x20a1,
0x20ab,
0x20b1,
0x20b9,
0x20c3,
0x20c5,
0x20e3,
0x20e7,
0x20ed,
0x20ef,
0x20fb,
0x20ff,
0x210d,
0x2113,
0x2135,
0x2141,
0x2149,
0x214f,
0x2159,
0x215b,
0x215f,
0x2173,
0x217d,
0x2185,
0x2195,
0x2197,
0x21a1,
0x21af,
0x21b3,
0x21b5,
0x21c1,
0x21c7,
0x21d7,
0x21dd,
0x21e5,
0x21e9,
0x21f1,
0x21f5,
0x21fb,
0x2203,
0x2209,
0x220f,
0x221b,
0x2221,
0x2225,
0x222b,
0x2231,
0x2239,
0x224b,
0x224f,
0x2263,
0x2267,
0x2273,
0x2275,
0x227f,
0x2285,
0x2287,
0x2291,
0x229d,
0x229f,
0x22a3,
0x22b7,
0x22bd,
0x22db,
0x22e1,
0x22e5,
0x22ed,
0x22f7,
0x2303,
0x2309,
0x230b,
0x2327,
0x2329,
0x232f,
0x2333,
0x2335,
0x2345,
0x2351,
0x2353,
0x2359,
0x2363,
0x236b,
0x2383,
0x238f,
0x2395,
0x23a7,
0x23ad,
0x23b1,
0x23bf,
0x23c5,
0x23c9,
0x23d5,
0x23dd,
0x23e3,
0x23ef,
0x23f3,
0x23f9,
0x2405,
0x240b,
0x2417,
0x2419,
0x2429,
0x243d,
0x2441,
0x2443,
0x244d,
0x245f,
0x2467,
0x246b,
0x2479,
0x247d,
0x247f,
0x2485,
0x249b,
0x24a1,
0x24af,
0x24b5,
0x24bb,
0x24c5,
0x24cb,
0x24cd,
0x24d7,
0x24d9,
0x24dd,
0x24df,
0x24f5,
0x24f7,
0x24fb,
0x2501,
0x2507,
0x2513,
0x2519,
0x2527,
0x2531,
0x253d,
0x2543,
0x254b,
0x254f,
0x2573,
0x2581,
0x258d,
0x2593,
0x2597,
0x259d,
0x259f,
0x25ab,
0x25b1,
0x25bd,
0x25cd,
0x25cf,
0x25d9,
0x25e1,
0x25f7,
0x25f9,
0x2605,
0x260b,
0x260f,
0x2615,
0x2627,
0x2629,
0x2635,
0x263b,
0x263f,
0x264b,
0x2653,
0x2659,
0x2665,
0x2669,
0x266f,
0x267b,
0x2681,
0x2683,
0x268f,
0x269b,
0x269f,
0x26ad,
0x26b3,
0x26c3,
0x26c9,
0x26cb,
0x26d5,
0x26dd,
0x26ef,
0x26f5,
0x2717,
0x2719,
0x2735,
0x2737,
0x274d,
0x2753,
0x2755,
0x275f,
0x276b,
0x276d,
0x2773,
0x2777,
0x277f,
0x2795,
0x279b,
0x279d,
0x27a7,
0x27af,
0x27b3,
0x27b9,
0x27c1,
0x27c5,
0x27d1,
0x27e3,
0x27ef,
0x2803,
0x2807,
0x280d,
0x2813,
0x281b,
0x281f,
0x2821,
0x2831,
0x283d,
0x283f,
0x2849,
0x2851,
0x285b,
0x285d,
0x2861,
0x2867,
0x2875,
0x2881,
0x2897,
0x289f,
0x28bb,
0x28bd,
0x28c1,
0x28d5,
0x28d9,
0x28db,
0x28df,
0x28ed,
0x28f7,
0x2903,
0x2905,
0x2911,
0x2921,
0x2923,
0x293f,
0x2947,
0x295d,
0x2965,
0x2969,
0x296f,
0x2975,
0x2983,
0x2987,
0x298f,
0x299b,
0x29a1,
0x29a7,
0x29ab,
0x29bf,
0x29c3,
0x29d5,
0x29d7,
0x29e3,
0x29e9,
0x29ed,
0x29f3,
0x2a01,
0x2a13,
0x2a1d,
0x2a25,
0x2a2f,
0x2a4f,
0x2a55,
0x2a5f,
0x2a65,
0x2a6b,
0x2a6d,
0x2a73,
0x2a83,
0x2a89,
0x2a8b,
0x2a97,
0x2a9d,
0x2ab9,
0x2abb,
0x2ac5,
0x2acd,
0x2add,
0x2ae3,
0x2aeb,
0x2af1,
0x2afb,
0x2b13,
0x2b27,
0x2b31,
0x2b33,
0x2b3d,
0x2b3f,
0x2b4b,
0x2b4f,
0x2b55,
0x2b69,
0x2b6d,
0x2b6f,
0x2b7b,
0x2b8d,
0x2b97,
0x2b99,
0x2ba3,
0x2ba5,
0x2ba9,
0x2bbd,
0x2bcd,
0x2be7,
0x2beb,
0x2bf3,
0x2bf9,
0x2bfd,
0x2c09,
0x2c0f,
0x2c17,
0x2c23,
0x2c2f,
0x2c35,
0x2c39,
0x2c41,
0x2c57,
0x2c59,
0x2c69,
0x2c77,
0x2c81,
0x2c87,
0x2c93,
0x2c9f,
0x2cad,
0x2cb3,
0x2cb7,
0x2ccb,
0x2ccf,
0x2cdb,
0x2ce1,
0x2ce3,
0x2ce9,
0x2cef,
0x2cff,
0x2d07,
0x2d1d,
0x2d1f,
0x2d3b,
0x2d43,
0x2d49,
0x2d4d,
0x2d61,
0x2d65,
0x2d71,
0x2d89,
0x2d9d,
0x2da1,
0x2da9,
0x2db3,
0x2db5,
0x2dc5,
0x2dc7,
0x2dd3,
0x2ddf,
0x2e01,
0x2e03,
0x2e07,
0x2e0d,
0x2e19,
0x2e1f,
0x2e25,
0x2e2d,
0x2e33,
0x2e37,
0x2e39,
0x2e3f,
0x2e57,
0x2e5b,
0x2e6f,
0x2e79,
0x2e7f,
0x2e85,
0x2e93,
0x2e97,
0x2e9d,
0x2ea3,
0x2ea5,
0x2eb1,
0x2eb7,
0x2ec1,
0x2ec3,
0x2ecd,
0x2ed3,
0x2ee7,
0x2eeb,
0x2f05,
0x2f09,
0x2f0b,
0x2f11,
0x2f27,
0x2f29,
0x2f41,
0x2f45,
0x2f4b,
0x2f4d,
0x2f51,
0x2f57,
0x2f6f,
0x2f75,
0x2f7d,
0x2f81,
0x2f83,
0x2fa5,
0x2fab,
0x2fb3,
0x2fc3,
0x2fcf,
0x2fd1,
0x2fdb,
0x2fdd,
0x2fe7,
0x2fed,
0x2ff5,
0x2ff9,
0x3001,
0x300d,
0x3023,
0x3029,
0x3037,
0x303b,
0x3055,
0x3059,
0x305b,
0x3067,
0x3071,
0x3079,
0x307d,
0x3085,
0x3091,
0x3095,
0x30a3,
0x30a9,
0x30b9,
0x30bf,
0x30c7,
0x30cb,
0x30d1,
0x30d7,
0x30df,
0x30e5,
0x30ef,
0x30fb,
0x30fd,
0x3103,
0x3109,
0x3119,
0x3121,
0x3127,
0x312d,
0x3139,
0x3143,
0x3145,
0x314b,
0x315d,
0x3161,
0x3167,
0x316d,
0x3173,
0x317f,
0x3191,
0x3199,
0x319f,
0x31a9,
0x31b1,
0x31c3,
0x31c7,
0x31d5,
0x31db,
0x31ed,
0x31f7,
0x31ff,
0x3209,
0x3215,
0x3217,
0x321d,
0x3229,
0x3235,
0x3259,
0x325d,
0x3263,
0x326b,
0x326f,
0x3275,
0x3277,
0x327b,
0x328d,
0x3299,
0x329f,
0x32a7,
0x32ad,
0x32b3,
0x32b7,
0x32c9,
0x32cb,
0x32cf,
0x32d1,
0x32e9,
0x32ed,
0x32f3,
0x32f9,
0x3307,
0x3325,
0x332b,
0x332f,
0x3335,
0x3341,
0x3347,
0x335b,
0x335f,
0x3367,
0x336b,
0x3373,
0x3379,
0x337f,
0x3383,
0x33a1,
0x33a3,
0x33ad,
0x33b9,
0x33c1,
0x33cb,
0x33d3,
0x33eb,
0x33f1,
0x33fd,
0x3401,
0x340f,
0x3413,
0x3419,
0x341b,
0x3437,
0x3445,
0x3455,
0x3457,
0x3463,
0x3469,
0x346d,
0x3481,
0x348b,
0x3491,
0x3497,
0x349d,
0x34a5,
0x34af,
0x34bb,
0x34c9,
0x34d3,
0x34e1,
0x34f1,
0x34ff,
0x3509,
0x3517,
0x351d,
0x352d,
0x3533,
0x353b,
0x3541,
0x3551,
0x3565,
0x356f,
0x3571,
0x3577,
0x357b,
0x357d,
0x3581,
0x358d,
0x358f,
0x3599,
0x359b,
0x35a1,
0x35b7,
0x35bd,
0x35bf,
0x35c3,
0x35d5,
0x35dd,
0x35e7,
0x35ef,
0x3605,
0x3607,
0x3611,
0x3623,
0x3631,
0x3635,
0x3637,
0x363b,
0x364d,
0x364f,
0x3653,
0x3659,
0x3661,
0x366b,
0x366d,
0x368b,
0x368f,
0x36ad,
0x36af,
0x36b9,
0x36bb,
0x36cd,
0x36d1,
0x36e3,
0x36e9,
0x36f7,
0x3701,
0x3703,
0x3707,
0x371b]

set_option maxRecDepth 20000 in
private theorem wheel_ok : parts.prod = wheel ∧ parts.all (fun n => 0 < n && n < 2000000) = true := by decide +kernel

private theorem skip_prime {p : ℕ} (hp : p.Prime) (lo : 2000000 ≤ p) : p.gcd wheel = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [← wheel_ok.1]
  intro hd
  have red (l : List ℕ) (small : ∀ a ∈ l, 0 < a ∧ a < 2000000) (dv : p ∣ l.prod) : False := by
    induction l with
    | nil => exact hp.not_dvd_one dv
    | cons a l ih =>
      rcases hp.dvd_mul.mp dv with h|h
      · have ha := small a (by simp)
        exact ha.2.not_ge (lo.trans (Nat.le_of_dvd ha.1 h))
      · exact ih (fun d hm => small d (List.mem_cons_of_mem _ hm)) h
  refine red parts (fun a ha => ?_) hd
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using List.all_eq_true.mp wheel_ok.2 a ha

private def leastNR (p : ℕ) : ℕ :=
  if !(Nat.testBit 0x3 (p % 3)) then 3 else
  if !(Nat.testBit 0x13 (p % 5)) then 5 else
  if !(Nat.testBit 0x17 (p % 7)) then 7 else
  if !(Nat.testBit 0x23b (p % 11)) then 11 else
  if !(Nat.testBit 0x161b (p % 13)) then 13 else
  if !(Nat.testBit 0x1a317 (p % 17)) then 17 else
  if !(Nat.testBit 0x30af3 (p % 19)) then 19 else
  if !(Nat.testBit 0x5335f (p % 23)) then 23 else
  if !(Nat.testBit 0x13d122f3 (p % 29)) then 29 else
  if !(Nat.testBit 0x121d47b7 (p % 31)) then 31 else
  if !(Nat.testBit 0x165e211e9b (p % 37)) then 37 else
  if !(Nat.testBit 0x1b382b50737 (p % 41)) then 41 else
  if !(Nat.testBit 0x35883a3ee53 (p % 43)) then 43 else
  if !(Nat.testBit 0x4351b2753df (p % 47)) then 47 else
  if !(Nat.testBit 0x12dd703303aed3 (p % 53)) then 53 else
  if !(Nat.testBit 0x22b62183e7b92bb (p % 59)) then 59 else
  if !(Nat.testBit 0x1713e6940a59f23b (p % 61)) then 61 else
  if !(Nat.testBit 0x359c281ba27ebc653 (p % 67)) then 67 else
  if !(Nat.testBit 0x1164729716b1d977f (p % 71)) then 71 else
  if !(Nat.testBit 0x1eb22c742790b8d135f (p % 73)) then 73 else
  if !(Nat.testBit 0x130b409e755186fd2f37 (p % 79)) then 79 else
  if !(Nat.testBit 0x26873a80b1372fea31e9b (p % 83)) then 83 else
  89

private def liftRoot (p : ℕ) : ℕ :=
  let q := leastNR p
  let e := p / 8
  let m := p^3
  let a := q^(e/1048576)%p
  let b := (a^32*q^(e/32768%32))%p
  let c := (b^32*q^(e/1024%32))%p
  let d := (c^32*q^(e/32%32))%p
  let r := (d^32*q^(e%32))%p
  let z := r^4
  (r*(45+z*(18+5*z))*((1+(32-(m%32)^7%32)*m)/32))%m

private def primeTest (p : ℕ) : Bool :=
  p.gcd wheel != 1 ||
    (let r := liftRoot p
     r < p^3 && (r^4+1)%p^3 == 0 && shortTest p (p^3) r)

private theorem primeTest_sound {p x y k : ℕ} (hp : p.Prime) (lo : 2000000 ≤ p)
    (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472) (hc : x.Coprime y)
    (he : x^4+y^4 = p^3*k^2) (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (ok : primeTest p = true) : False := by
  simp only [primeTest,skip_prime hp lo,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨rr,hr⟩,cert⟩ := ok
  have e : (x:ℤ)^4+(y:ℤ)^4=(p:ℤ)^3*k^2 := by exact_mod_cast he
  have good : Good p x y := by
    refine ⟨by simpa using hx,by simpa using (hx.trans_le hle),
      by simpa [bound] using (hle.trans hy), by simpa [bound] using hy,
      by simpa using hc, by simpa [limit] using ht, p*k, ?_⟩
    rw [e];push_cast;ring
  obtain ⟨X,Y,G,H,_⟩ := normalize_prime hp (by omega) rr hr good (by rw [e];exact dvd_mul_right ..)
  exact shortTest_sound (pow_pos hp.pos 3) (Nat.dvd_of_mod_eq_zero hr) cert X Y G
    (by simpa only [Nat.cast_pow] using H)

private def block (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, n+1 => (block f lo n) && (block f (lo+2^n) n)

private theorem block_sound {f : ℕ → Bool} {n i lo : ℕ}
    (h : block f lo n = true) (li : lo ≤ i) (hi : i < lo + 2^n) : f i = true := by
  induction n generalizing lo with
  | zero => obtain rfl : i=lo := by simp at hi;omega
            exact h
  | succ n ih =>
    rw [block,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases s : i < lo + 2^n
    · exact ih h.1 li s
    · exact ih h.2 (by omega) (by omega)

private def onIndex (i : ℕ) := primeTest (16*i+1)


/-- 在另一个质数的立方上求四个全部可能的斜率，保留坐标顺序与符号。 -/
private theorem otherSlope {b p r : ℕ} {x y : ℤ}
    (hp : p.Prime) (ho : p ≠ 2) (rr : r < p^3) (hr : (r^4+1)%p^3=0)
    (h : Good b x y) (dv : (p:ℤ)^3 ∣ x^4+y^4) :
    ∃ s ∈ roots4 (p^3) r, (p:ℤ)^3 ∣ x-(s:ℤ)*y := by
  let M := p^3
  have pos : 0 < M := pow_pos hp.pos 3
  let : NeZero M := ⟨pos.ne'⟩
  have he : (x:ZMod M)^4+(y:ZMod M)^4=0 := by
    have hh : (M:ℤ) ∣ x^4+y^4 := by simpa only [M,Nat.cast_pow] using dv
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hh
  have unit : IsUnit (y : ZMod M) := by
    by_contra n
    have c : IsCoprime x y := Int.isCoprime_iff_nat_coprime.mpr h.primitive
    have cp := (c.pow (m := 4) (n := 4)).map (Int.castRingHom (ZMod M))
    simp only [map_pow,Int.coe_castRingHom] at cp
    obtain ⟨u,v,e⟩ := cp
    rw [eq_neg_of_add_eq_zero_left he] at e
    apply n
    apply isUnit_of_dvd_one
    exact ⟨(v-u)*(y:ZMod M)^3,by linear_combination -e⟩
  obtain ⟨u,eu⟩ := unit
  let v := (x : ZMod M) * (↑u⁻¹ : ZMod M)
  have vy : v * (y:ZMod M) = (x:ZMod M) := by rw [← eu]; simp [v,mul_assoc]
  have hz : v^4+1=0 := by
    apply (show IsUnit ((y:ZMod M)^4) by rw [←eu]; exact (u.isUnit).pow 4).mul_left_cancel
    rw [mul_zero,mul_add,mul_one, mul_comm _ (v^4),←mul_pow,vy,he]
  have dh : p^3 ∣ v.val^4+1 :=
    (ZMod.natCast_eq_zero_iff _ M).mp (by simpa using hz)
  obtain ⟨s,sm,cs⟩ := root_lift_mem hp ho rr hr dh
  have sv : (s:ZMod M)=v := by
    simpa using (ZMod.natCast_eq_natCast_iff s v.val M).mpr cs.symm
  refine ⟨s,sm,?_⟩
  have : (M:ℤ) ∣ x-(s:ℤ)*y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by push_cast;rw [sv,vy,sub_self])
  simpa only [M,Nat.cast_pow] using this

private def combine (a p t s : ℕ) : ℕ :=
  let inverse := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ _ => 0)
    (fun _ prev x y z w => if y == 0 then z else prev y (x%y) w ((z+p-(x/y*w)%p)%p))
    48) p (a%p) 0 1
  let inv3 := (inverse * (3 + (a*inverse)^2 + 3*p^3 - 3*(a*inverse))) % p^3
  t + a*((s+p^3-t%p^3)*inv3%p^3)

private def merged (a p t s : ℕ) (next : ℕ → Bool) : Bool :=
  let v := combine a p t s
  v%a == t%a && v%(p^3) == s%(p^3) && next v

private theorem merged_sound {a p t s : ℕ} {x y : ℤ} {next : ℕ → Bool}
    (hc : a.Coprime p) (dt : (a:ℤ) ∣ x - (t:ℤ)*y)
    (ds : (p:ℤ)^3 ∣ x - (s:ℤ)*y) (ok : merged a p t s next = true) :
    ∃ v, next v = true ∧ ((a*p^3:ℕ):ℤ) ∣ x - (v:ℤ)*y := by
  let v := combine a p t s
  simp only [merged,Bool.and_eq_true,beq_iff_eq] at ok
  refine ⟨v,ok.2,?_⟩
  have changeMod {u m : ℕ} (d : (m:ℤ) ∣ x - (u:ℤ)*y) (e : v%m = u%m) :
      (m:ℤ) ∣ x - (v:ℤ)*y := by
    have hd := (Int.natCast_modEq_iff.mpr (show v ≡ u [MOD m] from e)).dvd
    rw [show x - (v:ℤ)*y = x-u*y+((u:ℤ)-v)*y by ring]
    exact dvd_add d (dvd_mul_of_dvd_left hd _)
  have ic := Int.isCoprime_iff_nat_coprime.mpr
    (show (a:ℤ).natAbs.Coprime ((p^3:ℕ):ℤ).natAbs by simpa using hc.pow_right 3)
  rw [Nat.cast_mul]
  exact ic.mul_dvd (changeMod dt ok.1.1) (changeMod (by rw [Nat.cast_pow];exact ds) ok.1.2)

private def badSmall : ℕ := 0xab2afdf9b1811aec69f58f424d7cd5962add5d0f3d4e61733effd784e3d80998439af59e61db034a041bdd0140016f0571ae947c088775d830be4df48ba19ba14e887d5c616658cbbfb28556d15b81fb068ec6e490d20015345ede2ac7cbe4b75f38979c9ef080ccd0ccee07af25cf71ab0d7705b7a5832c49b12f4c08156a1441b5daa67e2a30316d200f646c974aa974bae92451ed42fce3f7354b560bb076c978c1ba328f089e21e54943318b6550b4f3cd0b5c73f2e697a59159555541a17001e3c20002dcac7e1130cff046e1b2c4a12bf32276fa2a3c8567352cd396ebba33f7cfe2ce1f835ee7692e6fe181a0789cc2d3ad4f03d00d9404c86b0a37ac45ba8d271b6aac020636b0f926bc14eabea9e33d35d0d93d34dabd7f20c9eafdb1038f1013852bcb0b92f131ca68f1780947beae5acc83056f61c214e9bf3bbf0ba420d6b88532a4f19395de6b2d062f8110ce445935dcb749851e101410ed80ee3d6d31d80258367d739b36819f6a91f1c79faa1546d3645e7d44fa157d78943bb3f8d26edbf16bc7f8f712afaa25663db6a76a3ed7d56c0836b20407b96a4a21c15aaf244d467df69db20517a45906ef71b103914e20c948e7ef69388a6530db8d2868a5a0a681820ac973c21e3a668d7da76c588e21117cf99d014c6a492a7d6b1d8bb69a547d0954a18fba706908780736c321c906097be3358fda642259a4839c2cbcb3db36c7559feed8f54587aa7369ac3ba214a9eddcec78739211455d3e508d48f26b6efb1d0fa53e014ece9f864b6e13d8dc7d290ebf1b5d0b3fb9381d8c807b26e3bb6d5ed6566944ef02b092e08f59cdd6e207d3cafb6ba5d7ff7e25390c4b4dec34e1a845ed88ae70df200dcaac58e6086d5e91a37ed6e24bb03303ac6e8b2e50c34af845baa19bb1dd26ee78a0a9645f120af3180e68b0d507a7e5655340f6e5cbcf52bc7b8ee943f4b8e3991193aa7ccda112e54fb29645eaf1a79cb1e89a03108e01291be463d4f80e1b49db2c900d15902b5f157fb1ecc644c6d81c4cd63f5e175c196ccebeff282a9a6bedb606275e28976c39b6310b3821c8a6c60290ffa49caafc9750b8bf666783812eadb486f8e9586238442170f4962b0accb008a61212576f35bc59584f64410296234b5e5b020fb4d2448c51a310c6c346833df412bab25a4fad0c078c772cbe3254a66f16419ac2934ebe6e4cdc26a09d7e1fc09d12479d4976b4d217b892c387d61cb3e23030f66b42fdf33f46c465c59902a8d4a35af71d6b87135f6cbc14ce7997d6ee4f9bfe9583d957253649bc3e2ada30ff83e4e331b2fcf420c348028f78785e15b60587e710a5b1424d8ffdaa74e887cf22519b3768fd405f71c3b21660a2af4545cf160af2d5bbd704c4eecb0da815a4cfc0a579e5344b21bf7256bac599562c3ceff00be5d89f077ff5adfe00c3c0aab16e6116ee9d50a2e48a77889cd572eb6c781f610674f86a5be03cf5866301ef4dbb68fbe1825b2c33bf5cc7a7aae11c25a12134be2d66bcf7be347d749b806b258b90023594701e463350c6f96eac5317fd36c503c2f28a87f5127cfe846646b233989a7f6d2046de4b98b3dcd0a6e0cea21819099fef0494d2ec0b879d65898118e615e9f82ba08cecd2069505d539e6ae861fd1297a71ccfd79eeda612c461d4ebb47767443b4ca016d10e3ca13acdd141a3098103b0c554839045153e66a80fb4fb580462753c6fef203557d765a85a630dd17d888f92665ab35c19d0e787f8d351a0237352a0f9fd7e1dabb4f9e243d4cad36a389ca81fbac64f916d2635e784579087cb1a28cd09d170fe6f4bbd64aabeebfdd3da2b47932e72892bfa131f5fadab70d561c0175ebfaa81d0a5b1fa230d4d470234b59b4a27b1b816ee702aa68a05cdda06483017304c140e5b6bf134d12159a8dc30a37b494fd8446133dc9ac27608dca09810843095a149d404b3b7563c2541240657b671bbe614abcc615f5e2f1a526d19f4d2a4ab153ac5dcdf26a5d4b5be948c776b8f7d102696d67db9d63d1abd970ec8531b910c77041268433499eb1593ed8705f57776bb5cf2289a949f966d81546b3486aa37c49f24c4b6fb9e5adce6c1bf97e2516f434a12927fb1552f6a264ac761555d1abf0d47e3ee85cd7fa037962cd43a521460a6b79c948e614b6df75a03d37a823ccb90062186fcb99cd33f359ccedca4d297705a11b1bdbdebd39ea3eb01f432a4fc3076a7203b1b95f184951710dff0d3b9c6dfe4fa23c9417ff1ed08a061864ce0d9e99aa477ad12259e4415f14a4c6ad839c3e047017b6977c1e8a14d8df5d9a0e0cffce451dbe16db775484bc3206f6af59280fd3f978828e15082b52eff391add78ca690bf0f4f36da747fd04fd39901023741565f1115b2b29d73a0e6b3aa7df58cc918bdcbdc2bacd3293260bcd8d5be1d37879a9ee52fe2ecc21fc0dea3712684d4204725dd367e954004b2e7a7e3a1f92c7e0ec26fd72a07edd77f4fdb34f5986306bdd2e5ae326aca2e07fbab066ad2e6ad231740db410be751958d30fdd21e36ff93f1842021cd50d6aff3edd9cd16742ff813ae5108ff8ea84a39f407759a0f2bfcbe94b339d6220f8723da5ab55e561419cb4ed37e9828bb374d625980606f2be146ab2d1db99dc6c3978e88331d7dd69de7c1663e
private def primesBad : List ℕ := [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 79, 83, 101, 103, 107, 109, 127, 131, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 197, 199, 211, 223, 227, 229, 239, 251, 263, 269, 271, 277, 283, 293, 307, 311, 317, 331, 347, 349, 359, 367, 373, 379, 383, 389, 397, 419, 421, 431, 439, 443, 461, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541, 547, 557, 563, 571, 587, 599, 607, 613, 619, 631, 643, 647, 653, 659, 661, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 773, 787, 797, 811, 821, 823, 827, 829, 839, 853, 859, 863, 877, 883, 887, 907, 911, 919, 941, 947, 967, 971, 983, 991, 997, 1013, 1019, 1021, 1031, 1039, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1103, 1109, 1117, 1123, 1151, 1163, 1171, 1181, 1187, 1213, 1223, 1229, 1231, 1237, 1259, 1277, 1279, 1283, 1291, 1301, 1303, 1307, 1319, 1327, 1367, 1373, 1381, 1399, 1423, 1427, 1429, 1439, 1447, 1451, 1453, 1459, 1471, 1483, 1487, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1559, 1567, 1571, 1579, 1583, 1597, 1607, 1613, 1619, 1621, 1627, 1637, 1663, 1667, 1669, 1693, 1699, 1709, 1723, 1733, 1741, 1747, 1759, 1783, 1787, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1877, 1879, 1901, 1907, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2003, 2011, 2027, 2029, 2039, 2053, 2063, 2069, 2083, 2087, 2099, 2111, 2131, 2141, 2143, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2381, 2383, 2389, 2399, 2411, 2423, 2437, 2447, 2459, 2467, 2477, 2503, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2621, 2647, 2659, 2663, 2671, 2677, 2683, 2687, 2693, 2699, 2707, 2711, 2719, 2731, 2741, 2749, 2767, 2789, 2791, 2797, 2803, 2819, 2837, 2843, 2851, 2861, 2879, 2887, 2903, 2909, 2917, 2927, 2939, 2957, 2963, 2971, 2999, 3011, 3019, 3023, 3037, 3061, 3067, 3079, 3083, 3109, 3119, 3163, 3167, 3181, 3187, 3191, 3203, 3221, 3229, 3251, 3253, 3259, 3271, 3299, 3301, 3307, 3319, 3323, 3331, 3343, 3347, 3359, 3371, 3373, 3389, 3391, 3407, 3413, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3607, 3613, 3623, 3631, 3637, 3643, 3659, 3671, 3677, 3691, 3701, 3709, 3719, 3727, 3733, 3739, 3767, 3779, 3797, 3803, 3821, 3823, 3847, 3851, 3853, 3863, 3877, 3907, 3911, 3917, 3919, 3923, 3931, 3943, 3947, 3967, 3989, 4003, 4007, 4013, 4019, 4021, 4027, 4051, 4079, 4091, 4093, 4099, 4111, 4127, 4133, 4139, 4157, 4159, 4211, 4219, 4229, 4231, 4243, 4253, 4259, 4261, 4271, 4283, 4327, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4421, 4423, 4447, 4451, 4463, 4483, 4493, 4507, 4517, 4519, 4523, 4547, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4651, 4663, 4679, 4691, 4703, 4723, 4733, 4751, 4759, 4783, 4787, 4789, 4799, 4813, 4831, 4861, 4871, 4877, 4903, 4909, 4919, 4931, 4933, 4943, 4951, 4957, 4967, 4973, 4987, 4999, 5003, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5087, 5099, 5101, 5107, 5119, 5147, 5167, 5171, 5179, 5189, 5197, 5227, 5231, 5237, 5261, 5279, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5399, 5407, 5413, 5419, 5431, 5437, 5443, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5527, 5531, 5557, 5563, 5573, 5581, 5591, 5623, 5639, 5647, 5651, 5653, 5659, 5669, 5683, 5693, 5701, 5711, 5717, 5741, 5743, 5749, 5779, 5783, 5791, 5807, 5813, 5821, 5827, 5839, 5843, 5851, 5861, 5867, 5869, 5879, 5903, 5923, 5927, 5939, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6079, 6091, 6101, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6221, 6229, 6247, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6343, 6359, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6451, 6469, 6491, 6547, 6551, 6563, 6571, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6679, 6691, 6701, 6703, 6709, 6719, 6733, 6763, 6779, 6781, 6791, 6803, 6823, 6827, 6829, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6967, 6971, 6983, 6991, 6997, 7013, 7019, 7027, 7039, 7043, 7069, 7079, 7103, 7109, 7127, 7151, 7159, 7187, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7307, 7309, 7331, 7333, 7349, 7351, 7411, 7451, 7459, 7477, 7487, 7499, 7507, 7517, 7523, 7541, 7547, 7549, 7559, 7573, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7669, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7757, 7759, 7789, 7823, 7829, 7853, 7867, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7949, 7951, 7963, 8011, 8039, 8053, 8059, 8069, 8087, 8093, 8101, 8111, 8117, 8123, 8147, 8167, 8171, 8179, 8191, 8219, 8221, 8231, 8237, 8243, 8263, 8269, 8287, 8291, 8293, 8311, 8317, 8363, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8527, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8623, 8627, 8629, 8647, 8663, 8669, 8677, 8693, 8699, 8707, 8719, 8731, 8741, 8747, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8861, 8863, 8867, 8887, 8893, 8923, 8933, 8941, 8951, 8963, 8971, 8999, 9007, 9011, 9013, 9029, 9043, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9151, 9157, 9173, 9181, 9187, 9199, 9203, 9221, 9227, 9239, 9277, 9283, 9293, 9311, 9319, 9323, 9341, 9343, 9349, 9371, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9437, 9439, 9461, 9463, 9467, 9479, 9491, 9511, 9533, 9539, 9547, 9551, 9587, 9613, 9619, 9623, 9629, 9631, 9643, 9661, 9677, 9679, 9719, 9733, 9739, 9743, 9749, 9767, 9781, 9787, 9791, 9803, 9811, 9829, 9839, 9851, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9931, 9941, 9949, 9967, 9973, 10007, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10181, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10301, 10303, 10331, 10333, 10343, 10357, 10391, 10399, 10427, 10429, 10453, 10459, 10463, 10477, 10487, 10499, 10501, 10531, 10559, 10567, 10589, 10597, 10607, 10613, 10627, 10631, 10639, 10651, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10733, 10739, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10891, 10903, 10909, 10939, 10949, 10957, 10973, 10979, 10987, 11003, 11027, 11047, 11059, 11069, 11071, 11083, 11087, 11093, 11117, 11119, 11131, 11149, 11159, 11171, 11173, 11197, 11213, 11239, 11243, 11251, 11261, 11279, 11287, 11299, 11311, 11317, 11351, 11383, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11491, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11597, 11621, 11677, 11699, 11701, 11717, 11719, 11731, 11743, 11779, 11783, 11789, 11807, 11813, 11821, 11827, 11831, 11839, 11863, 11867, 11887, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11959, 11971, 11981, 11987, 12007, 12011, 12037, 12043, 12071, 12101, 12107, 12109, 12119, 12143, 12149, 12157, 12163, 12197, 12203, 12211, 12227, 12239, 12251, 12253, 12263, 12269, 12277, 12301, 12323, 12343, 12347, 12373, 12379, 12391, 12413, 12421, 12437, 12451, 12479, 12487, 12491, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12583, 12589, 12611, 12613, 12619, 12637, 12647, 12653, 12659, 12671, 12703, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12821, 12823, 12829, 12853, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12959, 12967, 12973, 12979, 12983, 13003, 13007, 13037, 13043, 13063, 13093, 13099, 13103, 13109, 13127, 13147, 13151, 13159, 13163, 13171, 13183, 13187, 13219, 13229, 13259, 13267, 13291, 13309, 13327, 13331, 13339, 13367, 13381, 13397, 13399, 13411, 13421, 13451, 13463, 13469, 13477, 13487, 13499, 13523, 13567, 13591, 13597, 13613, 13619, 13627, 13669, 13679, 13687, 13691, 13693, 13709, 13711, 13723, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13859, 13877, 13879, 13883, 13901, 13903, 13907, 13931, 13933, 13963, 13967, 13997, 13999, 14011, 14029, 14051, 14071, 14083, 14087, 14107]
private def goodSmall : ℕ := 0x55cee6f4218e4ec854425b951271681332c9911d78639049c9060ce90a03f0da34f9fb137b71cbfd3e0965f454a55d5543dbdcad839fc96511c1c2b51dfc40159ad89a8471ac191fc784fe7e453b4552c864b280b16f01d61ed59260eb7fe8724ed76eedc14f54979b3f5fe974f708997610b49bbfb1fe47644e3fe851151fc40e3e2e3b40f63552cfc55efbd24fb6266d52ac06fccde00b6c7151f30c7550f28481a7d8a34aaa74e92e8b019798ae8ce51e5799ba22ac78a1d29aedc5e33cf2c28842da8bc50f437db3fdd518dc7c8bb25c9d8e9a0f711fd5fbd57ec73b547b0edd119c77b9acc675d6cb4895f227bf892874761c5563d2bccefd953ee4dbd7faf17c840dbc0f6fb2c4266271a2e77e8a51a70ac819b71084d8fee178642c0e709abee0521a056a27ef1b5e6bfb38385f9439a2dc76a2a06e15d2d35ce884fd9925c84647fdc864fab5e877e0c4428a1f077ed2b1172b90e54bfa2bf07f3df61572235e237f26d205ee8007e232e281db20683fa77c0ac1e80536c7fb6faf0a200f922b65c947dc19925c0480fe8c39bec1a23f566fe3c938d38fca569431ac13659d6274c74399b37cb874de0ad5e585019ab11a78a73845bd28cbe2431678f51d065f1c57c476b0aae003c6ef4f83ae34e64a3e6918d62989a907ca1dfc0b78169c845fa312f0a93cf7dd2e60150b12ee65a3a2b9dff19467bfbe15eb1818493deee4f226a43e0f8bf270174e241a4d7e9ec39c83c47fb2c25e90b99c6e102ea9d6571d4228e3b593f5373d67f781574f512cb427fec8b14da29983d6dc6202f0ee3fcbdbc80dfb5797e83fc440531485fef7dfb9ed45503e948cec2b3186ebf17898691282f1
private def goodTiny : ℕ := 49635891049

private def tinyPrime (n : ℕ) : Bool :=
  if n < 120 then decide n.Prime else
    n ≤ 14142 && n.gcd (Nat.factorial 119) == 1

private theorem tinyPrime_ok {n : ℕ} (hn : n ≤ 14142) : tinyPrime n = true ↔ n.Prime := by
  unfold tinyPrime
  split
  · simp
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,hn,true_and]
    constructor
    · intro g
      by_contra np
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have hs := Nat.minFac_sq_le_self (by omega : 0<n) np
      have hl : n.minFac ≤ 119 := by nlinarith
      exact hp.not_dvd_one (g ▸ Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hl))
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr fun dv => h (Nat.lt_succ_of_le (hp.dvd_factorial.mp dv))
      
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem badOK : primesBad.prod = badSmall ∧
    primesBad.all (fun n => n ≤ 14142 && tinyPrime n && n%8 != 1) = true := by
  decide +kernel

private theorem no_bad {n : ℕ} (pr : ∀ p : ℕ, p.Prime → p ∣ n → p%8=1) :
    n.gcd badSmall = 1 := by
  rw [← badOK.1]
  apply Nat.coprime_of_dvd
  intro p hp hn h
  have extract (l : List ℕ) (dl : p ∣ l.prod) : ∃ q ∈ l, p ∣ q := by
    induction l with
    | nil => exact (hp.not_dvd_one dl).elim
    | cons a l ih =>
      rcases hp.dvd_mul.mp dl with e|e
      · exact ⟨a,List.mem_cons_self,e⟩
      obtain ⟨q,hq,dq⟩ := ih e
      exact ⟨q,List.mem_cons_of_mem _ hq,dq⟩
  obtain ⟨q,hq,dp⟩ := extract _ h
  have := List.all_eq_true.mp badOK.2 q hq
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at this
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp ((tinyPrime_ok this.1.1).mp this.1.2)).mp dp
  exact this.2 (pr p hp hn)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem goodOK : (List.range 1768).all (fun i =>
    let d := 8*i+1
    !tinyPrime d || (goodSmall%d==0 && (120 ≤ d || goodTiny%d==0))) = true := by
  decide +kernel

private def certifiedPrime (p : ℕ) : Bool :=
  1 < p && p ≤ 200000000 &&
    (p < 120 || (if p ≤ 14142 then p.gcd goodTiny else p.gcd goodSmall) == 1)

private theorem certifiedPrime_ok {p : ℕ} (pr : ∀ q : ℕ, q.Prime → q ∣ p → q%8=1)
    (ok : certifiedPrime p = true) : p.Prime := by
  simp only [certifiedPrime, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨lo,hi⟩,gs⟩ := ok
  by_contra np
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hd := Nat.minFac_dvd p
  have hs := Nat.minFac_sq_le_self (by omega : 0<p) np
  have hm := pr _ hp hd
  have hx : p.minFac ≤ 14142 := by nlinarith
  have hc := List.all_eq_true.mp goodOK (p.minFac/8) (List.mem_range.mpr (by omega))
  rw [show 8*(p.minFac/8)+1 = p.minFac by omega] at hc
  simp only [(tinyPrime_ok hx).mpr hp, Bool.not_true,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  rcases gs with sm|gs
  · have := hp.two_le
    have n9 : p.minFac ≠ 9 := by intro h;rw [h] at hp;norm_num at hp
    have : 17 ≤ p.minFac := by omega
    nlinarith
  apply hp.not_dvd_one
  rw [← gs]
  split
  · exact Nat.dvd_gcd hd (Nat.dvd_of_mod_eq_zero (hc.2.resolve_left (by intro; nlinarith)))
  · exact Nat.dvd_gcd hd (Nat.dvd_of_mod_eq_zero hc.1)

set_option maxRecDepth 4000 in
private def splitSmall (n : ℕ) : ℕ :=
  (if n.gcd 0x968204211d7177e9aacd2eb4bf03e17b029136cc2923063bb00df52207ab31fc2676b38d5e20872425fcc813bd4c9386f0b180bfb67bdbfc6d63915446d2d5109799e330b2829fd574b7194debf6219bc21fe95b0b059bbd19196b606ad3bb3541060305d622e2f80c24b5bb616648a735aab2c22aff3bda30f289bd6a42f6df5b0eecba1f95007e9781bde849a1c25e0bf6763dbccc92807c01b52d559ebc77c056f81804628d67890bcbd3986be8f0090beb83e32612c52975c8a80113538e8bb1f5cceb58f5eba0e953ce6ba9e2c0d542daee6619a044d19ac16a4b89387c9443b595187271a6162da400a72430ab7fbc41a5e62bdb4d7830aab00c6dd64d4288fcaa4c16d2f9eebb9588a7b046bf56f5de2725db8309 == 1 then (if n.gcd 0x80dccd532163466da68acecaa108ca07b36fe7087eb74f991ba1ca0d42d792145f7210da5d0e0f86e1306269360ba956a3675d84379c427bc33dfc6c7dfc0d1b09eb2ce87bb9d022b19bc37bf30577a31fe5408b8be864e72430f7bf6b53e606daa6c342a4774635011edd3e8729a8e4dd0a3a075076f9c81a57bcbebf2dc145ce6504da7a73cc0d4283965c5ae5db07b1c1f8fcec24baee4aa023e78a829f0015ccd3c69 == 1 then (if n.gcd 0x428f4c0f9e325bb4030f229a8bc5698d834c1887d54993ccd3c594a5a77c46ff99cb862308a5bd2a599b3041b07512d66571822e8b40864778e72ca624f24e2f279c15766a4000901e98e003b46d1447cb9aa1ac9 == 1 then (if n.gcd 0x1fcff8808c679cf2dee0753ed88c22c28696db5f887e98570ee3136f3283b62323166a4be687f508945201 == 1 then (if n.gcd 0x4d0ccb865c4cc3856c5efec8bc13db55b0cd89e2326d9 == 1 then (if n.gcd 0x58422dd3978672c80f909 == 1 then (if n.gcd 0x2719b71f669 == 1 then (if n.gcd 0xbb7b309 == 1 then (if n.gcd 0x36e9 == 1 then 14081 else 14057) else (if n.gcd 0x36b9 == 1 then 14033 else 14009)) else (if n.gcd 0x3631 == 1 then (if n.gcd 0x3659 == 1 then 13921 else 13913) else 13873)) else (if n.gcd 0x25380e12341 == 1 then (if n.gcd 0x3599 == 1 then (if n.gcd 0x35a1 == 1 then 13841 else 13729) else 13721) else (if n.gcd 0x3551 == 1 then (if n.gcd 0x3571 == 1 then 13697 else 13681) else 13649))) else (if n.gcd 0x498c2319844af77f56629 == 1 then (if n.gcd 0x23913f3ba59 == 1 then (if n.gcd 0xaef7bd1 == 1 then (if n.gcd 0x3509 == 1 then 13633 else 13577) else (if n.gcd 0x34e1 == 1 then 13553 else 13537)) else (if n.gcd 0x3481 == 1 then (if n.gcd 0x3491 == 1 then 13513 else 13457) else 13441)) else (if n.gcd 0x21f1f53d5e9 == 1 then (if n.gcd 0x3401 == 1 then (if n.gcd 0x3419 == 1 then 13417 else 13337) else 13313) else (if n.gcd 0x33b9 == 1 then (if n.gcd 0x33c1 == 1 then 13297 else 13249) else 13241)))) else (if n.gcd 0xa704a9776a4bf43912419e4e387f9bbb73a9b04f9 == 1 then (if n.gcd 0x3ac66c2f38628cafe3179 == 1 then (if n.gcd 0x20138d070c1 == 1 then (if n.gcd 0xa348c39 == 1 then (if n.gcd 0x3379 == 1 then 13217 else 13177) else (if n.gcd 0x32f9 == 1 then 13121 else 13049)) else (if n.gcd 0x32c9 == 1 then (if n.gcd 0x32d1 == 1 then 13033 else 13009) else 13001)) else (if n.gcd 0x1e24ee787a1 == 1 then (if n.gcd 0x3229 == 1 then (if n.gcd 0x3259 == 1 then 12953 else 12889) else 12841) else (if n.gcd 0x31a9 == 1 then (if n.gcd 0x31b1 == 1 then 12809 else 12721) else 12713))) else (if n.gcd 0x31c535f212286cd40b9c1 == 1 then (if n.gcd 0x1cfcaaa6ab1 == 1 then (if n.gcd 0x3161 == 1 then (if n.gcd 0x3191 == 1 then 12697 else 12689) else 12641) else (if n.gcd 0x3119 == 1 then (if n.gcd 0x3121 == 1 then 12601 else 12577) else 12569)) else (if n.gcd 0x1bf78f3ce71 == 1 then (if n.gcd 0x30b9 == 1 then (if n.gcd 0x30d1 == 1 then 12553 else 12497) else 12473) else (if n.gcd 0x3079 == 1 then (if n.gcd 0x3091 == 1 then 12457 else 12433) else 12409))))) else (if n.gcd 0xaa3fc470169a12eed6fcb3527060d5ae80e5c2a67a1b3c1b5b5dc64931c3d9653345acd9b2473b924d39 == 1 then (if n.gcd 0x49664bf10d80b0d2c5cdc79fa6918432cf06ec689 == 1 then (if n.gcd 0x28a837726fcd9dfe5fad1 == 1 then (if n.gcd 0x1a9a842ecc9 == 1 then (if n.gcd 0x907e029 == 1 then (if n.gcd 0x3059 == 1 then 12401 else 12377) else (if n.gcd 0x3001 == 1 then 12329 else 12289)) else (if n.gcd 0x2f81 == 1 then (if n.gcd 0x2fd1 == 1 then 12281 else 12241) else 12161)) else (if n.gcd 0x1944eaa3759 == 1 then (if n.gcd 0x2f29 == 1 then (if n.gcd 0x2f41 == 1 then 12113 else 12097) else 12073) else (if n.gcd 0x2ec1 == 1 then (if n.gcd 0x2f09 == 1 then 12049 else 12041) else 11969))) else (if n.gcd 0x2075d9acfe025868e9d69 == 1 then (if n.gcd 0x17a3e3a0181 == 1 then (if n.gcd 0x2e39 == 1 then (if n.gcd 0x2e79 == 1 then 11953 else 11897) else 11833) else (if n.gcd 0x2da9 == 1 then (if n.gcd 0x2e01 == 1 then 11801 else 11777) else 11689)) else (if n.gcd 0x16881f5ead1 == 1 then (if n.gcd 0x2d71 == 1 then (if n.gcd 0x2d89 == 1 then 11681 else 11657) else 11633) else (if n.gcd 0x2ce9 == 1 then (if n.gcd 0x2d49 == 1 then 11617 else 11593) else 11497)))) else (if n.gcd 0x15feea76f1a9a7f4dcb3ff4c48ca565c1d48801d9 == 1 then (if n.gcd 0x191ad20dd81e77d88ae41 == 1 then (if n.gcd 0x150a1ea0641 == 1 then (if n.gcd 0x7b17c81 == 1 then (if n.gcd 0x2c81 == 1 then 11489 else 11393) else (if n.gcd 0x2c59 == 1 then 11369 else 11353)) else (if n.gcd 0x2c09 == 1 then (if n.gcd 0x2c39 == 1 then 11329 else 11321) else 11273)) else (if n.gcd 0x13a80ce0389 == 1 then (if n.gcd 0x2b99 == 1 then (if n.gcd 0x2ba9 == 1 then 11257 else 11177) else 11161) else (if n.gcd 0x2af1 == 1 then (if n.gcd 0x2b31 == 1 then 11113 else 11057) else 10993))) else (if n.gcd 0x112186eac5bbdd3cd0429 == 1 then (if n.gcd 0x11a3738b531 == 1 then (if n.gcd 0x2a01 == 1 then (if n.gcd 0x2a89 == 1 then 10937 else 10889) else 10753) else (if n.gcd 0x2969 == 1 then (if n.gcd 0x29a1 == 1 then 10729 else 10657) else 10601)) else (if n.gcd 0x1045d2751a1 == 1 then (if n.gcd 0x28d9 == 1 then (if n.gcd 0x2911 == 1 then 10529 else 10513) else 10457) else (if n.gcd 0x2861 == 1 then (if n.gcd 0x2881 == 1 then 10433 else 10369) else 10337)))))) else (if n.gcd 0x79c81e34a0d9638736261d37429a69b0046e397ada8d1f6387488b81eda6dbcb4da1befc9ab925ad9286b24ebf24c48f4ad328643bcb7b709d2fff0e8eb08153844903e3d27c6e11125cae77511160629 == 1 then (if n.gcd 0xac2ff0b47cef6540f68076709cd84c230fc0f7e9ab26a757636aef19ebb934ec3ca471882dca4f7089 == 1 then (if n.gcd 0xdbe98abde6c74f0763e1f6c3b96895945a6d69dc6c1 == 1 then (if n.gcd 0xc39cc1231d847db5f6c9 == 1 then (if n.gcd 0xf59b4fc2c9 == 1 then (if n.gcd 0x64cd651 == 1 then (if n.gcd 0x2849 == 1 then 10321 else 10313) else (if n.gcd 0x2821 == 1 then 10289 else 10273)) else (if n.gcd 0x27b9 == 1 then (if n.gcd 0x27c1 == 1 then 10193 else 10177) else 10169)) else (if n.gcd 0xdb8f99aaa9 == 1 then (if n.gcd 0x2681 == 1 then (if n.gcd 0x26c9 == 1 then 10009 else 9929) else 9857) else (if n.gcd 0x2629 == 1 then (if n.gcd 0x2659 == 1 then 9833 else 9817) else 9769))) else (if n.gcd 0x8e55f3bc17104336b819 == 1 then (if n.gcd 0xca20aa2849 == 1 then (if n.gcd 0x5928809 == 1 then (if n.gcd 0x25e1 == 1 then 9721 else 9697) else (if n.gcd 0x25b1 == 1 then 9689 else 9649)) else (if n.gcd 0x2519 == 1 then (if n.gcd 0x2531 == 1 then 9601 else 9521) else 9497)) else (if n.gcd 0xbac5b757a1 == 1 then (if n.gcd 0x24a1 == 1 then (if n.gcd 0x24d9 == 1 then 9473 else 9433) else 9377) else (if n.gcd 0x2429 == 1 then (if n.gcd 0x2441 == 1 then 9337 else 9281) else 9257)))) else (if n.gcd 0x19ddde2dafc0617de671233d23e088af73b4ea71 == 1 then (if n.gcd 0x648b275c2863ed7a3fc1 == 1 then (if n.gcd 0xab74420b91 == 1 then (if n.gcd 0x4fd38f9 == 1 then (if n.gcd 0x23f9 == 1 then 9241 else 9209) else (if n.gcd 0x23b1 == 1 then 9161 else 9137)) else (if n.gcd 0x2329 == 1 then (if n.gcd 0x2351 == 1 then 9049 else 9041) else 9001)) else (if n.gcd 0x9bfef0ee09 == 1 then (if n.gcd 0x2291 == 1 then (if n.gcd 0x22e1 == 1 then 8969 else 8929) else 8849) else (if n.gcd 0x2221 == 1 then (if n.gcd 0x2231 == 1 then 8761 else 8753) else 8737))) else (if n.gcd 0x4aec1a01622b769e1959 == 1 then (if n.gcd 0x93dd2805b9 == 1 then (if n.gcd 0x21e9 == 1 then (if n.gcd 0x21f1 == 1 then 8713 else 8689) else 8681) else (if n.gcd 0x2159 == 1 then (if n.gcd 0x21a1 == 1 then 8641 else 8609) else 8537)) else (if n.gcd 0x8790c1f259 == 1 then (if n.gcd 0x20b9 == 1 then (if n.gcd 0x2141 == 1 then 8521 else 8513) else 8377) else (if n.gcd 0x2089 == 1 then (if n.gcd 0x20a1 == 1 then 8369 else 8353) else 8329))))) else (if n.gcd 0xac76d0cb460a798706d1aea90e85018cd3664f47688ec9af25de2ea6a875c95b040c5935d7652cf9 == 1 then (if n.gcd 0x6caea898fd178974200a20bd104a3bdd1a23dc9 == 1 then (if n.gcd 0x353fa5cf3f710675abf1 == 1 then (if n.gcd 0x7c34ccf789 == 1 then (if n.gcd 0x40742b9 == 1 then (if n.gcd 0x2051 == 1 then 8297 else 8273) else (if n.gcd 0x2011 == 1 then 8233 else 8209)) else (if n.gcd 0x1f91 == 1 then (if n.gcd 0x1f99 == 1 then 8161 else 8089) else 8081)) else (if n.gcd 0x721464b461 == 1 then (if n.gcd 0x1f39 == 1 then (if n.gcd 0x1f49 == 1 then 8017 else 8009) else 7993) else (if n.gcd 0x1ea1 == 1 then (if n.gcd 0x1ec1 == 1 then 7937 else 7873) else 7841))) else (if n.gcd 0x26919ced16dc65de93f1 == 1 then (if n.gcd 0x68f600fad9 == 1 then (if n.gcd 0x1e49 == 1 then (if n.gcd 0x1e71 == 1 then 7817 else 7793) else 7753) else (if n.gcd 0x1de1 == 1 then (if n.gcd 0x1df9 == 1 then 7681 else 7673) else 7649)) else (if n.gcd 0x62360fc6a1 == 1 then (if n.gcd 0x1d71 == 1 then (if n.gcd 0x1d89 == 1 then 7577 else 7561) else 7537) else (if n.gcd 0x1d39 == 1 then (if n.gcd 0x1d41 == 1 then 7529 else 7489) else 7481)))) else (if n.gcd 0x1a084d392f20fd55c18ae60fd6b77282af13169 == 1 then (if n.gcd 0x1b6b206d188c965836b1 == 1 then (if n.gcd 0x5ba812dca1 == 1 then (if n.gcd 0x344b2d9 == 1 then (if n.gcd 0x1d09 == 1 then 7457 else 7433) else (if n.gcd 0x1ce1 == 1 then 7417 else 7393)) else (if n.gcd 0x1c81 == 1 then (if n.gcd 0x1c99 == 1 then 7369 else 7321) else 7297)) else (if n.gcd 0x51ea2348b9 == 1 then (if n.gcd 0x1bd9 == 1 then (if n.gcd 0x1c09 == 1 then 7193 else 7177) else 7129) else (if n.gcd 0x1b59 == 1 then (if n.gcd 0x1b91 == 1 then 7121 else 7057) else 7001))) else (if n.gcd 0x1299c1ab70df341f5081 == 1 then (if n.gcd 0x49ee9b01b1 == 1 then (if n.gcd 0x1ac9 == 1 then (if n.gcd 0x1b31 == 1 then 6977 else 6961) else 6857) else (if n.gcd 0x1a89 == 1 then (if n.gcd 0x1ab1 == 1 then 6841 else 6833) else 6793)) else (if n.gcd 0x4320293669 == 1 then (if n.gcd 0x1a21 == 1 then (if n.gcd 0x1a51 == 1 then 6761 else 6737) else 6689) else (if n.gcd 0x19a9 == 1 then (if n.gcd 0x19b1 == 1 then 6673 else 6577) else 6569))))))) else (if n.gcd 0x3800fc41e969d5f28e94970987e6da66fccf78142a108e2e89938b3c68c1212af8cd49874a374065f953fe1d02ed34edf74ae1802abca1d56df58f4260adb05d089027a286a4430c7e138f424fae9e27a3cdff8fdba6001321ec558d3784e125b6bc4c2cbffceed81e9e44e36d5d80cd4dc15b01cb33df633a0e7f916c911 == 1 then (if n.gcd 0x57a41375ef9b0eac6d6f49cf3736332fe6e8a8373aaf0072e34a051950d4cb0777792cc3d2a26f6ef316f18a56a8a3139ae5889eb4c138f578ea903bb5574324d0217bd63134bae0130a9 == 1 then (if n.gcd 0xf417bc701ff82927508160650de8a9ec3888cab966644d82998169daf5c14659ffbeb7732fa39 == 1 then (if n.gcd 0x69bf0f438dba07e4cbb60f106ef6343e7a691e681 == 1 then (if n.gcd 0xcd8dff10d979154a7a9 == 1 then (if n.gcd 0x3dd32d8a11 == 1 then (if n.gcd 0x284e049 == 1 then (if n.gcd 0x1981 == 1 then 6553 else 6529) else (if n.gcd 0x1951 == 1 then 6521 else 6481)) else (if n.gcd 0x18d9 == 1 then (if n.gcd 0x1931 == 1 then 6473 else 6449) else 6361)) else (if n.gcd 0x37703162e1 == 1 then (if n.gcd 0x18b9 == 1 then (if n.gcd 0x18c1 == 1 then 6353 else 6337) else 6329) else (if n.gcd 0x17e9 == 1 then (if n.gcd 0x1849 == 1 then 6257 else 6217) else 6121))) else (if n.gcd 0x77bb391cac3e191ef81 == 1 then (if n.gcd 0x2f4b07cca1 == 1 then (if n.gcd 0x227a4f9 == 1 then (if n.gcd 0x17c9 == 1 then 6113 else 6089) else (if n.gcd 0x1741 == 1 then 6073 else 5953)) else (if n.gcd 0x16e1 == 1 then (if n.gcd 0x16f9 == 1 then 5897 else 5881) else 5857)) else (if n.gcd 0x2a44c61419 == 1 then (if n.gcd 0x1669 == 1 then (if n.gcd 0x16a9 == 1 then 5849 else 5801) else 5737) else (if n.gcd 0x1609 == 1 then (if n.gcd 0x1619 == 1 then 5689 else 5657) else 5641)))) else (if n.gcd 0x7e73fd8b1fed51498ea549ddc0e7999327ae1 == 1 then (if n.gcd 0x43c2a26aac3c055a459 == 1 then (if n.gcd 0x24079377e9 == 1 then (if n.gcd 0x1c46489 == 1 then (if n.gcd 0x1591 == 1 then 5569 else 5521) else (if n.gcd 0x1541 == 1 then 5449 else 5441)) else (if n.gcd 0x14b1 == 1 then (if n.gcd 0x1511 == 1 then 5417 else 5393) else 5297)) else (if n.gcd 0x1ff4526bb1 == 1 then (if n.gcd 0x1471 == 1 then (if n.gcd 0x1499 == 1 then 5281 else 5273) else 5233) else (if n.gcd 0x13f9 == 1 then (if n.gcd 0x1421 == 1 then 5209 else 5153) else 5113))) else (if n.gcd 0x272e53faa24c46f7cb1 == 1 then (if n.gcd 0x1becc91589 == 1 then (if n.gcd 0x1381 == 1 then (if n.gcd 0x1391 == 1 then 5081 else 5009) else 4993) else (if n.gcd 0x1319 == 1 then (if n.gcd 0x1349 == 1 then 4969 else 4937) else 4889)) else (if n.gcd 0x184a6865a9 == 1 then (if n.gcd 0x12b9 == 1 then (if n.gcd 0x12c1 == 1 then 4817 else 4801) else 4793) else (if n.gcd 0x1241 == 1 then (if n.gcd 0x1271 == 1 then 4729 else 4721) else 4673))))) else (if n.gcd 0x231c4a0f9e16f1d6613f243de897e94cd06dfdaa17cf6b7fb0a74a6b76e5b8202e5a4edbc9 == 1 then (if n.gcd 0xe73b55ed34b790e7e8c88ba4cee28f2ba629 == 1 then (if n.gcd 0x15a344817eeb886bfb1 == 1 then (if n.gcd 0x14a69fd801 == 1 then (if n.gcd 0x13a1571 == 1 then (if n.gcd 0x1229 == 1 then 4657 else 4649) else (if n.gcd 0x11a1 == 1 then 4561 else 4513)) else (if n.gcd 0x1159 == 1 then (if n.gcd 0x1169 == 1 then 4481 else 4457) else 4441)) else (if n.gcd 0x1218bbc501 == 1 then (if n.gcd 0x10c9 == 1 then (if n.gcd 0x10f1 == 1 then 4409 else 4337) else 4297) else (if n.gcd 0x1091 == 1 then (if n.gcd 0x10b1 == 1 then 4289 else 4273) else 4241))) else (if n.gcd 0xd34888277fb4f72eb9 == 1 then (if n.gcd 0x1042f38701 == 1 then (if n.gcd 0x1051 == 1 then (if n.gcd 0x1069 == 1 then 4217 else 4201) else 4177) else (if n.gcd 0xfe9 == 1 then (if n.gcd 0x1021 == 1 then 4153 else 4129) else 4073)) else (if n.gcd 0xdcea0c771 == 1 then (if n.gcd 0xfa1 == 1 then (if n.gcd 0xfd1 == 1 then 4057 else 4049) else 4001) else (if n.gcd 0xf29 == 1 then (if n.gcd 0xf31 == 1 then 3929 else 3889) else 3881)))) else (if n.gcd 0xb5a2e3af2f01bc5ff2a5ab2a009d30ca2a1 == 1 then (if n.gcd 0x5e9048bd8345a91851 == 1 then (if n.gcd 0xb6f839a69 == 1 then (if n.gcd 0xd84be9 == 1 then (if n.gcd 0xed1 == 1 then 3833 else 3793) else (if n.gcd 0xeb1 == 1 then 3769 else 3761)) else (if n.gcd 0xe21 == 1 then (if n.gcd 0xe59 == 1 then 3697 else 3673) else 3617)) else (if n.gcd 0x944014cc1 == 1 then (if n.gcd 0xd81 == 1 then (if n.gcd 0xdc9 == 1 then 3593 else 3529) else 3457) else (if n.gcd 0xd21 == 1 then (if n.gcd 0xd69 == 1 then 3449 else 3433) else 3361))) else (if n.gcd 0x2d9e7a95a9e64435c1 == 1 then (if n.gcd 0x79df2caf9 == 1 then (if n.gcd 0xcb9 == 1 then (if n.gcd 0xcf1 == 1 then 3329 else 3313) else 3257) else (if n.gcd 0xc61 == 1 then (if n.gcd 0xc89 == 1 then 3217 else 3209) else 3169)) else (if n.gcd 0x67a845e41 == 1 then (if n.gcd 0xc11 == 1 then (if n.gcd 0xc31 == 1 then 3137 else 3121) else 3089) else (if n.gcd 0xbb9 == 1 then (if n.gcd 0xbe1 == 1 then 3049 else 3041) else 3001)))))) else (if n.gcd 0x23e7b5c55f3e0818e64a5c626f7b7323eac46889e38dc0c95bb90f3cf262ded6d6fc1059d4bb999fd275db1492e1ec8e7f37c4f07ddaff09 == 1 then (if n.gcd 0x365bb627118b6c14f82005965b383930473652e575e87390f1b43b98e0479e98dd21 == 1 then (if n.gcd 0x4465894e25e8534e72b147f417076857446d1 == 1 then (if n.gcd 0x14c93deaf9478007e9 == 1 then (if n.gcd 0x52174d7d9 == 1 then (if n.gcd 0x7e4af9 == 1 then (if n.gcd 0xb89 == 1 then 2969 else 2953) else (if n.gcd 0xb29 == 1 then 2897 else 2857)) else (if n.gcd 0xad9 == 1 then (if n.gcd 0xaf1 == 1 then 2833 else 2801) else 2777)) else (if n.gcd 0x461472e29 == 1 then (if n.gcd 0xa99 == 1 then (if n.gcd 0xaa9 == 1 then 2753 else 2729) else 2713) else (if n.gcd 0xa49 == 1 then (if n.gcd 0xa61 == 1 then 2689 else 2657) else 2633))) else (if n.gcd 0x7ef92e570dc4fad51 == 1 then (if n.gcd 0x365a886e1 == 1 then (if n.gcd 0x63bef9 == 1 then (if n.gcd 0xa31 == 1 then 2617 else 2609) else (if n.gcd 0x9d9 == 1 then 2593 else 2521)) else (if n.gcd 0x971 == 1 then (if n.gcd 0x989 == 1 then 2473 else 2441) else 2417)) else (if n.gcd 0x29bd1fcb9 == 1 then (if n.gcd 0x8f9 == 1 then (if n.gcd 0x949 == 1 then 2393 else 2377) else 2297) else (if n.gcd 0x871 == 1 then (if n.gcd 0x8e1 == 1 then 2281 else 2273) else 2161)))) else (if n.gcd 0x9ab8c8ef342b39a0d818709f26bb0b01 == 1 then (if n.gcd 0x2571e916f2aff69a9 == 1 then (if n.gcd 0x20aa1f429 == 1 then (if n.gcd 0x44a491 == 1 then (if n.gcd 0x859 == 1 then 2153 else 2137) else (if n.gcd 0x841 == 1 then 2129 else 2113)) else (if n.gcd 0x7e1 == 1 then (if n.gcd 0x821 == 1 then 2089 else 2081) else 2017)) else (if n.gcd 0x16549da49 == 1 then (if n.gcd 0x761 == 1 then (if n.gcd 0x779 == 1 then 1993 else 1913) else 1889) else (if n.gcd 0x6f1 == 1 then (if n.gcd 0x709 == 1 then 1873 else 1801) else 1777))) else (if n.gcd 0x829aa55dcb8b79d1 == 1 then (if n.gcd 0xfe6b54c1 == 1 then (if n.gcd 0x6a1 == 1 then (if n.gcd 0x6b9 == 1 then 1753 else 1721) else 1697) else (if n.gcd 0x641 == 1 then (if n.gcd 0x649 == 1 then 1657 else 1609) else 1601)) else (if n.gcd 0xa3cb03e9 == 1 then (if n.gcd 0x5c9 == 1 then (if n.gcd 0x5d1 == 1 then 1553 else 1489) else 1481) else (if n.gcd 0x551 == 1 then (if n.gcd 0x581 == 1 then 1433 else 1409) else 1361))))) else (if n.gcd 0x1c0b69b67d094dd85326e82fbc2dd9741fc04c735ea9b9fdd1 == 1 then (if n.gcd 0xed9dfc26ce0fb717cd8a22e083481 == 1 then (if n.gcd 0x15aafc630d203c41 == 1 then (if n.gcd 0x67eee399 == 1 then (if n.gcd 0x1890e9 == 1 then (if n.gcd 0x511 == 1 then 1321 else 1297) else (if n.gcd 0x4e1 == 1 then 1289 else 1249)) else (if n.gcd 0x4a9 == 1 then (if n.gcd 0x4b1 == 1 then 1217 else 1201) else 1193)) else (if n.gcd 0x412b7ed1 == 1 then (if n.gcd 0x449 == 1 then (if n.gcd 0x469 == 1 then 1153 else 1129) else 1097) else (if n.gcd 0x3f1 == 1 then (if n.gcd 0x409 == 1 then 1049 else 1033) else 1009))) else (if n.gcd 0x1bfb0cbb98c2369 == 1 then (if n.gcd 0x29ceade9 == 1 then (if n.gcd 0x3a9 == 1 then (if n.gcd 0x3b9 == 1 then 977 else 953) else 937) else (if n.gcd 0x359 == 1 then (if n.gcd 0x371 == 1 then 929 else 881) else 857)) else (if n.gcd 0xfdd6c89 == 1 then (if n.gcd 0x2f9 == 1 then (if n.gcd 0x301 == 1 then 809 else 769) else 761) else (if n.gcd 0x269 == 1 then (if n.gcd 0x281 == 1 then 673 else 641) else 617)))) else (if n.gcd 0x46701a977c3e87609c6a1 == 1 then (if n.gcd 0x964f14695a601 == 1 then (if n.gcd 0x65f3fd1 == 1 then (if n.gcd 0x50279 == 1 then (if n.gcd 0x251 == 1 then 601 else 593) else (if n.gcd 0x239 == 1 then 577 else 569)) else (if n.gcd 0x1c1 == 1 then (if n.gcd 0x1c9 == 1 then 521 else 457) else 449)) else (if n.gcd 0x2382869 == 1 then (if n.gcd 0x191 == 1 then (if n.gcd 0x199 == 1 then 433 else 409) else 401) else (if n.gcd 0x139 == 1 then (if n.gcd 0x151 == 1 then 353 else 337) else 313))) else (if n.gcd 0xb8e879769 == 1 then (if n.gcd 0x5e0171 == 1 then (if n.gcd 0xf1 == 1 then (if n.gcd 0x101 == 1 then 281 else 257) else 241) else (if n.gcd 0x89 == 1 then (if n.gcd 0xc1 == 1 then 233 else 193) else 137)) else (if n.gcd 0xc6c1 == 1 then (if n.gcd 0x59 == 1 then (if n.gcd 0x61 == 1 then 113 else 97) else 89) else (if n.gcd 0x11 == 1 then (if n.gcd 0x29 == 1 then 73 else 41) else 17))))))))


private def nextFactor (n : ℕ) := if certifiedPrime n then n else splitSmall n

private def branches (b : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | f+1,n,a,t =>
    if n == 1 then (t^4+1)%a == 0 && test b t
    else
      let p := nextFactor n
      let r := liftRoot p
      n%p == 0 && (if n % (p*p) == 0 then decide (1 < p) else
        certifiedPrime p && a.gcd p == 1 && r < p^3 && (r^4+1)%p^3 == 0 &&
          (roots4 (p^3) r).all fun s =>
            merged a p t s (branches b test f (n/p) (a*p^3)))

private theorem branches_ok {b : ℕ} {test : ℕ → ℕ → Bool}
    (sound : ∀ t, b^3 ∣ t^4+1 → test b t = true → Safe b (b^3) t)
    {x y : ℤ} (G : Good b x y) (dxy : (b:ℤ)^3 ∣ x^4+y^4)
    (reg : ∀ p : ℕ, p.Prime → p ∣ b → p%8=1) (sf : Squarefree b)
    {f n a t : ℕ} (dn : n ∣ b) (ab : a*n^3=b^3) (dt : (a:ℤ) ∣ x-(t:ℤ)*y)
    (ok : branches b test f n a t = true) : False := by
  induction f generalizing n a t with
  | zero => simp [branches] at ok
  | succ f ih =>
    rw [branches] at ok
    by_cases en : n=1
    · subst n
      simp only [one_pow,mul_one] at ab
      subst a
      simp only [beq_self_eq_true,if_true,Bool.and_eq_true,beq_iff_eq] at ok
      exact sound t (Nat.dvd_of_mod_eq_zero ok.1) ok.2 x y G dt
    simp only [beq_iff_eq,en,if_false,Bool.and_eq_true] at ok
    let p := nextFactor n
    have dn' : p ∣ n := Nat.dvd_of_mod_eq_zero ok.1
    have dp := dn'.trans dn
    have nsq (hp : 1 < p) (e : n % (p*p)=0) : False := by
      have := sf p ((Nat.dvd_of_mod_eq_zero e).trans dn)
      rw [Nat.isUnit_iff] at this
      omega
    have tok := ok.2
    split at tok
    · rename_i hs
      exact nsq (by simpa using tok) (by simpa using hs)
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at tok
    obtain ⟨⟨⟨⟨pa,cp⟩,rl⟩,rr⟩,hall⟩ := tok
    have hp := certifiedPrime_ok (fun q hq dq => reg q hq (dq.trans dp)) pa
    have ph := reg p hp dp
    have dpx : (p:ℤ)^3 ∣ x^4+y^4 := (pow_dvd_pow_of_dvd (by exact_mod_cast dp : (p:ℤ) ∣ b) 3).trans dxy
    obtain ⟨s,sm,ds⟩ := otherSlope hp (by omega) rl rr G dpx
    obtain ⟨v,hv,dv⟩ := merged_sound (show Nat.Coprime a p from cp) dt ds (hall s sm)
    have ne := Nat.mul_div_cancel' dn'
    have dq : n/p ∣ n := ⟨p,by rw [mul_comm,ne]⟩
    refine ih (dq.trans dn) ?_ dv hv
    rw [mul_assoc,← mul_pow,ne,ab]

private def census (test : ℕ → ℕ → Bool) (b : ℕ) :=
  b.gcd badSmall != 1 ||
  (let p := nextFactor b
   let r := liftRoot p
   b%p == 0 && (if b%(p*p) == 0 then decide (1 < p) else
      certifiedPrime p && r < p^3 && (r^4+1)%p^3 == 0 &&
      branches b test 5 (b/p) (p^3) r))

private theorem census_ok {b k x y : ℕ} {test : ℕ → ℕ → Bool}
    (sound : ∀ t, b^3 ∣ t^4+1 → test b t = true → Safe b (b^3) t)
    (reg : ∀ p : ℕ, p.Prime → p ∣ b → p%8=1) (sf : Squarefree b)
    (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472) (hc : x.Coprime y)
    (he : x^4+y^4 = b^3*k^2) (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (ok : census test b = true) : False := by
  let p := nextFactor b
  simp only [census,no_bad reg,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at ok
  have dp : p ∣ b := Nat.dvd_of_mod_eq_zero ok.1
  have tok := ok.2
  split at tok
  · rename_i hs
    have hu := sf p (Nat.dvd_of_mod_eq_zero (show b%(p*p)=0 by simpa using hs))
    rw [Nat.isUnit_iff] at hu
    have : 1 < p := by simpa using tok
    omega
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at tok
  obtain ⟨⟨⟨pa,rl⟩,rr⟩,rest⟩ := tok
  have hp := certifiedPrime_ok (fun q hq dq => reg q hq (dq.trans dp)) pa
  have ph := reg p hp dp
  have e : (x:ℤ)^4+(y:ℤ)^4=(b:ℤ)^3*k^2 := by exact_mod_cast he
  have good : Good b x y := by
    refine ⟨by simpa using hx,by simpa using (hx.trans_le hle),
      by simpa [bound] using (hle.trans hy), by simpa [bound] using hy,
      by simpa using hc, by simpa [limit] using ht, b*k, ?_⟩
    rw [e];push_cast;ring
  have dv : (b:ℤ)^3 ∣ (x:ℤ)^4+(y:ℤ)^4 := by rw [e];exact dvd_mul_right ..
  obtain ⟨X,Y,G,H,eq⟩ := normalize_prime hp (by omega) rl rr good
    ((pow_dvd_pow_of_dvd (by exact_mod_cast dp : (p:ℤ) ∣ b) 3).trans dv)
  have ne := Nat.mul_div_cancel' dp
  have dq : b/p ∣ b := ⟨p,by rw [mul_comm,ne]⟩
  exact branches_ok sound G (eq.symm ▸ dv) reg sf dq (by rw [←mul_pow,ne])
    (by simpa only [Nat.cast_pow] using H) rest


private def compositeIndex (i : ℕ) :=
  let b := 16*i+1
  b.gcd wheel == 1 || census (fun d t => shortTest d (d^3) t) b

private theorem composite_ok {b k x y : ℕ}
    (lo : 2000000 ≤ b) (hi : b ≤ 200000000) (reg : ∀ p : ℕ, p.Prime → p ∣ b → p%8=1)
    (sf : Squarefree b) (np : ¬ b.Prime)
    (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472) (hc : x.Coprime y)
    (he : x^4+y^4 = b^3*k^2) (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (ok : (b.gcd wheel == 1 || census (fun d t => shortTest d (d^3) t) b) = true) : False := by
  have nw : b.gcd wheel ≠ 1 := by
    intro eq
    have hm := Nat.minFac_sq_le_self (by omega : 0<b) np
    have hp := Nat.minFac_prime (by omega : b ≠ 1)
    have h8 := reg _ hp (Nat.minFac_dvd b)
    have bound : b.minFac ≤ 14142 := by nlinarith
    have hh := List.all_eq_true.mp goodOK (b.minFac/8) (List.mem_range.mpr (by omega))
    rw [show 8*(b.minFac/8)+1=b.minFac by omega] at hh
    simp only [(tinyPrime_ok bound).mpr hp,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    have gw : goodSmall ∣ wheel := by decide +kernel
    exact hp.not_dvd_one (eq ▸ Nat.dvd_gcd (Nat.minFac_dvd b)
        ((Nat.dvd_of_mod_eq_zero hh.1).trans gw))
  rw [Bool.or_eq_true,beq_iff_eq] at ok
  exact census_ok (test := fun d t => shortTest d (d^3) t)
    (fun _ e => shortTest_sound (pow_pos (by omega) _) e) reg sf hx hle hy hc he ht (ok.resolve_left nw)

theorem exclude_prime {l j b k x y : ℕ} (lo : 2000000 ≤ b) (p : b.Prime) (res : b%16=1)
    (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472) (hc : x.Coprime y)
    (he : x^4+y^4 = b^3*k^2) (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (il : 16*l ≤ b) (ih : b < 16*(l+2^j)) (eval : block onIndex l j = true) : False := by
  have h := block_sound (i := b/16) eval (by omega) (by omega)
  unfold onIndex at h
  rw [show 16*(b/16)+1=b by omega] at h
  exact primeTest_sound p lo hx hle hy hc he ht h

theorem exclude_comp {l j b k x y : ℕ} (lo : 2000000 ≤ b) (hi : b ≤ 200000000)
    (reg : ∀ p : ℕ, p.Prime → p ∣ b → p%8=1) (sf : Squarefree b) (np : ¬ b.Prime) (res : b%16=1)
    (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472) (hc : x.Coprime y)
    (he : x^4+y^4 = b^3*k^2) (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (il : 16*l ≤ b) (ih : b < 16*(l+2^j)) (eval : block compositeIndex l j = true) : False := by
  have h := block_sound (i := b/16) eval (by omega) (by omega)
  unfold compositeIndex at h
  dsimp only at h
  rw [show 16*(b/16)+1=b by omega] at h
  exact composite_ok lo hi reg sf np hx hle hy hc he ht h


/-!
当模数还不足以保证唯一性时，在约化格基中筛二元四次式。
格坐标证明来自 proofs/mo-191889.R1.H2.lean。射影方向和位筛
改编自 @masmt555 的 proofs/mo-191889.R1.H1.lean。
-/
private structure Chart where
  twist : ℕ
  root : ℕ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  uBound : ℕ
  vBound : ℕ
  deriving Inhabited, DecidableEq

private def Chart.x (L : Chart) (u v : ℤ) := L.a*u + L.c*v
private def Chart.y (L : Chart) (u v : ℤ) := L.b*u + L.d*v

/-- Reduction of the two-dimensional congruence lattice. The determinant is
the modulus, so Cramer's rule gives integer coordinates. -/
private theorem coordinates (L : Chart) (x y : ℤ) (hM : 0 < (L.twist^3 : ℤ))
    (det : L.a*L.d-L.b*L.c=(L.twist:ℤ)^3)
    (ac : (L.twist:ℤ)^3 ∣ L.a-(L.root:ℤ)*L.b)
    (cc : (L.twist:ℤ)^3 ∣ L.c-(L.root:ℤ)*L.d)
    (h : (L.twist:ℤ)^3 ∣ x-(L.root:ℤ)*y)
    (hx : |x| ≤ (bound:ℤ)) (hy : |y| ≤ (bound:ℤ))
    (ub : (|L.c|+|L.d|)*(bound:ℤ) < ((L.uBound:ℤ)+1)*(L.twist:ℤ)^3)
    (vb : (|L.a|+|L.b|)*(bound:ℤ) < ((L.vBound:ℤ)+1)*(L.twist:ℤ)^3) :
    ∃ u v : ℤ, |u| ≤ (L.uBound:ℤ) ∧ |v| ≤ (L.vBound:ℤ) ∧ L.x u v=x ∧ L.y u v=y := by
  let M := (L.twist:ℤ)^3
  have udiv : M ∣ L.d*x - L.c*y := by
    have e : L.d*x-L.c*y=L.d*(x-L.root*y)-(L.c-L.root*L.d)*y := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left cc _)
  have vdiv : M ∣ L.a*y - L.b*x := by
    have e : L.a*y-L.b*x=(L.a-L.root*L.b)*y-L.b*(x-L.root*y) := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_left ac _) (dvd_mul_of_dvd_right h _)
  obtain ⟨u,hu⟩ := udiv
  obtain ⟨v,hv⟩ := vdiv
  have small (e f w X Y : ℤ) (he : e*X-f*Y=M*w)
      (hX : |X| ≤ (bound:ℤ)) (hY : |Y| ≤ (bound:ℤ)) (K : ℕ)
      (hk : (|e|+|f|)*(bound:ℤ) < ((K:ℤ)+1)*M) : |w| ≤ (K:ℤ) := by
    have le : |M*w| ≤ (|e|+|f|)*(bound:ℤ) := calc
      |M*w| = |e*X-f*Y| := congrArg abs he.symm
      _ ≤ |e*X|+|f*Y| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul,abs_mul,add_mul]; gcongr
    rw [abs_mul,abs_of_pos hM,mul_comm M] at le
    have q := (mul_lt_mul_iff_left₀ hM).mp (le.trans_lt hk)
    omega
  refine ⟨u,v,small _ _ _ _ _ hu hx hy _ (by simpa only [add_comm] using ub),
    small _ _ _ _ _ hv hy hx _ vb,?_,?_⟩
  · apply mul_left_cancel₀ (ne_of_gt hM)
    change M*(L.a*u+L.c*v)=M*x
    linear_combination -L.a*hu-L.c*hv+x*det
  · apply mul_left_cancel₀ (ne_of_gt hM)
    change M*(L.b*u+L.d*v)=M*y
    linear_combination -L.b*hu-L.d*hv+y*det

private def Region (P : ℕ → Prop) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → P j

private def width (L : Chart) := 2*L.uBound+1
private def clearPoint (L : Chart) (j : ℕ) : Prop :=
  ∀ i, i<width L → ¬Good L.twist (L.x ((i:ℤ)-L.uBound) j) (L.y ((i:ℤ)-L.uBound) j)

private def Clear (L : Chart) : Prop :=
  ∀ x y : ℤ, Good L.twist x y → (L.twist:ℤ)^3 ∣ x-(L.root:ℤ)*y → False

private def Chart.OK (L : Chart) : Prop :=
  0 < (L.twist:ℤ)^3 ∧ L.a*L.d-L.b*L.c=(L.twist:ℤ)^3 ∧
  (L.twist:ℤ)^3 ∣ L.a-(L.root:ℤ)*L.b ∧ (L.twist:ℤ)^3 ∣ L.c-(L.root:ℤ)*L.d ∧
  (|L.c|+|L.d|)*(bound:ℤ) < ((L.uBound:ℤ)+1)*(L.twist:ℤ)^3 ∧
  (|L.a|+|L.b|)*(bound:ℤ) < ((L.vBound:ℤ)+1)*(L.twist:ℤ)^3

private instance (L : Chart) : Decidable L.OK := by unfold Chart.OK; infer_instance

private theorem clear_of_scan {L : Chart} (ok : L.OK)
    (scanned : Region (clearPoint L) 0 (L.vBound+1)) : Clear L := by
  intro x y h hxy
  obtain ⟨hm,hd,ha,hc,hu,hv⟩ := ok
  have ax : |x| ≤ (bound:ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h.bx
  have ay : |y| ≤ (bound:ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast h.by'
  obtain ⟨u,v,ub,vb,ex,ey⟩ := coordinates L x y hm hd ha hc hxy ax ay hu hv
  have test (s t : ℤ) (hs : |s| ≤ (L.uBound:ℤ)) (ht : |t| ≤ (L.vBound:ℤ))
      (h0 : 0 ≤ t) (possible : Good L.twist (L.x s t) (L.y s t)) : False := by
    let i := (s+L.uBound).toNat
    let j := t.toNat
    have rangeS := abs_le.mp hs
    have rangeT := abs_le.mp ht
    have ei : (i:ℤ)-L.uBound = s := by dsimp [i]; omega
    have ej : (j:ℤ)=t := by dsimp [j]; omega
    have hi : i < 2*L.uBound+1 := by omega
    have hj : j < L.vBound+1 := by omega
    exact scanned _ (Nat.zero_le _) hj _ hi (by rw [ei,ej]; exact possible)
  have position : Good L.twist (L.x u v) (L.y u v) := by rwa [ex,ey]
  by_cases hv0 : 0 ≤ v
  · exact test u v ub vb hv0 position
  · apply test (-u) (-v) (by simpa using ub) (by simpa using vb) (by omega)
    have both := good_swap (good_neg (good_swap (good_neg position)))
    convert both using 1 <;> simp only [Chart.x,Chart.y] <;> ring

namespace Gaussian191889
private def lowMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (lowMask f n) ||| (if f n then 2^n else 0)

theorem lowMask_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n) (hf : f i=true) :
    (lowMask f n).testBit i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [lowMask,Nat.testBit_lor,Bool.or_eq_true]
    by_cases h : i=n
    · subst i; right; simp [hf]
    · left; exact ih (by omega)

/-- Repeat a binary word of width p exactly 2^e times by doubling. -/
private def tile (p bits : ℕ) : ℕ → ℕ
  | 0 => bits
  | e+1 =>
    let lo := tile p bits e
    lo ||| (lo <<< (p*2^e))

theorem tile_spec (p bits e i : ℕ) (h : i<p*2^e)
    (hb : bits.testBit (i%p)=true) : (tile p bits e).testBit i=true := by
  induction e generalizing i with
  | zero => simp only [pow_zero,mul_one] at h; simpa [tile,Nat.mod_eq_of_lt h] using hb
  | succ e ih =>
    rw [tile,Nat.testBit_lor,Bool.or_eq_true]
    by_cases hi : i < p*2^e
    · left; exact ih i hi hb
    · right
      have hbound : i<2*(p*2^e) := by simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using h
      have hmod : (i-p*2^e)%p=i%p := by
        have hh : i=(i-p*2^e)+p*2^e := by omega
        conv_rhs => rw [hh]
        simp
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ih _ (by omega) (hmod ▸ hb)⟩

/-- A window cut from a periodic mask; the width bounds the repeated bits. -/
private def squareBits (p : ℕ) : ℕ :=
  (List.range p).foldl (fun b t => b ||| 2^(t*t%p)) 0


theorem squareBits_fold (p target acc : ℕ) (ts : List ℕ)
    (h : acc.testBit target=true ∨ ∃ t∈ts, t*t%p=target) :
    (ts.foldl (fun b t => b ||| 2^(t*t%p)) acc).testBit target=true := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons a ts ih =>
    apply ih (acc ||| 2^(a*a%p))
    rw [Nat.testBit_lor,Bool.or_eq_true]
    rcases h with h|⟨t,ht,et⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp ht with rfl|hm
      · exact Or.inl (Or.inr (by simp [et]))
      · exact Or.inr ⟨t,hm,et⟩

theorem squareBits_spec {p t : ℕ} (ht : t<p) :
    (squareBits p).testBit (t*t%p)=true :=
  squareBits_fold _ _ _ _ (Or.inr ⟨t,List.mem_range.mpr ht,rfl⟩)


private theorem tile_lt (p bits : ℕ) (h : bits<2^p) (e : ℕ) :
    tile p bits e < 2^(p*2^e) := by
  induction e with
  | zero => simpa [tile] using h
  | succ e ih =>
    rw [tile,show p*2^(e+1)=p*2^e+p*2^e by ring,pow_add]
    let B := 2^(p*2^e)
    let m := tile p bits e
    change m ||| (m <<< (p*2^e)) < B*B
    rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt ih m,Nat.shiftLeft_eq]
    change m*B+m<B*B
    have ml : m+1≤B := ih
    calc m*B+m < m*B+B := by omega
         _ = (m+1)*B := by ring
         _ ≤ B*B := Nat.mul_le_mul_right _ ml

theorem tile_as_mul (p bits : ℕ) (hp : 0<p) (hb : bits<2^p) (e : ℕ) :
    tile p bits e = bits*tile p 1 e := by
  induction e with
  | zero => simp [tile]
  | succ e ih =>
    simp only [tile]
    rw [Nat.or_comm (tile p bits e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p bits hb e)]
    rw [Nat.or_comm (tile p 1 e),←Nat.shiftLeft_add_eq_or_of_lt (tile_lt p 1 (Nat.one_lt_two_pow (by omega)) e)]
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ih];ring


private abbrev Raw := ℕ × ℕ


private def baseRow (m : Raw) (v : ℕ) : ℕ :=
  (m.2 >>> (m.1*(v%m.1))) &&& ((1 <<< m.1)-1)


private structure Stripe where
  word : Raw
  factor : ℕ


private def applyStripes (v acc : ℕ) : List Stripe → ℕ
  | [] => acc
  | t::ts =>
    if acc=0 then 0 else
      applyStripes v (acc &&& (baseRow t.word v*t.factor)) ts
end Gaussian191889

namespace PrimeQuartic191889
open Gaussian191889
private structure QuarticBox where
  A : ℤ
  B : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  U : ℕ
  V : ℕ
deriving Repr

private def QuarticBox.eval (b : QuarticBox) (m n : ℤ) : ℤ :=
  b.E*((b.A*m+b.C*n)^4+(b.B*m+b.D*n)^4)

private def QuarticBox.signed (b : QuarticBox) (neg : Bool) (m n : ℤ) : ℤ :=
  if neg then -b.eval m n else b.eval m n
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889
open Gaussian191889

/-- All square computations for a nonzero row reduce to directions (t,1). -/
private def directionMask (b : QuarticBox) (neg : Bool) (p : ℕ) : ℕ :=
  let sq:=squareBits p
  lowMask (fun t=>sq.testBit ((b.signed neg t 1%(p:ℤ)).toNat)) p

private def infinityBit (b : QuarticBox) (neg : Bool) (p : ℕ) : Bool :=
  (squareBits p).testBit ((b.signed neg 1 0%(p:ℤ)).toNat)

private theorem homogeneous_mod {p : ℕ} (b : QuarticBox) (neg : Bool) {m n a c : ℤ} {d : ZMod p}
    (hm : (m:ZMod p)=d*(a:ZMod p)) (hn : (n:ZMod p)=d*(c:ZMod p)) :
    (b.signed neg m n : ZMod p)=d^4*(b.signed neg a c : ZMod p) := by
  cases neg <;> simp only [QuarticBox.signed,QuarticBox.eval,Bool.false_eq_true,if_false,if_true] <;>
    push_cast <;> rw [hm,hn] <;> ring

private theorem qr_scaled {p : ℕ} [Fact p.Prime] (b : QuarticBox) (neg : Bool)
    {m n a c z : ℤ} {d : ZMod p} (hd : d≠0) (hm : (m:ZMod p)=d*(a:ZMod p))
    (hn : (n:ZMod p)=d*(c:ZMod p)) (hz : b.signed neg m n=z^2) :
    (squareBits p).testBit ((b.signed neg a c%(p:ℤ)).toNat)=true := by
  have eq := homogeneous_mod b neg hm hn
  rw [hz] at eq
  push_cast at eq
  let u:= (z:ZMod p)/d^2
  have hw : (b.signed neg a c:ZMod p)=u^2 := by
    dsimp [u];field_simp;linear_combination -eq
  have hh : b.signed neg a c%(p:ℤ)= ((u.val*u.val:ℕ):ℤ)%(p:ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' ..).mp
    push_cast;simp [hw,pow_two]
  rw [hh,←Int.natCast_mod,Int.toNat_natCast];exact squareBits_spec (ZMod.val_lt u)

/-- Move the bit for direction t to the corresponding column in this row. -/
private def permRow (p off n ds : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => permRow p off n ds t ||| (if ds.testBit t then 1 <<< ((t*n+off)%p) else 0)

private theorem permRow_spec {p off n ds t k : ℕ} (ht : t<k) (hbit : ds.testBit t=true) :
    (permRow p off n ds k).testBit ((t*n+off)%p)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [permRow,Nat.testBit_lor,Bool.or_eq_true]
    by_cases eq : t=k
    · subst t;right;simp [hbit,Nat.shiftLeft_eq]
    · exact Or.inl (ih (by omega))

private def projRow (p offset dirs : ℕ) (inf : Bool) (n : ℕ) : ℕ :=
  if n=0 then (if inf then lowMask (fun i=>decide (i≠offset)) p else 0)
  else permRow p offset n dirs p

theorem projRow_spec {p : ℕ} (hp : p.Prime) (b : QuarticBox) (neg : Bool) {i n : ℕ} {z : ℤ}
    (hc : IsCoprime ((i:ℤ)-b.U) (n:ℤ)) (hz : b.signed neg ((i:ℤ)-b.U) n=z^2) :
    (projRow p (b.U%p) (directionMask b neg p) (infinityBit b neg p) (n%p)).testBit (i%p)=true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m : ℤ := (i:ℤ)-b.U
  by_cases hn : (n:ZMod p)=0
  · have nm : n%p=0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp hn)
    have hm : (m:ZMod p)≠0 := by
      obtain ⟨c,d,hcd⟩:=hc
      have x:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      change (c*m+d*(n:ℤ):ℤ)=1 at hcd
      have y:=congrArg (fun w : ℤ=>(w:ZMod p)) hcd
      push_cast at y
      intro e;simp [e,hn] at y
    have hi : i%p≠b.U%p := by
      intro e;apply hm;dsimp [m];push_cast;apply sub_eq_zero.mpr
      exact (ZMod.natCast_eq_natCast_iff ..).2 e
    have fin : infinityBit b neg p=true := qr_scaled b neg hm (by simp [m]) (by simp [hn]) hz
    simp only [projRow,nm,if_true,fin]
    exact lowMask_spec _ (Nat.mod_lt _ hp.pos) (by simp [hi])
  · have nm : n%p≠0 := by intro e;exact hn ((ZMod.natCast_eq_zero_iff ..).2 (Nat.dvd_of_mod_eq_zero e))
    let t : ZMod p := (m:ZMod p)/n
    have em : (m:ZMod p)=(n:ZMod p)*((t.val:ℤ):ZMod p) := by simp [t,hn,mul_div_cancel₀]
    have pass : (directionMask b neg p).testBit t.val=true := by
      apply lowMask_spec _ (ZMod.val_lt t)
      exact qr_scaled b neg hn em (by simp) hz
    have ix : (t.val*(n%p)+b.U%p)%p=i%p := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      rw [show ((n%p:ℕ):ZMod p)=n from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq n p),show ((b.U%p:ℕ):ZMod p)=b.U from (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq b.U p),ZMod.natCast_zmod_val]
      dsimp [m] at em;push_cast at em
      simpa [mul_comm] using (sub_eq_iff_eq_add.mp em).symm
    rw [projRow,if_neg nm,←ix]
    exact permRow_spec (ZMod.val_lt t) pass
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889
open Gaussian191889

private def packWords (p : ℕ) (row : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => packWords p row n ||| (row n <<< (p*n))

private theorem packWords_spec (p : ℕ) (row : ℕ→ℕ) {n i len : ℕ} (hn : n<len)
    (h : (row n).testBit i=true) : (packWords p row len).testBit (p*n+i)=true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [packWords,Nat.testBit_lor,Bool.or_eq_true]
    by_cases e : n=len
    · subst n;right;simpa [Nat.testBit_shiftLeft] using h
    · exact Or.inl (ih (by omega))

private def projectData (b : QuarticBox) (neg : Bool) (p : ℕ) : Raw :=
  let off:=b.U%p
  let dirs:=directionMask b neg p
  let inf:=infinityBit b neg p
  (p,packWords p (projRow p off dirs inf) p)

private def projectStripe (b : QuarticBox) (neg : Bool) (p : ℕ) : Stripe :=
  ⟨projectData b neg p,tile p 1 (((2*b.U+1)/p).log2+1)⟩

private theorem projectStripe_sound (b : QuarticBox) (neg : Bool) {p : ℕ} (hp : p.Prime)
    {i v : ℕ} (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ}
    (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) :
    (baseRow (projectData b neg p) v * (projectStripe b neg p).factor).testBit i=true := by
  have h:=projRow_spec hp b neg hc hz
  have packed:=packWords_spec p _ (Nat.mod_lt v hp.pos) h
  have row : (baseRow (projectData b neg p) v).testBit (i%p)=true := by
    simpa [baseRow,projectData,Nat.testBit_shiftRight,Nat.shiftLeft_eq,Nat.mod_lt i hp.pos] using packed
  have lt : baseRow (projectData b neg p) v < 2^p := by
    unfold baseRow;rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by dsimp [projectData];positivity)
  unfold projectStripe
  rw [←tile_as_mul _ _ hp.pos lt]
  apply tile_spec _ _ _ _ _ row
  have hb:=Nat.lt_log2_self (n:=(2*b.U+1)/p)
  have hu:=(Nat.div_lt_iff_lt_mul hp.pos).mp hb
  exact hi.trans_le (by simpa only [mul_comm p] using hu.le)

theorem directionFold (b : QuarticBox) (neg : Bool) {ps : List ℕ} {i v : ℕ}
    (hp : ∀ p∈ps, p.Prime) (hi : i<2*b.U+1) (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ))
    {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2) (acc : ℕ) (ha : acc.testBit i=true) :
    (applyStripes v acc (ps.map (projectStripe b neg))).testBit i=true := by
  induction ps generalizing acc with
  | nil => exact ha
  | cons p ps ih =>
    have h0 : acc≠0 := by rintro rfl;simp at ha
    simp only [List.map_cons,applyStripes,if_neg h0]
    apply ih (fun a h=>hp a (by simp [h])) _
    rw [Nat.testBit_land,Bool.and_eq_true]
    exact ⟨ha,projectStripe_sound b neg (hp p (by simp)) hi hc hz⟩
end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889
/-- Search a fixed-width binary expansion by halving the interval. -/
private def fastPeak : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth+1,w =>
      let half := 1 <<< depth
      let hi := w >>> half
      if hi = 0 then fastPeak depth w else half + fastPeak depth hi

/-- Inspect only the set bits of the surviving mask. A zero fuel value is
accepted only for an empty mask. -/
private def visitSparseAt (depth : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | fuel+1, w => if w=0 then true else
      let k := fastPeak depth w
      test k && visitSparseAt depth test fuel (w ^^^ (1 <<< k))

theorem visitSparseAt_sound {depth : ℕ} {test : ℕ → Bool} {fuel w i : ℕ}
    (hi : w.testBit i = true) (h : visitSparseAt depth test fuel w = true) : test i = true := by
  induction fuel generalizing w with
  | zero => simp [visitSparseAt] at h; simp [h] at hi
  | succ fuel ih =>
    have hn : w ≠ 0 := by rintro rfl; simp at hi
    simp only [visitSparseAt,if_neg hn,Bool.and_eq_true] at h
    by_cases e : i=fastPeak depth w
    · simpa [e] using h.1
    · apply ih (w:=w ^^^ (1 <<< fastPeak depth w)) _ h.2
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, hi, Ne.symm e]

end PrimeQuartic191889

namespace PrimeQuartic191889
open Gaussian191889
open Gaussian191889

private def scanDirections (b : QuarticBox) (ps : List ℕ) (both : Bool) (test : ℕ→ℕ→Bool) (fuel lo len : ℕ) : Bool :=
  let pos:=ps.map (projectStripe b false)
  let neg:=ps.map (projectStripe b true)
  let full:=(1 <<< (2*b.U+1))-1
  let depth:=(2*b.U+1).log2+1
  (List.range len).all fun j=>
    let v:=lo+j
    let w:=applyStripes v full pos
    let bits:=if both then w ||| applyStripes v full neg else w
    visitSparseAt depth (test v) fuel bits

theorem scanDirections_sound {b : QuarticBox} {ps : List ℕ} {both neg : Bool} {test : ℕ→ℕ→Bool}
    {fuel lo len i v : ℕ} (prime : ∀p∈ps, p.Prime) (hi : i<2*b.U+1) (hlo : lo≤v) (hhi : v<lo+len)
    (hc : IsCoprime ((i:ℤ)-b.U) (v:ℤ)) {z : ℤ} (hz : b.signed neg ((i:ℤ)-b.U) v=z^2)
    (mode : both=true ∨ neg=false) (cert : scanDirections b ps both test fuel lo len=true) : test v i=true := by
  simp only [scanDirections,List.all_eq_true] at cert
  have row:=cert (v-lo) (List.mem_range.mpr (by omega))
  rw [show lo+(v-lo)=v by omega] at row
  let full:=(1 <<< (2*b.U+1))-1
  have base:=(directionFold b neg prime hi hc hz full (by simp [full,Nat.shiftLeft_eq,hi]))
  apply visitSparseAt_sound _ row
  cases both <;> cases neg <;> simp_all [full]
end PrimeQuartic191889



open PrimeQuartic191889
private def box (L : Chart) : QuarticBox :=
  ⟨L.a,L.b,L.c,L.d,L.twist,L.uBound,L.vBound⟩

private theorem reduced_args (L : Chart) (u v : ℤ)
    (good : Good L.twist (L.x u v) (L.y u v)) :
    IsCoprime u v ∧ ∃ z : ℤ, (box L).signed false u v = z^2 := by
  constructor
  · obtain ⟨a,b,e⟩ := Int.isCoprime_iff_nat_coprime.mpr good.primitive
    refine ⟨a*L.a+b*L.b,a*L.c+b*L.d,?_⟩
    unfold Chart.x Chart.y at e
    linear_combination e
  · obtain ⟨z,ez⟩ := good.value
    refine ⟨(L.twist:ℤ)*z,?_⟩
    change (L.twist:ℤ)*(L.x u v ^ 4 + L.y u v ^ 4) = _
    rw [ez];ring

private def discard (L : Chart) (j i : ℕ) : Bool :=
  let x := (L.x ((i:ℤ)-L.uBound) j).natAbs
  let y := (L.y ((i:ℤ)-L.uBound) j).natAbs
  let s := x^4+y^4
  let w := L.twist*s
  x == 0 || y == 0 || bound < x || bound < y || x.gcd y != 1 ||
    limit ≤ s || !possibleSquare w || (Nat.sqrt w)^2 != w

private theorem discard_ok {L : Chart} {j i : ℕ} (t : discard L j i = true)
    (h : Good L.twist (L.x ((i:ℤ)-L.uBound) j) (L.y ((i:ℤ)-L.uBound) j)) : False := by
  let x := L.x ((i:ℤ)-L.uBound) j
  let y := L.y ((i:ℤ)-L.uBound) j
  obtain ⟨z,hz⟩ := h.value
  have abs4 (v : ℤ) : (v.natAbs:ℤ)^4=v^4 := by
    rw [Int.natCast_natAbs, ← abs_pow, abs_of_nonneg (by positivity)]
  have e : (x.natAbs:ℤ)^4+(y.natAbs:ℤ)^4=(L.twist:ℤ)*z^2 := by rw [abs4,abs4]; exact hz
  have en : x.natAbs^4+y.natAbs^4=L.twist*z^2 := by exact_mod_cast e
  have sq : L.twist*(x.natAbs^4+y.natAbs^4)=(L.twist*z)^2 := by rw [en];ring
  simp only [discard, Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true'] at t
  rw [testPoint h, sq, show Nat.sqrt ((L.twist*z)^2) = L.twist*z by rw [pow_two, Nat.sqrt_eq]] at t
  simp [h.px.ne',h.py.ne',not_lt.mpr h.bx,not_lt.mpr h.by',h.primitive.gcd_eq_one,
    not_le.mpr h.small] at t

private def ps (u : ℕ) : List ℕ :=
  if u < 5 then [] else if u < 12 then [2,3,5,7] else
  if u < 22 then [2,3,5,7,11,13] else if u < 42 then [2,3,5,7,11,13,17] else
  if u < 90 then [2,3,5,7,11,13,17,19,23] else
  if u < 180 then [2,3,5,7,11,13,17,19,23,29,31] else
  if u < 480 then [2,3,5,7,11,13,17,19,23,29,31,37,41,43] else
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private theorem ps_ok (u : ℕ) : ∀ p ∈ ps u, p.Prime := by
  unfold ps;split_ifs <;> decide

private def inspect (L : Chart) :=
  decide L.OK && scanDirections (box L) (ps L.uBound) false (discard L) (2*L.uBound+1) 0 (L.vBound+1)

private theorem inspect_ok (L : Chart) (ok : inspect L = true) : Safe L.twist (L.twist^3) L.root := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok
  have clear : Clear L := by
    apply clear_of_scan ok.1
    intro j jl jh i ih hg
    obtain ⟨cop,z,hz⟩ := reduced_args _ _ _ hg
    have val := scanDirections_sound (b:=box L) (neg:=false) (both:=false) (test:=discard L) (lo:=0)
      (len:=L.vBound+1) (i:=i) (v:=j) (ps_ok L.uBound) ih jl (by simpa using jh) cop hz (Or.inr rfl) ok.2
    exact discard_ok val hg
  simpa only [Safe,Clear,Nat.cast_pow] using clear

private def reduceBasis : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ × ℤ
  | 0,a,b,c,d => (a,b,c,d)
  | f+1,a,b,c,d =>
    let m := c*c+d*d
    let t := (a*c+b*d+m/2)/m
    let u := a-t*c
    let v := b-t*d
    if u*u+v*v < m then reduceBasis f c d u v else (c,d,u,v)

private def chartOf (b r : ℕ) : Chart :=
  let m := (b:ℤ)^3
  let (u,v,z,w) := reduceBasis 50 m 0 r 1
  let s := if u*w-v*z<0 then (-1:ℤ) else 1
  ⟨b,r,u,v,s*z,s*w,(z.natAbs+w.natAbs)*bound/b^3,(u.natAbs+v.natAbs)*bound/b^3⟩

private theorem in_box {b t : ℕ} (ok : inspect (chartOf b t) = true) :
    Safe b (b^3) t := inspect_ok _ ok

private def boxIndex (i : ℕ) := census (fun b r => inspect (chartOf b r)) (16*i+1)

theorem exclude_box {l j b k x y : ℕ} (reg : ∀ p : ℕ, p.Prime → p ∣ b → p%8=1)
    (sf : Squarefree b) (res : b%16=1) (hx : 0<x) (hle : x ≤ y) (hy : y ≤ 1325648472)
    (hc : x.Coprime y) (he : x^4+y^4 = b^3*k^2)
    (ht : x^4+y^4 < 3088257489493360278725196965477359217)
    (il : 16*l ≤ b) (ih : b < 16*(l+2^j)) (eval : block boxIndex l j = true) : False := by
  have h := block_sound (i := b/16) eval (by omega) (by omega)
  unfold boxIndex at h
  rw [show 16*(b/16)+1=b by omega] at h
  exact census_ok (test := fun d r => inspect (chartOf d r)) (fun _ _ => in_box)
    reg sf hx hle hy hc he ht h

def H1 : Prop := ∀ i : ℕ, 625 ≤ i → i < 125000 → boxIndex i = true

def H2 : Prop := ∀ i : ℕ, 125000 ≤ i → i < 12500000 → onIndex i = true

def H3 : Prop := ∀ i : ℕ, 125000 ≤ i → i < 12500000 → compositeIndex i = true

theorem main : H1 → H2 → H3 → OMA.R_mo_191889_R3.H3 := by
  intro boxRange primeRange compRange b blo bhi k x y sf res reg hx hxy hy hc he ht
  by_cases mid : b < 2000000
  · apply exclude_box (l:=b/16) (j:=0) reg sf res hx hxy hy hc he ht (by omega) (by omega)
    exact boxRange (b/16) (by omega) (by omega)
  by_cases pr : b.Prime
  · apply exclude_prime (l:=b/16) (j:=0) (by omega) pr res hx hxy hy hc he ht (by omega) (by omega)
    exact primeRange (b/16) (by omega) (by omega)
  apply exclude_comp (l:=b/16) (j:=0) (by omega) bhi reg sf pr res hx hxy hy hc he ht (by omega) (by omega)
  exact compRange (b/16) (by omega) (by omega)

end OMA.R_mo_191889_R3_H3_R1
