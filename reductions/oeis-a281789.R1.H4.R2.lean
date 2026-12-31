import OMAReductions.R_oeis_a281789_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A281789
-- Write X = n+h for the larger base, with X³-Y³ = n³-1 and Y signed.
-- With D=9u², T=27u⁴+h, we get (DY)³-Dh T³ = D(81u⁴-h⁴).
namespace OMA.R_oeis_a281789_R1_H4_R2

open OMA.S_oeis_a281789

/-- In the short interval only noncubes Dh need be tested.
Up to 5u only unpaired displacements survive. -/
def H1 : Prop := ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u : ℤ := 10*v
    ∀ h y : ℤ, 0 < |h| → |h| ≤ 3*u^2 →
      (h%3 = 0 ∧ y%9 = 1 ∨ h%9 = 8 ∧ y%3 = 0) →
      (∀ z : ℤ, z^3 ≠ 9*u^2*h) →
      (|h| ≤ 5*u → ∀ b : ℤ, b^3 + (9*u^4)^3 ≠ (9*u^4+ -h)^3 + 1) →
      y^3 + (9*u^4)^3 ≠ (9*u^4+h)^3 + 1

/-- Beyond the short interval the larger base is still bounded.
For a cube Dh impose the explicit gap estimate as well. -/
def H2 : Prop := ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u : ℤ := 10*v
    ∀ h y : ℤ, 3*u^2 < |h| → |y| ≤ 9*u^4+h → 9*u^4+h ≤ 54*u^6 →
      (h%3 = 0 ∧ y%9 = 1 ∨ h%9 = 8 ∧ y%3 = 0) →
      (∀ z : ℤ, z^3 = 9*u^2*h →
        3*z^2*(27*u^4+h)^2 ≤ 36*u^2*|81*u^4-h^4|) →
      y^3 + (9*u^4)^3 ≠ (9*u^4+h)^3 + 1

lemma gap (a b : ℤ) (hne : a ≠ b) : 3*b^2 ≤ 4*|a^3-b^3| := by
  have h : 1 ≤ |a-b| := Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hne))
  rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring, abs_mul]
  have hs : 3*b^2 ≤ 4*|a^2+a*b+b^2| := by
    nlinarith [sq_nonneg (2*a+b), le_abs_self (a^2+a*b+b^2)]
  exact hs.trans (by gcongr; exact le_mul_of_one_le_left (abs_nonneg _) h)

lemma transformed (u h y : ℤ)
    (e : y^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1) :
    (9*u^2*y)^3 - 9*u^2*h*(27*u^4+h)^3 = 9*u^2*(81*u^4-h^4) := by
  linear_combination 729*u^6*e

lemma off_center (u h y z : ℤ) (hu : 10 ≤ u)
    (e : y^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1)
    (hz : z^3 = 9*u^2*h) (hne : |h| ≠ 3*u) :
    3*z^2*(27*u^4+h)^2 ≤ 36*u^2*|81*u^4-h^4| := by
  have eq := transformed u h y e
  rw [← hz, ← mul_pow] at eq
  have hh : 9*u^2*y ≠ z*(27*u^4+h) := by
    intro he
    rw [he, sub_self, eq_comm] at eq
    have hc := (mul_eq_zero.mp eq).resolve_left (by positivity)
    apply hne
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity : 0 ≤ 3*u) (by decide : 4 ≠ 0)).mp
    rw [show |h|^4 = h^4 by simpa using (show Even 4 by decide).pow_abs h]
    linarith
  have g := gap _ _ hh
  rw [eq, abs_mul, abs_of_nonneg (show 0 ≤ 9*u^2 by positivity)] at g
  linarith

/-- An integral leading cube forces the Mahler displacements throughout
the square-root window. The estimate does not use the hypothesis at v. -/
theorem near_cube (u h y z : ℤ) (hu : 10 ≤ u) (hh : h ≠ 0)
    (hs : |h| ≤ 3*u^2) (e : y^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1)
    (hz : z^3 = 9*u^2*h) : |h| = 3*u := by
  by_contra hn
  have hg := off_center u h y z hu e hz hn
  have ha : 1 ≤ |h| := Int.add_one_le_of_lt (abs_pos.mpr hh)
  have u2 : 100 ≤ u^2 := by nlinarith
  have u4 : u^2 ≤ u^4 := by nlinarith
  have hz' : |z|^3 = 9*u^2*|h| := by
    rw [← abs_pow, hz, abs_mul, abs_of_nonneg (show 0 ≤ 9*u^2 by positivity)]
  have hzu : |z| ≤ 9*u^2 := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).le_iff_le.mp
    rw [hz', pow_succ]
    have : |h| ≤ (9*u^2)^2 := by nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left this (by positivity)) (by ring_nf; exact le_rfl)
  have hz2 : |h| ≤ z^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 9*u^2 by positivity)
    rw [← hz', pow_succ, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hzu (sq_nonneg z)]
  have ht : 24*u^4 ≤ 27*u^4+h := by linarith [neg_le_abs h]
  have lo : 1728*u^8*|h| ≤ 3*z^2*(27*u^4+h)^2 := by
    calc
      _ = 3*|h| *(24*u^4)^2 := by ring
      _ ≤ _ := by gcongr
  have he : |81*u^4-h^4| ≤ 28*u^6*|h| := by
    have t : h^4 ≤ 27*u^6*|h| := by
      calc
        _ = |h|^3 * |h| := by rw [← pow_succ, ← abs_pow, abs_of_nonneg (show 0 ≤ h^4 by positivity)]
        _ ≤ (3*u^2)^3 * |h| := by gcongr
        _ = _ := by ring
    have t' : 81*u^4 ≤ u^6*|h| := by
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ u^6 by positivity),
        mul_le_mul_of_nonneg_right u2 (show 0 ≤ u^4 by positivity)]
    exact abs_le.mpr ⟨by linarith [show 0 ≤ u^4 by positivity],
      by linarith [show 0 ≤ h^4 by positivity, show 0 ≤ u^4 by positivity]⟩
  have upper := mul_le_mul_of_nonneg_left he (show 0 ≤ 36*u^2 by positivity)
  linarith [show 0 < u^8*|h| by positivity]

lemma cube_res (x : ℤ) : x^3 ≡ (x%9)^3 [ZMOD 27] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(x/9) * (x^2 - 9*x*(x/9) + 27*(x/9)^2), ?_⟩
  rw [Int.emod_def]
  ring

lemma local_test (u h y : ℤ) (e : y^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1) :
    h%3 = 0 ∧ y%9 = 1 ∨ h%9 = 8 ∧ y%3 = 0 := by
  have he : y^3 ≡ h^3 + 1 [ZMOD 27] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(9*u^8*h+u^4*h^2), ?_⟩
    linear_combination -e
  have hr := (cube_res y).symm.trans (he.trans ((cube_res h).add_right 1))
  have small : ∀ a b : ℤ, 0 ≤ a → a ≤ 8 → 0 ≤ b → b ≤ 8 →
      b^3 ≡ a^3+1 [ZMOD 27] → (a%3=0 ∧ b=1 ∨ a=8 ∧ b%3=0) := by
    intro a b a0 a8 b0 b8
    interval_cases a <;> interval_cases b <;> decide
  have := small (h%9) (y%9) (by omega) (by omega) (by omega) (by omega) hr
  omega

lemma parity_cube (a : ℤ) : a^3 % 2 = a % 2 := by
  rw [pow_succ,sq,Int.mul_emod,Int.mul_emod a a]
  have h : a%2 = 0 ∨ a%2 = 1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

/-- Opposite displacements of size at most 5u can occur together
only at 3u. No integrality of the leading cube root is required. -/
theorem mirrored (u h a b : ℤ) (hu : 10 ≤ u) (hh : 0 < h) (hs : h ≤ 5*u)
    (ea : a^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1)
    (eb : b^3 + (9*u^4)^3 = (9*u^4+ -h)^3 + 1) : h = 3*u := by
  have ra := local_test u h a ea
  have rb := local_test u (-h) b eb
  have eq : a^3 + b^3 = 54*u^4*h^2 + 2 := by linarith
  have hp : (a+b)%2 = 0 := by
    rw [Int.add_emod, ← parity_cube a, ← parity_cube b, ← Int.add_emod, eq, show 54*u^4*h^2 = 54*(u^4*h^2) by ring]
    omega
  have pos : -b < a := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).lt_iff_lt.mp
    linarith [show 0 < u^4*h^2 by positivity]
  have ha : 243*u^8*h ≤ a^3 := by
    linarith [show 0 < u^4*h^2 by positivity, show 0 < h^3 by positivity]
  have h2 : a+b = 2 := by
    by_contra ne
    have hd : 20 ≤ a+b := by omega
    have hg : 3*a^2 ≤ 4*(a^2-a*b+b^2) := by nlinarith [sq_nonneg (a-2*b)]
    have lo := mul_le_mul hd hg (by positivity) (by omega)
    have hum : 1 ≤ u^4*h^2 := Int.add_one_le_of_lt (show 0 < u^4*h^2 by positivity)
    have ha2 : 2*a^2 ≤ 9*u^4*h^2 := by linarith
    have hi := pow_le_pow_left₀ (by positivity) ha2 3
    have low := pow_le_pow_left₀ (by positivity) ha 2
    have hh4 := pow_le_pow_left₀ hh.le hs 4
    have big := mul_le_mul_of_nonneg_left hh4 (show 0 ≤ u^12*h^2 by positivity)
    linarith [show 0 < u^16*h^2 by positivity]
  have hb : b = 2-a := by omega
  rw [hb] at eq
  have hmul : (a-1-3*u^2*h)*(a-1+3*u^2*h) = 0 := by linarith
  have aa : a = 1+3*u^2*h := by
    have ha1 : 1 ≤ a := by
      apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).le_iff_le.mp
      linarith [Int.add_one_le_of_lt (show 0 < u^8*h by positivity)]
    rcases mul_eq_zero.mp hmul with e|e
    · linarith
    · linarith [show 0 < u^2*h by positivity]
  rw [aa] at ea
  have main_eq : (27*u^6-1)*h*(h-3*u)*(h+3*u) = 0 := by linarith
  have hh6 : 1 ≤ u^6 := one_le_pow₀ (by omega)
  have nr : (27*u^6-1)*h ≠ 0 := mul_ne_zero (by linarith) hh.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp main_eq).resolve_right
    (by positivity))).resolve_left nr)

theorem main : H1 → H2 → OMA.R_oeis_a281789_R1.H4 := by
  intro h1 h2 v hv ht
  dsimp only
  intro k r hk hpar heq
  let u : ℤ := 10*v
  let x : ℤ := (k + (r : ℤ)) / 2
  let y : ℤ := x - k
  let h : ℤ := x - 9*u^4
  have hu : 10 ≤ u := by unfold u; omega
  have hu' : 10 ≤ u^2 := by nlinarith
  have xx : 2*x = (k : ℤ) + r := by unfold x; omega
  have yy : x-y = k := by unfold y; ring
  have key : (k:ℤ)*(k^2+3*(r:ℤ)^2)+4 = 4*(9*u^4)^3 := by
    unfold u
    exact_mod_cast heq
  have hxy : x^3-y^3 = (9*u^4)^3-1 := by
    have rr : (r : ℤ) = x+y := by linarith
    rw [rr, ← yy] at key
    linarith
  have e : y^3 + (9*u^4)^3 = (9*u^4+h)^3 + 1 := by
    rw [show 9*u^4+h = x by unfold h; ring]; linarith
  have bound : |y| ≤ x := abs_le.mpr (by constructor <;> omega)
  have upper : x ≤ 54*u^6 := by
    have g := gap y x (by omega)
    have hbig : 1 ≤ (9*u^4)^3 := one_le_pow₀ (by nlinarith)
    rw [← neg_sub (x^3) (y^3), abs_neg,hxy,abs_of_nonneg (by linarith)] at g
    nlinarith [show 0 ≤ 54*u^6 by positivity]
  have loc := local_test u h y e
  have win : h = 0 ∨ |h| = 3*u := by
    by_cases hh : h = 0
    · exact .inl hh
    right
    by_cases hs : |h| ≤ 3*u^2
    · by_cases hz : ∃ z : ℤ, z^3 = 9*u^2*h
      · obtain ⟨z,hz⟩ := hz
        exact near_cube u h y z hu hh hs e hz
      · exfalso
        refine h1 v hv ht h y (abs_pos.mpr hh) hs loc (not_exists.mp hz) ?_ e
        intro h5 b hb
        have habs : |h| = 3*u := by
          rcases lt_or_gt_of_ne hh with hn|hp
          · rw [abs_of_neg hn] at h5 ⊢
            exact mirrored u (-h) b y hu (by omega) (by omega) hb (by simpa using e)
          · rw [abs_of_pos hp] at h5 ⊢
            exact mirrored u h y b hu hp (by omega) e hb
        apply hz
        rw [abs_eq (by positivity : 0 ≤ 3*u)] at habs
        rcases habs with ht'|ht'
        · exact ⟨3*u, by rw [ht']; ring⟩
        · exact ⟨-3*u, by rw [ht']; ring⟩
    · have hl : 3*u^2 < |h| := by omega
      have hx : 9*u^4+h = x := by unfold h; ring
      exact (h2 v hv ht h y hl (hx.symm ▸ bound) (hx.symm ▸ upper) loc
        (fun z hz => off_center u h y z hu e hz (by nlinarith)) e).elim
  have shape : (k:ℤ)+1 = 9*u^4 ∨ (k:ℤ)+3*u+1 = 9*u^4+9*u^3 ∨
      (k:ℤ)+9*u^3+1 = 9*u^4+3*u := by
    have ex : x = 9*u^4+h := by unfold h; ring
    have inj := Odd.pow_injective (R := ℤ) (by decide : Odd 3)
    rcases win with h0|habs
    · rw [h0] at e ex
      have hy : y = 1 := inj (by change y^3 = (1:ℤ)^3; linarith)
      left; linarith
    rw [abs_eq (by positivity : 0 ≤ 3*u)] at habs
    rcases habs with hp|hm
    · rw [hp] at e ex
      have hy : y = 9*u^3+1 := inj (by change y^3 = (9*u^3+1)^3; linarith)
      right; right; linarith
    · rw [hm] at e ex
      have hy : y = 1-9*u^3 := inj (by change y^3 = (1-9*u^3)^3; linarith)
      right; left; linarith
  unfold u at shape
  exact_mod_cast shape

end OMA.R_oeis_a281789_R1_H4_R2
