import OMAReductions.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Previous solution by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/pull/353846
-- Credit: @jmillertasirio
-- Extend to 1500..2700; x ≤ 1320, with obstruction to any smaller bound at 2023.

namespace TwinProducts

-- For numbers above b, one gcd excludes every candidate divisor ≤ b.
private def test (b n : ℕ) : Bool :=
  if n ≤ b then decide n.Prime
  else decide (2 ≤ n ∧ n < (b+1)*(b+1) ∧ n.gcd b.factorial = 1)

private theorem sound {b n : ℕ} (h : test b n = true) : n.Prime := by
  unfold test at h
  split at h
  · exact of_decide_eq_true h
  rw [decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hs hdv
  have hl := Nat.sqrt_lt.mpr h.2.1
  have hfac : d ∣ b.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hg := Nat.dvd_gcd hdv hfac
  rw [h.2.2] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

private def verify (n : ℕ) : Bool :=
  if n ≤ 1362 then test 65 n else test 1362 n

private theorem verify_sound {n : ℕ} (h : verify n = true) : n.Prime := by
  unfold verify at h
  split at h <;> exact sound h

private def valid (n x : ℕ) : Bool :=
  let y := n-x
  decide (x ≤ 1320 ∧ 0 < x ∧ 0 < y ∧ n = x + y) &&
    (verify (x-1) && (verify (x+1) && (verify (2*x*y+1))))

-- The next 11 bits give a candidate, not an assumption.
private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, i, a => valid i (a &&& 2047) && scan k (i+1) (a >>> 11)

private theorem extract {k i a : ℕ} (h : scan k i a = true) :
    ∀ j, i ≤ j → j < i + k → ∃ w, valid j w = true := by
  induction k generalizing i a with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    intro j lo hi
    rcases eq_or_ne i j with rfl | hn
    · exact ⟨_, h.1⟩
    · exact ih h.2 j (by omega) (by omega)

private def data : ℕ :=
  0x40180783303c0080101e0060902580203c00c078060b4008030090060080782400400c0480900c00c030030040780301500c168018060060541b02401e0240300200c00c0100f01e0180a80900403c0a8060040540480301e1e00301e006008018020960180481509603c01806004008048030040182280200c0080100301203c048020060d801806096054010d200600c048780060cc0480203c03c2d0030040d8030060120180100300600c0186300c00c048020120cc030150060240a8030060080785a00c054018020060180100300400c0480302a024078020120182280602a00843802006018078020c600c010360040d8078030040180100301e0080180901e03c0f0060e400c1980300c0080a81e01e0080f00f004180048020060180100f01e21c018090040240303600c0080101e00400c1200201e00c0180908a018010090040780180f06c00c0789c0060080480f02a008048090040180300300c12c0300300403c04803004018010020480083000301e03c048360060d80a80900c054078030060080300200c0540100303c00c0300302a03c0181e0060240f00601e00c0104b0f000c0300200400c0f00300603c018060040080481e00c00c1203600612c0480600403c0f003006024030060120780781e00603c03002096054030150c6018018030060080300603c00c1b0150060540780900c00803006004168048150060080185a02a0080f0030120780105a0060080f03600403c0300f0040240f0030060d8010150060080180200c03c0100306c0180100f0060080f00203c00c2280300600812009048018030020120180100200c03c018030040080f00600c054198360060080780909600c018020041140180302a0081b00600c0180181e00600c0300f0120180180600403c3000200400c0100f02a03c0100f03c0080180301e03c0a80200c0780300f00400c0f00304803c0300900c008010060120180180201218c0180201e0080100300400c0183601e00c0180208a00c0a80602a0d8018020060d8048060060080a86300c00c0480301e00c0100600603c0180300603c078060060240100203c0180300900400c1200901e0240a80200c0082d00f0060080a80f03c00c0a80306c0cc0480302a0d8018630c000c0f00f0480080188700603c0784b004018010020120080301e00600c048e700603c0100200600c0100609600c0300300412c03006066024010060040180304b01e0240100201e03c018030120240780300c018010030120080180f00c0081b00600405403003096a500f00300612c0f00300400c018020b400801815004018018150040787380600600c0780300400c018020060180100201200c0180601e0781980200400c0780600c00c01009006008030030120781200300603c0180f0040081b00601e0180100901e0540100601200c0a80301203c1200200600c0100302a0180f03602a12c0780206c00c01003004024018060040240101e0060080781e01e00c03002004018010060060080300308a0081b01500400c0100f00c00c1983600400c0a80306602407802012018078030060080780f00c00c0101501203c0101500c0d80184504803c3180600c00c0781e0063480180600400c0102400c0080a80904800c04806004018018020b4024030060041800180900403c0300206c00c0f0060960080f00900600c0101501e00c018030041680300600400c04803006018010090060180480208a054030020120240180600c00c0482400403c318020060cc0180301e12c0180600403c0a80200c168010030060080303600c0180180f10e018030060040080305a0060900100302a00c0100f00c0180301501201801806012024018060040080780300400c0100f00c0540100f00403c0f00300c0240180202a0780101500400c0480200603c0a81506c00c0100300403c018020060181b01500c00c048090060080480600403c0100f01e024120030040082580300403c0180f0060080300301e018018090040780a80600600c0481500c0081200206600c0100201e090018030060080a80300c01804803012008030360060180180201200c078020120780780300c0902d01500600c0100202a0080103601e00c318600040d80180600c008258060040080300200603c0780306c0180100601e0080300201e00c0100f00c0080100f0060080300301e00c01802006114018060040080482402a1140100900600c0181501200c1980300402403003006024010030040180180203c00c0100201e00c0480300612c0780f004

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem checked : scan 1201 1500 data = true := by decide +kernel

-- At n = 2023, the defining relation determines the remaining expression(s).
private abbrev candidate (x : ℕ) : Prop :=
  let y := 2023-x
  Nat.Prime (x-1) ∧ Nat.Prime (x+1) ∧ Nat.Prime (2*x*y+1)

-- To exclude smaller witnesses we need only a necessary test, not a primality proof.
private def sieve (z : ℕ) : Bool :=
  if z ≤ 65 then decide z.Prime
  else decide (z.gcd (if z ≤ 683 then 65 else 683).factorial = 1)

private theorem passes {z : ℕ} (hz : z.Prime) : sieve z = true := by
  unfold sieve
  split
  · exact decide_eq_true hz
  · apply decide_eq_true
    exact hz.coprime_factorial_of_lt (by split <;> omega)

private def possible (x : ℕ) : Bool :=
  let y := 2023-x
  sieve (x-1) && sieve (x+1) && sieve (2*x*y+1)

private def exclude : ℕ → Bool
  | 0 => true
  | k+1 => !possible k && exclude k

private theorem ruledOut {k z : ℕ} (h : exclude k = true) (lt : z < k) : possible z ≠ true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [exclude, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_ne z k with rfl | hn
    · simp [h.1]
    · exact ih h.2 (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private theorem sharp (x : ℕ) (lt : x < 1320) : ¬candidate x := by
  intro h
  apply ruledOut (k := 1320) (by decide +kernel) lt
  obtain ⟨h0, h1, h2⟩ := h
  simp only [possible, Bool.and_eq_true]
  exact ⟨⟨passes h0, passes h1⟩, passes h2⟩

private theorem extended (n : ℕ) (lo : 1500 ≤ n) (hi : n ≤ 2700) :
    ∃ x y : ℕ, x ≤ 1320 ∧ 0 < x ∧ 0 < y ∧ n = x + y ∧
      Nat.Prime (x-1) ∧ Nat.Prime (x+1) ∧ Nat.Prime (2*x*y+1) := by
  obtain ⟨x, h⟩ := extract checked n lo (by omega)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨bound, h0, h1, h2⟩, hp0, hp1, hp2⟩ := h
  exact ⟨x, (n-x), bound, h0, h1, h2, verify_sound hp0, verify_sound hp1, verify_sound hp2⟩

end TwinProducts

theorem OMA.solution : OMA.R_oeis_a219923_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi _
  obtain ⟨x, y, _, h0, h1, h2, hp0, hp1, hp2⟩ := TwinProducts.extended n (by omega) (by omega)
  exact ⟨x, y, h0, h1, h2, hp0, hp1, hp2⟩
