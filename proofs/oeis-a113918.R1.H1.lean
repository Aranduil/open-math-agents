import OMAReductions.R_oeis_a113918_R1

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A113918 (statement formalized by @gaudinfrederic)
-- Source: https://lefttosolve.com/p/oeis-a113918
-- This formalizes the zero-run argument in @wzwzwz9394's public note
-- 2486289 (2026-12-12) and extends both lifting cases to arbitrary words.

/-!
# Digit blocks in iterated squares

For b,s ≥ 2 and any width h, there is a bound G such that among any
G consecutive positive indices n at least one s^(2^n) has h consecutive
zero digits in base b. The digits lie strictly below the leading digit.
Neither reachability nor the extra exclusion in R1.H1 is needed.

If b is not a power of two and has a prime factor absent from s, the
same conclusion holds for any prescribed h-digit word, with G uniform
in the word. No assertion about the sizes of pieces after a split is used
or proved.

For an odd missing prime p, fix the complementary residues. Two applications
of lifting the exponent give an exact distance formula on the p-component.
This fills a whole congruence class as n traverses a bounded progression.

When only 2 is missing and b = c * 2^a with c > 1 odd, a fixed modulus
does not suffice. Vary the window position k and pack every short binary
word into one odd unit. A power of c adjusts that unit to match a stable
block of the iterated squares. Choose which part of the packed word to
use by varying n, compensating for the CRT residue and the requested word.
Finally count both choices to bound the delay.
-/

namespace ZeroBlocks

/-! ## Periodic powers and an elementary lift of congruences -/

lemma expand₂ (x z k : ℕ) :
    ∃ D : ℕ, (x+z)^(k+1) = x^(k+1) + (k+1)*x^k*z + z*z*D := by
  induction k with
  | zero => exact ⟨0,by ring⟩
  | succ k ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨(k+1)*x^k + d*(x+z),by rw [pow_succ (x+z),hd]; ring⟩

lemma gain_aux {a b m c : ℕ} (h : a ≡ b [MOD m]) (hab : a ≤ b) (hc : c ∣ m) :
    a^c ≡ b^c [MOD m*c] := by
  cases c with
  | zero => simp
  | succ k =>
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hab).mp h
    rw [show b = a + m*u by omega]
    obtain ⟨D,hD⟩ := expand₂ a (m*u) k
    rw [hD,add_assoc]
    apply (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mpr
    rw [Nat.add_sub_cancel_left]
    apply dvd_add
    · exact ⟨a^k*u, by ring⟩
    · obtain ⟨w, hw⟩ := hc
      exact ⟨w*u*u*D, by rw [hw];ring⟩

lemma gain {a b m c : ℕ} (h : a ≡ b [MOD m]) (hc : c ∣ m) (k : ℕ) :
    a^(c^k) ≡ b^(c^k) [MOD m*c^k] := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ c k,pow_mul,pow_mul,← mul_assoc]
    have hv := dvd_mul_of_dvd_left hc (c^k)
    rcases Nat.le_total (a^(c^k)) (b^(c^k)) with ht|ht
    · exact gain_aux ih ht hv
    exact (gain_aux ih.symm ht hv).symm

def Stable (a m t : ℕ) := a^t ≡ a^(t+t) [MOD m]

lemma repeat_at {a m t : ℕ} (h : Stable a m t) (n : ℕ) (hn : t ≤ n)
    (w : ℕ) : a^n ≡ a^(n+t*w) [MOD m] := by
  have aux (v : ℕ) (hv : t ≤ v) : a^v ≡ a^(v+t) [MOD m] := by
    have hh := Nat.ModEq.mul_left (a^(v-t)) h
    rwa [← pow_add,← pow_add,← add_assoc,Nat.sub_add_cancel hv] at hh
  induction w with
  | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
  | succ w ih =>
    rw [mul_add,mul_one,← add_assoc]
    exact ih.trans (aux _ (by omega))

lemma stable_multiple {a m t : ℕ} (h : Stable a m t) {d : ℕ} (hd : t ∣ d) (hpos : 0 < d) :
    Stable a m d := by
  have hl := Nat.le_of_dvd hpos hd
  obtain ⟨u,hu⟩ := hd
  have := repeat_at h d hl u
  rw [← hu] at this
  exact this

lemma stable_some {m : ℕ} (a : ℕ) (hm : 0 < m) :
    ∃ t, 0 < t ∧ Stable a m t := by
  let f : ℕ → Fin m := fun x => ⟨a^x % m,Nat.mod_lt _ hm⟩
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have aux {x y : ℕ} (hl : x < y) (hv : f x = f y) : ∃ t, 0 < t ∧ Stable a m t := by
    let d := y-x
    have hpos : 0 < d := by omega
    have hm' : a^x ≡ a^(x+d) [MOD m] := by
      rw [show x+d=y by omega]
      exact congrArg Fin.val hv
    have go (k : ℕ) : a^x ≡ a^(x+d*k) [MOD m] := by
      induction k with
      | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
      | succ k ih =>
        have t := hm'.mul_right (a^(d*k))
        rw [← pow_add, ← pow_add] at t
        rw [mul_add,mul_one,show x+(d*k+d)=x+d+d*k by omega]
        exact ih.trans t
    let t := d*(x+1)
    have ht : x < t := Nat.lt_of_lt_of_le (Nat.lt_succ_self x)
      (by simpa only [one_mul] using Nat.mul_le_mul_right (x+1) (show 1 ≤ d from hpos))
    refine ⟨t,by omega,?_⟩
    have hs := (go (x+1)).mul_left (a^(t-x))
    rw [← pow_add,← pow_add,← add_assoc,Nat.sub_add_cancel ht.le] at hs
    exact hs
  rcases Nat.lt_or_gt_of_ne hij with hl|hl
  · exact aux hl he
  exact aux hl he.symm

lemma stable_gain {a m t c : ℕ} (h : Stable a m t) (hc : c ∣ m) (k : ℕ) :
    Stable a (m*c^k) (t*c^k) := by
  have hh := gain h hc k
  rw [← pow_mul,← pow_mul,add_mul] at hh
  exact hh

lemma stable_step {a m t : ℕ} (h : Stable a m t) :
    a^t ≡ a^t * a^t [MOD m] := by
  rwa [← pow_add]

lemma converge {s t F m : ℕ} (hf : Stable s m F) (ht : Stable 2 F t) (hle : F ≤ t) :
    s^(2^t) ≡ s^(2^t * 2^t) [MOD m] := by
  have h2 := Nat.lt_two_pow_self (n := t)
  have hne : 2^t ≤ 2^t * 2^t := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hne).mp (stable_step ht)
  have := repeat_at hf (2^t) (by omega) u
  rwa [show 2^t+F*u = 2^t * 2^t by omega] at this

lemma periods {p c : ℕ} (hp : 0 < p) (hc : 0 < c) (s : ℕ) :
    ∃ T : ℕ, 0 < T ∧ Stable 2 p T ∧
      ∀ k : ℕ, let M := 2^(T*c^k); s^M ≡ s^(M*M) [MOD p*c^k] := by
  obtain ⟨f,hf,hfs⟩ := stable_some s (Nat.mul_pos hp hc)
  let F := f*c
  have hF : 0 < F := Nat.mul_pos hf hc
  have hFs : Stable s (p*c) F := stable_multiple hfs (dvd_mul_right ..) hF
  obtain ⟨t,ht,hts⟩ := stable_some 2 (Nat.mul_pos hp hF)
  let T := t*F
  have hT : 0 < T := Nat.mul_pos ht hF
  have hTs : Stable 2 (p*F) T := stable_multiple hts (dvd_mul_right ..) hT
  refine ⟨T,hT,Nat.ModEq.of_dvd (dvd_mul_right ..) hTs,?_⟩
  intro k
  have g1 := stable_gain hFs (dvd_mul_left c p) k
  have hcf : c ∣ p*F := dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have g2 := stable_gain hTs hcf k
  have g3 : Stable 2 (F*c^k) (T*c^k) :=
    Nat.ModEq.of_dvd (mul_dvd_mul_right (dvd_mul_left F p) _) g2
  have hle : F ≤ T := Nat.le_mul_of_pos_left _ ht
  exact (converge g1 g3 (Nat.mul_le_mul_right _ hle)).of_dvd
    (mul_dvd_mul_right (dvd_mul_right p c) _)

lemma freeze {s M m : ℕ} (h : s^M ≡ s^(M*M) [MOD m]) (i : ℕ) :
    s^M ≡ s^(M^(i+1)) [MOD m] := by
  induction i with
  | zero => rw [pow_one]
  | succ i ih =>
    have t := ih.pow M
    rw [← pow_mul,← pow_mul,← pow_succ] at t
    exact h.trans t

/-! ## Filling an entire congruence class by counting residues -/

lemma join_mod {S N x y : ℕ} (h : x ≡ y [MOD S]) (q : x/S ≡ y/S [MOD N]) :
    x ≡ y [MOD S*N] := by
  have hx := Nat.mod_add_div (x % (S*N)) S
  have hy := Nat.mod_add_div (y % (S*N)) S
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,h,q] at hx
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at hy
  exact hx.symm.trans hy

lemma exhaust {S N : ℕ} (hn : 0 < N) (X : ℕ → ℕ)
    (hc : ∀ i, X i ≡ X 0 [MOD S])
    (hd : ∀ i j, i < j → j < N → ¬ X i ≡ X j [MOD S*N])
    (z : ℕ) (hz : z ≡ X 0 [MOD S]) : ∃ i < N, X i ≡ z [MOD S*N] := by
  let f : Fin N → Fin N := fun i => ⟨X i.val / S % N, Nat.mod_lt _ hn⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : X i.val ≡ X j.val [MOD S*N] :=
      join_mod ((hc i).trans (hc j).symm) (congrArg Fin.val e)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact False.elim (hd _ _ lt j.isLt h)
    · exact Fin.ext eq
    exact False.elim (hd _ _ gt i.isLt h.symm)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj ⟨z/S % N,Nat.mod_lt _ hn⟩
  exact ⟨i,i.isLt,join_mod ((hc i).trans hz.symm) (congrArg Fin.val hi)⟩

lemma cover {p D v t : ℕ} [Fact p.Prime] (hD : D.Coprime p) (hvt : v ≤ t)
    (X : ℕ → ℕ) (hc : ∀ i, X i ≡ X 0 [MOD D])
    (hv : ∀ i j, i < j → X i < X j ∧
      padicValNat p (X j - X i) = v + padicValNat p (j-i))
    (z : ℕ) (hz : z ≡ X 0 [MOD D*p^v]) : ∃ i < p^(t-v), X i ≡ z [MOD D*p^t] := by
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have he : D*p^t = D*p^v * p^(t-v) := by
    rw [mul_assoc,← pow_add,Nat.add_sub_of_le hvt]
  rw [he]
  refine exhaust (by positivity) X ?_ ?_ z hz
  · intro i
    refine (Nat.modEq_and_modEq_iff_modEq_mul (hD.pow_right v)).mp ⟨hc i,?_⟩
    by_cases e : i = 0
    · rw [e]
    have ⟨h1,h2⟩ := hv 0 i (by omega)
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' h1.le,padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt h1),h2]
    exact Nat.le_add_right ..
  · intro i j hij hj heq
    rw [← he] at heq
    have ⟨h1,h2⟩ := hv i j hij
    have h3 := heq.of_dvd (dvd_mul_left (p^t) D)
    rw [Nat.modEq_iff_dvd' h1.le,padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt h1),h2] at h3
    have h4 := (padicValNat_dvd_iff_le (p := p) (n := t-v) (Nat.sub_ne_zero_of_lt hij)).mpr
      (by omega)
    have h5 := Nat.le_of_dvd (by omega) h4
    omega

/-! ## Arithmetic form of the window condition -/

/-- For each width h one can find *any* given h-digit word, including its
padding, away from the leading digit, within uniformly bounded waiting time. -/
def DenseWords (b s : ℕ) : Prop :=
  ∀ h : ℕ, ∃ G : ℕ, ∀ N w : ℕ, ∃ n k r : ℕ, N < n ∧ n ≤ N + G ∧
    h ≤ k ∧ b^k ≤ s^(2^n) ∧ r < b^(k-h) ∧
    s^(2^n) ≡ w*b^(k-h) + r [MOD b^k]

lemma distance_mod {S : ℕ} (hS : 0 < S) (x y : ℕ) :
    ∃ r < S, x + r ≡ y [MOD S] := by
  have e : x % S ≤ y % S + S := by have := Nat.mod_lt x hS; omega
  let d := y % S + S - x % S
  refine ⟨d%S,Nat.mod_lt _ hS,?_⟩
  change (x+d%S)%S = y%S
  rw [Nat.add_mod,Nat.mod_mod,Nat.add_mod_mod]
  have ex : x%S + d = y%S + S := Nat.add_sub_of_le e
  rw [ex,Nat.add_mod_right,Nat.mod_mod]

lemma room {b p c a v : ℕ} (hp : 1 < p) (ha : 1 ≤ a) (hc : 0 < c)
    (e : b = c * p^a) (h : ℕ) :
    ∃ k : ℕ, h ≤ k ∧ v ≤ a*k ∧ c^k * p^v ≤ b^(k-h) := by
  let k := h+v+b^h
  have ha' : k ≤ a*k := Nat.le_mul_of_pos_left k ha
  have hk : h ≤ k := by omega
  refine ⟨k,hk,by omega,?_⟩
  have hb : 0 < b := by
    rw [e];positivity
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^h by positivity)
  rw [Nat.pow_sub_mul_pow b hk]
  have he : b^k = c^k * p^(a*k) := by rw [e,mul_pow,pow_mul]
  rw [he,mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ p^v * p^(b^h) := Nat.mul_le_mul_left _ (Nat.lt_pow_self hp).le
    _ = p^(v+b^h) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

lemma in_window {m : ℕ} (hm : 0 < m) (N : ℕ) :
    m * (N / m) ≤ N ∧ N < m * (N / m) + m := by
  have := Nat.mod_add_div N m
  have := Nat.mod_lt N hm
  omega

lemma tower_bound {s n : ℕ} (hs : 1 < s) : n < s^(2^n) :=
  Nat.lt_two_pow_self.trans (Nat.lt_pow_self hs)

/-! ## Two uses of the lifting-the-exponent lemma -/

lemma pow_gap {x i j d r : ℕ} (e : j = i + d*r) :
    x^j - x^i = x^i * ((x^d)^r - 1) := by
  rw [e,pow_add,pow_mul,Nat.mul_sub,mul_one]

lemma odd_jump {p s d i j : ℕ} [Fact p.Prime] (ho : Odd p) (hs : 1 < s)
    (hps : p.Coprime s) (hd : 0 < d) (hone : 1 ≡ s^d [MOD p])
    (hij : i < j) (hdiv : d ∣ j-i) :
    padicValNat p (s^j - s^i) + padicValNat p d =
      padicValNat p (s^d-1) + padicValNat p (j-i) := by
  obtain ⟨r,hr⟩ := hdiv
  have hp : p.Prime := Fact.out
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
  have hsd := Nat.one_lt_pow hd.ne' hs
  have hsr := Nat.one_lt_pow hr0 hsd
  have he : j = i + d*r := by omega
  have hdivp := (Nat.modEq_iff_dvd' hsd.le).mp hone
  rw [pow_gap (x := s) he,padicValNat.mul (pow_ne_zero _ (by omega))
    (Nat.sub_ne_zero_of_lt hsr),padicValNat.eq_zero_of_not_dvd
    (hp.coprime_iff_not_dvd.mp (hps.pow_right i)),hr,padicValNat.mul hd.ne' hr0]
  have hl := padicValNat.pow_sub_pow ho hsd hdivp
    (hp.coprime_iff_not_dvd.mp (hps.pow_right d)) hr0
  rw [one_pow] at hl
  omega

lemma split_gap {M i j : ℕ} (hi : 0 < i) (hij : i < j) :
    M*(M-1) ∣ M^j - M^i := by
  have hd := Nat.pow_sub_one_dvd_pow_sub_one M (one_dvd (j-i))
  rw [pow_one] at hd
  rw [pow_gap (d := 1) (r := j-i) (by omega : j = i + 1*(j-i)),pow_one]
  exact mul_dvd_mul (by simpa only [pow_one] using Nat.pow_dvd_pow M (show 1 ≤ i from hi)) hd

lemma layered_gap {p M s D i j : ℕ} [Fact p.Prime] (ho : Odd p)
    (hM : 1 < M) (hpm : p.Coprime M) (hm : 1 ≡ M [MOD p])
    (hs : 1 < s) (hps : p.Coprime s) (he : s^M ≡ s^(M*M) [MOD p])
    (hD : 0 < D) (hpd : p.Coprime D) (hij : i < j) :
    s^(M^(D*(i+1))) < s^(M^(D*(j+1))) ∧
    padicValNat p (s^(M^(D*(j+1))) - s^(M^(D*(i+1)))) =
      padicValNat p (s^(M*(M-1)) - 1) + padicValNat p (j-i) := by
  have hp : p.Prime := Fact.out
  have h1 : D*(i+1)<D*(j+1) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hD
  have h2 := Nat.pow_lt_pow_right hM h1
  refine ⟨Nat.pow_lt_pow_right hs h2,?_⟩
  have hw : 1 ≡ s^(M*(M-1)) [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime (hps.pow_right M)
    rw [mul_one,← pow_add,show M+M*(M-1) = M*M by
      rw [Nat.mul_sub,mul_one]; have := Nat.le_mul_of_pos_right M (show 0 < M by omega);omega]
    exact he
  have hx := odd_jump ho hs hps (Nat.mul_pos (show 0 < M by omega)
    (show 0 < M-1 by omega)) hw h2 (split_gap (by positivity) h1)
  have hy := odd_jump ho hM hpm Nat.one_pos (by simpa using hm : 1 ≡ M^1 [MOD p])
    h1 (one_dvd _)
  have eq : D*(j+1)-D*(i+1) = D*(j-i) := by rw [← Nat.mul_sub];congr 1;omega
  rw [eq,padicValNat.mul hD.ne' (Nat.sub_ne_zero_of_lt hij),
    padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpd),pow_one,
    padicValNat.eq_zero_of_not_dvd hp.not_dvd_one] at hy
  rw [padicValNat.mul (by omega : M ≠ 0) (by omega : M-1 ≠ 0),
    padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hpm)] at hx
  omega

/-! ## An odd prime of the base is missing from the seed -/

/-- Freeze the complementary prime powers. The moving p-component then
visits every point of a coset with a step small enough for any h-digit word. -/
theorem odd_case {p a c s b : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 1 ≤ a)
    (hc : 0 < c) (hpc : p.Coprime c) (he : b = c * p^a)
    (hs : 1 < s) (hps : p.Coprime s) : DenseWords b s := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T,hT,hst,hall⟩ := periods hp.pos hc s
  let M := 2^T
  have hm : 1 < M := Nat.one_lt_pow hT.ne' (by decide)
  have hpm : p.Coprime M := (Nat.coprime_two_right.mpr ho).pow_right T
  have hpM : 1 ≡ M [MOD p] := by
    apply Nat.ModEq.cancel_left_of_coprime hpm
    rw [mul_one]
    exact stable_step hst
  have hsq : s^M ≡ s^(M*M) [MOD p] := by simpa [M] using hall 0
  let v := padicValNat p (s^(M*(M-1))-1)
  intro h
  obtain ⟨k,hk,hv,hw⟩ := room (v := v) hp.one_lt ha hc he h
  let D := c^k
  let m := T*D
  let L := p^(a*k-v)
  have hD : 0 < D := by unfold D;positivity
  have hpd : p.Coprime D := hpc.pow_right k
  have hm0 : 0 < m := Nat.mul_pos hT hD
  have hS : 0 < D*p^v := Nat.mul_pos hD (pow_pos hp.pos _)
  refine ⟨m*(b^k+L+1),?_⟩
  intro N w
  let R := N/m + b^k
  let X : ℕ → ℕ := fun i => s^(M^(D*(R+i+1)))
  have hx (i : ℕ) : X i = s^(2^(m*(R+i+1))) := by
    unfold X M m; rw [← pow_mul,mul_assoc]
  have hbase (i : ℕ) : s^(2^m) ≡ X i [MOD D] := by
    rw [hx,pow_mul 2 m (R+i+1)]
    exact freeze (Nat.ModEq.of_mul_left p (hall k)) _
  have hfix (i : ℕ) : X i ≡ X 0 [MOD D] := (hbase i).symm.trans (hbase 0)
  have hgap (i j : ℕ) (hij : i < j) :
      X i < X j ∧ padicValNat p (X j-X i) = v + padicValNat p (j-i) := by
    have H := layered_gap ho hm hpm hpM hs hps hsq hD hpd (Nat.add_lt_add_left hij R)
    rw [show R+j-(R+i)=j-i by omega] at H
    exact H
  obtain ⟨r,hr,hz⟩ := distance_mod hS (w*b^(k-h)) (X 0)
  obtain ⟨i,hi,hit⟩ := cover hpd.symm hv X hfix hgap (w*b^(k-h)+r) hz
  rw [hx,show D*p^(a*k) = b^k by unfold D; rw [he,mul_pow,pow_mul]] at hit
  have hl : i < L := hi
  have heq : m*(R+i+1) = m*(N/m)+m*(b^k+i+1) := by unfold R;ring
  have hwin := in_window hm0 N
  have hlow : m ≤ m*(b^k+i+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hupp := Nat.mul_le_mul_left m (show b^k+i+1 ≤ b^k+L+1 by omega)
  have hnum : b^k+i+1 ≤ m*(b^k+i+1) := Nat.le_mul_of_pos_left _ hm0
  refine ⟨m*(R+i+1),k,r,by omega,by omega,hk,?_,hr.trans_le hw,hit⟩
  exact le_trans (by omega : b^k ≤ m*(R+i+1)) (tower_bound hs).le

/-! ## Adjusting the unit at 2 and packing all binary windows -/

lemma two_gap {c : ℕ} (hc : 1 < c) (ho : ¬2 ∣ c) {d : ℕ} (hd : d ≠ 0) :
    padicValNat 2 (c^(2*d)-1) = padicValNat 2 (c^2-1) + padicValNat 2 d := by
  have h := padicValNat.pow_two_sub_one hc ho (mul_ne_zero (by decide : 2 ≠ 0) hd)
    (even_two_mul _)
  have h' := padicValNat.pow_two_sub_one hc ho (by decide : 2 ≠ 0) even_two
  rw [padicValNat.mul (by decide : 2 ≠ 0) hd] at h
  omega

lemma two_cover {c : ℕ} (hc : 1 < c) (ho : ¬2 ∣ c)
    {J u L : ℕ} (hJ : padicValNat 2 (c^2-1) ≤ J) (hu : ¬2 ∣ u)
    (hul : L ≡ u [MOD 2^(padicValNat 2 (c^2-1))]) (R : ℕ) :
    ∃ i < 2^J, c^(2*(R+i)) * u ≡ L [MOD 2^J] := by
  let v := padicValNat 2 (c^2-1)
  let X : ℕ → ℕ := fun i => c^(2*(R+i)) * u
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => hu (by simp [e]))
  have hv (i j : ℕ) (hij : i < j) :
      X i < X j ∧ padicValNat 2 (X j-X i) = v + padicValNat 2 (j-i) := by
    have hl : 2*(R+i) < 2*(R+j) := by omega
    refine ⟨Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hc hl) hu0,?_⟩
    have hx := Nat.one_lt_pow (show 2*(j-i) ≠ 0 by omega) hc
    have hn : ¬2 ∣ c^(2*(R+i)) := fun e => ho (Nat.prime_two.dvd_of_dvd_pow e)
    unfold X
    rw [← Nat.sub_mul,show 2*(R+j)=2*(R+i)+2*(j-i) by omega,pow_add,
      ← show c^(2*(R+i)) * (c^(2*(j-i))-1) =
        c^(2*(R+i))*c^(2*(j-i))-c^(2*(R+i)) by rw [Nat.mul_sub,mul_one]]
    rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.sub_ne_zero_of_lt hx))
      hu0.ne',padicValNat.mul (pow_ne_zero _ (by omega)) (Nat.sub_ne_zero_of_lt hx),
      padicValNat.eq_zero_of_not_dvd hn,padicValNat.eq_zero_of_not_dvd hu,
      two_gap hc ho (Nat.sub_ne_zero_of_lt hij),zero_add,add_zero]
  have he : 1 ≡ c^2 [MOD 2^v] :=
    (Nat.modEq_iff_dvd' (Nat.one_lt_pow (by decide : 2 ≠ 0) hc).le).mpr pow_padicValNat_dvd
  have hz : L ≡ X 0 [MOD 1*2^v] := by
    rw [one_mul]
    have := (he.pow (R+0)).mul_right u
    rw [one_pow,one_mul,← pow_mul] at this
    exact hul.trans this
  obtain ⟨i,hi,hit⟩ := cover (p := 2) (Nat.coprime_one_left 2) hJ X
    (fun _ => Nat.modEq_one) hv L hz
  rw [one_mul] at hit
  exact ⟨i,hi.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)),hit⟩

/-- Append the binary words 0, ..., B-1, each in a fresh l-bit window. -/
lemma pack (L v l B : ℕ) (hb : B ≤ 2^l) :
    ∃ u < 2^(v+B*l), L ≡ u [MOD 2^v] ∧ ∀ j < B,
      ∃ d, d+l ≤ v+B*l ∧ ∃ r < 2^d, u ≡ j*2^d+r [MOD 2^(d+l)] := by
  induction B with
  | zero =>
    refine ⟨L % 2^v,by simpa using Nat.mod_lt L (by positivity : 0 < 2^v),?_,by simp⟩
    exact (Nat.mod_mod _ _).symm
  | succ B ih =>
    obtain ⟨u,hu,he,hall⟩ := ih (by omega)
    let q := v+B*l
    let y := B*2^q+u
    have heq : v+(B+1)*l = q+l := by unfold q;ring
    have hs : y ≡ u [MOD 2^q] := by
      unfold y; rw [mul_comm]; exact Nat.ModEq.modulus_mul_add
    rw [heq]
    refine ⟨y,?_,he.trans (hs.symm.of_dvd (Nat.pow_dvd_pow _ (by unfold q;omega))),?_⟩
    · have hup := Nat.mul_le_mul_right (2^q) hb
      rw [add_mul,one_mul] at hup
      rw [pow_add,mul_comm]
      exact lt_of_lt_of_le (Nat.add_lt_add_left hu _) hup
    intro j hj
    rcases Nat.lt_or_eq_of_le (show j ≤ B by omega) with hl|rfl
    · obtain ⟨d,hd,r,hr,hx⟩ := hall j hl
      exact ⟨d,by unfold q;omega,r,hr,(hs.of_dvd (Nat.pow_dvd_pow _ hd)).trans hx⟩
    exact ⟨q,le_rfl,u,hu,Nat.ModEq.refl _⟩

/-! ## Holding a block of significant binary digits fixed under squaring -/

lemma strip {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    ∃ c, x = c*p^(padicValNat p x) ∧ 0 < c ∧ p.Coprime c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc⟩ := (pow_padicValNat_dvd (p := p) (n := x))
  refine ⟨c,hc.trans (mul_comm ..),Nat.pos_of_ne_zero (fun e => hx (by rw [hc,e,mul_zero])),?_⟩
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hh : p^(padicValNat p x+1) ∣ x := by
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ hd) (dvd_of_eq hc.symm)
  have := (padicValNat_dvd_iff_le hx).mp hh
  omega

lemma valuation_pos {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hd : p ∣ x) :
    1 ≤ padicValNat p x := by
  let : Fact p.Prime := ⟨hp⟩
  exact (padicValNat_dvd_iff_le hx).mp (by rw [pow_one]; exact hd)

lemma odd_one {s : ℕ} (hs : ¬2 ∣ s) : 1 ≡ s [MOD 2] := by
  change 1 % 2 = s % 2; omega

lemma binary_power {s : ℕ} (hs : ¬2 ∣ s) (n : ℕ) :
    1 ≡ s^(2^n) [MOD 2^(n+1)] := by
  have h := gain (odd_one hs) (dvd_refl 2) n
  rwa [one_pow,← pow_succ'] at h

lemma select_unit {s : ℕ} (hs : 1 < s) (ho : ¬2 ∣ s) (J : ℕ) :
    ∃ w L : ℕ, J+1 ≤ w ∧ ¬2 ∣ L ∧ s^(2^J) = 1+2^w*L := by
  have hh := Nat.one_lt_pow (by positivity : 2^J ≠ 0) hs
  have hn := Nat.sub_ne_zero_of_lt hh
  obtain ⟨L,he,_,hL⟩ := strip Nat.prime_two hn
  have h2 := (Nat.modEq_iff_dvd' hh.le).mp (binary_power ho J)
  refine ⟨_,L,(padicValNat_dvd_iff_le hn).mp h2,
    Nat.prime_two.coprime_iff_not_dvd.mp hL,?_⟩
  rw [mul_comm _ L,← he]; omega

lemma next_bit {j J : ℕ} (hj : J+1 ≤ j) (L : ℕ) :
    (1+2^j*L)^2 ≡ 1+2^(j+1)*L [MOD 2^(j+1+J)] := by
  have hd : 2^(j+1+J) ∣ 2^(j+j)*L^2 := dvd_mul_of_dvd_left
    (Nat.pow_dvd_pow _ (by omega)) _
  have eq : (1+2^j*L)^2 = 2^(j+j)*L^2 + (1+2^(j+1)*L) := by
    rw [pow_add,pow_succ];ring
  rw [eq]
  have := (Nat.modEq_zero_iff_dvd.mpr hd).add_right (1+2^(j+1)*L)
  rwa [zero_add] at this

lemma fixed_bits {s w J L : ℕ} (hw : J+1 ≤ w) (he : s^(2^J) = 1+2^w*L)
    (m : ℕ) : s^(2^(J+m)) ≡ 1+2^(w+m)*L [MOD 2^(w+m+J)] := by
  induction m with
  | zero => rw [add_zero,add_zero,he]
  | succ m ih =>
    have hd : 2 ∣ 2^(w+m+J) := by
      simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1 ≤ w+m+J by omega)
    have ht : (s^(2^(J+m)))^2 ≡ (1+2^(w+m)*L)^2 [MOD 2^(w+m+J)*2] := by
      rcases Nat.le_total (s^(2^(J+m))) (1+2^(w+m)*L) with h|h
      · exact gain_aux ih h hd
      exact (gain_aux ih.symm h hd).symm
    rw [← pow_succ,show w+m+J+1 = w+m+1+J by omega] at ht
    rw [← add_assoc J m 1,← add_assoc w m 1,pow_succ 2 (J+m),pow_mul]
    exact ht.trans (next_bit (by omega) L)

/-! ## Moving the block into a prescribed interval -/

/-- Use a window of the packed integer u to cancel the high l bits
of q relative to z. Only the two low remainders are left. -/
lemma target_window {A J l u : ℕ} (hA : J ≤ A) (hl : l ≤ J)
    (hall : ∀ j < 2^l, ∃ d, d+l ≤ J ∧ ∃ r < 2^d, u ≡ j*2^d+r [MOD 2^(d+l)])
    (q z : ℕ) : ∃ f r : ℕ, f ≤ A ∧ A ≤ f+J ∧ r < 2*2^(A-l) ∧
      q+2^f*u ≡ z+r [MOD 2^A] := by
  let H := 2^(A-l)
  have hH : 0 < H := by unfold H; positivity
  have hP : H*2^l = 2^A := Nat.pow_sub_mul_pow _ (by omega)
  obtain ⟨x,hx,hex⟩ := distance_mod (by positivity : 0 < 2^A) z q
  obtain ⟨j,hj,hej⟩ := distance_mod (by positivity : 0 < 2^l) (x/H) 0
  obtain ⟨d,hd,t,ht,hu⟩ := hall j hj
  let f := A-(d+l)
  have hf : f+(d+l)=A := by omega
  have hfd : 2^f * 2^d = H := by rw [← pow_add,show f+d = A-l by omega]
  have he : 2^f*u ≡ H*j+2^f*t [MOD 2^A] := by
    have h := hu.mul_left' (2^f)
    rw [← pow_add,hf,mul_add,mul_comm j,← mul_assoc,hfd] at h
    exact h
  have hj0 := hej.mul_left' H
  rw [hP,mul_zero] at hj0
  have ht' : 2^f*t < H := by
    rw [← hfd]; exact Nat.mul_lt_mul_of_pos_left ht (by positivity)
  refine ⟨f,x%H+2^f*t,by omega,by omega,?_,?_⟩
  · change x%H+2^f*t < 2*H
    have := Nat.mod_lt x hH
    omega
  have hq := hex.symm.add he
  have eq : z+x+(H*j+2^f*t) = z+(x%H+2^f*t)+H*(x/H+j) := by
    rw [mul_add]; have := Nat.div_add_mod x H; omega
  rw [eq] at hq
  have h' := hj0.add_left (z+(x%H+2^f*t))
  rw [add_zero] at h'
  exact hq.trans h'

/-- Transfer the moving binary window to a prescribed interval modulo C*2^A. -/
lemma transfer {X C A l f u r q z : ℕ} (hc : 0 < C) (hco : C.Coprime (2^A))
    (hdiv : C ∣ X) (hinv : C*q ≡ 1 [MOD 2^A])
    (hs : X ≡ 1+2^f*(C*u) [MOD 2^A]) (hr : r < 2*2^(A-l))
    (ht : q+2^f*u ≡ z/C+1+r [MOD 2^A]) :
    ∃ e < 3*C*2^(A-l), X ≡ z+e [MOD C*2^A] := by
  have hstep : X ≡ C*(z/C+1+r) [MOD C*2^A] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨?_,?_⟩
    · exact (Nat.modEq_zero_iff_dvd.mpr hdiv).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
    have he : 1+2^f*(C*u) ≡ C*(q+2^f*u) [MOD 2^A] := by
      rw [mul_add C q,mul_left_comm C]
      exact hinv.symm.add_right _
    exact hs.trans (he.trans (ht.mul_left C))
  have hm := Nat.mod_lt z hc
  have hn := Nat.div_add_mod z C
  have he : C*(z/C+1+r) = z+(C-z%C+C*r) := by
    rw [mul_add,mul_add,mul_one];omega
  rw [he] at hstep
  refine ⟨_,?_,hstep⟩
  have hh := Nat.mul_lt_mul_of_pos_left hr hc
  have hp : C ≤ C*2^(A-l) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [show C*(2*2^(A-l)) = 2*(C*2^(A-l)) by ring] at hh
  rw [mul_assoc];omega

/-! ## Bounding the waiting time in the mixed case -/

lemma time_window {a w J : ℕ} (ha : 1 ≤ a) (hw : J+1 ≤ w) (B h : ℕ) :
    ∃ G : ℕ, ∀ N : ℕ, ∃ R : ℕ, ∀ i < 2^J,
      let k := 2*(R+i)
      h ≤ k ∧ J ≤ a*k ∧ ∀ f : ℕ, f ≤ a*k → a*k ≤ f+J →
        w ≤ f ∧ N < J+(f-w) ∧ J+(f-w) ≤ N+G ∧ B*k ≤ 2^(J+(f-w)) := by
  let m := a*2
  let K := w+J+2*B+h+1
  have hm : 0 < m := by unfold m;omega
  refine ⟨J+m*(K+2^J),?_⟩
  intro N
  let R := N/m+K
  refine ⟨R,?_⟩
  intro i hi
  let y := R+i
  let k := 2*y
  have hy : w+J+2*B+h+1 ≤ y := (Nat.le_add_left K (N/m)).trans (Nat.le_add_right R i)
  have hk : h ≤ k := by unfold k;omega
  have hkm : 2*y ≤ a*k := Nat.le_mul_of_pos_left _ ha
  have he : a*k = m*(N/m)+m*(K+i) := by unfold m k y R;ring
  have hw' := in_window hm N
  have hl : m+w+J ≤ m*(K+i) := by
    have h := Nat.le_mul_of_pos_left (w+J) hm
    have t := Nat.mul_le_mul_left m (show 1+(w+J) ≤ K+i by unfold K;omega)
    rw [mul_add,mul_one] at t
    omega
  have hu := Nat.mul_le_mul_left m (show K+i ≤ K+2^J by omega)
  refine ⟨hk,show J ≤ a*k by omega,?_⟩
  intro f hf hlow
  change f ≤ a*k at hf
  change a*k ≤ f+J at hlow
  refine ⟨by omega,by omega,by omega,?_⟩
  have hN : 2*B+y ≤ J+(f-w) := by omega
  calc
    B*k = 2*B*y := by unfold k;ring
    _ ≤ 2^(2*B) * 2^y := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2^(2*B+y) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hN

lemma room_two {a b c k l h : ℕ} (hb : 1 < b) (he : b = c * 2^a)
    (hk : h ≤ k) (hl : l ≤ a*k) (hwide : 3*b^h ≤ 2^l) :
    3*c^k*2^(a*k-l) ≤ b^(k-h) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < b^h)
  have heq : b^k = c^k * 2^(a*k) := by rw [he,mul_pow,pow_mul]
  rw [Nat.pow_sub_mul_pow _ hk,heq]
  calc
    _ = c^k*2^(a*k-l)*(3*b^h) := by ring
    _ ≤ c^k*2^(a*k-l)*2^l := Nat.mul_le_mul_left _ hwide
    _ = _ := by rw [mul_assoc,Nat.pow_sub_mul_pow _ hl]

lemma large_base {b s k n : ℕ} (hs : 1 < s) (hn : b*k ≤ 2^n) :
    b^k ≤ s^(2^n) := by
  calc
    _ ≤ (s^b)^k := Nat.pow_le_pow_left (Nat.lt_pow_self hs).le _
    _ = s^(b*k) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hn

/-! ## Only the prime 2 is missing, and the base has an odd factor -/

/-- In the mixed case a power of c supplies an adjustable binary window.
Changing k by a bounded amount brings every word into reach, even though
for each *fixed* k the residues modulo b^k eventually stop changing. -/
theorem mixed_case {a b c s E : ℕ} (ha : 1 ≤ a) (hc : 1 < c) (ho : ¬2 ∣ c)
    (hb : 1 < b) (he : b = c * 2^a) (hs : 1 < s) (hso : ¬2 ∣ s)
    (hd : c ∣ s^E) : DenseWords b s := by
  intro h
  let v := padicValNat 2 (c^2-1)
  let l := 3*b^h
  let J := v+2^l*l
  have hwide : 3*b^h ≤ 2^l := Nat.lt_two_pow_self.le
  have hJ : v ≤ J := Nat.le_add_right ..
  have hl : l ≤ J := (Nat.le_mul_of_pos_left l (by positivity : 0 < 2^l)).trans
    (Nat.le_add_left ..)
  have hv : 1 ≤ v := by
    have hh := Nat.one_lt_pow (by decide : 2 ≠ 0) hc
    apply valuation_pos Nat.prime_two (Nat.sub_ne_zero_of_lt hh)
    exact (Nat.modEq_iff_dvd' hh.le).mp (odd_one (fun e => ho (Nat.prime_two.dvd_of_dvd_pow e)))
  obtain ⟨w,L,hw,hL,hbase⟩ := select_unit hs hso J
  obtain ⟨u,_,hu,hall⟩ := pack L v l (2^l) le_rfl
  have huo : ¬2 ∣ u := by
    have he2 : L ≡ u [MOD 2] := hu.of_dvd
      (by simpa only [pow_one] using Nat.pow_dvd_pow 2 hv)
    intro hdu
    exact hL (Nat.modEq_zero_iff_dvd.mp (he2.trans (Nat.modEq_zero_iff_dvd.mpr hdu)))
  obtain ⟨G,hG⟩ := time_window ha hw (b+E) h
  refine ⟨G,?_⟩
  intro N word
  obtain ⟨R,hR⟩ := hG N
  obtain ⟨i,hi,hunit⟩ := two_cover hc ho hJ huo hu R
  let k := 2*(R+i)
  let A := a*k
  let C := c^k
  let z := word*b^(k-h)
  obtain ⟨hk,hA,hf⟩ := hR i hi
  have hco : C.Coprime (2^A) := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow k A
  obtain ⟨q,_,hq⟩ := Nat.exists_mul_mod_eq_of_coprime 1 hco (by positivity)
  obtain ⟨f,r,hfa,haf,hr,hqr⟩ := target_window hA hl hall q (z/C+1)
  obtain ⟨hwf,hlo,hup,hbig⟩ := hf f hfa haf
  let n := J+(f-w)
  have hdiv : C ∣ s^(2^n) := by
    have ht := pow_dvd_pow_of_dvd hd k
    rw [← pow_mul] at ht
    exact ht.trans (Nat.pow_dvd_pow _ ((Nat.mul_le_mul_right k (Nat.le_add_left E b)).trans hbig))
  have hit : s^(2^n) ≡ 1+2^f*(C*u) [MOD 2^A] := by
    have hh := fixed_bits hw hbase (f-w)
    rw [Nat.add_sub_of_le hwf] at hh
    have hu' : 2^f*L ≡ 2^f*(C*u) [MOD 2^(f+J)] := by
      rw [pow_add]
      exact hunit.symm.mul_left' _
    exact (hh.trans (hu'.add_left 1)).of_dvd (Nat.pow_dvd_pow _ haf)
  obtain ⟨r',hr',he'⟩ := transfer (show 0 < C by unfold C;positivity) hco hdiv hq hit hr hqr
  have hbound := room_two hb he hk (hl.trans hA) hwide
  have hbk : C*2^A = b^k := by unfold C A; rw [he,mul_pow,pow_mul 2 a k]
  rw [hbk] at he'
  refine ⟨n,k,r',hlo,hup,hk,large_base hs ?_,hr'.trans_le hbound,he'⟩
  exact (Nat.mul_le_mul_right k (Nat.le_add_right b E)).trans hbig

/-! ## Turning congruences into actual digits -/

/-- An actual (least-significant first) h-digit window, strictly below the
most significant digit. Reading w in base b pads it to width h with zeros. -/
def Occurs (b x h w : ℕ) : Prop :=
  ∃ d : ℕ, d+h < (b.digits x).length ∧
    ∀ i < h, (b.digits x)[d+i]? = some (w / b^i % b)

/-- The gap bound depends on h and on the bases, but is uniform in the word. -/
def AllWords (b s : ℕ) : Prop :=
  ∀ h : ℕ, ∃ G : ℕ, ∀ N w : ℕ, w < b^h → ∃ n : ℕ, N < n ∧ n ≤ N+G ∧
    Occurs b (s^(2^n)) h w

def ZeroRuns (b s : ℕ) : Prop :=
  ∀ h : ℕ, ∃ G : ℕ, ∀ N : ℕ, ∃ n : ℕ, N < n ∧ n ≤ N+G ∧
    Occurs b (s^(2^n)) h 0

lemma actual {b x h k r w : ℕ} (hb : 1 < b) (hk : h ≤ k) (hx : b^k ≤ x)
    (hr : r < b^(k-h)) (he : x ≡ w*b^(k-h)+r [MOD b^k]) : Occurs b x h w := by
  let d := k-h
  have hd : d+h=k := Nat.sub_add_cancel hk
  have len : k < (b.digits x).length :=
    (Nat.pow_lt_pow_iff_right hb).mp (hx.trans_lt (Nat.lt_base_pow_length_digits hb))
  have hw : x/b^d ≡ w [MOD b^h] := by
    have ht : x % (b^d * b^h) = (w*b^d+r) % (b^d * b^h) := by
      rw [← pow_add,hd]; exact he
    have := congrArg (fun z => z / b^d) ht
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,mul_comm w,
      Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hr,add_zero] at this
    exact this
  refine ⟨d,by omega,?_⟩
  intro i hi
  have he' : (x/b^d)%(b^i*b) = w%(b^i*b) := by
    rw [← pow_succ]; exact hw.of_dvd (Nat.pow_dvd_pow _ hi)
  have hg := congrArg (fun z => z / b^i) he'
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul,← pow_add,← Nat.getD_digits x (d+i) hb] at hg
  have hi' : d+i < (b.digits x).length := by omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi'] at hg
  rw [List.getElem?_eq_getElem hi']
  exact congrArg some hg

lemma all_of_dense {b s : ℕ} (hb : 1 < b) (H : DenseWords b s) : AllWords b s := by
  intro h
  obtain ⟨G,hG⟩ := H h
  refine ⟨G,?_⟩
  intro N w _
  obtain ⟨n,k,r,hn,hu,hk,hx,hr,he⟩ := hG N w
  exact ⟨n,hn,hu,actual hb hk hx hr he⟩

lemma zeros_of_all {b s : ℕ} (hb : 1 < b) (H : AllWords b s) : ZeroRuns b s := by
  intro h
  obtain ⟨G,hG⟩ := H h
  exact ⟨G,fun N => hG N 0 (by positivity)⟩

lemma zeros_of_eventual {b s : ℕ} (hb : 1 < b) (hs : 1 < s)
    (H : ∀ h : ℕ, ∃ k E r : ℕ, h ≤ k ∧ r < b^(k-h) ∧
      ∀ n ≥ E, s^(2^n) ≡ r [MOD b^k]) : ZeroRuns b s := by
  intro h
  obtain ⟨k,E,r,hk,hr,he⟩ := H h
  refine ⟨E+b^k+1,?_⟩
  intro N
  let n := N+(E+b^k+1)
  refine ⟨n,by unfold n;omega,le_rfl,actual (r := r) hb hk ?_ hr ?_⟩
  · exact (show b^k ≤ n by unfold n;omega).trans (tower_bound hs).le
  rw [zero_mul,zero_add]
  exact he n (by unfold n;omega)

lemma hit {b s : ℕ} (H : ZeroRuns b s) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n)) := by
  obtain ⟨G,hG⟩ := H 1
  obtain ⟨n,hn,_,d,_,hd⟩ := hG 0
  refine ⟨n,hn,List.mem_iff_getElem?.mpr ⟨d,?_⟩⟩
  simpa using hd 0 (by decide)

/-! ## Remaining cases and main results -/

lemma absorbs {b s : ℕ} (hb : 0 < b) (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ s) :
    ∃ E : ℕ, b ∣ s^E := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases he : b = 1
    · exact ⟨0,by simp [he]⟩
    obtain ⟨p,hp,hpb⟩ := Nat.exists_prime_and_dvd he
    have hps := h p hp hpb
    obtain ⟨c,rfl⟩ := hpb
    have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
    have hl : c < p*c := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hc
    obtain ⟨E,hE⟩ := ih c hl hc (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))
    exact ⟨E+1,by rw [pow_succ'];exact mul_dvd_mul hps hE⟩

/-- If some prime of b is absent from s, and b is not a power of two,
every prescribed finite word occurs with bounded gaps in n. -/
theorem arbitrary_words {b s : ℕ} (hb : 1 < b) (hs : 1 < s)
    (hb2 : ¬ ∃ a : ℕ, b = 2^a) (hmiss : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬p ∣ s) :
    AllWords b s := by
  apply all_of_dense hb
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬p ∣ s ∧ p ≠ 2
  · obtain ⟨p,hp,hd,hn,ho⟩ := hodd
    obtain ⟨c,he,hc,hpc⟩ := strip hp (by omega : b ≠ 0)
    exact odd_case hp (hp.odd_of_ne_two ho) (valuation_pos hp (by omega) hd) hc hpc he hs
      (hp.coprime_iff_not_dvd.mpr hn)
  obtain ⟨p,hp,hd,hn⟩ := hmiss
  have he2 : p = 2 := by by_contra hh;exact hodd ⟨p,hp,hd,hn,hh⟩
  subst p
  obtain ⟨c,he,hc,hpc⟩ := strip hp (by omega : b ≠ 0)
  have hc2 : 1 < c := by
    by_contra! hle
    exact hb2 ⟨_,by rw [he,show c=1 by omega,one_mul]⟩
  have ho := hp.coprime_iff_not_dvd.mp hpc
  have ha := valuation_pos hp (by omega) hd
  have hall (q : ℕ) (hq : q.Prime) (hqc : q ∣ c) : q ∣ s := by
    have hqb : q ∣ b := by rw [he];exact dvd_mul_of_dvd_left hqc _
    by_contra hqs
    exact hodd ⟨q,hq,hqb,hqs,fun e => ho (e ▸ hqc)⟩
  obtain ⟨E,hE⟩ := absorbs hc hall
  exact mixed_case ha hc2 ho hb he hs hn hE

/-- For all b,s ≥ 2 and each h, runs of at least h actual zero digits
in the base-b expansion of s^(2^n) occur with bounded gaps in n. -/
theorem zero_runs {b s : ℕ} (hb : 1 < b) (hs : 1 < s) : ZeroRuns b s := by
  by_cases hm : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬p ∣ s
  · by_cases hb2 : ∃ a : ℕ, b = 2^a
    · obtain ⟨a,he⟩ := hb2
      obtain ⟨p,hp,hd,hps⟩ := hm
      rw [he] at hd
      have : p = 2 := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
        |>.resolve_left hp.ne_one
      subst p
      apply zeros_of_eventual hb hs
      intro h
      refine ⟨h+1,a*(h+1),1,by omega,by simpa using hb,?_⟩
      intro n hn
      rw [he,← pow_mul]
      exact (binary_power hps n).symm.of_dvd (Nat.pow_dvd_pow _ (by omega))
    exact zeros_of_all hb (arbitrary_words hb hs hb2 hm)
  have hall (p : ℕ) (hp : p.Prime) (hd : p ∣ b) : p ∣ s := by
    by_contra h;exact hm ⟨p,hp,hd,h⟩
  obtain ⟨E,hE⟩ := absorbs (by omega) hall
  apply zeros_of_eventual hb hs
  intro h
  refine ⟨h,E*h,0,le_rfl,by positivity,?_⟩
  intro n hn
  apply Nat.modEq_zero_iff_dvd.mpr
  have ht := pow_dvd_pow_of_dvd hE h
  rw [← pow_mul] at ht
  exact ht.trans (Nat.pow_dvd_pow _ (hn.trans Nat.lt_two_pow_self.le))

theorem zero_digit {b s : ℕ} (hb : 1 < b) (hs : 1 < s) :
    ∃ n : ℕ, 1 ≤ n ∧ 0 ∈ b.digits (s^(2^n)) :=
  hit (zero_runs hb hs)

end ZeroBlocks

theorem OMA.solution : OMA.R_oeis_a113918_R1.H1 := by
  intro b hb s _ hs _
  exact ZeroBlocks.zero_digit hb hs
