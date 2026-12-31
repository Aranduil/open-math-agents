import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Odd-pair blocks and bounded path tests for A351871

Reduction oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H1.R2
of step oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H1.

Credit: @er3s56. The parent reduction is by @LiamQuatrevaux.

Look only at adjacent odd slopes a,b, with determinant w. The even letter
m divides a+b and w. Write c = (a+b)/m and q = w/m. If c is odd the next
state is (b,c,mb-q). If c is even exactly two unit letters intervene and
the next state is (b+c,b+2c,(m+1)b-q). The next determinant is even,
so q+c is odd. The two forbidden zero determinants inside a long block
are also checked.

The finite image of the circular word has both a successor and a
predecessor at every vertex. It avoids equal coordinates by a contraction
of |3w-4| at (1,1). The maximum second coordinate M occurs just after a
long block. Its determinant is divisible by four. With B = 2M(M-1), all
determinants lie strictly between 0 and B in the positive case. If the
minimum is -T then 3T+8 ≤ 2B and every determinant is at most B+T/2.

The kernel checks the small peak cases through M = 13. The remaining
tests start at a peak or a negative minimum. They involve no unknown
period, coefficient word, or slope sequence. A sweep retains states
admitting one more step. The depth cap 4M^4 is generous since each strip
contains fewer than 4M² integer values at each of at most M² slope pairs.
Only the implication from a hypothetical cycle to arbitrarily long
surviving paths is needed in the proof below.
-/

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H1_R2

private lemma wrapNext (P : ℕ) (hp : 4 ≤ P) (u : ℕ → ℕ)
    (h₀ : u P = u 0) (h₁ : u (P+1) = u 1) (i : ℕ) :
    u ((i+1) % P) = u (i%P+1) ∧ u ((i+2) % P) = u (i%P+2) := by
  have h : i % P < P := Nat.mod_lt i (by omega)
  have wrap (k : ℕ) (hk : k ≤ P+1) : u (k%P) = u k := by
    by_cases hlt : k < P
    · rw [Nat.mod_eq_of_lt hlt]
    have hor : k = P ∨ k = P+1 := by omega
    rcases hor with rfl | rfl
    · rw [Nat.mod_self, h₀]
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < P), h₁]
  rw [← Nat.mod_add_mod i P 1, ← Nat.mod_add_mod i P 2]
  exact ⟨wrap _ (by omega), wrap _ (by omega)⟩

private lemma evenDet {m b : ℕ} {w v : ℤ}
    (hm : 2 ∣ m) (h : w + (m : ℤ) * v = (m : ℤ)^2 * b) : w % 2 = 0 := by
  obtain ⟨j, rfl⟩ := hm
  have ht : w = 2 * (j * ((2 : ℤ) * j * b - v)) := by
    push_cast at h
    linear_combination h
  omega

private lemma unitAt {u g : ℕ → ℕ}
    (par : ∀ i, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (unit : ∀ i, 2 ∣ g i ∨ g i = 1)
    (i : ℕ) (h : u i % 2 = 0 ∨ u (i+1) % 2 = 0) : g i = 1 := by
  apply (unit i).resolve_left
  rw [par]
  omega

private lemma oddQuot {m b c : ℕ} {w t v : ℤ}
    (hm : 2 ∣ m)
    (h : w + (m : ℤ) * t = (m : ℤ)^2 * b)
    (hv : v % 2 = 0)
    (he : (c % 2 = 1 ∧ v = t) ∨ (c % 2 = 0 ∧ v = t + b)) (hb : b % 2 = 1) :
    ∃ q : ℤ, w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧ t = (m : ℤ) * b - q := by
  have hpar : (m : ℤ) * b % 2 = 0 := by
    obtain ⟨j, rfl⟩ := hm
    push_cast
    rw [mul_assoc]
    omega
  refine ⟨(m : ℤ) * b - t, ?_, ?_, by ring⟩
  · linear_combination h
  · omega

/-- Compress an even letter with its forced run of unit letters. -/
private lemma advance (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (pos : ∀ i, 0 < u i)
    (step : ∀ i, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ) * z (i+1) = (g i : ℤ)^2 * u (i+1))
    (par : ∀ i, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (unit : ∀ i, 2 ∣ g i ∨ g i = 1)
    (i : ℕ) (hi : 2 ∣ g i) :
    let a := u i
    let b := u (i+1)
    let w := z i
    let j := if u (i+2) % 2 = 1 then i+1 else i+3
    let x := u j
    let y := u (j+1)
    let v := z j
    2 ∣ g j ∧ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)) := by
  dsimp only
  obtain ⟨hm, _, hc, _, hw⟩ := step i
  have hm2 : 2 ≤ g i := Nat.le_of_dvd hm hi
  have hb := ((par i).mp hi).2
  split_ifs with hd
  · have hj := (par (i+1)).mpr ⟨hb, hd⟩
    have hv := evenDet hj (step _).2.2.2.2
    obtain ⟨q, hq, hpar, he⟩ := oddQuot hi hw hv (Or.inl ⟨hd, rfl⟩) hb
    exact ⟨hj, g i, u (i+2), q, hm2, hi, pos _, hc, hq, hpar, Or.inl ⟨hd, rfl, rfl, he⟩⟩
  · have hc0 : u (i+2) % 2 = 0 := by omega
    have h₁ := unitAt par unit (i+1) (Or.inr hc0)
    have h₂ := unitAt par unit (i+2) (Or.inl hc0)
    obtain ⟨_, _, hx, hn₁, hz₁⟩ := step (i+1)
    obtain ⟨_, _, hy, hn₂, hz₂⟩ := step (i+2)
    simp only [h₁, h₂, one_mul, Nat.cast_one, one_pow, Nat.add_assoc,
      Nat.reduceAdd] at hx hy hz₁ hz₂
    have hy' : u (i+4) = u (i+1) + 2 * u (i+2) := by omega
    have hj : 2 ∣ g (i+3) := (par _).mpr
      ⟨by omega, show u (i+4) % 2 = 1 by omega⟩
    have hv := evenDet hj (step _).2.2.2.2
    have hsum : z (i+3) = z (i+1) + u (i+1) := by omega
    obtain ⟨q, hq, hpar, he⟩ := oddQuot hi hw hv (Or.inr ⟨hc0, hsum⟩) hb
    refine ⟨hj, g i, u (i+2), q, hm2, hi, pos _, hc, hq, hpar,
      Or.inr ⟨hc0, hx, hy', ?_, ?_, ?_⟩⟩
    · rw [hsum, he]
      ring
    · exact he ▸ hn₁
    · omega

/-- Every odd-pair index has a predecessor one or three steps back. -/
private lemma previous (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (step : ∀ i, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ) * z (i+1) = (g i : ℤ)^2 * u (i+1))
    (par : ∀ i, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (unit : ∀ i, 2 ∣ g i ∨ g i = 1)
    (i : ℕ) (hi : 2 ∣ g (i+3)) :
    ∃ j, 2 ∣ g j ∧ (if u (j+2) % 2 = 1 then j+1 else j+3) = i+3 := by
  have ho : u (i+3) % 2 = 1 := ((par _).mp hi).1
  by_cases hc : u (i+2) % 2 = 1
  · refine ⟨i+2, (par _).mpr ⟨hc, ho⟩, ?_⟩
    rw [if_pos (show u (i+2+2) % 2 = 1 from ((par _).mp hi).2)]
  · have hc0 : u (i+2) % 2 = 0 := by omega
    have h₁ := unitAt par unit (i+1) (Or.inr hc0)
    have h := (step (i+1)).2.2.1
    rw [h₁, one_mul] at h
    change u (i+3) = u (i+1) + u (i+2) at h
    have hb : u (i+1) % 2 = 1 := by omega
    refine ⟨i, ?_, if_neg hc⟩
    rcases unit i with h₂ | h₂
    · exact h₂
    · have ht := (step i).2.2.1
      rw [h₂, one_mul] at ht
      exact (par i).mpr ⟨by omega, hb⟩

/-- Image of a periodic orbit under compression, retaining both directions. -/
private lemma orbit (u g : ℕ → ℕ) (z : ℕ → ℤ)
    (pos : ∀ i, 0 < u i)
    (step : ∀ i, 0 < g i ∧ (u i).Coprime (u (i+1)) ∧
      g i * u (i+2) = u i + u (i+1) ∧ z i ≠ 0 ∧
      z i + (g i : ℤ) * z (i+1) = (g i : ℤ)^2 * u (i+1))
    (par : ∀ i, 2 ∣ g i ↔ (u i % 2 = 1 ∧ u (i+1) % 2 = 1))
    (unit : ∀ i, 2 ∣ g i ∨ g i = 1)
    (P : ℕ) (hp : 4 ≤ P)
    (per : ∀ n, u (n+P) = u n ∧ g (n+P) = g n ∧ z (n+P) = z n)
    (big : ∃ i, 2 ∣ g i)
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c))) :
    ∃ S : Finset (ℕ × ℕ × ℤ), S.Nonempty ∧
    (∀ a b w, (a, b, w) ∈ S → 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
        a.Coprime b ∧ w ≠ 0 ∧ w % 2 = 0) ∧
    (∀ a b w, (a, b, w) ∈ S → ∃ x y v, (x, y, v) ∈ S ∧ E a b w x y v) ∧
    (∀ x y v, (x, y, v) ∈ S → ∃ a b w, (a, b, w) ∈ S ∧ E a b w x y v) := by
  let f (i : ℕ) := (u i, u (i+1), z i)
  let S := ((Finset.range P).filter (fun i => 2 ∣ g i)).image f
  have periodic (n : ℕ) : f (n+P) = f n := by
    simp only [f, (per n).1, (per n).2.2, show n+P+1 = n+1+P by omega, (per (n+1)).1]
  have mem (i : ℕ) (hi : 2 ∣ g i) : f i ∈ S := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases he : i < P
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he, hi⟩, rfl⟩
      · have eq : i-P+P = i := by omega
        have h' := (per (i-P)).2.1
        have w' := periodic (i-P)
        rw [eq] at h' w'
        rw [w']
        exact ih _ (by omega) (h' ▸ hi)
  have get (a b : ℕ) (w : ℤ) (hs : (a,b,w) ∈ S) :
      ∃ i, 2 ∣ g i ∧ u i = a ∧ u (i+1) = b ∧ z i = w := by
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hs
    exact ⟨i, (Finset.mem_filter.mp hi).2, by simpa only [f, Prod.mk.injEq] using he⟩
  obtain ⟨i, hi⟩ := big
  refine ⟨S, ⟨_, mem i hi⟩, ?_, ?_, ?_⟩
  · intro a b w hm
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := get _ _ _ hm
    obtain ⟨ha, hb⟩ := (par j).mp hj
    obtain ⟨_, hc, _, hw, hv⟩ := step j
    exact ⟨pos _, pos _, ha, hb, hc, hw, evenDet hj hv⟩
  · intro a b w hm
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := get _ _ _ hm
    obtain ⟨hk, he⟩ := advance u g z pos step par unit j hj
    exact ⟨_, _, _, mem _ hk, (edge _ _ _ _ _ _).mpr he⟩
  · intro x y v hm
    obtain ⟨j, hj, rfl, rfl, rfl⟩ := get _ _ _ hm
    let k := j+P-3
    have hk : k+3 = j+P := by unfold k; omega
    have hk' : 2 ∣ g (k+3) := by rw [hk, (per j).2.1]; exact hj
    obtain ⟨t, ht, hjump⟩ := previous u g z step par unit k hk'
    obtain ⟨_, he⟩ := advance u g z pos step par unit t ht
    rw [hjump, hk, (per j).1, (per j).2.2,
      show j+P+1 = j+1+P by omega, (per (j+1)).1] at he
    exact ⟨_, _, _, mem _ ht, (edge _ _ _ _ _ _).mpr he⟩

/-- The only coprime diagonal pair contracts towards a nonintegral fixed point. -/
private lemma distinct (S : Finset (ℕ × ℕ × ℤ))
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (nodes : ∀ a b w, (a, b, w) ∈ S → 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
        a.Coprime b ∧ w ≠ 0 ∧ w % 2 = 0)
    (out : ∀ a b w, (a, b, w) ∈ S → ∃ x y v, (x, y, v) ∈ S ∧ E a b w x y v) :
    ∀ a b w, (a, b, w) ∈ S → a ≠ b := by
  intro a b w hs he
  subst b
  have h₁ : a = 1 := (Nat.coprime_self a).mp (nodes _ _ _ hs).2.2.2.2.1
  subst a
  let T := S.filter fun s => s.1 = 1 ∧ s.2.1 = 1
  have ht : (1,1,w) ∈ T := Finset.mem_filter.mpr ⟨hs, rfl, rfl⟩
  obtain ⟨⟨l,r,w₀⟩, hmem, best⟩ := Finset.exists_min_image T
    (fun s => |3 * s.2.2 - 4|) ⟨_, ht⟩
  obtain ⟨h₀, hl, hr⟩ := Finset.mem_filter.mp hmem
  change l = 1 at hl
  change r = 1 at hr
  subst l r
  obtain ⟨x, y, v, hm, he⟩ := out 1 1 w₀ h₀
  obtain ⟨m, c, q, h₂, _, hc, hmc, hw, _, he⟩ := (edge _ _ _ _ _ _).mp he
  have hm2 : m = 2 := by nlinarith
  subst m
  have hc1 : c = 1 := by omega
  subst c
  rcases he with ⟨_, rfl, rfl, hv⟩ | he
  · have h := best (1,1,v) (Finset.mem_filter.mpr ⟨hm, rfl, rfl⟩)
    change |3 * w₀ - 4| ≤ |3 * v - 4| at h
    norm_num at hw hv
    rw [abs_le] at h
    rcases le_total 0 (3*v-4) with h' | h'
    · rw [abs_of_nonneg h'] at h
      omega
    · rw [abs_of_nonpos h'] at h
      omega
  · exact absurd he.1 (by decide)

/-- The largest second slope must be attained immediately after a long block. -/
private lemma peak (S : Finset (ℕ × ℕ × ℤ)) (ne : S.Nonempty)
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (nodes : ∀ a b w, (a, b, w) ∈ S → 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
        a.Coprime b ∧ w ≠ 0 ∧ w % 2 = 0)
    (distinct : ∀ a b w, (a, b, w) ∈ S → a ≠ b)
    (inc : ∀ x y v, (x, y, v) ∈ S → ∃ a b w, (a, b, w) ∈ S ∧ E a b w x y v) :
    ∃ M : ℕ, 5 ≤ M ∧ M % 2 = 1 ∧ (∀ a b w, (a, b, w) ∈ S → a ≤ M ∧ b ≤ M) ∧
    ∃ a b w c m q v, (a, b, w) ∈ S ∧ (b+c, M, v) ∈ S ∧
      2 ≤ c ∧ c % 2 = 0 ∧ b+2*c = M ∧ 2 ≤ m ∧ 2 ∣ m ∧ m*c = a+b ∧
      w = (m : ℤ) * q ∧ q % 2 = 1 ∧ v = (m + 1 : ℤ)*b - q := by
  obtain ⟨⟨x, M, v⟩, hmem, top⟩ := Finset.exists_max_image S
    (fun s => s.2.1) ne
  have upper (a b : ℕ) (w : ℤ) (hs : (a, b, w) ∈ S) : b ≤ M := top _ hs
  have box : ∀ a b w, (a, b, w) ∈ S → a ≤ M ∧ b ≤ M := by
    intro l r t ht
    refine ⟨?_, upper _ _ _ ht⟩
    obtain ⟨a, b, w, hw, h⟩ := inc l r t ht
    obtain ⟨_, _, _, _, _, _, _, _, _, he⟩ := (edge _ _ _ _ _ _).mp h
    rcases he with ⟨_, rfl, _, _⟩ | ⟨_, hl, hr, _⟩
    · exact upper _ _ _ hw
    · have := upper _ _ _ ht
      omega
  obtain ⟨a, b, w, hw, he⟩ := inc x M v hmem
  obtain ⟨m, c, q, h₂, hd, hc, hmc, hq, hpar, he⟩ := (edge _ _ _ _ _ _).mp he
  obtain ⟨ha, hb⟩ := box _ _ _ hw
  have hne := distinct _ _ _ hw
  have hp := (nodes _ _ _ hw).2.1
  rcases he with ⟨_, _, hcM, _⟩ | ⟨hc0, rfl, hM, hv, _⟩
  · have : 2 * c ≤ a + b := by rw [← hmc]; exact Nat.mul_le_mul_right c h₂
    omega
  · have odd := (nodes _ _ _ hmem).2.2.2.1
    exact ⟨M, by omega, odd, box, a, b, w, c, m, q, v, hw, hmem,
      by omega, hc0, hM.symm, h₂, hd, hmc, hq, by omega, hv⟩

/-- The affine constant on an incoming edge is at most 2M(M-1). -/
private lemma incomingBound (S : Finset (ℕ × ℕ × ℤ)) (M : ℕ)
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (nodes : ∀ a b w, (a, b, w) ∈ S → 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
        a.Coprime b ∧ w ≠ 0 ∧ w % 2 = 0)
    (distinct : ∀ a b w, (a, b, w) ∈ S → a ≠ b)
    (box : ∀ a b w, (a, b, w) ∈ S → a ≤ M ∧ b ≤ M)
    (inc : ∀ x y v, (x, y, v) ∈ S → ∃ a b w, (a, b, w) ∈ S ∧ E a b w x y v) :
    let B := (2 * ((M : ℤ) - 1) * M)
    ∀ x y v, (x, y, v) ∈ S →
      ∃ (a b : ℕ) (w m k q : ℤ), (a, b, w) ∈ S ∧
        2 ≤ m ∧ w = m*q ∧ m*b ≤ k ∧ 2 ≤ k ∧ k ≤ B ∧ v = k-q := by
  intro B x y v hx
  obtain ⟨a, b, w, hw, he⟩ := inc _ _ _ hx
  obtain ⟨m, c, q, h₂, _, hc, hmc, hq, _, he⟩ := (edge _ _ _ _ _ _).mp he
  obtain ⟨ha, hb⟩ := box _ _ _ hw
  have hne := distinct _ _ _ hw
  obtain ⟨_, hp, ha', hb', _⟩ := nodes _ _ _ hw
  have hsum : a+b ≤ 2*(M-1) := by omega
  have bounds (t : ℕ) (lo : m ≤ t) (hi : t ≤ a+b) :
      (m : ℤ)*b ≤ (t : ℤ)*b ∧ (2 : ℤ) ≤ (t : ℤ)*b ∧ (t : ℤ)*b ≤ B := by
    refine ⟨by exact_mod_cast Nat.mul_le_mul_right b lo, ?_, ?_⟩
    · have : 2 ≤ t*b := by nlinarith
      exact_mod_cast this
    · have : (t : ℤ) ≤ 2*((M : ℤ)-1) := by omega
      exact mul_le_mul this (by exact_mod_cast hb) (by positivity) (by omega)
  rcases he with ⟨_, _, _, hv⟩ | ⟨h₀, _, _, hv, _⟩
  · obtain ⟨ht, hl, hu⟩ := bounds m le_rfl (by nlinarith)
    exact ⟨a, b, w, m, (m : ℤ)*b, q, hw, by omega, hq, ht, hl, hu, hv⟩
  · have hc2 : 2 ≤ c := by omega
    obtain ⟨ht, hl, hu⟩ := bounds (m+1) (by omega) (by nlinarith)
    exact ⟨a, b, w, m, ((m+1 : ℕ) : ℤ)*b, q, hw, by omega, hq, ht, hl, hu,
      by push_cast; exact hv⟩

/-- A negative minimum forces a large positive predecessor. -/
private lemma signs (S : Finset (ℕ × ℕ × ℤ)) (ne : S.Nonempty)
    (B : ℤ)
    (nodes : ∀ a b w, (a, b, w) ∈ S → 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
        a.Coprime b ∧ w ≠ 0 ∧ w % 2 = 0)
    (pre : ∀ x y v, (x, y, v) ∈ S →
      ∃ (a b : ℕ) (w m k q : ℤ), (a, b, w) ∈ S ∧
        2 ≤ m ∧ w = m*q ∧ m*b ≤ k ∧ 2 ≤ k ∧ k ≤ B ∧ v = k-q) :
    (∀ a b w, (a, b, w) ∈ S → 0 < w ∧ w < B) ∨
    (∃ T : ℤ, 2 ≤ T ∧ T % 2 = 0 ∧ 3*T + 8 ≤ 2*B ∧
        (∀ a b w, (a, b, w) ∈ S → -T ≤ w ∧ 2*w ≤ 2*B + T) ∧
        ∃ x y a b w, (x, y, -T) ∈ S ∧ (a, b, w) ∈ S ∧
          4*(b : ℤ) + 2*T ≤ w) := by
  obtain ⟨⟨x, y, u⟩, hu, best⟩ := Finset.exists_min_image S (fun s => s.2.2) ne
  have low (a b : ℕ) (w : ℤ) (hw : (a, b, w) ∈ S) : u ≤ w := best _ hw
  by_cases hpos : 0 < u
  · left
    intro l r v hv
    obtain ⟨a,b,w,m,k,q,hw,hm,hq,_,_,hk,he⟩ := pre _ _ _ hv
    have h₁ := low _ _ _ hw
    have h₂ := low _ _ _ hv
    have : 0 < q := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m) hn
      omega
    omega
  · right
    obtain ⟨_, _, _, _, _, hn, hd⟩ := nodes _ _ _ hu
    let T := -u
    have ht : 2 ≤ T := by dsimp [T]; omega
    have box (l r : ℕ) (v : ℤ) (hv : (l, r, v) ∈ S) : -T ≤ v ∧ 2*v ≤ 2*B + T := by
      obtain ⟨a,b,w,m,k,q,hw,hm,hq,_,_,hk,he⟩ := pre _ _ _ hv
      have h₁ := low _ _ _ hw
      have h₂ := low _ _ _ hv
      have h₃ : 0 ≤ q ∨ m*q ≤ 2*q := by
        rcases le_total 0 q with h | h
        · exact Or.inl h
        · exact Or.inr (mul_le_mul_of_nonpos_right hm h)
      dsimp only [T]
      omega
    obtain ⟨a,b,w,m,k,q,hw,hm,hq,hmb,hk,_,he⟩ := pre _ _ _ hu
    have hb := (nodes _ _ _ hw).2.1
    have h4 : 4 * (b : ℤ) + 2*T ≤ w := by
      have h₂ := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℤ) ≤ b)
      have h₃ := mul_le_mul_of_nonneg_right hm (by omega : 0 ≤ q)
      dsimp only [T]
      omega
    have := (box _ _ _ hw).2
    refine ⟨T, ht, ?_, by omega, box, x, y, a, b, w, ?_, hw, h4⟩
    · dsimp only [T]; omega
    · simpa only [T, neg_neg] using hu

/-- A closed family of good states survives every finite number of sweeps. -/
private lemma survives (S : Finset (ℕ × ℕ × ℤ))
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (out : ∀ a b w, (a, b, w) ∈ S → ∃ x y v, (x, y, v) ∈ S ∧ E a b w x y v)
    (good : ℕ → ℕ → ℤ → Bool)
    (ok : ∀ a b w, (a, b, w) ∈ S → good a b w = true) :
    let sweep : (ℕ → ℕ → ℤ → Bool) → ℕ → ℕ → ℤ → Bool := fun keep a b w =>
    good a b w &&
    (List.range ((a + b) / 2)).any fun i =>
      let m := 2 * (i + 1)
      let c := (a + b) / m
      let q := w / m
      decide (m*c = a+b ∧ (m : ℤ)*q = w ∧ (q + c) % 2 = 1) &&
        if c % 2 = 1 then keep b c ((m : ℤ)*b-q)
        else decide ((m : ℤ)*b-q ≠ 0 ∧ (m : ℤ)*b-q ≠ c) &&
          keep (b+c) (b+2*c) (((m : ℤ)+1)*b-q)
    ∀ n : ℕ, ∀ a b w, (a, b, w) ∈ S → (sweep^[n] good) a b w = true := by
  intro sweep n
  induction n with
  | zero => exact ok
  | succ n ih =>
    intro a b w h
    rw [Function.iterate_succ_apply']
    dsimp only [sweep]
    rw [Bool.and_eq_true, List.any_eq_true]
    obtain ⟨x,y,v,hv,he⟩ := out a b w h
    obtain ⟨m,c,q,hm,hd,hc,hmc,hq,ho,he⟩ := (edge _ _ _ _ _ _).mp he
    obtain ⟨i, hi⟩ := hd
    have hm' : m ≤ a+b := by nlinarith
    have hip : 0 < i := by omega
    have hi' : i-1 < (a+b)/2 := by omega
    refine ⟨ok _ _ _ h, i-1, List.mem_range.mpr hi', ?_⟩
    have hc' : (a+b)/m = c := by
      rw [← hmc, Nat.mul_div_cancel_left _ (by omega)]
    have hq' : w / (m : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
    have hm'' : 2 * (i-1+1) = m := by omega
    rw [hm'', hc', hq', Bool.and_eq_true]
    refine ⟨decide_eq_true ⟨hmc, hq.symm, ho⟩, ?_⟩
    rcases he with ⟨hd', rfl, rfl, rfl⟩ | ⟨hd', rfl, rfl, rfl, h₁, h₂⟩
    · rw [if_pos hd']
      exact ih _ _ _ hv
    · rw [if_neg (by omega : c % 2 ≠ 1), Bool.and_eq_true]
      exact ⟨decide_eq_true ⟨h₁, h₂⟩, ih _ _ _ hv⟩

/-- An edge out of a peak must be short, and hence its quotient is even. -/
private lemma peakDiv (S : Finset (ℕ × ℕ × ℤ)) (M : ℕ)
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (box : ∀ a b w, (a, b, w) ∈ S → a ≤ M ∧ b ≤ M)
    (out : ∀ a b w, (a, b, w) ∈ S → ∃ x y v, (x, y, v) ∈ S ∧ E a b w x y v) (x : ℕ) (v : ℤ)
    (hs : (x, M, v) ∈ S) : v % 4 = 0 := by
  obtain ⟨a, b, w, ht, he⟩ := out _ _ _ hs
  obtain ⟨m,c,q,_,hd,hc,_,hv,ho,he⟩ := (edge _ _ _ _ _ _).mp he
  have hb := (box _ _ _ ht).2
  rcases he with ⟨hc', _, _, _⟩ | ⟨_, _, hbig, _⟩
  · obtain ⟨i, rfl⟩ := hd
    have hq : 2 ∣ q := by omega
    obtain ⟨j, rfl⟩ := hq
    have hv' : v = 4 * ((i : ℤ)*j) := by rw [hv]; push_cast; ring
    omega
  · omega

set_option maxHeartbeats 1800000 in
private lemma small (S : Finset (ℕ × ℕ × ℤ)) (M : ℕ)
    (E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop)
    (edge : ∀ a b w x y v, E a b w x y v ↔ ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c)))
    (out : ∀ a b w, (a, b, w) ∈ S → ∃ x y v, (x, y, v) ∈ S ∧ E a b w x y v)
    (ok : ∀ a b w, (a,b,w) ∈ S → a ≠ b ∧ b ≤ M ∧ w ≠ 0)
    (x : ℕ) (v : ℤ) (hs : (x,M,v) ∈ S)
    (hx : x % 2 = 1) (hm : M % 2 = 1) (hl : M < 2*x) (hh : x < M)
    (hv : v % 4 = 0) (vlo : -2 * (2 * ((M : ℤ) - 1) * M) ≤ 3*v)
    (vhi : 3*v ≤ 4 * (2 * ((M : ℤ) - 1) * M)) : 15 ≤ M := by
  by_contra! h
  have hM : M ≤ 13 := by omega
  let good : ℕ → ℕ → ℤ → Bool := fun a b w => decide (a ≠ b ∧ b ≤ 13 ∧ w ≠ 0)
  let sweep : (ℕ → ℕ → ℤ → Bool) → ℕ → ℕ → ℤ → Bool := fun keep a b w =>
    good a b w &&
    (List.range ((a + b) / 2)).any fun i =>
      let m := 2 * (i + 1)
      let c := (a + b) / m
      let q := w / m
      decide (m*c = a+b ∧ (m : ℤ)*q = w ∧ (q + c) % 2 = 1) &&
        if c % 2 = 1 then keep b c ((m : ℤ)*b-q)
        else decide ((m : ℤ)*b-q ≠ 0 ∧ (m : ℤ)*b-q ≠ c) &&
          keep (b+c) (b+2*c) (((m : ℤ)+1)*b-q)
  let test := sweep^[10] good
  have htest : test x M v = true := by
    apply survives S E edge out good _ 10 _ _ _ hs
    intro a b w hw
    obtain ⟨h₁, h₂, h₃⟩ := ok _ _ _ hw
    exact decide_eq_true ⟨h₁, h₂.trans hM, h₃⟩
  have hb : (2 * ((M : ℤ) - 1) * M) ≤ 312 := by
    have h' : (M : ℤ) ≤ 13 := by omega
    nlinarith
  let i := ((v+208)/4).toNat
  have hi : i < 157 := by dsimp only [i]; omega
  have hval : 4*(i : ℤ) - 208 = v := by dsimp only [i]; omega
  have empty (p : ℤ → Bool)
      (val : p v = true)
      (check : ((List.range 157).any fun j => p (4*(j : ℤ) - 208)) = false) :
      False := by
    apply Bool.false_ne_true
    rw [← check, List.any_eq_true]
    exact ⟨i, List.mem_range.mpr hi, by rw [hval]; exact val⟩
  have cases : (x = 3 ∧ M = 5) ∨ (x = 5 ∧ M = 7) ∨ (x = 5 ∧ M = 9) ∨ (x = 7 ∧ M = 9) ∨ (x = 7 ∧ M = 11) ∨ (x = 9 ∧ M = 11) ∨ (x = 7 ∧ M = 13) ∨ (x = 9 ∧ M = 13) ∨ (x = 11 ∧ M = 13) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    refine empty (test _ _) htest ?_ <;> unfold test sweep good <;> decide +kernel

/-- No sufficiently long path from a peak if all block determinants are positive. -/
def H1 : Prop := ∀ (M x : ℕ) (v : ℤ), 15 ≤ M → M % 2 = 1 →
    M < 2*x → x < M → x % 2 = 1 → x.Coprime M → v % 4 = 0 →
    let B := (2 * ((M : ℤ) - 1) * M)
    0 < v → v < B →
    let good : ℕ → ℕ → ℤ → Bool := fun a b w =>
      decide (0 < a ∧ a ≤ M ∧ 0 < b ∧ b ≤ M ∧ a ≠ b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ a.Coprime b ∧ w % 2 = 0 ∧ 0 < w ∧ w < B)
    let sweep : (ℕ → ℕ → ℤ → Bool) → ℕ → ℕ → ℤ → Bool := fun keep a b w =>
      good a b w &&
      (List.range ((a + b) / 2)).any fun i =>
        let m := 2 * (i + 1)
        let c := (a + b) / m
        let q := w / m
        decide (m*c = a+b ∧ (m : ℤ)*q = w ∧ (q + c) % 2 = 1) &&
          if c % 2 = 1 then keep b c ((m : ℤ)*b-q)
          else decide ((m : ℤ)*b-q ≠ 0 ∧ (m : ℤ)*b-q ≠ c) &&
            keep (b+c) (b+2*c) (((m : ℤ)+1)*b-q)
    ∃ n ≤ 4*M^4, (sweep^[n] good) x M v = false

/-- No sufficiently long path from a negative minimum in its admissible strip. -/
def H2 : Prop := ∀ (M x y : ℕ) (T : ℤ), 15 ≤ M → M % 2 = 1 →
    0 < x → x ≤ M → 0 < y → y ≤ M → x ≠ y →
    x % 2 = 1 → y % 2 = 1 → x.Coprime y →
    let B := (2 * ((M : ℤ) - 1) * M)
    2 ≤ T → T % 2 = 0 → 3*T+8 ≤ 2*B →
    let good : ℕ → ℕ → ℤ → Bool := fun a b w =>
      decide (0 < a ∧ a ≤ M ∧ 0 < b ∧ b ≤ M ∧ a ≠ b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ a.Coprime b ∧ w % 2 = 0 ∧ w ≠ 0 ∧ -T ≤ w ∧ 2*w ≤ 2*B + T)
    let sweep : (ℕ → ℕ → ℤ → Bool) → ℕ → ℕ → ℤ → Bool := fun keep a b w =>
      good a b w &&
      (List.range ((a + b) / 2)).any fun i =>
        let m := 2 * (i + 1)
        let c := (a + b) / m
        let q := w / m
        decide (m*c = a+b ∧ (m : ℤ)*q = w ∧ (q + c) % 2 = 1) &&
          if c % 2 = 1 then keep b c ((m : ℤ)*b-q)
          else decide ((m : ℤ)*b-q ≠ 0 ∧ (m : ℤ)*b-q ≠ c) &&
            keep (b+c) (b+2*c) (((m : ℤ)+1)*b-q)
    ∃ n ≤ 4*M^4, (sweep^[n] good) x y (-T) = false

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h₁ h₂ P u g z hp pos u₀ u₁ z₀ _ big step par unit
  let U (i : ℕ) := u (i%P)
  let G (i : ℕ) := g (i%P)
  let Z (i : ℕ) := z (i%P)
  have hlt (i : ℕ) : i%P < P := Nat.mod_lt i (by omega)
  have per (i : ℕ) : U (i+P) = U i ∧ G (i+P) = G i ∧ Z (i+P) = Z i := by
    simp only [U, G, Z, Nat.add_mod_right, and_self]
  have pos' (i : ℕ) : 0 < U i := pos _ (by have := hlt i; omega)
  have step' (i : ℕ) : 0 < G i ∧ (U i).Coprime (U (i+1)) ∧
      G i * U (i+2) = U i + U (i+1) ∧ Z i ≠ 0 ∧
      Z i + (G i : ℤ) * Z (i+1) = (G i : ℤ)^2 * U (i+1) := by
    have hz : z ((i+1)%P) = z (i%P+1) := by
      rw [← Nat.mod_add_mod]
      by_cases hl : i%P+1 < P
      · rw [Nat.mod_eq_of_lt hl]
      · have h := hlt i
        rw [show i%P+1 = P by omega, Nat.mod_self, z₀]
    obtain ⟨ha, hb⟩ := wrapNext P hp u u₀ u₁ i
    simp only [U, G, Z, ha, hb, hz]
    exact step _ (hlt i)
  have par' (i : ℕ) : 2 ∣ G i ↔ (U i % 2 = 1 ∧ U (i+1) % 2 = 1) := by
    dsimp only [U, G]
    rw [(wrapNext P hp u u₀ u₁ i).1]
    exact par _ (hlt i)
  have unit' (i : ℕ) : 2 ∣ G i ∨ G i = 1 := unit _ (hlt i)
  obtain ⟨k,hk,hg⟩ := big
  have hbig : ∃ i, 2 ∣ G i := by
    refine ⟨k, (unit' k).resolve_right ?_⟩
    rw [show G k = g k by simp only [G, Nat.mod_eq_of_lt hk]]
    omega
  let E : ℕ → ℕ → ℤ → ℕ → ℕ → ℤ → Prop := fun a b w x y v =>
    ∃ (m c : ℕ) (q : ℤ), 2 ≤ m ∧ 2 ∣ m ∧ 0 < c ∧
      m * c = a + b ∧ w = (m : ℤ) * q ∧ (q + c) % 2 = 1 ∧
      ((c % 2 = 1 ∧ x = b ∧ y = c ∧ v = (m : ℤ) * b - q) ∨
       (c % 2 = 0 ∧ x = b + c ∧ y = b + 2*c ∧ v = (m + 1 : ℤ) * b - q ∧
         (m : ℤ) * b - q ≠ 0 ∧ (m : ℤ) * b - q ≠ c))
  obtain ⟨S, ne, nodes, out, inc⟩ :=
    orbit U G Z pos' step' par' unit' P hp per hbig E (by intros; rfl)
  have diff := distinct S E (by intros; rfl) nodes out
  obtain ⟨M, hM, odd, box, a₀, b₀, w₀, c, m, q, v, hs, ht, hc, _, heq, _⟩ :=
    peak S ne E (by intros; rfl) nodes diff inc
  have hdiv := peakDiv S M E (by intros; rfl) box out _ _ ht
  obtain ⟨_, _, hx, _, hcop, _, _⟩ := nodes _ _ _ ht
  have hbp := (nodes _ _ _ hs).2.1
  have hlow : M < 2*(b₀+c) := by omega
  have hhigh : b₀+c < M := by omega
  let B := (2 * ((M : ℤ) - 1) * M)
  have hsigns := signs S ne B nodes
    (incomingBound S M E (by intros; rfl) nodes diff box inc)
  have bounds : -2*B ≤ 3*v ∧ 3*v ≤ 4*B := by
    rcases hsigns with all | ⟨T, _, _, hb, ran, _⟩
    · have := all _ _ _ ht
      omega
    · have := ran _ _ _ ht
      omega
  have large := small S M E (by intros; rfl) out
    (fun a b w h => ⟨diff _ _ _ h, (box _ _ _ h).2, (nodes _ _ _ h).2.2.2.2.2.1⟩)
    _ _ ht hx odd hlow hhigh hdiv bounds.1 bounds.2
  rcases hsigns with all | ⟨T, hT, even, htb, ran, x, y, _, _, _, htr, _⟩
  · obtain ⟨lo, hi⟩ := all _ _ _ ht
    obtain ⟨n, _, hn⟩ := h₁ M _ v large odd hlow hhigh hx hcop hdiv lo hi
    let good : ℕ → ℕ → ℤ → Bool := fun a b w =>
      decide (0 < a ∧ a ≤ M ∧ 0 < b ∧ b ≤ M ∧ a ≠ b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ a.Coprime b ∧ w % 2 = 0 ∧ 0 < w ∧ w < B)
    have ok (a b : ℕ) (w : ℤ) (h : (a,b,w) ∈ S) : good a b w = true := by
      obtain ⟨ha, hb, ha', hb', hab, _, hw⟩ := nodes _ _ _ h
      obtain ⟨ham, hbm⟩ := box _ _ _ h
      exact decide_eq_true ⟨ha, ham, hb, hbm, diff _ _ _ h, ha', hb', hab, hw, all _ _ _ h⟩
    have yes := survives S E (by intros; rfl) out good ok n _ _ _ ht
    exact Bool.false_ne_true (hn.symm.trans yes)
  · obtain ⟨px, py, ox, oy, cop, _⟩ := nodes _ _ _ htr
    obtain ⟨bx, by'⟩ := box _ _ _ htr
    obtain ⟨n, _, hn⟩ := h₂ M x y T large odd px bx py by' (diff _ _ _ htr)
      ox oy cop hT even htb
    let good : ℕ → ℕ → ℤ → Bool := fun a b w =>
      decide (0 < a ∧ a ≤ M ∧ 0 < b ∧ b ≤ M ∧ a ≠ b ∧
        a % 2 = 1 ∧ b % 2 = 1 ∧ a.Coprime b ∧ w % 2 = 0 ∧ w ≠ 0 ∧ -T ≤ w ∧ 2*w ≤ 2*B + T)
    have ok (a b : ℕ) (w : ℤ) (h : (a,b,w) ∈ S) : good a b w = true := by
      obtain ⟨ha, hb, ha', hb', hab, hn', hw⟩ := nodes _ _ _ h
      obtain ⟨ham, hbm⟩ := box _ _ _ h
      exact decide_eq_true ⟨ha, ham, hb, hbm, diff _ _ _ h, ha', hb', hab, hw, hn', ran _ _ _ h⟩
    have yes := survives S E (by intros; rfl) out good ok n _ _ _ htr
    exact Bool.false_ne_true (hn.symm.trans yes)

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H1_R2
