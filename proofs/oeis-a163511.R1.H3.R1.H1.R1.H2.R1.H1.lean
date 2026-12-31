import OMAReductions.R_oeis_a163511_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a163511.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a163511.R1.H3.R1.H1.R1.H2.R1
-- Credit: @Falcury
-- H1 := ∀ n : ℕ, 1049576 < n → n ≤ 2099152 → Odd n → n % 31 ∈ [7, 14] →     n % 1024 ∈ [1, 19, 83, 193, 207, 211, 255, 359, 415, 417, 449, 487, 511,       595, 639, 705, 719, 743, 831, 833, 851, 927, 975, 999, 1023] →     (∃ j p : ℕ, j < 5 ∧ p ∈ [8192, 8200, 8204, 8206, 8207, 8448, 8452, 8454, 8455,       8576, 8578, 8579, 8640, 8641, 8672, 8688, 8696, 8700, 8702, 8703] ∧       p * 2 ^ (5 * n.log2 + j) ≤ 8192 * n ^ 5 ∧       8192 * n ^ 5 < (p + 1) * 2 ^ (5 * n.log2 + j)) →     (∀ i : ℕ, ∃ d ∈ ([0, 1, 2, 3, 4] : List ℕ),       ∃ q ∈ [0, 1, 3, 7, 15, 16, 31, 32, 33, 63, 65, 67, 96, 127, 131, 135, 193, 224, 255,         263, 271, 387, 449, 480, 511, 512, 527, 543, 775, 899, 961, 992, 1023],         (n ^ 5 / 2 ^ i) % 1024 = (2 ^ d * q) % 1024) →     (∀ r a b : ℕ, 3 ≤ r → Odd a → Odd b → b ^ 5 < 2 ^ r → 5 * a * b ^ 4 < 2 ^ r →       10 * a ^ 2 * b ^ 3 < 2 ^ r → 10 * a ^ 3 * b ^ 2 < 2 ^ r →       5 * a ^ 4 * b < 2 ^ r → n ≠ 2 ^ r * a + b) →     (∀ r a b : ℕ, 3 ≤ r → a % 8 = 1 → Odd b → b ^ 5 < 2 ^ r → n ≠ 2 ^ r * a + b) →     (∀ r a b : ℕ, 3 ≤ r → Odd a → a % 16 ≠ 13 → Odd b → b ^ 5 < 2 ^ (r - 1) →       n + b ≠ 2 ^ r * a) →     (∀ r s a b : ℕ, s < r → Odd a → Odd b → 2 ^ s ≤ b ^ 5 → b ^ 5 < 2 ^ (s + 1) →       n = 2 ^ r * a + b → 5 ∣ r - s - 1) →     ¬ ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 32 * u) 16 (n ^ 5)

/-!
A163511, exponent five. The positive part of OEIS A365802 is the
walk from 16 with tokens 1 and 00000. See Karttunen's comments there,
R1, and @ultimatechris's H3.R1 for this formulation and the earlier
bound below 2^20. The assignment is the interval in @walterreade's
refinement. Note 3357374 also suggested reading words backwards.

We branch on the low bits of the *root*, maintaining the unfinished
zero run in its fifth power. The next bit of the power depends only
on the root bits seen so far, so a failed transition eliminates all
extensions at once. No residue or leading-digit hypotheses are needed.
The result holds for every root with odd part below 2^48.
-/

namespace FifthTree

private abbrev Walk (x : ℕ) :=
  Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 32*u) 16 x

/-- Try to certify failure by reading whole tokens from the right.
    Exhausting the fuel proves nothing. -/

private def miss : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ next x =>
      cond (Nat.beq (Nat.mod x 2) 1) (next (Nat.div x 2))
        (cond (Nat.beq x 16) false
          (cond (Nat.beq x 0) true
            (cond (Nat.beq (Nat.mod x 32) 0) (next (Nat.div x 32)) true))))



private theorem eqb (x y : ℕ) : Nat.beq x y = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq, Nat.beq_eq_true_eq]

private theorem miss_sound {fuel x : ℕ} (h : miss fuel x = true) : ¬Walk x := by
  have pos : ∀ {y : ℕ}, Walk y → 0 < y := by
    intro y w
    induction w with
    | refl => decide
    | tail _ e ih => rcases e with e | e <;> omega
  induction fuel generalizing x with
  | zero => contradiction
  | succ k ih =>
    change (bif Nat.beq (x % 2) 1 then miss k (x / 2)
            else bif Nat.beq x 16 then false
            else bif Nat.beq x 0 then true else bif Nat.beq (x % 32) 0 then miss k (x / 32)
            else true) = true at h
    simp only [eqb] at h
    intro w
    cases w with
    | refl => simp at h
    | @tail u _ w e =>
      rcases e with rfl | rfl
      · simp only [show (2*u+1) % 2 = 1 by omega, show (2*u+1) / 2 = u by omega,
          beq_self_eq_true, cond_true] at h
        exact ih h w
      · have hu := pos w
        simp only [show (32*u == 0) = false by simp; omega, show 32*u % 2 = 0 by omega, show 32*u % 32 = 0 by omega,
          show 32*u / 32 = u by omega, show (32*u == 16) = false by simp; omega,
          show (0 == 1) = false by decide, cond_false, beq_self_eq_true,
          cond_true] at h
        exact ih h w

-- Same observation as stripZeroBlock in @ultimatechris's H3.R1.
private theorem strip (u : ℕ) (h : Walk (32*u)) : Walk u := by
  generalize he : 32*u = x at h
  cases h with
  | refl => omega
  | @tail a _ w e =>
    rcases e with e | e
    · omega
    · rwa [show u = a by omega]

/-- At the cut after k bits (m = 2^k), put back the z already
    consumed zeros in the unfinished token. Allow passing the seed. -/
private def State (x z : ℕ) := x = 0 ∨ Walk (2^z * x)

private theorem next_zero {x z : ℕ} (hz : z < 5) (w : State x z) (hx : x % 2 = 0) :
    State (x / 2) ((z+1)%5) := by
  rcases w with rfl | w
  · exact .inl rfl
  right
  have hw : Walk (2^(z+1) * (x / 2)) := by
    rwa [pow_succ, Nat.mul_assoc, show 2*(x/2) = x by omega]
  by_cases e : z + 1 = 5
  · rw [e] at hw ⊢
    rw [show 2^(5%5) = 1 by decide, one_mul]
    exact strip _ hw
  · rwa [Nat.mod_eq_of_lt (by omega : z + 1 < 5)]

private theorem next_one {x z : ℕ} (hz : z < 5) (w : State x z) (hx : x % 2 = 1) :
    (z = 0 ∨ x ≤ 1) ∧ State (x / 2) 0 := by
  rcases w with e | w
  · omega
  generalize he : 2^z * x = y at w
  cases w with
  | refl =>
    have : x = 1 := by interval_cases z <;> norm_num at he <;> omega
    exact ⟨.inr (by omega), .inl (by omega)⟩
  | @tail a _ wa e =>
    rcases e with e | e
    · have h : z = 0 := by interval_cases z <;> norm_num at he ⊢ <;> omega
      subst z
      simp only [pow_zero, one_mul] at he
      exact ⟨.inl rfl, .inr (by rw [pow_zero, one_mul, show x/2 = a by omega]; exact wa)⟩
    · interval_cases z <;> norm_num at he <;> omega
private abbrev Node := ℕ → ℕ → ℕ → Bool

private def child (go : Node) (m r z : ℕ) : Bool :=
  let v := Nat.div (Nat.pow r 5) m
  cond (Nat.beq (Nat.mod v 2) 0) (go (Nat.mul m 2) r (Nat.mod (Nat.add z 1) 5))
    (cond (Nat.beq z 0 || Nat.ble v 1) (go (Nat.mul m 2) r 0) true)

private def finalCheck : Node := fun m r z =>
  let v := Nat.div (Nat.pow r 5) m
  cond (Nat.beq v 0) (miss 100 (Nat.pow r 5)) (miss 100 (Nat.mul (Nat.pow 2 z) v))

private def tree (atLeaf : Node) (d : ℕ) : Node :=
  Nat.rec (motive := fun _ => Node) atLeaf
    (fun _ go m r z => child go m r z && child go m (Nat.add r m) z) d

private theorem child_sound {go : Node} {m r z n : ℕ}
    (h : child go m r z = true) (hr : n % (m*2) = r)
    (hz : z < 5) (w : State (n^5 / m) z) :
    ∃ z' < 5, State (n^5 / (m*2)) z' ∧ go (m*2) r z' = true := by
  have bit : n^5 / m % 2 = r^5 / m % 2 := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (r^5),
      Nat.pow_mod n, hr]
  rw [← Nat.div_div_eq_div_mul]
  change (bif Nat.beq (r^5 / m % 2) 0 then go (m*2) r ((z+1)%5)
          else bif Nat.beq z 0 || Nat.ble (r^5 / m) 1 then go (m*2) r 0 else true) = true at h
  simp only [eqb] at h
  by_cases e : r^5 / m % 2 = 0
  · exact ⟨_, Nat.mod_lt _ (by decide : 0 < 5), next_zero hz w (bit.trans e),
      by simpa only [e, beq_self_eq_true, cond_true] using h⟩
  · have hb : n^5 / m % 2 = 1 := by omega
    obtain ⟨ht, hs⟩ := next_one hz w hb
    refine ⟨0, by decide, hs, ?_⟩
    have hc : (z == 0 || Nat.ble (r^5 / m) 1) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, Nat.ble_eq]
      exact ht.imp_right fun h' => le_trans (Nat.div_le_div_right
        (Nat.pow_le_pow_left (hr ▸ Nat.mod_le n (m*2) : r ≤ n) _)) h'
    simpa only [show (r^5 / m % 2 == 0) = false by simpa using e, cond_false, hc, cond_true] using h

private theorem tree_sound {f : Node} {d m r z n : ℕ}
    (h : tree f d m r z = true) (hr : n % m = r)
    (hm : 0 < m) (hz : z < 5) (w : State (n^5 / m) z) :
    ∃ t < 5, State (n^5 / (m * 2^d)) t ∧ f (m * 2^d) (n % (m * 2^d)) t = true := by
  induction d generalizing m r z with
  | zero =>
    simp only [pow_zero, mul_one, hr]
    exact ⟨z, hz, w, h⟩
  | succ k ih =>
    change (child (tree f k) m r z && child (tree f k) m (r+m) z) = true at h
    rw [Bool.and_eq_true] at h
    rw [pow_succ' 2 k, ← Nat.mul_assoc]
    have hv : n % (m*2) % m = r := (Nat.mod_mul_right_mod _ _ _).trans hr
    have lt := Nat.mod_lt n (by omega : 0 < m*2)
    have split' : n % (m*2) = r ∨ n % (m*2) = r+m := by
      by_cases hg : m ≤ n % (m*2)
      · rw [Nat.mod_eq_sub_mod hg, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        exact .inl hv
    have hc : child (tree f k) m (n % (m*2)) z = true :=
      split'.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
    obtain ⟨_, hz', w', ht⟩ := child_sound hc rfl hz w
    exact ih ht rfl (by omega) hz' w'


private theorem finish {m n z : ℕ} (hb : n < m) (w : State (n^5 / m) z)
    (h : finalCheck m (n % m) z = true) : ¬Walk (n^5) := by
  rw [Nat.mod_eq_of_lt hb] at h
  change (bif Nat.beq (n^5 / m) 0 then miss 100 (n^5)
          else miss 100 (2^z * (n^5 / m))) = true at h
  simp only [eqb] at h
  cases he : (n^5 / m == 0) <;> rw [he] at h
  · exact False.elim (miss_sound (show miss 100 (2^z * (n^5 / m)) = true from h)
      (w.resolve_left (by simpa using he)))
  · exact miss_sound (show miss 100 (n^5) = true from h)

-- Break at a modest depth to keep kernel memory independent of the total tree size.
private structure Checked (L : List (ℕ × ℕ)) : Type where
  ok : ∀ p ∈ L, tree finalCheck 33 32768 p.1 p.2 = true

private def start : Checked [] := ⟨by simp⟩

private def addBranch (r z : ℕ) {L : List (ℕ × ℕ)} (a : Checked L)
    (h : tree finalCheck 33 32768 r z = true := by
      set_option maxRecDepth 100000 in decide +kernel) : Checked ((r,z)::L) :=
  ⟨by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | e
    · exact h
    · exact a.ok p e⟩

private theorem combine {L : List (ℕ × ℕ)} (c : Checked L)
    (h : tree (fun _ r z => decide ((r,z) ∈ L)) 14 2 1 0 = true)
    {n : ℕ} (hn : n % 2 = 1) (hb : n < 2^48) : ¬Walk (n^5) := by
  intro w
  have hw : State (n^5 / 2) 0 :=
    (next_one (z := 0) (x := n^5) (by decide)
      (.inr (by simpa using w)) (by rw [Nat.pow_mod, hn])).2
  obtain ⟨z, hz, hstate, hmem⟩ := tree_sound h hn (by decide) (by decide) hw
  change State (n^5 / 32768) z at hstate
  have pass := c.ok (n % 32768, z) (of_decide_eq_true hmem)
  obtain ⟨_, _, out, stop⟩ := tree_sound pass rfl (by decide) hz hstate
  exact finish (n := n) hb out stop w

private def c1 := addBranch 1 4 start
private def c2 := addBranch 26625 3 c1
private def c3 := addBranch 6145 0 c2
private def c4 := addBranch 22529 1 c3
private def c5 := addBranch 14337 2 c4
private def c6 := addBranch 833 1 c5
private def c7 := addBranch 17217 0 c6
private def c8 := addBranch 25409 2 c7
private def c9 := addBranch 4929 3 c8
private def c10 := addBranch 24769 0 c9
private def c11 := addBranch 5313 4 c10
private def c12 := addBranch 19649 2 c11
private def c13 := addBranch 11457 0 c12
private def c14 := addBranch 27841 1 c13
private def c15 := addBranch 31937 3 c14
private def c16 := addBranch 1729 0 c15
private def c17 := addBranch 18113 1 c16
private def c18 := addBranch 6593 1 c17
private def c19 := addBranch 22977 0 c18
private def c20 := addBranch 31169 2 c19
private def c21 := addBranch 13395 0 c20
private def c22 := addBranch 29779 1 c21
private def c23 := addBranch 25171 4 c22
private def c24 := addBranch 19027 3 c23
private def c25 := addBranch 6739 2 c24
private def c26 := addBranch 14931 1 c25
private def c27 := addBranch 31315 0 c26
private def c28 := addBranch 28243 0 c27
private def c29 := addBranch 5971 1 c28
private def c30 := addBranch 22355 0 c29
private def c31 := addBranch 30547 2 c30
private def c32 := addBranch 18643 2 c31
private def c33 := addBranch 10451 0 c32
private def c34 := addBranch 26835 1 c33
private def c35 := addBranch 30931 3 c34
private def c36 := addBranch 18151 2 c35
private def c37 := addBranch 9959 0 c36
private def c38 := addBranch 26343 1 c37
private def c39 := addBranch 16871 4 c38
private def c40 := addBranch 10727 3 c39
private def c41 := addBranch 6631 1 c40
private def c42 := addBranch 23015 0 c41
private def c43 := addBranch 31207 2 c42
private def c44 := addBranch 3559 0 c43
private def c45 := addBranch 13287 1 c44
private def c46 := addBranch 29671 0 c45
private def c47 := addBranch 6351 0 c46
private def c48 := addBranch 1231 2 c47
private def c49 := addBranch 9423 1 c48
private def c50 := addBranch 25807 0 c49
private def c51 := addBranch 13519 3 c50
private def c52 := addBranch 19663 4 c51
private def c53 := addBranch 16079 0 c52
private def c54 := addBranch 32463 1 c53
private def c55 := addBranch 24991 0 c54
private def c56 := addBranch 5535 4 c55
private def c57 := addBranch 19871 2 c56
private def c58 := addBranch 11679 0 c57
private def c59 := addBranch 28063 1 c58
private def c60 := addBranch 32159 3 c59
private def c61 := addBranch 21311 4 c60
private def c62 := addBranch 2879 2 c61
private def c63 := addBranch 11071 1 c62
private def c64 := addBranch 27455 0 c63
private def c65 := addBranch 15167 3 c64
private def c66 := addBranch 26239 3 c65
private def c67 := addBranch 5759 0 c66
private def c68 := addBranch 22143 1 c67
private def c69 := addBranch 13951 2 c68
private def c70 := addBranch 19711 2 c69
private def c71 := addBranch 11519 0 c70
private def c72 := addBranch 27903 1 c71
private def c73 := addBranch 6655 1 c72
private def c74 := addBranch 23039 0 c73
private def c75 := addBranch 13311 0 c74
private def c76 := addBranch 26623 4 c75
private def c77 := addBranch 20479 3 c76
private def c78 := addBranch 8191 2 c77
private def c79 := addBranch 16383 1 c78
private def c80 := addBranch 32767 0 c79

private theorem odd {n : ℕ} (hn : n % 2 = 1) (hb : n < 2^48) : ¬Walk (n^5) := by
  apply combine c80 _ hn hb
  set_option maxRecDepth 100000 in decide +kernel

/-- No fifth power with a root below 2^48 is in A365802's positive part. -/
theorem bounded (n : ℕ) (hb : n < 2^48) :
    ¬Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 32*u) 16 (n^5) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact miss_sound (fuel := 1) (x := 0) (by decide)
    by_cases h : n % 2 = 1
    · exact odd h hb
    intro w
    have e : n^5 = 32 * (n/2)^5 := by
      calc
        n^5 = (2 * (n/2))^5 := congrArg (· ^ 5) (by omega)
        _ = _ := by rw [Nat.mul_pow]
    rw [e] at w
    exact ih (n/2) (by omega) (by omega) (strip _ w)

/-- The bound may be applied to the odd part alone. -/
theorem scaled (n j : ℕ) (hb : n < 2^48) :
    ¬Relation.ReflTransGen (fun u v : ℕ => v = 2*u+1 ∨ v = 32*u) 16 ((2^j*n)^5) := by
  induction j with
  | zero => simpa using bounded n hb
  | succ j ih =>
    intro w
    rw [pow_succ' 2 j, Nat.mul_assoc, Nat.mul_pow] at w
    exact ih (strip _ w)

end FifthTree

theorem OMA.solution : OMA.R_oeis_a163511_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n _ hb _ _ _ _ _ _ _ _ _
  exact FifthTree.bounded n (by omega)


