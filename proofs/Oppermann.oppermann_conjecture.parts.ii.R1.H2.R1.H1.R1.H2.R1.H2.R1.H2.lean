import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77

-- Credit: @bigdegenenergy
open OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit for the computational strategy goes to Sorenson and Webster.
-- The power-of-two variant needs no precomputed list of auxiliary primes.
namespace OppermannBlocks

def Good (x : ℕ) : Prop :=
  ∃ r k a : ℕ,
    let F := 2^(r+1)
    let n := k*F+1
    x^2 < n ∧ n < x*(x+1) ∧ (k/F+1)/F < 8192 ∧
    (fun b : ℕ => b*b%n)^[r] a = n-1 ∧
    (∀ i : ℕ, i ≤ (k/F+1)/F →
      let s := k%F + i*F
      let t := k/F - i
      s ≤ t+1 → 4*t ≤ s*s → (s*s - 4*t).sqrt ^ 2 ≠ s*s - 4*t)

def pow3 (m e : ℕ) : ℕ → ℕ
  | 0 => 3 ^ e % m
  | z + 1 =>
    if e = 0 then 1 else
    let y := pow3 m (e / 32) z
    y^32 * 3^(e%32) % m

-- A Newton estimate only saves work. Check both bounds before using it.
def newton (n u : ℕ) := (u+n/u)/2

def nonsquare (n : ℕ) : Bool :=
  let a := 2^(n.log2/2 + 1)
  let b := newton n (newton n (newton n (newton n (newton n a))))
  (decide (b*b < n) && decide (n < (b+1)*(b+1))) || (Nat.sqrt n)^2 != n

private theorem nonsquare_spec (n : ℕ) (h : nonsquare n = true) :
    (Nat.sqrt n)^2 ≠ n := by
  simp only [nonsquare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne] at h
  rcases h with ⟨hl, hh⟩ | h
  · have h1 := Nat.le_sqrt.mpr hl.le
    have h2 := Nat.sqrt_lt.mpr hh
    have h3 := Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
    rw [h3, sq]
    exact hl.ne
  · exact h

-- A composite (uF + 1)(vF + 1) forces k = tF + s where t = uv, s = u+v.
-- Starting with Euclidean division, try every carry with s ≤ t+1.
def exclude (F s t : ℕ) : ℕ → Bool
  | 0 => false
  | z + 1 =>
    if t + 1 < s then true else
    let d := s*s - 4*t
    (decide (s*s < 4*t) || nonsquare d) &&
      exclude F (s + F) (t - 1) z

def cert (r k : ℕ) : Bool :=
  let F := 2^(r+1)
  let n := k*F+1
  decide (1 < n) && Nat.gcd n 2180460221945005 == 1 &&
    decide ((k/F+1)/F < 8192) &&
    pow3 n (k*2^r) 20 == n-1 &&
    exclude F (k%F) (k/F) ((k/F+1)/F + 1)

def scan (x r k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel+1 =>
    let n := k * 2^(r+1) + 1
    if n < x*(x+1) then
      (decide (x*x < n) && cert r k) || scan x r (k+3) fuel
    else false

def stage (x j : ℕ) : Bool :=
  let r := max 1 (2*x.log2/3 + 1 - j)
  let F := 2^(r+1)
  let k := (x*x-1)/F + 1
  scan x r (k + ((F+3-k%3)%3)) (if x < 12288 then 64 else 1536)

def test (x : ℕ) : Bool := stage x 0 || stage x 1 || stage x 2 || stage x 3 || stage x 4 || stage x 5

def go (a : ℕ) : ℕ → Bool
  | 0 => true
  | z+1 => test (a+z) && go a z

theorem go_sound (a z : ℕ) (h : go a z = true) (x : ℕ)
    (ha : a ≤ x) (hz : x < a+z) : test x = true := by
  induction z with
  | zero => omega
  | succ z ih =>
    rw [go, Bool.and_eq_true] at h
    rcases (by omega : x = a+z ∨ x < a+z) with rfl | hx
    · exact h.1
    · exact ih h.2 hx

private theorem exclude_spec (F s t z : ℕ) (h : exclude F s t z = true)
    (i : ℕ) (hi : i < z) :
    let S := s+i*F
    let T := t-i
    S ≤ T+1 → 4*T ≤ S*S → (S*S-4*T).sqrt ^ 2 ≠ S*S-4*T := by
  induction z generalizing s t i with
  | zero => omega
  | succ z ih =>
    rw [exclude] at h
    split at h
    · intro S T hST
      have : t-i ≤ t := Nat.sub_le _ _
      unfold S T at hST
      omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
        exact fun _ he => nonsquare_spec _ (h.1.resolve_left (not_lt_of_ge he))
      | succ i =>
        have hb := ih (s+F) (t-1) h.2 i (by omega)
        dsimp only
        dsimp only at hb
        rw [Nat.succ_mul, show s + (i*F + F) = s+F+i*F by omega,
          show t - (i+1) = t-1-i by omega]
        exact hb

private theorem pow3_spec (m e z : ℕ) : pow3 m e z ≡ 3 ^ e [MOD m] := by
  induction z generalizing e with
  | zero => exact Nat.mod_mod _ _
  | succ z ih =>
    rw [pow3]
    split
    · subst e
      simp [Nat.ModEq]
    · dsimp only
      have h := ((ih (e/32)).pow 32).mul_right (3^(e%32))
      rw [← pow_mul, ← pow_add, Nat.mul_comm (e/32), Nat.div_add_mod] at h
      exact (show _ ≡ _ [MOD m] from Nat.mod_mod _ _).trans h

private theorem squarings (m a r : ℕ) :
    (fun b : ℕ => b*b%m)^[r] (a%m) = a^(2^r)%m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul, sq, ← Nat.mul_mod]

private theorem scan_sound (x r k z : ℕ) (he : scan x r k z = true) :
    Good x := by
  induction z generalizing k with
  | zero => simp [scan] at he
  | succ z ih =>
    rw [scan] at he
    split at he
    · rename_i hi
      rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      rcases he with ⟨hl, hc⟩ | he
      · simp only [cert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨hm, _⟩, hc⟩, hv⟩, hd⟩ := hc
        let n := k*2^(r+1)+1
        have hmod := pow3_spec n (k*2^r) 20
        change pow3 n (k*2^r) 20 = n-1 at hv
        change 1 < n at hm
        rw [hv, pow_mul] at hmod
        refine ⟨r, k, 3^k%n, by rw [sq]; exact hl, hi, hc, ?_, ?_⟩
        · rw [squarings]
          exact Eq.trans (Eq.symm hmod) (Nat.mod_eq_of_lt (by omega : n-1 < n))
        intro i hi
        exact exclude_spec _ _ _ _ hd i (Nat.lt_succ_of_le hi)
      · exact ih _ he
    · contradiction

theorem test_sound (x : ℕ) (he : test x = true) : Good x := by
  simp only [test, Bool.or_eq_true, stage] at he
  rcases he with ((((he | he) | he) | he) | he) | he <;> exact scan_sound x _ _ _ he

def Covers (a b : ℕ) : Prop := ∀ x, a ≤ x → x < b → Good x

private theorem join {a b c : ℕ} (h : Covers a b) (g : Covers b c) : Covers a c := by
  intro x hx hy
  rcases lt_or_ge x b with hi | hi
  · exact h x hx hi
  · exact g x hi hy

private theorem block (a z : ℕ) (h : go a z = true) : Covers a (a+z) :=
  fun x hx hy => test_sound x (go_sound a z h x hx hy)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10001 : Covers 10001 10065 :=
  block 10001 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10065 : Covers 10065 10129 :=
  block 10065 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10129 : Covers 10129 10193 :=
  block 10129 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10193 : Covers 10193 10257 :=
  block 10193 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10257 : Covers 10257 10321 :=
  block 10257 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10321 : Covers 10321 10385 :=
  block 10321 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10385 : Covers 10385 10449 :=
  block 10385 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10449 : Covers 10449 10513 :=
  block 10449 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10513 : Covers 10513 10577 :=
  block 10513 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10577 : Covers 10577 10641 :=
  block 10577 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10641 : Covers 10641 10705 :=
  block 10641 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10705 : Covers 10705 10769 :=
  block 10705 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10769 : Covers 10769 10833 :=
  block 10769 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10833 : Covers 10833 10897 :=
  block 10833 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10897 : Covers 10897 10961 :=
  block 10897 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk10961 : Covers 10961 11025 :=
  block 10961 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11025 : Covers 11025 11089 :=
  block 11025 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11089 : Covers 11089 11153 :=
  block 11089 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11153 : Covers 11153 11217 :=
  block 11153 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11217 : Covers 11217 11281 :=
  block 11217 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11281 : Covers 11281 11345 :=
  block 11281 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11345 : Covers 11345 11409 :=
  block 11345 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11409 : Covers 11409 11473 :=
  block 11409 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11473 : Covers 11473 11537 :=
  block 11473 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11537 : Covers 11537 11601 :=
  block 11537 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11601 : Covers 11601 11665 :=
  block 11601 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11665 : Covers 11665 11729 :=
  block 11665 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11729 : Covers 11729 11793 :=
  block 11729 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11793 : Covers 11793 11857 :=
  block 11793 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11857 : Covers 11857 11921 :=
  block 11857 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11921 : Covers 11921 11985 :=
  block 11921 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk11985 : Covers 11985 12049 :=
  block 11985 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk12049 : Covers 12049 12113 :=
  block 12049 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk12113 : Covers 12113 12177 :=
  block 12113 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk12177 : Covers 12177 12241 :=
  block 12177 64 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem chunk12241 : Covers 12241 12288 :=
  block 12241 47 (by decide +kernel)

private theorem group0 : Covers 10001 10641 :=
  (join (join (join chunk10001 chunk10065) (join chunk10129 (join chunk10193 chunk10257))) (join (join chunk10321 chunk10385) (join chunk10449 (join chunk10513 chunk10577))))

private theorem group10 : Covers 10641 11281 :=
  (join (join (join chunk10641 chunk10705) (join chunk10769 (join chunk10833 chunk10897))) (join (join chunk10961 chunk11025) (join chunk11089 (join chunk11153 chunk11217))))

private theorem group20 : Covers 11281 11921 :=
  (join (join (join chunk11281 chunk11345) (join chunk11409 (join chunk11473 chunk11537))) (join (join chunk11601 chunk11665) (join chunk11729 (join chunk11793 chunk11857))))

private theorem group30 : Covers 11921 12288 :=
  (join (join chunk11921 (join chunk11985 chunk12049)) (join chunk12113 (join chunk12177 chunk12241)))

private theorem firstInterval : Covers 10001 12288 :=
  (join (join group0 group10) (join group20 group30))

end OppermannBlocks

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro x hx hh
  exact OppermannBlocks.firstInterval x hx hh
