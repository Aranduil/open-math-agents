import OMAReductions.R_oeis_a370662_R2
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-
# Certified carry cover for exponents below 86,093,442

Credit: @retiredrats
Source: https://oeis.org/A370662

At a node, r = a + q*u with u < 3^n. The state x is congruent
to 2^a, and m to 2^q, modulo 3^54. If m = 1 mod p and the
representative gives a carry modulo p, it holds throughout the
node. Otherwise refine into u = 3w, 3w+1, 3w+2. At a leaf the
exponent is a and we check through position 54. A carry is tested
on (x + 3^54 - 1) so that zero remainders are harmless.

The bottom part is just evaluation of this verified predicate,
split into small subtrees to keep the memory requirement modest.
-/
namespace CarryCover

def top : ℕ := 3^54

def hit (x p : ℕ) : Bool := decide (p ≤ 2*((x+top-1)%p))

def finish (x : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ => false) (fun _ prev p => hit x p || prev (3*p))

def turn (x m : ℕ) := x*m%top

def branch : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun x _ p a _ => decide (a < 9) || finish x 38 p)
    (fun _ f x m p a q =>
      let M := turn (turn m m) m
      let y := turn x m
      (hit x p && decide (m%p=1)) ||
        (f x M (3*p) a (3*q) && f y M (3*p) (a+q) (3*q) &&
         f (turn y m) M (3*p) (a+2*q) (3*q)))

def Good (r : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ 54 ∧ 3^j ≤ 2*((2^r-1)%3^j)

theorem turn_ok {x m a b : ℕ} (hx : x ≡ 2^a [MOD top]) (hm : m ≡ 2^b [MOD top]) :
    turn x m ≡ 2^(a+b) [MOD top] := by
  rw [pow_add]
  exact (Nat.mod_modEq _ _).trans (hx.mul hm)

theorem carry {r x j : ℕ} (hj : j ≤ 54) (hx : x ≡ 2^r [MOD 3^j])
    (ok : hit x (3^j) = true) : Good r := by
  have top0 : top ≡ 0 [MOD 3^j] := by
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 hj)
  have t := hx.add top0
  rw [add_zero] at t
  have e : (x+top-1) % 3^j = (2^r-1) % 3^j := t.sub
    (by unfold top; exact Nat.succ_le_of_lt (by positivity)) (Nat.one_le_pow _ _ (by decide)) (Nat.ModEq.refl _)
  have h : 3^j ≤ 2*((x+top-1) % 3^j) := of_decide_eq_true ok
  exact ⟨j,hj,by rw [← e];exact h⟩

theorem finish_ok {r x : ℕ} (hx : x ≡ 2^r [MOD top]) (t j : ℕ)
    (size : j+t ≤ 55) (ok : finish x t (3^j) = true) : Good r := by
  induction t generalizing j with
  | zero => contradiction
  | succ t ih =>
    change (hit x (3^j) || finish x t (3*3^j)) = true at ok
    rw [Bool.or_eq_true,← pow_succ'] at ok
    rcases ok with h|h
    · exact carry (by omega : j ≤ 54) (Nat.ModEq.of_dvd (pow_dvd_pow _ (by omega : j ≤ 54)) hx) h
    · exact ih (j+1) (by omega) h

theorem sound (n : ℕ) {x m k a q : ℕ} (level : k+n=17)
    (hx : x ≡ 2^a [MOD top]) (hm : m ≡ 2^q [MOD top])
    (ok : branch n x m (3^k) a q = true)
    (u : ℕ) (hu : u < 3^n) (lo : 9 ≤ a+q*u) : Good (a+q*u) := by
  induction n generalizing x m k a q u with
  | zero =>
    have uz : u = 0 := by simpa using hu
    subst u
    simp only [mul_zero,add_zero] at lo ⊢
    change (decide (a < 9) || finish x 38 (3^k)) = true at ok
    rw [Bool.or_eq_true,decide_eq_true_eq] at ok
    exact finish_ok hx 38 k (by omega) (ok.resolve_left (by omega))
  | succ n ih =>
    let M := turn (turn m m) m
    let y := turn x m
    change ((hit x (3^k) && decide (m%3^k=1)) ||
        (branch n x M (3*3^k) a (3*q) &&
         branch n y M (3*3^k) (a+q) (3*q) &&
         branch n (turn y m) M (3*3^k) (a+2*q) (3*q))) = true at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,← pow_succ'] at ok
    rcases ok with ⟨h,e⟩|⟨⟨s,t⟩,w⟩
    · have v : 3^k ∣ top := pow_dvd_pow _ (by omega : k ≤ 54)
      have pos : 1 < 3^k := by
        have := Nat.mod_lt m (show 0 < 3^k by positivity)
        omega
      have mo : m ≡ 1 [MOD 3^k] := e.trans (Nat.mod_eq_of_lt pos).symm
      have pm : 2^(q*u) ≡ 1 [MOD 3^k] := by
        rw [pow_mul]
        simpa only [one_pow] using (((Nat.ModEq.of_dvd v hm).symm.trans mo).pow u)
      apply carry (by omega : k ≤ 54) _ h
      rw [pow_add]
      simpa only [mul_one] using (Nat.ModEq.of_dvd v hx).mul pm.symm
    · have next : M ≡ 2^(3*q) [MOD top] := by
        rw [show 3*q=q+q+q by omega]
        exact turn_ok (turn_ok hm hm) hm
      have mid : y ≡ 2^(a+q) [MOD top] := turn_ok hx hm
      have last : turn y m ≡ 2^(a+2*q) [MOD top] := by
        rw [show a+2*q=a+q+q by omega]
        exact turn_ok mid hm
      have h : u/3 < 3^n := by rw [pow_succ] at hu;omega
      have j : k+1+n=17 := by omega
      rcases (show u=3*(u/3) ∨ u=3*(u/3)+1 ∨ u=3*(u/3)+2 by omega) with e|e|e
      · have g : a+q*u = a+3*q*(u/3) := by
          calc
            _ = a+q*(3*(u/3)) := congrArg (fun z => a+q*z) e
            _ = _ := by ring
        rw [g] at lo ⊢
        exact ih j hx next s _ h lo
      · have g : a+q*u = a+q+3*q*(u/3) := by
          calc
            _ = a+q*(3*(u/3)+1) := congrArg (fun z => a+q*z) e
            _ = _ := by ring
        rw [g] at lo ⊢
        exact ih j mid next t _ h lo
      · have g : a+q*u = a+2*q+3*q*(u/3) := by
          calc
            _ = a+q*(3*(u/3)+2) := congrArg (fun z => a+q*z) e
            _ = _ := by ring
        rw [g] at lo ⊢
        exact ih j last next w _ h lo

theorem combine (n x m p a q : ℕ)
    (s : branch n x (turn (turn m m) m) (3*p) a (3*q) = true)
    (t : branch n (turn x m) (turn (turn m m) m) (3*p) (a+q) (3*q) = true)
    (u : branch n (turn (turn x m) m) (turn (turn m m) m) (3*p)
      (a+2*q) (3*q) = true) : branch (n+1) x m p a q = true := by
  change ((hit x p && decide (m%p=1)) ||
    (branch n x (turn (turn m m) m) (3*p) a (3*q) &&
     branch n (turn x m) (turn (turn m m) m) (3*p) (a+q) (3*q) &&
     branch n (turn (turn x m) m) (turn (turn m m) m) (3*p)
       (a+2*q) (3*q))) = true
  rw [s,t,u]
  simp

theorem cover
    (even : branch 16 1 4 3 0 2 = true) (odd : branch 16 2 4 3 1 2 = true)
    (r : ℕ) (hr : 9 ≤ r) (hi : r < 2*3^16) : Good r := by
  have h : r/2 < 3^16 := by omega
  have pm : 4 ≡ 2^2 [MOD top] := by rfl
  rcases (show r=0+2*(r/2) ∨ r=1+2*(r/2) by omega) with e|e
  · have t := sound 16 (x:=1) (k:=1) (a:=0) (by decide) (by rfl) pm even (r/2) h (by omega)
    rwa [← e] at t
  · have t := sound 16 (x:=2) (k:=1) (a:=1) (by decide) (by rfl) pm odd (r/2) h (by omega)
    rwa [← e] at t

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_0 : branch 10 1 13877346645053021374849549 2187 0 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_486 : branch 10 35715058746091161041936485 13877346645053021374849549 2187 486 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_972 : branch 10 57578839270452769863985291 13877346645053021374849549 2187 972 1458 = true :=
  by decide +kernel

theorem node5_0 : branch 11 1 35715058746091161041936485 729 0 486 = true :=
  combine 10 1 35715058746091161041936485 729 0 486 node6_0 node6_486 node6_972

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_162 : branch 10 21766076652788503583508181 13877346645053021374849549 2187 162 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_648 : branch 10 34279980708458320728506821 13877346645053021374849549 2187 648 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1134 : branch 10 8520156228679571835141859 13877346645053021374849549 2187 1134 1458 = true :=
  by decide +kernel

theorem node5_162 : branch 11 21766076652788503583508181 35715058746091161041936485 729 162 486 = true :=
  combine 10 21766076652788503583508181 35715058746091161041936485 729 162 486 node6_162 node6_648 node6_1134

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_324 : branch 11 35431314645333610219213198 35715058746091161041936485 729 324 486 = true :=
  by decide +kernel

theorem node4_0 : branch 12 1 21766076652788503583508181 243 0 162 = true :=
  combine 11 1 21766076652788503583508181 243 0 162 node5_0 node5_162 node5_324

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_54 : branch 11 18014398509481984 35715058746091161041936485 729 54 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_216 : branch 10 42222090776900128400900107 13877346645053021374849549 2187 216 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_702 : branch 10 5209908029320375772429950 13877346645053021374849549 2187 702 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1188 : branch 10 28577285048956886943383188 13877346645053021374849549 2187 1188 1458 = true :=
  by decide +kernel

theorem node5_216 : branch 11 42222090776900128400900107 35715058746091161041936485 729 216 486 = true :=
  combine 10 42222090776900128400900107 35715058746091161041936485 729 216 486 node6_216 node6_702 node6_1188

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_378 : branch 10 55886034118496002774994179 13877346645053021374849549 2187 378 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_864 : branch 10 40113376955724742041361861 13877346645053021374849549 2187 864 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1350 : branch 10 51530273837244221961191311 13877346645053021374849549 2187 1350 1458 = true :=
  by decide +kernel

theorem node5_378 : branch 11 55886034118496002774994179 35715058746091161041936485 729 378 486 = true :=
  combine 10 55886034118496002774994179 35715058746091161041936485 729 378 486 node6_378 node6_864 node6_1350

theorem node4_54 : branch 12 18014398509481984 21766076652788503583508181 243 54 162 = true :=
  combine 11 18014398509481984 21766076652788503583508181 243 54 162 node5_54 node5_216 node5_378

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_108 : branch 12 48525817947106667679221365 21766076652788503583508181 243 108 162 = true :=
  by decide +kernel

theorem node3_0 : branch 13 1 18014398509481984 81 0 54 = true :=
  combine 12 1 18014398509481984 81 0 54 node4_0 node4_54 node4_108

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_18 : branch 12 262144 21766076652788503583508181 243 18 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_72 : branch 10 4722366482869645213696 13877346645053021374849549 2187 72 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_558 : branch 10 42191989430399062943995783 13877346645053021374849549 2187 558 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1044 : branch 10 35886640746833530782541354 13877346645053021374849549 2187 1044 1458 = true :=
  by decide +kernel

theorem node5_72 : branch 11 4722366482869645213696 35715058746091161041936485 729 72 486 = true :=
  combine 10 4722366482869645213696 35715058746091161041936485 729 72 486 node6_72 node6_558 node6_1044

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_234 : branch 11 46823461062298056692881948 35715058746091161041936485 729 234 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_396 : branch 10 1937150106553110865272085 13877346645053021374849549 2187 396 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_882 : branch 10 31547473760623638747869038 13877346645053021374849549 2187 882 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1368 : branch 10 51899510337375597517991746 13877346645053021374849549 2187 1368 1458 = true :=
  by decide +kernel

theorem node5_396 : branch 11 1937150106553110865272085 35715058746091161041936485 729 396 486 = true :=
  combine 10 1937150106553110865272085 35715058746091161041936485 729 396 486 node6_396 node6_882 node6_1368

theorem node4_72 : branch 12 4722366482869645213696 21766076652788503583508181 243 72 162 = true :=
  combine 11 4722366482869645213696 21766076652788503583508181 243 72 162 node5_72 node5_234 node5_396

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_126 : branch 10 31852615292914351432916458 13877346645053021374849549 2187 126 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_612 : branch 10 49357767310430233200744745 13877346645053021374849549 2187 612 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1098 : branch 10 15425240303963554095014767 13877346645053021374849549 2187 1098 1458 = true :=
  by decide +kernel

theorem node5_126 : branch 11 31852615292914351432916458 35715058746091161041936485 729 126 486 = true :=
  combine 10 31852615292914351432916458 35715058746091161041936485 729 126 486 node6_126 node6_612 node6_1098

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_288 : branch 10 3653579940972272789271760 13877346645053021374849549 2187 288 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_774 : branch 10 12649378903691397510193669 13877346645053021374849549 2187 774 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1260 : branch 10 43412000888899090001400724 13877346645053021374849549 2187 1260 1458 = true :=
  by decide +kernel

theorem node5_288 : branch 11 3653579940972272789271760 35715058746091161041936485 729 288 486 = true :=
  combine 10 3653579940972272789271760 35715058746091161041936485 729 288 486 node6_288 node6_774 node6_1260

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_450 : branch 11 43221787498977331252390903 35715058746091161041936485 729 450 486 = true :=
  by decide +kernel

theorem node4_126 : branch 12 31852615292914351432916458 21766076652788503583508181 243 126 162 = true :=
  combine 11 31852615292914351432916458 21766076652788503583508181 243 126 162 node5_126 node5_288 node5_450

theorem node3_18 : branch 13 262144 18014398509481984 81 18 54 = true :=
  combine 12 262144 18014398509481984 81 18 54 node4_18 node4_72 node4_126

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_36 : branch 13 68719476736 18014398509481984 81 36 54 = true :=
  by decide +kernel

theorem node2_0 : branch 14 1 262144 27 0 18 = true :=
  combine 13 1 262144 27 0 18 node3_0 node3_18 node3_36

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_6 : branch 13 64 18014398509481984 81 6 54 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_24 : branch 10 16777216 13877346645053021374849549 2187 24 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_510 : branch 10 216731515656562892268949 13877346645053021374849549 2187 510 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_996 : branch 10 1207191540119645784637018 13877346645053021374849549 2187 996 1458 = true :=
  by decide +kernel

theorem node5_24 : branch 11 16777216 35715058746091161041936485 729 24 486 = true :=
  combine 10 16777216 35715058746091161041936485 729 24 486 node6_24 node6_510 node6_996

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_186 : branch 10 43119157477368027400832179 13877346645053021374849549 2187 186 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_672 : branch 10 52009669949579213006447299 13877346645053021374849549 2187 672 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1158 : branch 10 3805111454173938580186378 13877346645053021374849549 2187 1158 1458 = true :=
  by decide +kernel

theorem node5_186 : branch 11 43119157477368027400832179 35715058746091161041936485 729 186 486 = true :=
  combine 10 43119157477368027400832179 35715058746091161041936485 729 186 486 node6_186 node6_672 node6_1158

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_348 : branch 11 50519087199399370079615311 35715058746091161041936485 729 348 486 = true :=
  by decide +kernel

theorem node4_24 : branch 12 16777216 21766076652788503583508181 243 24 162 = true :=
  combine 11 16777216 21766076652788503583508181 243 24 162 node5_24 node5_186 node5_348

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_78 : branch 11 302231454903657293676544 35715058746091161041936485 729 78 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_240 : branch 10 31064920832032584134546053 13877346645053021374849549 2187 240 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_726 : branch 10 33321659614851673823877019 13877346645053021374849549 2187 726 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1212 : branch 10 27481952834946706814491834 13877346645053021374849549 2187 1212 1458 = true :=
  by decide +kernel

theorem node5_240 : branch 11 31064920832032584134546053 35715058746091161041936485 729 240 486 = true :=
  combine 10 31064920832032584134546053 35715058746091161041936485 729 240 486 node6_240 node6_726 node6_1212

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_402 : branch 10 7678132813318975996633102 13877346645053021374849549 2187 402 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_888 : branch 10 41947262576550850390352686 13877346645053021374849549 2187 888 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1374 : branch 10 7033652418754838799232111 13877346645053021374849549 2187 1374 1458 = true :=
  by decide +kernel

theorem node5_402 : branch 11 7678132813318975996633102 35715058746091161041936485 729 402 486 = true :=
  combine 10 7678132813318975996633102 35715058746091161041936485 729 402 486 node6_402 node6_888 node6_1374

theorem node4_78 : branch 12 302231454903657293676544 21766076652788503583508181 243 78 162 = true :=
  combine 11 302231454903657293676544 21766076652788503583508181 243 78 162 node5_78 node5_240 node5_402

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_132 : branch 12 3326583640116402542997397 21766076652788503583508181 243 132 162 = true :=
  by decide +kernel

theorem node3_24 : branch 13 16777216 18014398509481984 81 24 54 = true :=
  combine 12 16777216 18014398509481984 81 24 54 node4_24 node4_78 node4_132

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_42 : branch 12 4398046511104 21766076652788503583508181 243 42 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_96 : branch 11 28220716123776295232540158 35715058746091161041936485 729 96 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_258 : branch 10 18987475610656145130080365 13877346645053021374849549 2187 258 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_744 : branch 10 52244427011576434767642232 13877346645053021374849549 2187 744 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1230 : branch 10 58126657636516135709294686 13877346645053021374849549 2187 1230 1458 = true :=
  by decide +kernel

theorem node5_258 : branch 11 18987475610656145130080365 35715058746091161041936485 729 258 486 = true :=
  combine 10 18987475610656145130080365 35715058746091161041936485 729 258 486 node6_258 node6_744 node6_1230

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_420 : branch 10 39601328464057597912971091 13877346645053021374849549 2187 420 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_906 : branch 10 49783855467797216143170715 13877346645053021374849549 2187 906 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1392 : branch 10 17918769674249523011027332 13877346645053021374849549 2187 1392 1458 = true :=
  by decide +kernel

theorem node5_420 : branch 11 39601328464057597912971091 35715058746091161041936485 729 420 486 = true :=
  combine 10 39601328464057597912971091 35715058746091161041936485 729 420 486 node6_420 node6_906 node6_1392

theorem node4_96 : branch 12 28220716123776295232540158 21766076652788503583508181 243 96 162 = true :=
  combine 11 28220716123776295232540158 21766076652788503583508181 243 96 162 node5_96 node5_258 node5_420

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_150 : branch 10 30485657085493114418664844 13877346645053021374849549 2187 150 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_636 : branch 10 57973548868193608895652238 13877346645053021374849549 2187 636 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1122 : branch 10 33236585566490590651132453 13877346645053021374849549 2187 1122 1458 = true :=
  by decide +kernel

theorem node5_150 : branch 11 30485657085493114418664844 35715058746091161041936485 729 150 486 = true :=
  combine 10 30485657085493114418664844 35715058746091161041936485 729 150 486 node6_150 node6_636 node6_1122

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_312 : branch 11 40923577479835641024883711 35715058746091161041936485 729 312 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_474 : branch 10 30261915188531361904605319 13877346645053021374849549 2187 474 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_960 : branch 10 4514415397762244065360759 13877346645053021374849549 2187 960 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1446 : branch 10 30597304831102632239786539 13877346645053021374849549 2187 1446 1458 = true :=
  by decide +kernel

theorem node5_474 : branch 11 30261915188531361904605319 35715058746091161041936485 729 474 486 = true :=
  combine 10 30261915188531361904605319 35715058746091161041936485 729 474 486 node6_474 node6_960 node6_1446

theorem node4_150 : branch 12 30485657085493114418664844 21766076652788503583508181 243 150 162 = true :=
  combine 11 30485657085493114418664844 21766076652788503583508181 243 150 162 node5_150 node5_312 node5_474

theorem node3_42 : branch 13 4398046511104 18014398509481984 81 42 54 = true :=
  combine 12 4398046511104 18014398509481984 81 42 54 node4_42 node4_96 node4_150

theorem node2_6 : branch 14 64 262144 27 6 18 = true :=
  combine 13 64 262144 27 6 18 node3_6 node3_24 node3_42

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node2_12 : branch 14 4096 262144 27 12 18 = true :=
  by decide +kernel

theorem node1_0 : branch 15 1 64 9 0 6 = true :=
  combine 14 1 64 9 0 6 node2_0 node2_6 node2_12

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_2 : branch 10 4 13877346645053021374849549 2187 2 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_488 : branch 10 26560760978284524786965602 13877346645053021374849549 2187 488 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_974 : branch 10 55866146072690900384770657 13877346645053021374849549 2187 974 1458 = true :=
  by decide +kernel

theorem node5_2 : branch 11 4 35715058746091161041936485 729 2 486 = true :=
  combine 10 4 35715058746091161041936485 729 2 486 node6_2 node6_488 node6_974

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_164 : branch 10 28914569608113954643642555 13877346645053021374849549 2187 164 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_650 : branch 10 20820448827753163533246946 13877346645053021374849549 2187 650 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1136 : branch 10 34080624914718287340567436 13877346645053021374849549 2187 1136 1458 = true :=
  by decide +kernel

theorem node5_164 : branch 11 28914569608113954643642555 35715058746091161041936485 729 164 486 = true :=
  combine 10 28914569608113954643642555 35715058746091161041936485 729 164 486 node6_164 node6_650 node6_1136

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_326 : branch 11 25425784575254321496072454 35715058746091161041936485 729 326 486 = true :=
  by decide +kernel

theorem node4_2 : branch 12 4 21766076652788503583508181 243 2 162 = true :=
  combine 11 4 21766076652788503583508181 243 2 162 node5_2 node5_164 node5_326

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_56 : branch 10 72057594037927936 13877346645053021374849549 2187 56 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_542 : branch 10 3834643639824928237687987 13877346645053021374849549 2187 542 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1028 : branch 10 37314833474221702632910930 13877346645053021374849549 2187 1028 1458 = true :=
  by decide +kernel

theorem node5_56 : branch 11 72057594037927936 35715058746091161041936485 729 56 486 = true :=
  combine 10 72057594037927936 35715058746091161041936485 729 56 486 node6_56 node6_542 node6_1028

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_218 : branch 10 52588889101520394222820090 13877346645053021374849549 2187 218 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_704 : branch 10 20839632117281503089719800 13877346645053021374849549 2187 704 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1190 : branch 10 56159403192787488083142583 13877346645053021374849549 2187 1190 1458 = true :=
  by decide +kernel

theorem node5_218 : branch 11 52588889101520394222820090 35715058746091161041936485 729 218 486 = true :=
  combine 10 52588889101520394222820090 35715058746091161041936485 729 218 486 node6_218 node6_704 node6_1190

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_380 : branch 11 49094925464863832028806209 35715058746091161041936485 729 380 486 = true :=
  by decide +kernel

theorem node4_56 : branch 12 72057594037927936 21766076652788503583508181 243 56 162 = true :=
  combine 11 72057594037927936 21766076652788503583508181 243 56 162 node5_56 node5_218 node5_380

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_110 : branch 12 19654060779306491645714953 21766076652788503583508181 243 110 162 = true :=
  by decide +kernel

theorem node3_2 : branch 13 4 18014398509481984 81 2 54 = true :=
  combine 12 4 18014398509481984 81 2 54 node4_2 node4_56 node4_110

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_20 : branch 10 1048576 13877346645053021374849549 2187 20 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_506 : branch 10 10916621407798546372714966 13877346645053021374849549 2187 506 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_992 : branch 10 21881600847397500245436127 13877346645053021374849549 2187 992 1458 = true :=
  by decide +kernel

theorem node5_20 : branch 11 1048576 35715058746091161041936485 729 20 486 = true :=
  combine 10 1048576 35715058746091161041936485 729 20 486 node6_20 node6_506 node6_992

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_182 : branch 11 20866740155785520365798939 35715058746091161041936485 729 182 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_344 : branch 10 35866670014172494205820427 13877346645053021374849549 2187 344 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_830 : branch 10 25644965441877520211182135 13877346645053021374849549 2187 830 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1316 : branch 10 37665456630331545150218293 13877346645053021374849549 2187 1316 1458 = true :=
  by decide +kernel

theorem node5_344 : branch 11 35866670014172494205820427 35715058746091161041936485 729 344 486 = true :=
  combine 10 35866670014172494205820427 35715058746091161041936485 729 344 486 node6_344 node6_830 node6_1316

theorem node4_20 : branch 12 1048576 21766076652788503583508181 243 20 162 = true :=
  combine 11 1048576 21766076652788503583508181 243 20 162 node5_20 node5_182 node5_344

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_74 : branch 10 18889465931478580854784 13877346645053021374849549 2187 74 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_560 : branch 10 52468483715516132395202794 13877346645053021374849549 2187 560 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1046 : branch 10 27247088981254003749385078 13877346645053021374849549 2187 1046 1458 = true :=
  by decide +kernel

theorem node5_74 : branch 11 18889465931478580854784 35715058746091161041936485 729 74 486 = true :=
  combine 10 18889465931478580854784 35715058746091161041936485 729 74 486 node6_74 node6_560 node6_1046

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_236 : branch 11 12844633240072047700357285 35715058746091161041936485 729 236 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_398 : branch 10 7748600426212443461088340 13877346645053021374849549 2187 398 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_884 : branch 10 9890421036414435610695814 13877346645053021374849549 2187 884 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1370 : branch 10 33148830340382211000796477 13877346645053021374849549 2187 1370 1458 = true :=
  by decide +kernel

theorem node5_398 : branch 11 7748600426212443461088340 35715058746091161041936485 729 398 486 = true :=
  combine 10 7748600426212443461088340 35715058746091161041936485 729 398 486 node6_398 node6_884 node6_1370

theorem node4_74 : branch 12 18889465931478580854784 21766076652788503583508181 243 74 162 = true :=
  combine 11 18889465931478580854784 21766076652788503583508181 243 74 162 node5_74 node5_236 node5_398

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_128 : branch 12 11110987165577286350885494 21766076652788503583508181 243 128 162 = true :=
  by decide +kernel

theorem node3_20 : branch 13 1048576 18014398509481984 81 20 54 = true :=
  combine 12 1048576 18014398509481984 81 20 54 node4_20 node4_74 node4_128

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_38 : branch 13 274877906944 18014398509481984 81 38 54 = true :=
  by decide +kernel

theorem node2_2 : branch 14 4 262144 27 2 18 = true :=
  combine 13 4 262144 27 2 18 node3_2 node3_20 node3_38

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_8 : branch 10 256 13877346645053021374849549 2187 8 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_494 : branch 10 13546329522047855344483627 13877346645053021374849549 2187 494 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_980 : branch 10 28299391466773983511521739 13877346645053021374849549 2187 980 1458 = true :=
  by decide +kernel

theorem node5_8 : branch 11 256 35715058746091161041936485 729 8 486 = true :=
  combine 10 256 35715058746091161041936485 729 8 486 node6_8 node6_494 node6_980

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_170 : branch 11 47890607825051246791028281 35715058746091161041936485 729 170 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_332 : branch 10 57207313734194964108102493 13877346645053021374849549 2187 332 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_818 : branch 10 9787796328255976232150881 13877346645053021374849549 2187 818 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1304 : branch 10 29126654309049192863803822 13877346645053021374849549 2187 1304 1458 = true :=
  by decide +kernel

theorem node5_332 : branch 11 57207313734194964108102493 35715058746091161041936485 729 332 486 = true :=
  combine 10 57207313734194964108102493 35715058746091161041936485 729 332 486 node6_332 node6_818 node6_1304

theorem node4_8 : branch 12 256 21766076652788503583508181 243 8 162 = true :=
  combine 11 256 21766076652788503583508181 243 8 162 node5_8 node5_170 node5_332

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_62 : branch 10 4611686018427387904 13877346645053021374849549 2187 62 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_548 : branch 10 12818244936635168450470492 13877346645053021374849549 2187 548 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1034 : branch 10 4010125225546521200302591 13877346645053021374849549 2187 1034 1458 = true :=
  by decide +kernel

theorem node5_62 : branch 11 4611686018427387904 35715058746091161041936485 729 62 486 = true :=
  combine 10 4611686018427387904 35715058746091161041936485 729 62 486 node6_62 node6_548 node6_1034

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_224 : branch 11 51153893324021827908246127 35715058746091161041936485 729 224 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_386 : branch 10 1989431587122026562528250 13877346645053021374849549 2187 386 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_872 : branch 10 34670788130483457079966672 13877346645053021374849549 2187 872 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1358 : branch 10 49909539647467332036797422 13877346645053021374849549 2187 1358 1458 = true :=
  by decide +kernel

theorem node5_386 : branch 11 1989431587122026562528250 35715058746091161041936485 729 386 486 = true :=
  combine 10 1989431587122026562528250 35715058746091161041936485 729 386 486 node6_386 node6_872 node6_1358

theorem node4_62 : branch 12 4611686018427387904 21766076652788503583508181 243 62 162 = true :=
  combine 11 4611686018427387904 21766076652788503583508181 243 62 162 node5_62 node5_224 node5_386

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_116 : branch 12 36715412811774211827563443 21766076652788503583508181 243 116 162 = true :=
  by decide +kernel

theorem node3_8 : branch 13 256 18014398509481984 81 8 54 = true :=
  combine 12 256 18014398509481984 81 8 54 node4_8 node4_62 node4_116

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_26 : branch 10 67108864 13877346645053021374849549 2187 26 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_512 : branch 10 866926062626251569075796 13877346645053021374849549 2187 512 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_998 : branch 10 4828766160478583138548072 13877346645053021374849549 2187 998 1458 = true :=
  by decide +kernel

theorem node5_26 : branch 11 67108864 35715058746091161041936485 729 26 486 = true :=
  combine 10 67108864 35715058746091161041936485 729 26 486 node6_26 node6_512 node6_998

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_188 : branch 10 56177155903391990222548378 13877346645053021374849549 2187 188 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_674 : branch 10 33589468789196672954618689 13877346645053021374849549 2187 674 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1160 : branch 10 15220445816695754320745512 13877346645053021374849549 2187 1160 1458 = true :=
  by decide +kernel

theorem node5_188 : branch 11 56177155903391990222548378 35715058746091161041936485 729 188 486 = true :=
  combine 10 56177155903391990222548378 35715058746091161041936485 729 188 486 node6_188 node6_674 node6_1160

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_350 : branch 11 27627137788477301247290737 35715058746091161041936485 729 350 486 = true :=
  by decide +kernel

theorem node4_26 : branch 12 67108864 21766076652788503583508181 243 26 162 = true :=
  combine 11 67108864 21766076652788503583508181 243 26 162 node5_26 node5_188 node5_350

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_80 : branch 10 1208925819614629174706176 13877346645053021374849549 2187 80 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_566 : branch 10 43447948619749070940739183 13877346645053021374849549 2187 566 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1052 : branch 10 57471321712094508939330091 13877346645053021374849549 2187 1052 1458 = true :=
  by decide +kernel

theorem node5_80 : branch 11 1208925819614629174706176 35715058746091161041936485 729 80 486 = true :=
  combine 10 1208925819614629174706176 35715058746091161041936485 729 80 486 node6_80 node6_566 node6_1052

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_242 : branch 10 7960209322050217157403874 13877346645053021374849549 2187 242 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_728 : branch 10 16987164453326575914727738 13877346645053021374849549 2187 728 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1214 : branch 10 51778074336746767567577167 13877346645053021374849549 2187 1214 1458 = true :=
  by decide +kernel

theorem node5_242 : branch 11 7960209322050217157403874 35715058746091161041936485 729 242 486 = true :=
  combine 10 7960209322050217157403874 35715058746091161041936485 729 242 486 node6_242 node6_728 node6_1214

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_404 : branch 11 30712531253275903986532408 35715058746091161041936485 729 404 486 = true :=
  by decide +kernel

theorem node4_80 : branch 12 1208925819614629174706176 21766076652788503583508181 243 80 162 = true :=
  combine 11 1208925819614629174706176 21766076652788503583508181 243 80 162 node5_80 node5_242 node5_404

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_134 : branch 12 13306334560465610171989588 21766076652788503583508181 243 134 162 = true :=
  by decide +kernel

theorem node3_26 : branch 13 67108864 18014398509481984 81 26 54 = true :=
  combine 12 67108864 18014398509481984 81 26 54 node4_26 node4_80 node4_134

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_44 : branch 13 17592186044416 18014398509481984 81 44 54 = true :=
  by decide +kernel

theorem node2_8 : branch 14 256 262144 27 8 18 = true :=
  combine 13 256 262144 27 8 18 node3_8 node3_26 node3_44

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node2_14 : branch 14 16384 262144 27 14 18 = true :=
  by decide +kernel

theorem node1_2 : branch 15 4 64 9 2 6 = true :=
  combine 14 4 64 9 2 6 node2_2 node2_8 node2_14

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node1_4 : branch 15 16 64 9 4 6 = true :=
  by decide +kernel

theorem node0_0 : branch 16 1 4 3 0 2 = true :=
  combine 15 1 4 3 0 2 node1_0 node1_2 node1_4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1 : branch 10 2 13877346645053021374849549 2187 1 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_487 : branch 10 13280380489142262393482801 13877346645053021374849549 2187 487 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_973 : branch 10 57007941537865480037580413 13877346645053021374849549 2187 973 1458 = true :=
  by decide +kernel

theorem node5_1 : branch 11 2 35715058746091161041936485 729 1 486 = true :=
  combine 10 2 35715058746091161041936485 729 1 486 node6_1 node6_487 node6_973

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_163 : branch 11 43532153305577007167016362 35715058746091161041936485 729 163 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_325 : branch 10 12712892287627160748036227 13877346645053021374849549 2187 325 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_811 : branch 10 54137550778828305307723289 13877346645053021374849549 2187 811 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1297 : branch 10 15673575878221962674508356 13877346645053021374849549 2187 1297 1458 = true :=
  by decide +kernel

theorem node5_325 : branch 11 12712892287627160748036227 35715058746091161041936485 729 325 486 = true :=
  combine 10 12712892287627160748036227 35715058746091161041936485 729 325 486 node6_325 node6_811 node6_1297

theorem node4_1 : branch 12 2 21766076652788503583508181 243 1 162 = true :=
  combine 11 2 21766076652788503583508181 243 1 162 node5_1 node5_163 node5_325

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_55 : branch 12 36028797018963968 21766076652788503583508181 243 55 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_109 : branch 10 38901898891173275668052561 13877346645053021374849549 2187 109 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_595 : branch 10 39402910230196482327539090 13877346645053021374849549 2187 595 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1081 : branch 10 23251228270207446684782054 13877346645053021374849549 2187 1081 1458 = true :=
  by decide +kernel

theorem node5_109 : branch 11 38901898891173275668052561 35715058746091161041936485 729 109 486 = true :=
  combine 10 38901898891173275668052561 35715058746091161041936485 729 109 486 node6_109 node6_595 node6_1081

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_271 : branch 11 53003456366021293515038174 35715058746091161041936485 729 271 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_433 : branch 10 54849774602389150062814790 13877346645053021374849549 2187 433 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_919 : branch 10 25238389874856036148242083 13877346645053021374849549 2187 919 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1405 : branch 10 20624975778981847791117188 13877346645053021374849549 2187 1405 1458 = true :=
  by decide +kernel

theorem node5_433 : branch 11 54849774602389150062814790 35715058746091161041936485 729 433 486 = true :=
  combine 10 54849774602389150062814790 35715058746091161041936485 729 433 486 node6_433 node6_919 node6_1405

theorem node4_109 : branch 12 38901898891173275668052561 21766076652788503583508181 243 109 162 = true :=
  combine 11 38901898891173275668052561 21766076652788503583508181 243 109 162 node5_109 node5_271 node5_433

theorem node3_1 : branch 13 2 18014398509481984 81 1 54 = true :=
  combine 12 2 18014398509481984 81 1 54 node4_1 node4_55 node4_109

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_19 : branch 13 524288 18014398509481984 81 19 54 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_37 : branch 10 137438953472 13877346645053021374849549 2187 37 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_523 : branch 10 30972466167361422755525138 13877346645053021374849549 2187 523 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1009 : branch 10 3857806143328120380122726 13877346645053021374849549 2187 1009 1458 = true :=
  by decide +kernel

theorem node5_37 : branch 11 137438953472 35715058746091161041936485 729 37 486 = true :=
  combine 10 137438953472 35715058746091161041936485 729 37 486 node6_37 node6_523 node6_1009

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_199 : branch 10 30635498133557908187323862 13877346645053021374849549 2187 199 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_685 : branch 10 93205678395597327505145 13877346645053021374849549 2187 685 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1171 : branch 10 3213998963432854837677992 13877346645053021374849549 2187 1171 1458 = true :=
  by decide +kernel

theorem node5_199 : branch 11 30635498133557908187323862 35715058746091161041936485 729 199 486 = true :=
  combine 10 30635498133557908187323862 35715058746091161041936485 729 199 486 node6_199 node6_685 node6_1171

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_361 : branch 11 684086843534875701794939 35715058746091161041936485 729 361 486 = true :=
  by decide +kernel

theorem node4_37 : branch 12 137438953472 21766076652788503583508181 243 37 162 = true :=
  combine 11 137438953472 21766076652788503583508181 243 37 162 node5_37 node5_199 node5_361

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_91 : branch 12 33591124443078042801861350 21766076652788503583508181 243 91 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_145 : branch 10 37296262410821697132077132 13877346645053021374849549 2187 145 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_631 : branch 10 5446031964821054008638518 13877346645053021374849549 2187 631 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1117 : branch 10 35565049644507866399017052 13877346645053021374849549 2187 1117 1458 = true :=
  by decide +kernel

theorem node5_145 : branch 11 37296262410821697132077132 35715058746091161041936485 729 145 486 = true :=
  combine 10 37296262410821697132077132 35715058746091161041936485 729 145 486 node6_145 node6_631 node6_1117

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_307 : branch 10 17633475328349880569949851 13877346645053021374849549 2187 307 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_793 : branch 10 56360935842690254800338560 13877346645053021374849549 2187 793 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1279 : branch 10 2561679216335238766736222 13877346645053021374849549 2187 1279 1458 = true :=
  by decide +kernel

theorem node5_307 : branch 11 17633475328349880569949851 35715058746091161041936485 729 307 486 = true :=
  combine 10 17633475328349880569949851 35715058746091161041936485 729 307 486 node6_307 node6_793 node6_1279

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_469 : branch 11 2762864130986606924843609 35715058746091161041936485 729 469 486 = true :=
  by decide +kernel

theorem node4_145 : branch 12 37296262410821697132077132 21766076652788503583508181 243 145 162 = true :=
  combine 11 37296262410821697132077132 21766076652788503583508181 243 145 162 node5_145 node5_307 node5_469

theorem node3_37 : branch 13 137438953472 18014398509481984 81 37 54 = true :=
  combine 12 137438953472 18014398509481984 81 37 54 node4_37 node4_91 node4_145

theorem node2_1 : branch 14 2 262144 27 1 18 = true :=
  combine 13 2 262144 27 1 18 node3_1 node3_19 node3_37

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node2_7 : branch 14 128 262144 27 7 18 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_13 : branch 12 8192 21766076652788503583508181 243 13 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_67 : branch 11 147573952589676412928 35715058746091161041936485 729 67 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_229 : branch 10 8731950283576821732951332 13877346645053021374849549 2187 229 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_715 : branch 10 55809352964154574690156523 13877346645053021374849549 2187 715 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1201 : branch 10 52427683818577586374645871 13877346645053021374849549 2187 1201 1458 = true :=
  by decide +kernel

theorem node5_229 : branch 11 8731950283576821732951332 35715058746091161041936485 729 229 486 = true :=
  combine 10 8731950283576821732951332 35715058746091161041936485 729 229 486 node6_229 node6_715 node6_1201

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_391 : branch 10 5512073784864790310513831 13877346645053021374849549 2187 391 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_877 : branch 10 4620217117709492441520293 13877346645053021374849549 2187 877 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1363 : branch 10 27062369636873013536982941 13877346645053021374849549 2187 1363 1458 = true :=
  by decide +kernel

theorem node5_391 : branch 11 5512073784864790310513831 35715058746091161041936485 729 391 486 = true :=
  combine 10 5512073784864790310513831 35715058746091161041936485 729 391 486 node6_391 node6_877 node6_1363

theorem node4_67 : branch 12 147573952589676412928 21766076652788503583508181 243 67 162 = true :=
  combine 11 147573952589676412928 21766076652788503583508181 243 67 162 node5_67 node5_229 node5_391

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_121 : branch 10 11898469915973584674226796 13877346645053021374849549 2187 121 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_607 : branch 10 28800119448625972767393665 13877346645053021374849549 2187 607 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1093 : branch 10 45911520793123907698586531 13877346645053021374849549 2187 1093 1458 = true :=
  by decide +kernel

theorem node5_121 : branch 11 11898469915973584674226796 35715058746091161041936485 729 121 486 = true :=
  combine 10 11898469915973584674226796 35715058746091161041936485 729 121 486 node6_121 node6_607 node6_1093

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_283 : branch 10 29189042874675413369859827 13877346645053021374849549 2187 283 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_769 : branch 10 34921699436295391613362715 13877346645053021374849549 2187 769 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1255 : branch 10 23162776403918118946440086 13877346645053021374849549 2187 1255 1458 = true :=
  by decide +kernel

theorem node5_283 : branch 11 29189042874675413369859827 35715058746091161041936485 729 283 486 = true :=
  combine 10 29189042874675413369859827 35715058746091161041936485 729 283 486 node6_283 node6_769 node6_1255

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_445 : branch 11 32242728642208073312156993 35715058746091161041936485 729 445 486 = true :=
  by decide +kernel

theorem node4_121 : branch 12 11898469915973584674226796 21766076652788503583508181 243 121 162 = true :=
  combine 11 11898469915973584674226796 21766076652788503583508181 243 121 162 node5_121 node5_283 node5_445

theorem node3_13 : branch 13 8192 18014398509481984 81 13 54 = true :=
  combine 12 8192 18014398509481984 81 13 54 node4_13 node4_67 node4_121

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_31 : branch 13 2147483648 18014398509481984 81 31 54 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_49 : branch 12 562949953421312 21766076652788503583508181 243 49 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_103 : branch 11 6967969654882088960949746 35715058746091161041936485 729 103 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_265 : branch 10 46257661039344129344289791 13877346645053021374849549 2187 265 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_751 : branch 10 66902132176785863336261 13877346645053021374849549 2187 751 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1237 : branch 10 55195578087977790110168345 13877346645053021374849549 2187 1237 1458 = true :=
  by decide +kernel

theorem node5_265 : branch 11 46257661039344129344289791 35715058746091161041936485 729 265 486 = true :=
  combine 10 46257661039344129344289791 35715058746091161041936485 729 265 486 node6_265 node6_751 node6_1237

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_427 : branch 10 9942924134887339796354945 13877346645053021374849549 2187 427 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_913 : branch 10 34012166546677160073323099 13877346645053021374849549 2187 913 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1399 : branch 10 25762775185376617486281905 13877346645053021374849549 2187 1399 1458 = true :=
  by decide +kernel

theorem node5_427 : branch 11 9942924134887339796354945 35715058746091161041936485 729 427 486 = true :=
  combine 10 9942924134887339796354945 35715058746091161041936485 729 427 486 node6_427 node6_913 node6_1399

theorem node4_103 : branch 12 6967969654882088960949746 21766076652788503583508181 243 103 162 = true :=
  combine 11 6967969654882088960949746 21766076652788503583508181 243 103 162 node5_103 node5_265 node5_427

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_157 : branch 10 6131727739434646332958709 13877346645053021374849549 2187 157 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_643 : branch 10 35597655742694357963935001 13877346645053021374849549 2187 643 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1129 : branch 10 9352151288871245946471647 13877346645053021374849549 2187 1129 1458 = true :=
  by decide +kernel

theorem node5_157 : branch 11 6131727739434646332958709 35715058746091161041936485 729 157 486 = true :=
  combine 10 6131727739434646332958709 35715058746091161041936485 729 157 486 node6_157 node6_643 node6_1129

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_319 : branch 10 4741587145356679049999798 13877346645053021374849549 2187 319 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_805 : branch 10 58087046593286751028160999 13877346645053021374849549 2187 805 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1291 : branch 10 25685409561927244281334892 13877346645053021374849549 2187 1291 1458 = true :=
  by decide +kernel

theorem node5_319 : branch 11 4741587145356679049999798 35715058746091161041936485 729 319 486 = true :=
  combine 10 4741587145356679049999798 35715058746091161041936485 729 319 486 node6_319 node6_805 node6_1291

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_481 : branch 11 35642501931370384223729678 35715058746091161041936485 729 481 486 = true :=
  by decide +kernel

theorem node4_157 : branch 12 6131727739434646332958709 21766076652788503583508181 243 157 162 = true :=
  combine 11 6131727739434646332958709 21766076652788503583508181 243 157 162 node5_157 node5_319 node5_481

theorem node3_49 : branch 13 562949953421312 18014398509481984 81 49 54 = true :=
  combine 12 562949953421312 18014398509481984 81 49 54 node4_49 node4_103 node4_157

theorem node2_13 : branch 14 8192 262144 27 13 18 = true :=
  combine 13 8192 262144 27 13 18 node3_13 node3_31 node3_49

theorem node1_1 : branch 15 2 64 9 1 6 = true :=
  combine 14 2 64 9 1 6 node2_1 node2_7 node2_13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node1_3 : branch 15 8 64 9 3 6 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_5 : branch 10 32 13877346645053021374849549 2187 5 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_491 : branch 10 38036876817156019224554309 13877346645053021374849549 2187 491 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_977 : branch 10 39881009560246785245434073 13877346645053021374849549 2187 977 1458 = true :=
  by decide +kernel

theorem node5_5 : branch 11 32 35715058746091161041936485 729 5 486 = true :=
  combine 10 32 35715058746091161041936485 729 5 486 node6_5 node6_491 node6_977

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_167 : branch 11 56867345855791458077969933 35715058746091161041936485 729 167 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_329 : branch 10 28957065592914392897409125 13877346645053021374849549 2187 329 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_815 : branch 10 52104494418692049258110258 13877346645053021374849549 2187 815 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1301 : branch 10 18178266039391164030573020 13877346645053021374849549 2187 1301 1458 = true :=
  by decide +kernel

theorem node5_329 : branch 11 28957065592914392897409125 35715058746091161041936485 729 329 486 = true :=
  combine 10 28957065592914392897409125 35715058746091161041936485 729 329 486 node6_329 node6_815 node6_1301

theorem node4_5 : branch 12 32 21766076652788503583508181 243 5 162 = true :=
  combine 11 32 21766076652788503583508181 243 5 162 node5_5 node5_167 node5_329

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_59 : branch 12 576460752303423488 21766076652788503583508181 243 59 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_113 : branch 11 40933012228371813784939286 35715058746091161041936485 729 113 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_275 : branch 10 33958983813779860575148418 13877346645053021374849549 2187 275 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_761 : branch 10 10358046345988664365941095 13877346645053021374849549 2187 761 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1247 : branch 10 56877332137359113443531181 13877346645053021374849549 2187 1247 1458 = true :=
  by decide +kernel

theorem node5_275 : branch 11 33958983813779860575148418 35715058746091161041936485 729 275 486 = true :=
  combine 10 33958983813779860575148418 35715058746091161041936485 729 275 486 node6_275 node6_761 node6_1247

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_437 : branch 10 5350338592625505649184105 13877346645053021374849549 2187 437 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_923 : branch 10 54915815979456220229532314 13877346645053021374849549 2187 923 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1409 : branch 10 39250927448509266205924163 13877346645053021374849549 2187 1409 1458 = true :=
  by decide +kernel

theorem node5_437 : branch 11 5350338592625505649184105 35715058746091161041936485 729 437 486 = true :=
  combine 10 5350338592625505649184105 35715058746091161041936485 729 437 486 node6_437 node6_923 node6_1409

theorem node4_113 : branch 12 40933012228371813784939286 21766076652788503583508181 243 113 162 = true :=
  combine 11 40933012228371813784939286 21766076652788503583508181 243 113 162 node5_113 node5_275 node5_437

theorem node3_5 : branch 13 32 18014398509481984 81 5 54 = true :=
  combine 12 32 18014398509481984 81 5 54 node4_5 node4_59 node4_113

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_23 : branch 10 8388608 13877346645053021374849549 2187 23 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_509 : branch 10 29183234259348311291329559 13877346645053021374849549 2187 509 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_995 : branch 10 603595770059822892318509 13877346645053021374849549 2187 995 1458 = true :=
  by decide +kernel

theorem node5_23 : branch 11 8388608 35715058746091161041936485 729 23 486 = true :=
  combine 10 8388608 35715058746091161041936485 729 23 486 node6_23 node6_509 node6_995

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_185 : branch 11 50634447240204043545611174 35715058746091161041936485 729 185 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_347 : branch 10 54334412101219714885002740 13877346645053021374849549 2187 347 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_833 : branch 10 30710512525899982618286573 13877346645053021374849549 2187 833 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1319 : branch 10 10574968027452062749795499 13877346645053021374849549 2187 1319 1458 = true :=
  by decide +kernel

theorem node5_347 : branch 11 54334412101219714885002740 35715058746091161041936485 729 347 486 = true :=
  combine 10 54334412101219714885002740 35715058746091161041936485 729 347 486 node6_347 node6_833 node6_1319

theorem node4_23 : branch 12 8388608 21766076652788503583508181 243 23 162 = true :=
  combine 11 8388608 21766076652788503583508181 243 23 162 node5_23 node5_185 node5_347

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_77 : branch 12 151115727451828646838272 21766076652788503583508181 243 77 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_131 : branch 11 30738160321578231116693783 35715058746091161041936485 729 131 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_293 : branch 10 615084105032609875915982 13877346645053021374849549 2187 293 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_779 : branch 10 55881702899884362183856394 13877346645053021374849549 2187 779 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1265 : branch 10 51740077374849507165849281 13877346645053021374849549 2187 1265 1458 = true :=
  by decide +kernel

theorem node5_293 : branch 11 615084105032609875915982 35715058746091161041936485 729 293 486 = true :=
  combine 10 615084105032609875915982 35715058746091161041936485 729 293 486 node6_293 node6_779 node6_1265

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_455 : branch 10 45653248897353227197535009 13877346645053021374849549 2187 455 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_941 : branch 10 12022960959018599076732731 13877346645053021374849549 2187 941 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1427 : branch 10 31761322086678310004941598 13877346645053021374849549 2187 1427 1458 = true :=
  by decide +kernel

theorem node5_455 : branch 11 45653248897353227197535009 35715058746091161041936485 729 455 486 = true :=
  combine 10 45653248897353227197535009 35715058746091161041936485 729 455 486 node6_455 node6_941 node6_1427

theorem node4_131 : branch 12 30738160321578231116693783 21766076652788503583508181 243 131 162 = true :=
  combine 11 30738160321578231116693783 21766076652788503583508181 243 131 162 node5_131 node5_293 node5_455

theorem node3_23 : branch 13 8388608 18014398509481984 81 23 54 = true :=
  combine 12 8388608 18014398509481984 81 23 54 node4_23 node4_77 node4_131

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_41 : branch 13 2199023255552 18014398509481984 81 41 54 = true :=
  by decide +kernel

theorem node2_5 : branch 14 32 262144 27 5 18 = true :=
  combine 13 32 262144 27 5 18 node3_5 node3_23 node3_41

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node2_11 : branch 14 2048 262144 27 11 18 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_17 : branch 11 131072 35715058746091161041936485 729 17 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_179 : branch 10 38951928146373227352218723 13877346645053021374849549 2187 179 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_665 : branch 10 31752668149682369778463820 13877346645053021374849549 2187 665 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1151 : branch 10 46367799107533281460937372 13877346645053021374849549 2187 1151 1458 = true :=
  by decide +kernel

theorem node5_179 : branch 11 38951928146373227352218723 35715058746091161041936485 729 179 486 = true :=
  combine 10 38951928146373227352218723 35715058746091161041936485 729 179 486 node6_179 node6_665 node6_1151

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_341 : branch 10 40826919378671599082221409 13877346645053021374849549 2187 341 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_827 : branch 10 10474337805614697487696538 13877346645053021374849549 2187 827 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1313 : branch 10 26514333454931465527673600 13877346645053021374849549 2187 1313 1458 = true :=
  by decide +kernel

theorem node5_341 : branch 11 40826919378671599082221409 35715058746091161041936485 729 341 486 = true :=
  combine 10 40826919378671599082221409 35715058746091161041936485 729 341 486 node6_341 node6_827 node6_1313

theorem node4_17 : branch 12 131072 21766076652788503583508181 243 17 162 = true :=
  combine 11 131072 21766076652788503583508181 243 17 162 node5_17 node5_179 node5_341

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_71 : branch 11 2361183241434822606848 35715058746091161041936485 729 71 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_233 : branch 10 23411730531149028346440974 13877346645053021374849549 2187 233 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_719 : branch 10 20703592380872299686651833 13877346645053021374849549 2187 719 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1205 : branch 10 24746623054680546328871570 13877346645053021374849549 2187 1205 1458 = true :=
  by decide +kernel

theorem node5_233 : branch 11 23411730531149028346440974 35715058746091161041936485 729 233 486 = true :=
  combine 10 23411730531149028346440974 35715058746091161041936485 729 233 486 node6_233 node6_719 node6_1205

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_395 : branch 10 30043443554796585277831127 13877346645053021374849549 2187 395 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_881 : branch 10 15773736880311819373934519 13877346645053021374849549 2187 881 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1367 : branch 10 25949755168687798758995873 13877346645053021374849549 2187 1367 1458 = true :=
  by decide +kernel

theorem node5_395 : branch 11 30043443554796585277831127 35715058746091161041936485 729 395 486 = true :=
  combine 10 30043443554796585277831127 35715058746091161041936485 729 395 486 node6_395 node6_881 node6_1367

theorem node4_71 : branch 12 2361183241434822606848 21766076652788503583508181 243 71 162 = true :=
  combine 11 2361183241434822606848 21766076652788503583508181 243 71 162 node5_71 node5_233 node5_395

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_125 : branch 12 15926307646457175716458229 21766076652788503583508181 243 125 162 = true :=
  by decide +kernel

theorem node3_17 : branch 13 131072 18014398509481984 81 17 54 = true :=
  combine 12 131072 18014398509481984 81 17 54 node4_17 node4_71 node4_125

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node3_35 : branch 13 34359738368 18014398509481984 81 35 54 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_53 : branch 10 9007199254740992 13877346645053021374849549 2187 53 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_539 : branch 10 36822916081878153336204854 13877346645053021374849549 2187 539 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1025 : branch 10 48276656936557757596906493 13877346645053021374849549 2187 1025 1458 = true :=
  by decide +kernel

theorem node5_53 : branch 11 9007199254740992 35715058746091161041936485 729 53 486 = true :=
  combine 10 9007199254740992 35715058746091161041936485 729 53 486 node6_53 node6_539 node6_1025

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_215 : branch 10 50185913889970094045645138 13877346645053021374849549 2187 215 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_701 : branch 10 2604954014660187886214975 13877346645053021374849549 2187 701 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1187 : branch 10 14288642524478443471691594 13877346645053021374849549 2187 1187 1458 = true :=
  by decide +kernel

theorem node5_215 : branch 11 50185913889970094045645138 35715058746091161041936485 729 215 486 = true :=
  combine 10 50185913889970094045645138 35715058746091161041936485 729 215 486 node6_215 node6_701 node6_1187

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_377 : branch 11 57017885560768031232692174 35715058746091161041936485 729 377 486 = true :=
  by decide +kernel

theorem node4_53 : branch 12 9007199254740992 21766076652788503583508181 243 53 162 = true :=
  combine 11 9007199254740992 21766076652788503583508181 243 53 162 node5_53 node5_215 node5_377

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node4_107 : branch 12 53337777475073363684805767 21766076652788503583508181 243 107 162 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_161 : branch 10 39957906827914281636949175 13877346645053021374849549 2187 161 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_647 : branch 10 46214858855749190209448495 13877346645053021374849549 2187 647 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1133 : branch 10 33334946615859815762766014 13877346645053021374849549 2187 1133 1458 = true :=
  by decide +kernel

theorem node5_161 : branch 11 39957906827914281636949175 35715058746091161041936485 729 161 486 = true :=
  combine 10 39957906827914281636949175 35715058746091161041936485 729 161 486 node6_161 node6_647 node6_1133

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node5_323 : branch 11 17715657322666805109606599 35715058746091161041936485 729 323 486 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_485 : branch 10 46932397874565610366163327 13877346645053021374849549 2187 485 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_971 : branch 10 57864288136746414777187730 13877346645053021374849549 2187 971 1458 = true :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem node6_1457 : branch 10 36013541824046540532619859 13877346645053021374849549 2187 1457 1458 = true :=
  by decide +kernel

theorem node5_485 : branch 11 46932397874565610366163327 35715058746091161041936485 729 485 486 = true :=
  combine 10 46932397874565610366163327 35715058746091161041936485 729 485 486 node6_485 node6_971 node6_1457

theorem node4_161 : branch 12 39957906827914281636949175 21766076652788503583508181 243 161 162 = true :=
  combine 11 39957906827914281636949175 21766076652788503583508181 243 161 162 node5_161 node5_323 node5_485

theorem node3_53 : branch 13 9007199254740992 18014398509481984 81 53 54 = true :=
  combine 12 9007199254740992 18014398509481984 81 53 54 node4_53 node4_107 node4_161

theorem node2_17 : branch 14 131072 262144 27 17 18 = true :=
  combine 13 131072 262144 27 17 18 node3_17 node3_35 node3_53

theorem node1_5 : branch 15 32 64 9 5 6 = true :=
  combine 14 32 64 9 5 6 node2_5 node2_11 node2_17

theorem node0_1 : branch 16 2 4 3 1 2 = true :=
  combine 15 2 4 3 1 2 node1_1 node1_3 node1_5

end CarryCover

theorem OMA.solution : OMA.R_oeis_a370662_R2.H1 :=
  CarryCover.cover CarryCover.node0_0 CarryCover.node0_1
