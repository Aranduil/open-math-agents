import OMAStatements.S_mo_10013
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The price of fixing the control bits
Source: https://mathoverflow.net/questions/10013
Credit: @MacChan1203

Charge a node by the Pascal weight of each block whose half-integral
center must be excluded. Even if a strategy interleaves the blocks or
keeps splitting after excluding a center, the children carry at least
the parent charge. Stopping each block at its first exclusion attains it.
-/

open OMA.S_mo_10013

namespace OMA.ControlPrice

lemma integerGap (m x : ℕ) : 1 ≤ gap m x := by
  unfold gap
  by_cases h : x ≤ m
  · have hx : (x : ℝ) ≤ m := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have hx : (m : ℝ) + 1 ≤ x := by exact_mod_cast Nat.lt_of_not_ge h
    exact le_trans (by linarith) (le_abs_self _)

lemma atCenter (m : ℕ) : gap m m = 1 := by
  unfold gap
  rw [abs_of_nonpos (by linarith)]
  ring

lemma offset (m n x y z : ℕ) (hz : 0 < z) :
    loss m n x y 0 = loss m n x y z + 1 := by
  have hp : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hy := integerGap n y
  unfold loss
  rw [min_eq_right zero_le_one, min_eq_left hp, sub_zero, max_eq_right (by linarith : 0 ≤ gap n y),
    max_eq_right (by linarith : 0 ≤ gap n y - 1)]
  ring

def Live (m a b : ℕ) : Prop :=
  a ≤ m + 1 ∧ b ≤ m + 1 ∧ a + b ≤ 2 * m + 1

def Cut (m a b : ℕ) : Prop := m < a ∨ m < b

lemma integralBound {m a b : ℕ} {x : ℝ} (stop : Cut m a b) (hx : Within m a b x) :
    1 ≤ gap m x := by
  obtain ⟨lo,hi⟩ := hx
  unfold gap
  rcases stop with ha | hb
  · have h : (m : ℝ) + 1 ≤ a := by exact_mod_cast ha
    exact le_trans (by linarith) (le_abs_self _)
  · have h : (m : ℝ) + 1 ≤ b := by exact_mod_cast hb
    exact le_trans (by linarith) (neg_le_abs _)

lemma witness {m a b : ℕ} (h : Live m a b) :
    ∃ x, Within m a b x ∧ gap m x = 1 := by
  unfold Live at h
  by_cases ha : a ≤ m
  · have lo : (a : ℝ) ≤ m := by exact_mod_cast ha
    have hi : (b : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h.2.1
    exact ⟨m, ⟨lo, by linarith⟩, atCenter m⟩
  · have lo : (a : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h.1
    have hi : (b : ℝ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
    refine ⟨(m : ℝ) + 1, ⟨lo, by linarith⟩, ?_⟩
    unfold gap
    rw [abs_of_nonneg (by linarith)]
    ring

lemma fractional {m a b : ℕ} (h : ¬ Cut m a b) :
    ∃ x, Within m a b x ∧ gap m x = 0 := by
  unfold Cut at h
  have ha : (a : ℝ) ≤ m := by exact_mod_cast (show a ≤ m by omega)
  have hb : (b : ℝ) ≤ m := by exact_mod_cast (show b ≤ m by omega)
  refine ⟨(m : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
  unfold gap
  rw [abs_eq_zero]
  ring

def weight (m a b : ℕ) : ℕ :=
  Nat.choose ((m + 1 - a) + (m + 1 - b)) (m + 1 - a)

lemma initial (m : ℕ) : weight m 0 0 = Nat.centralBinom (m + 1) := by
  simp [weight, Nat.centralBinom_eq_two_mul_choose, two_mul]

lemma unitWeight {m a b : ℕ} (h : Cut m a b) : weight m a b = 1 := by
  rcases h with ha | hb
  · simp [weight, Nat.sub_eq_zero_of_le ha]
  · simp [weight, Nat.sub_eq_zero_of_le hb]

lemma pascal {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    weight m a b = weight m (a + 1) b + weight m a (b + 1) := by
  unfold weight
  have e : m + 1 - a = (m + 1 - (a + 1)).succ := by omega
  have h : m + 1 - b = (m + 1 - (b + 1)).succ := by omega
  rw [e, h, Nat.add_succ, Nat.choose_succ_succ, Nat.succ_add]
  rfl

/-- An extra split after a block has met its stopping condition still
leaves at least one child compatible with an optimal integer count. -/
lemma pay {m a b l r w : ℕ} (h : Live m a b) (room : a + b < 2 * m + 1)
    (yes : Live m (a + 1) b → weight m (a + 1) b * w ≤ l)
    (no : Live m a (b + 1) → weight m a (b + 1) * w ≤ r) :
    weight m a b * w ≤ l + r := by
  unfold Live at *
  by_cases ha : m < a
  · specialize no (by omega)
    rw [unitWeight (Or.inl ha)] at no ⊢
    exact no.trans (Nat.le_add_left _ _)
  by_cases hb : m < b
  · specialize yes (by omega)
    rw [unitWeight (Or.inr hb)] at yes ⊢
    exact yes.trans (Nat.le_add_right _ _)
  rw [pascal (by omega) (by omega), Nat.add_mul]
  exact Nat.add_le_add (yes (by omega)) (no (by omega))

lemma freeLeaf {m n a b c d e f : ℕ} (hy : Live n c d) (he : e ≤ f) (hf : 0 < f)
    (bound : ∀ x y z : ℝ, Within m a b x → Within n c d y →
      (e : ℝ) ≤ z → z ≤ (f : ℝ) → 1 ≤ loss m n x y z) : Cut m a b := by
  by_contra h
  obtain ⟨x,hx,gx⟩ := fractional h
  obtain ⟨y,hy',gy⟩ := witness hy
  have hf' : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hb := bound x y f hx hy' (by exact_mod_cast he) le_rfl
  norm_num [loss, gx, gy, min_eq_left hf'] at hb

lemma fixedLeaf {m n a b c d : ℕ} (hx : Live m a b) (hy : Live n c d)
    (bound : ∀ x y z : ℝ, Within m a b x → Within n c d y →
      (0 : ℝ) ≤ z → z ≤ 0 → 2 ≤ loss m n x y z) : Cut m a b ∧ Cut n c d := by
  constructor
  · by_contra h
    obtain ⟨x,hx',gx⟩ := fractional h
    obtain ⟨y,hy',gy⟩ := witness hy
    have hb := bound x y 0 hx' hy' le_rfl le_rfl
    norm_num [loss, gx, gy] at hb
  · by_contra h
    obtain ⟨x,hx',gx⟩ := witness hx
    obtain ⟨y,hy',gy⟩ := fractional h
    have hb := bound x y 0 hx' hy' le_rfl le_rfl
    norm_num [loss, gx, gy] at hb

lemma freeLower {m n a b c d e f l : ℕ} (h : Cert m n 1 a b c d e f l)
    (hx : Live m a b) (hy : Live n c d) (he : e ≤ f) (hf : 0 < f) :
    weight m a b ≤ l := by
  induction h with
  | leaf bound => exact le_of_eq (unitWeight (freeLeaf hy he hf bound))
  | first room _ _ iy iz =>
    simpa only [Nat.mul_one] using pay (w := 1) hx room
      (fun h => by simpa only [Nat.mul_one] using iy h hy he hf)
      (fun h => by simpa only [Nat.mul_one] using iz h hy he hf)
  | @second a b c d e f l r room _ _ iy iz =>
    unfold Live at hy
    by_cases hc : c ≤ n
    · exact (iy hx (by unfold Live; omega) he hf).trans (Nat.le_add_right _ _)
    · exact (iz hx (by unfold Live; omega) he hf).trans (Nat.le_add_left _ _)
  | control room _ _ iy _ =>
    exact (iy hx hy room hf).trans (Nat.le_add_right _ _)

lemma fixedLower {m n a b c d e f l : ℕ} (h : Cert m n 2 a b c d e f l)
    (hx : Live m a b) (hy : Live n c d) (he : e = 0) (hf : f = 0) :
    weight m a b * weight n c d ≤ l := by
  induction h with
  | leaf bound =>
    subst_vars
    obtain ⟨h₁,h₂⟩ := fixedLeaf hx hy (by simpa only [Nat.cast_zero] using bound)
    rw [unitWeight h₁, unitWeight h₂, Nat.one_mul]
  | first room _ _ iy iz =>
    exact pay hx room (fun h => iy h hy he hf) (fun h => iz h hy he hf)
  | second room _ _ iy iz =>
    rw [Nat.mul_comm]
    exact pay hy room (fun h => by rw [Nat.mul_comm]; exact iy hx h he hf)
      (fun h => by rw [Nat.mul_comm]; exact iz hx h he hf)
  | control room _ _ _ _ => omega

/-- Resolve one block to its first cut, then run a continuation of
constant leaf count w at every resulting node. -/
lemma resolveBlock (m w : ℕ) (P : ℕ → ℕ → ℕ → Prop)
    (finish : ∀ a b, Cut m a b → P a b w)
    (split : ∀ a b l r, a + b < 2 * m + 1 → P (a + 1) b l → P a (b + 1) r → P a b (l + r)) :
    P 0 0 (Nat.centralBinom (m + 1) * w) := by
  have aux (fuel a b : ℕ) (room : 2 * m + 1 ≤ fuel + a + b) :
      P a b (weight m a b * w) := by
    induction fuel generalizing a b with
    | zero =>
      have h : Cut m a b := by unfold Cut; omega
      rw [unitWeight h, Nat.one_mul]
      exact finish a b h
    | succ f ih =>
      by_cases h : Cut m a b
      · rw [unitWeight h, Nat.one_mul]
        exact finish a b h
      unfold Cut at h
      rw [pascal (by omega) (by omega), Nat.add_mul]
      exact split a b _ _ (by omega) (ih _ _ (by omega)) (ih _ _ (by omega))
  rw [← initial]
  exact aux (2 * m + 1) 0 0 (by omega)

lemma freeUpper (m n k : ℕ) :
    Cert m n 1 0 0 0 0 0 k (Nat.centralBinom (m + 1)) := by
  refine (Nat.mul_one (Nat.centralBinom (m + 1))) ▸
    resolveBlock m 1 (fun a b l => Cert m n 1 a b 0 0 0 k l) ?_ ?_
  · intro a b stop
    apply Cert.leaf
    intro x y z hx _ _ _
    exact (integralBound stop hx).trans (le_add_of_nonneg_right (le_max_left _ _))
  · exact fun _ _ _ _ => Cert.first

lemma fixedUpper (m n : ℕ) :
    Cert m n 2 0 0 0 0 0 0 (Nat.centralBinom (m + 1) * Nat.centralBinom (n + 1)) := by
  refine resolveBlock m (Nat.centralBinom (n + 1)) (fun a b l => Cert m n 2 a b 0 0 0 0 l) ?_
    (fun _ _ _ _ => Cert.first)
  intro a b stop
  rw [← Nat.mul_one (Nat.centralBinom (n + 1))]
  refine resolveBlock n 1 (fun c d l => Cert m n 2 a b c d 0 0 l) ?_
    (fun _ _ _ _ => Cert.second)
  intro c d halt
  apply Cert.leaf
  intro x y z hx hy _ hz
  have h₁ := integralBound stop hx
  have h₂ := integralBound halt hy
  have h₃ := le_max_right (0 : ℝ) (gap n y - min 1 z)
  have h₄ := min_le_right (1 : ℝ) z
  unfold loss
  norm_num at hz
  linarith

lemma expBound (n : ℕ) : 2 ^ n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ]
    calc
      _ = 2 * (n + 1) * 2 ^ n := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

end OMA.ControlPrice

open OMA.ControlPrice

theorem OMA.solution : type_of% @OMA.S_mo_10013.main := by
  intro m n k hk
  have start (r : ℕ) : Live r 0 0 := by unfold Live; omega
  refine ⟨fun x y z _ _ hz _ => offset m n x y z hz, ?_, ?_, expBound (n + 1)⟩
  · refine ⟨?_, ?_, freeUpper m n k, ?_⟩
    · have hp : (1 : ℝ) ≤ k := by exact_mod_cast hk
      norm_num [loss, atCenter, min_eq_left hp]
    · intro x y z _ _ _
      exact (integerGap m x).trans (le_add_of_nonneg_right (le_max_left _ _))
    · intro l h
      rw [← initial]
      exact freeLower h (start m) (start n) (Nat.zero_le _) hk
  · refine ⟨?_, ?_, fixedUpper m n, ?_⟩
    · norm_num [loss, atCenter]
    · intro x y z _ _ hz
      have hz' : z = 0 := by omega
      subst z
      have hy := integerGap n y
      unfold loss
      rw [Nat.cast_zero, min_eq_right zero_le_one, sub_zero, max_eq_right (by linarith : 0 ≤ gap n y)]
      linarith [integerGap m x]
    · intro l h
      rw [← initial, ← initial]
      exact fixedLower h (start m) (start n) rfl rfl
