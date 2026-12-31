import OMAStatements.S_oeis_a008909_c2
import Mathlib

/-!
Proof of oeis-a008909-c2.

Part 1 (namespace A008909c2): the count of the name. Pairings of the points 0, ..., 2n-1 are functions f on ℕ
(`Mt`), a listing c of the arcs along the path takes any end of each arc (`Li`), and D(n, x) is the set of
the pairings whose crossing graph is a path that has the arc of x at an end.
* Turning by one place and reflecting keep crossings (`transport`), so all D(n, x) have the same size
  (`D_const`).
* `leaf`: for f in D(n, 0), n ≥ 2, the arc of 0 ends at 2 or 2n - 2. The arcs after the second one do not
  cross it and cross each other in turn, so they all lie on one side of it, and the other side has one point.
* Inserting the arc from 0 to 2 is a bijection from D(n, 0) to the f in D(n+1, 0) with f(0) = 2 (`ins_mem`,
  `del_mem`), and reflection exchanges the two cases. So D(n+1, 0) is twice D(n, 0) for n ≥ 2, D(2, 0) has
  one element, and D(n, 0) has 2^(n-2) (`D_card`).
* Each path with n ≥ 2 arcs is in D(n, x) for the 4 ends x of its two end arcs (`fiber`); counting pairs
  gives 4 count = 2n 2^(n-2) (`All_card`).

Part 2: Strassburger's count and the two formulas.
* For j ≥ 0 let T j be the generating function of the lists l of positive integers by the sum
  steps(j, l) = Sum (1 + max(next - previous, 0)) taken along j followed by l (`mem_E`, `t_succ`), and let
  U j = Sum_{b > j} x^(b-j) T b. Splitting off the first element gives (`U_rec`, `T_rec`, `T_zero`)
    U j = x (T (j+1) + U (j+1)),   T (j+1) = T j + (1 - x) U j,   T 0 = 1 + x U 0,
  and W = U 0 is the generating function of the nonempty lists by b(1) + steps (`ncard_seqs`).
* The determinant U j T (j+1) - U (j+1) T j is x times the next one, so every power of x divides it
  (`det_dvd`) and U 0 T 1 = U 1 T 0. With the three relations this is the quadratic equation
    x - (1 - 2x - x^2) W + x^2 W^2 = 0   (`W_quad`).
* (1 - x) Sum a(n) x^n = x (1 - x) + x W (`gf_eq`), so R = 1 - 2x - x^2 - 2x^2 W is the square root in
  Weiner's formula (`weiner`).
* One level of Gladkovskii's fraction sends a nonzero power series S to the power series
  -x D / ((1 - x) D - x) with D = 1 - x + x^2 S (`level_coe`). By the quadratic equation -W is a fixed point
  (`step_fix`), and a level raises the power of x that divides a difference (`step_contr`). So -W is the only
  fixed point (`gladkovskii_tail`), and N levels give -W up to a multiple of x^N (`iter`, `gladkovskii`).

Part 3: the pairings of the statement are those of part 1 (`pathJoins_iff`). The count at n = 5 is 20 and
a(5) = 21, and each formula determines the coefficients, so none fits the count.
-/

namespace A008909c2

/-- y lies strictly between a and b. -/
def Bt (a b y : ℕ) : Prop := (a < y ∧ y < b) ∨ (b < y ∧ y < a)

/-- The arcs of x and y cross. -/
def Cr (f : ℕ → ℕ) (x y : ℕ) : Prop := ¬ (Bt x (f x) y ↔ Bt x (f x) (f y))

/-- f pairs the points below 2n, and does nothing else. -/
structure Mt (n : ℕ) (f : ℕ → ℕ) : Prop where
  lt : ∀ x, x < 2 * n → f x < 2 * n
  ne : ∀ x, x < 2 * n → f x ≠ x
  inv : ∀ x, x < 2 * n → f (f x) = x
  out : ∀ x, 2 * n ≤ x → f x = x

/-- c lists the arcs, by one end each, along a path of crossings. -/
structure Li (n : ℕ) (f c : ℕ → ℕ) : Prop where
  lt : ∀ u, u < n → c u < 2 * n
  sur : ∀ x, x < 2 * n → ∃ u, u < n ∧ (x = c u ∨ x = f (c u))
  inj : ∀ u v, u < n → v < n → (c u = c v ∨ c u = f (c v)) → u = v
  cr : ∀ u v, u < n → v < n → (Cr f (c u) (c v) ↔ (u + 1 = v ∨ v + 1 = u))

def All (n : ℕ) : Set (ℕ → ℕ) := {f | Mt n f ∧ ∃ c, Li n f c}

/-- The first arc of a listing contains x. -/
def D (n x : ℕ) : Set (ℕ → ℕ) := {f | Mt n f ∧ ∃ c, Li n f c ∧ (x = c 0 ∨ x = f (c 0))}

variable {n : ℕ} {f c : ℕ → ℕ}

lemma Mt.inj (h : Mt n f) {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) (e : f x = f y) : x = y := by
  rw [← h.inv x hx, ← h.inv y hy, e]

lemma Cr_left (h : Mt n f) {x : ℕ} (hx : x < 2 * n) (y : ℕ) : Cr f (f x) y ↔ Cr f x y := by
  unfold Cr Bt; rw [h.inv x hx]
  rw [or_comm (a := f x < y ∧ y < x), or_comm (a := f x < f y ∧ f y < x)]

lemma Cr_right (h : Mt n f) (x : ℕ) {y : ℕ} (hy : y < 2 * n) : Cr f x (f y) ↔ Cr f x y := by
  unfold Cr; rw [h.inv y hy]; tauto

lemma Cr_self (x : ℕ) : ¬ Cr f x x := by unfold Cr Bt; omega

lemma Cr_symm (h : Mt n f) {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) : Cr f x y ↔ Cr f y x := by
  by_cases h1 : x = y
  · rw [h1]
  by_cases h2 : f x = y
  · subst h2
    rw [Cr_right h x hx, Cr_left h hx]
  have h3 : f x ≠ f y := fun e => h1 (h.inj hx hy e)
  have h4 : x ≠ f y := fun e => h2 (by rw [e, h.inv y hy])
  have := h.ne x hx; have := h.ne y hy
  unfold Cr Bt; omega

/-- Moving the points by τ (with inverse τ') when this keeps crossings. -/
lemma transport (τ τ' : ℕ → ℕ) (h1 : ∀ x, τ' (τ x) = x) (h2 : ∀ x, τ (τ' x) = x)
    (hlt : ∀ x, x < 2 * n ↔ τ x < 2 * n) (hout : ∀ x, 2 * n ≤ x → τ x = x)
    (hB : ∀ a b y z, a < 2 * n → b < 2 * n → y < 2 * n → z < 2 * n → a ≠ b → y ≠ z → y ≠ a → y ≠ b → z ≠ a →
      z ≠ b → ((Bt (τ a) (τ b) (τ y) ↔ Bt (τ a) (τ b) (τ z)) ↔ (Bt a b y ↔ Bt a b z)))
    (x : ℕ) (hf : f ∈ D n x) : (fun y => τ (f (τ' y))) ∈ D n (τ x) := by
  obtain ⟨hM, c, hL, hx⟩ := hf
  have ht : Function.Injective τ := fun a b e => by rw [← h1 a, ← h1 b, e]
  have hlt' : ∀ x, x < 2 * n → τ' x < 2 * n := fun x hx => (hlt _).2 (by rwa [h2])
  have hM' : Mt n (fun y => τ (f (τ' y))) := by
    refine ⟨fun x hx => (hlt _).1 (hM.lt _ (hlt' x hx)), fun x hx e => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact hM.ne _ (hlt' x hx) (ht (by rw [h2]; exact e))
    · (try simp only); rw [h1, hM.inv _ (hlt' x hx), h2]
    · have e : τ' x = x := by have := h1 x; rwa [hout x hx] at this
      (try simp only); rw [e, hM.out x hx, hout x hx]
  have hC : ∀ a b, a < 2 * n → b < 2 * n → (Cr (fun y => τ (f (τ' y))) (τ a) (τ b) ↔ Cr f a b) := by
    intro a b ha hb
    by_cases e1 : a = b
    · subst e1; exact iff_of_false (Cr_self _) (Cr_self _)
    by_cases e2 : f a = b
    · subst e2
      have : τ (f a) = (fun y => τ (f (τ' y))) (τ a) := by (try simp only); rw [h1]
      rw [this, Cr_right hM' _ ((hlt a).1 ha), Cr_right hM _ ha]
      exact iff_of_false (Cr_self _) (Cr_self _)
    unfold Cr
    simp only
    rw [h1, h1]
    exact not_congr (hB a (f a) b (f b) ha (hM.lt a ha) hb (hM.lt b hb) (hM.ne a ha).symm (hM.ne b hb).symm
      (Ne.symm e1) (Ne.symm e2) (fun e => e2 (by rw [← e, hM.inv b hb])) (fun e => e1 (hM.inj hb ha e).symm))
  refine ⟨hM', fun u => τ (c u), ⟨fun u hu => (hlt _).1 (hL.lt u hu), fun x hx => ?_, fun u v hu hv e => ?_,
    fun u v hu hv => ?_⟩, ?_⟩
  · obtain ⟨u, hu, h3⟩ := hL.sur (τ' x) (hlt' x hx)
    refine ⟨u, hu, ?_⟩
    (try simp only); rw [h1]
    rcases h3 with h3 | h3
    · left; rw [← h3, h2]
    · right; rw [← h3, h2]
  · rw [h1] at e
    exact hL.inj u v hu hv (e.imp (fun e => ht e) (fun e => ht e))
  · change Cr _ (τ (c u)) (τ (c v)) ↔ _; rw [hC _ _ (hL.lt u hu) (hL.lt v hv)]; exact hL.cr u v hu hv
  · (try simp only); rw [h1]
    exact hx.imp (congrArg τ) (congrArg τ)

/-- Turning by one place. -/
def ro (n x : ℕ) : ℕ := if x + 1 < 2 * n then x + 1 else if x + 1 = 2 * n then 0 else x
def ro' (n x : ℕ) : ℕ := if x < 2 * n then (if x = 0 then 2 * n - 1 else x - 1) else x

lemma ro_ro' (n x : ℕ) : ro n (ro' n x) = x := by
  unfold ro'
  by_cases h : x < 2 * n
  · by_cases h0 : x = 0
    · rw [if_pos h, if_pos h0]; unfold ro; rw [if_neg (by omega), if_pos (by omega), h0]
    · rw [if_pos h, if_neg h0]; unfold ro; rw [if_pos (by omega)]; omega
  · rw [if_neg h]; unfold ro; rw [if_neg (by omega), if_neg (by omega)]

lemma ro'_ro (n x : ℕ) : ro' n (ro n x) = x := by
  unfold ro
  by_cases h : x + 1 < 2 * n
  · rw [if_pos h]; unfold ro'; rw [if_pos h, if_neg (by omega)]; omega
  · by_cases h0 : x + 1 = 2 * n
    · rw [if_neg h, if_pos h0]; unfold ro'; rw [if_pos (by omega), if_pos rfl]; omega
    · rw [if_neg h, if_neg h0]; unfold ro'; rw [if_neg (by omega)]

lemma Bt_ro (a b y : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (hy : y < 2 * n) (h1 : a ≠ b) (h2 : y ≠ a) (h3 : y ≠ b) :
    Bt (ro n a) (ro n b) (ro n y) ↔ (if a + 1 = 2 * n ∨ b + 1 = 2 * n then ¬ Bt a b y else Bt a b y) := by
  have e : ∀ x, x < 2 * n → (x + 1 = 2 * n ∧ ro n x = 0) ∨ (x + 1 < 2 * n ∧ ro n x = x + 1) := by
    intro x hx; unfold ro
    by_cases h : x + 1 < 2 * n
    · right; rw [if_pos h]; exact ⟨h, rfl⟩
    · left; rw [if_neg h, if_pos (by omega)]; exact ⟨by omega, rfl⟩
  unfold Bt
  rcases e a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases e b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases e y hy with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> rw [a2, b2, y2] <;> split_ifs <;> omega

lemma ro_keeps (a b y z : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (hy : y < 2 * n) (hz : z < 2 * n) (h1 : a ≠ b)
    (_ : y ≠ z) (h2 : y ≠ a) (h3 : y ≠ b) (h4 : z ≠ a) (h5 : z ≠ b) :
    (Bt (ro n a) (ro n b) (ro n y) ↔ Bt (ro n a) (ro n b) (ro n z)) ↔ (Bt a b y ↔ Bt a b z) := by
  rw [Bt_ro a b y ha hb hy h1 h2 h3, Bt_ro a b z ha hb hz h1 h4 h5]
  split_ifs
  · exact not_iff_not
  · rfl

lemma ro_lt (x : ℕ) : x < 2 * n ↔ ro n x < 2 * n := by unfold ro; split_ifs <;> omega
lemma ro'_lt (x : ℕ) : x < 2 * n ↔ ro' n x < 2 * n := by unfold ro'; split_ifs <;> omega

lemma ro'_keeps (a b y z : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (hy : y < 2 * n) (hz : z < 2 * n) (h1 : a ≠ b)
    (h0 : y ≠ z) (h2 : y ≠ a) (h3 : y ≠ b) (h4 : z ≠ a) (h5 : z ≠ b) :
    (Bt (ro' n a) (ro' n b) (ro' n y) ↔ Bt (ro' n a) (ro' n b) (ro' n z)) ↔ (Bt a b y ↔ Bt a b z) := by
  have hi : ∀ u v, u ≠ v → ro' n u ≠ ro' n v := fun u v h e => h (by rw [← ro_ro' n u, e, ro_ro'])
  have := ro_keeps (ro' n a) (ro' n b) (ro' n y) (ro' n z) ((ro'_lt a).1 ha) ((ro'_lt b).1 hb)
    ((ro'_lt y).1 hy) ((ro'_lt z).1 hz) (hi _ _ h1) (hi _ _ h0) (hi _ _ h2) (hi _ _ h3) (hi _ _ h4) (hi _ _ h5)
  simp only [ro_ro'] at this
  exact this.symm

lemma D_turn (n x : ℕ) (hx : x + 1 < 2 * n) : (D n x).ncard = (D n (x + 1)).ncard := by
  have e1 : ro n x = x + 1 := by unfold ro; rw [if_pos hx]
  have e2 : ro' n (x + 1) = x := by rw [← e1, ro'_ro]
  have t1 : ∀ f ∈ D n x, (fun y => ro n (f (ro' n y))) ∈ D n (x + 1) := by
    intro f hf
    have := transport (n := n) (ro n) (ro' n) (ro'_ro n) (ro_ro' n)
      ro_lt (fun x hx => by unfold ro; split_ifs <;> omega) ro_keeps x hf
    rwa [e1] at this
  have t2 : ∀ f ∈ D n (x + 1), (fun y => ro' n (f (ro n y))) ∈ D n x := by
    intro f hf
    have := transport (n := n) (ro' n) (ro n) (ro_ro' n) (ro'_ro n)
      ro'_lt (fun x hx => by unfold ro'; split_ifs <;> omega) ro'_keeps (x + 1) hf
    rwa [e2] at this
  refine Set.ncard_congr (fun f _ => fun y => ro n (f (ro' n y))) t1 ?_ ?_
  · intro f g _ _ e
    funext y
    have := congrFun e (ro n y)
    simp only [ro'_ro] at this
    rw [← ro'_ro n (f y), this, ro'_ro]
  · intro g hg
    exact ⟨_, t2 g hg, by funext y; simp only [ro_ro']⟩

lemma D_const (n x : ℕ) (hx : x < 2 * n) : (D n x).ncard = (D n 0).ncard := by
  induction x with
  | zero => rfl
  | succ x ih => rw [← D_turn n x hx, ih (by omega)]

/-- Reflection that keeps 0. -/
def re (n x : ℕ) : ℕ := if x = 0 then 0 else if x < 2 * n then 2 * n - x else x

lemma re_re (n x : ℕ) : re n (re n x) = x := by
  unfold re
  by_cases h0 : x = 0
  · rw [if_pos h0, if_pos rfl, h0]
  · by_cases h : x < 2 * n
    · rw [if_neg h0, if_pos h, if_neg (by omega), if_pos (by omega)]; omega
    · rw [if_neg h0, if_neg h, if_neg h0, if_neg h]

lemma Bt_re (a b y : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (hy : y < 2 * n) (h1 : a ≠ b) (h2 : y ≠ a) (h3 : y ≠ b) :
    Bt (re n a) (re n b) (re n y) ↔ (if a = 0 ∨ b = 0 then ¬ Bt a b y else Bt a b y) := by
  have e : ∀ x, x < 2 * n → (x = 0 ∧ re n x = 0) ∨ (0 < x ∧ re n x = 2 * n - x) := by
    intro x hx; unfold re
    by_cases h : x = 0
    · left; rw [if_pos h]; exact ⟨h, rfl⟩
    · right; rw [if_neg h, if_pos hx]; exact ⟨by omega, rfl⟩
  unfold Bt
  rcases e a ha with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases e b hb with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    rcases e y hy with ⟨y1, y2⟩ | ⟨y1, y2⟩ <;> rw [a2, b2, y2] <;> split_ifs <;> omega

lemma re_keeps (a b y z : ℕ) (ha : a < 2 * n) (hb : b < 2 * n) (hy : y < 2 * n) (hz : z < 2 * n) (h1 : a ≠ b)
    (_ : y ≠ z) (h2 : y ≠ a) (h3 : y ≠ b) (h4 : z ≠ a) (h5 : z ≠ b) :
    (Bt (re n a) (re n b) (re n y) ↔ Bt (re n a) (re n b) (re n z)) ↔ (Bt a b y ↔ Bt a b z) := by
  rw [Bt_re a b y ha hb hy h1 h2 h3, Bt_re a b z ha hb hz h1 h4 h5]
  split_ifs
  · exact not_iff_not
  · rfl

lemma D_reflect (n : ℕ) (hn : 2 ≤ n) :
    {f | f ∈ D n 0 ∧ f 0 = 2 * n - 2}.ncard = {f | f ∈ D n 0 ∧ f 0 = 2}.ncard := by
  have e0 : re n 0 = 0 := by simp [re]
  have t1 : ∀ f ∈ D n 0, (fun y => re n (f (re n y))) ∈ D n 0 := by
    intro f hf
    have := transport (n := n) (re n) (re n) (re_re n) (re_re n)
      (fun x => by unfold re; split_ifs <;> omega) (fun x hx => by unfold re; split_ifs <;> omega)
      re_keeps 0 hf
    rwa [e0] at this
  refine Set.ncard_congr (fun f _ => fun y => re n (f (re n y))) ?_ ?_ ?_
  · rintro f ⟨h1, h2⟩
    refine ⟨t1 f h1, ?_⟩
    change re n (f (re n 0)) = _; rw [e0, h2]; unfold re; rw [if_neg (by omega), if_pos (by omega)]; try omega
  · intro f g _ _ e
    funext y
    have := congrFun e (re n y)
    simp only [re_re] at this
    rw [← re_re n (f y), this, re_re]
  · rintro g ⟨h1, h2⟩
    refine ⟨_, ⟨t1 g h1, ?_⟩, ?_⟩
    · change re n (g (re n 0)) = _; rw [e0, h2]; unfold re; rw [if_neg (by omega), if_pos (by omega)]; try omega
    · funext y; simp only [re_re]

/-- The arc of 0, being at an end of the path, joins 0 to a point at distance 2. -/
lemma leaf (hn : 2 ≤ n) (hf : f ∈ D n 0) : f 0 = 2 ∨ f 0 = 2 * n - 2 := by
  obtain ⟨hM, c, hL, hx⟩ := hf
  have h00 : (0 : ℕ) < 2 * n := by omega
  have hm := hM.lt 0 h00
  have hm0 := hM.ne 0 h00
  have hinv := hM.inv 0 h00
  have c0 := hL.lt 0 (by omega)
  have hC0 : ∀ k, k < n → (Cr f 0 (c k) ↔ k = 1) := by
    intro k hk
    have h1 := hL.cr 0 k (by omega) hk
    rcases hx with hx | hx
    · rw [hx, h1]; omega
    · rw [hx, Cr_left hM c0, h1]; omega
  -- ends of the other arcs are not 0 and not f 0
  have hoff : ∀ k, k < n → 1 ≤ k → c k ≠ 0 ∧ c k ≠ f 0 ∧ f (c k) ≠ 0 ∧ f (c k) ≠ f 0 ∧ c k ≠ f (c k) ∧
      c k < 2 * n ∧ f (c k) < 2 * n := by
    intro k hk hk1
    have h1 : ∀ (e : c k = c 0 ∨ c k = f (c 0)), False := fun e => by
      have := hL.inj k 0 hk (by omega) e; omega
    have hck := hL.lt k hk
    have h2 : c k ≠ 0 := fun e => h1 (hx.imp (fun h => e.trans h) (fun h => e.trans h))
    have h3 : c k ≠ f 0 := fun e => h1 (by
      rcases hx with h | h
      · right; rw [e, ← h]
      · left; have h' := congrArg f h; rw [hM.inv _ c0] at h'; exact e.trans h')
    refine ⟨h2, h3, fun e => h3 ?_, fun e => h2 (hM.inj hck h00 e), (hM.ne _ hck).symm, hck, hM.lt _ hck⟩
    rw [← hM.inv _ hck, e]
  have hcov : ∀ x, x < 2 * n → x ≠ 0 → x ≠ f 0 → ∃ k, k < n ∧ 1 ≤ k ∧ (x = c k ∨ x = f (c k)) := by
    intro x hx1 hx2 hx3
    obtain ⟨u, hu, h⟩ := hL.sur x hx1
    refine ⟨u, hu, ?_, h⟩
    rcases Nat.eq_zero_or_pos u with rfl | h4
    · exfalso
      rcases hx with h5 | h5 <;> rcases h with h | h
      · exact hx2 (h.trans h5.symm)
      · exact hx3 (by rw [h, ← h5])
      · exact hx3 (by have h' := congrArg f h5; rw [hM.inv _ c0] at h'; exact h.trans h'.symm)
      · exact hx2 (h.trans h5.symm)
    · exact h4
  have hc1 : (c 1 < f 0 ∧ f 0 < f (c 1)) ∨ (f (c 1) < f 0 ∧ f 0 < c 1) := by
    have h1 := (hC0 1 (by omega)).2 rfl
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hoff 1 (by omega) le_rfl
    unfold Cr Bt at h1; omega
  have hside : ∀ k, k < n → 2 ≤ k → ((c k < f 0 ∧ f (c k) < f 0) ∨ (f 0 < c k ∧ f 0 < f (c k))) := by
    intro k hk hk2
    have h1 := mt (hC0 k hk).1 (by omega)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hoff k hk (by omega)
    unfold Cr Bt at h1; omega
  have hstep : ∀ k, k + 1 < n → 2 ≤ k → (c k < f 0 ↔ c (k + 1) < f 0) := by
    intro k hk hk2
    have h1 := (hL.cr k (k + 1) (by omega) hk).2 (Or.inl rfl)
    have h2 := hside k (by omega) hk2
    have h3 := hside (k + 1) hk (by omega)
    unfold Cr Bt at h1; omega
  have hall : ∀ k, 2 ≤ k → k < n → (c k < f 0 ↔ c 2 < f 0) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih => intro h; rw [← hstep k h hk]; exact ih (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hoff 1 (by omega) le_rfl
  by_cases hs : 2 < n ∧ c 2 < f 0
  · -- the points above f 0 belong to the second arc only
    right
    have hup : ∀ x, x < 2 * n → f 0 < x → x = c 1 ∨ x = f (c 1) := by
      intro x h1 h2
      obtain ⟨k, hk, hk1, h⟩ := hcov x h1 (by omega) (by omega)
      by_cases h3 : k = 1
      · subst h3; exact h
      · have h4 := (hall k (by omega) hk).2 hs.2
        have h5 := hside k hk (by omega)
        omega
    by_contra hne
    have h1 := hup (2 * n - 1) (by omega) (by omega)
    have h2 := hup (2 * n - 2) (by omega) (by omega)
    omega
  · left
    have hdn : ∀ x, 0 < x → x < f 0 → x = c 1 ∨ x = f (c 1) := by
      intro x h1 h2
      obtain ⟨k, hk, hk1, h⟩ := hcov x (by omega) (by omega) (by omega)
      by_cases h3 : k = 1
      · subst h3; exact h
      · have h4 := mt (hall k (by omega) hk).1 (fun h => hs ⟨by omega, h⟩)
        have h5 := hside k hk (by omega)
        omega
    by_contra hne
    have h1 := hdn 1 (by omega) (by omega)
    have h2 := hdn 2 (by omega) (by omega)
    omega

/-- Making room for the points 0 and 2. -/
def ph (k : ℕ) : ℕ := if k = 0 then 1 else k + 2
def ps (x : ℕ) : ℕ := if x = 1 then 0 else x - 2

lemma ps_ph (k : ℕ) : ps (ph k) = k := by
  unfold ph; by_cases h : k = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]; unfold ps; rw [if_neg (by omega)]; omega

lemma ph_ps (x : ℕ) (h0 : x ≠ 0) (h2 : x ≠ 2) : ph (ps x) = x := by
  unfold ps; by_cases h : x = 1
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]; unfold ph; rw [if_neg (by omega)]; omega

lemma ph_lt (a b : ℕ) : ph a < ph b ↔ a < b := by unfold ph; split_ifs <;> omega
lemma ph_ne (a : ℕ) : ph a ≠ 0 ∧ ph a ≠ 2 := by unfold ph; split_ifs <;> omega
lemma ph_bd (a n : ℕ) : ph a < 2 * (n + 1) ↔ a < 2 * n ∨ (a = 0) := by unfold ph; split_ifs <;> omega
lemma ph_inj {a b : ℕ} (h : ph a = ph b) : a = b := by rw [← ps_ph a, h, ps_ph]

/-- Inserting the arc from 0 to 2, and deleting it. -/
def ins (n : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = 0 then 2 else if x = 2 then 0 else if x < 2 * (n + 1) then ph (f (ps x)) else x
def del (n : ℕ) (g : ℕ → ℕ) (k : ℕ) : ℕ := if k < 2 * n then ps (g (ph k)) else k

lemma Bt_ph (a b y : ℕ) : Bt (ph a) (ph b) (ph y) ↔ Bt a b y := by unfold Bt; simp only [ph_lt]

/-- g is f with the arc from 0 to 2 inserted. -/
structure Ext (n : ℕ) (f g : ℕ → ℕ) : Prop where
  z : g 0 = 2
  t : g 2 = 0
  s : ∀ k, k < 2 * n → g (ph k) = ph (f k)

lemma Ext.cr {g : ℕ → ℕ} (h : Ext n f g) {x y : ℕ} (hx : x < 2 * n) (hy : y < 2 * n) :
    Cr g (ph x) (ph y) ↔ Cr f x y := by
  unfold Cr; rw [h.s x hx, h.s y hy, Bt_ph, Bt_ph]

lemma Bt_one (y : ℕ) : Bt 0 2 (ph y) ↔ y = 0 := by unfold Bt ph; split_ifs <;> omega

lemma Ext.cr0 {g : ℕ → ℕ} (h : Ext n f g) (hf : Mt n f) {y : ℕ} (hy : y < 2 * n) :
    Cr g 0 (ph y) ↔ (0 = y ∨ 0 = f y) := by
  unfold Cr; rw [h.z, h.s y hy, Bt_one, Bt_one]
  have := hf.ne y hy
  omega

lemma ins_ext : Ext n f (ins n f) := by
  refine ⟨by simp [ins], by simp [ins], fun k hk => ?_⟩
  have := ph_ne k
  unfold ins; rw [if_neg this.1, if_neg this.2, if_pos ((ph_bd _ _).2 (Or.inl hk)), ps_ph]

lemma ins_mem (hn : 1 ≤ n) (hf : f ∈ D n 0) : ins n f ∈ {g | g ∈ D (n + 1) 0 ∧ g 0 = 2} := by
  obtain ⟨hM, c, hL, hx⟩ := hf
  have hE := ins_ext (n := n) (f := f)
  set g := ins n f with hg
  have hcase : ∀ x, x < 2 * (n + 1) → x = 0 ∨ x = 2 ∨ ∃ k, k < 2 * n ∧ x = ph k := by
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h2 : x = 2
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨ps x, ?_, (ph_ps x h0 h2).symm⟩)
    unfold ps; split_ifs <;> omega
  have hbd : ∀ k, k < 2 * n → ph k < 2 * (n + 1) := fun k hk => (ph_bd _ _).2 (Or.inl hk)
  have hM' : Mt (n + 1) g := by
    refine ⟨fun x h => ?_, fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
    · rcases hcase x h with rfl | rfl | ⟨k, hk, rfl⟩
      · rw [hE.z]; omega
      · rw [hE.t]; omega
      · rw [hE.s k hk]; exact hbd _ (hM.lt k hk)
    · rcases hcase x h with rfl | rfl | ⟨k, hk, rfl⟩
      · rw [hE.z]; omega
      · rw [hE.t]; omega
      · rw [hE.s k hk]; exact fun e => hM.ne k hk (ph_inj e)
    · rcases hcase x h with rfl | rfl | ⟨k, hk, rfl⟩
      · rw [hE.z, hE.t]
      · rw [hE.t, hE.z]
      · rw [hE.s k hk, hE.s _ (hM.lt k hk), hM.inv k hk]
    · rw [hg]; unfold ins; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have h0 : ∀ v, v < n → (Cr g 0 (ph (c v)) ↔ v = 0) := by
    intro v hv
    rw [hE.cr0 hM (hL.lt v hv)]
    constructor
    · intro h
      rcases hx with hx | hx
      · refine (hL.inj 0 v (by omega) hv ?_).symm
        rw [← hx]; exact h
      · refine (hL.inj 0 v (by omega) hv ?_).symm
        have h00 : c 0 = f 0 := by
          have h' := congrArg f hx; rw [hM.inv _ (hL.lt 0 (by omega))] at h'; exact h'.symm
        rcases h with h | h
        · right; rw [h00, ← h]
        · left; rw [h00, h, hM.inv _ (hL.lt v hv)]
    · rintro rfl; exact hx
  refine ⟨⟨hM', fun u => if u = 0 then 0 else ph (c (u - 1)), ⟨fun u hu => ?_, fun x h => ?_, fun u v hu hv e => ?_,
    fun u v hu hv => ?_⟩, Or.inl (by simp)⟩, hE.z⟩
  · by_cases h : u = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact hbd _ (hL.lt _ (by omega))
  · rcases hcase x h with rfl | rfl | ⟨k, hk, rfl⟩
    · exact ⟨0, by omega, Or.inl (by simp)⟩
    · exact ⟨0, by omega, Or.inr (by rw [if_pos rfl, hE.z])⟩
    · obtain ⟨u, hu, h⟩ := hL.sur k hk
      refine ⟨u + 1, by omega, ?_⟩
      rw [if_neg (by omega), Nat.add_sub_cancel, hE.s _ (hL.lt u hu)]
      exact h.imp (congrArg ph) (congrArg ph)
  · by_cases h : u = 0 <;> by_cases h' : v = 0
    · omega
    · rw [if_pos h, if_neg h', hE.s _ (hL.lt _ (by omega))] at e
      exact absurd e (by have := ph_ne (c (v - 1)); have := ph_ne (f (c (v - 1))); omega)
    · rw [if_neg h, if_pos h', hE.z] at e
      exact absurd e (by have := ph_ne (c (u - 1)); omega)
    · rw [if_neg h, if_neg h', hE.s _ (hL.lt _ (by omega))] at e
      have := hL.inj (u - 1) (v - 1) (by omega) (by omega) (e.imp ph_inj ph_inj)
      omega
  · by_cases h : u = 0 <;> by_cases h' : v = 0
    · simp only [h, h', if_true]
      exact iff_of_false (Cr_self 0) (by omega)
    · simp only [if_pos h, if_neg h']
      rw [h0 _ (by omega)]; omega
    · simp only [if_neg h, if_pos h']
      rw [Cr_symm hM' (hbd _ (hL.lt _ (by omega))) (by omega), h0 _ (by omega)]; omega
    · simp only [if_neg h, if_neg h']
      rw [hE.cr (hL.lt _ (by omega)) (hL.lt _ (by omega)), hL.cr _ _ (by omega) (by omega)]; omega

lemma del_mem (hn : 1 ≤ n) {g : ℕ → ℕ} (hg : g ∈ D (n + 1) 0) (h2 : g 0 = 2) :
    del n g ∈ D n 0 ∧ ins n (del n g) = g := by
  obtain ⟨hM, c, hL, hx⟩ := hg
  have ht : g 2 = 0 := by rw [← h2, hM.inv 0 (by omega)]
  have hbd : ∀ k, k < 2 * n → ph k < 2 * (n + 1) := fun k hk => (ph_bd _ _).2 (Or.inl hk)
  have hng : ∀ x, x < 2 * (n + 1) → x ≠ 0 → x ≠ 2 → g x ≠ 0 ∧ g x ≠ 2 := by
    intro x hx h0 h3
    exact ⟨fun e => h3 (hM.inj hx (by omega) (e.trans ht.symm)), fun e => h0 (hM.inj hx (by omega) (e.trans h2.symm))⟩
  have hps : ∀ x, x < 2 * (n + 1) → x ≠ 0 → x ≠ 2 → ps x < 2 * n := by
    intro x h h0 h3; unfold ps; split_ifs <;> omega
  set f := del n g with hf
  have hs : ∀ k, k < 2 * n → g (ph k) = ph (f k) := by
    intro k hk
    have := hng _ (hbd k hk) (ph_ne k).1 (ph_ne k).2
    rw [hf]; unfold del; rw [if_pos hk, ph_ps _ this.1 this.2]
  have hE : Ext n f g := ⟨h2, ht, hs⟩
  have hflt : ∀ k, k < 2 * n → f k < 2 * n := by
    intro k hk
    have := hng _ (hbd k hk) (ph_ne k).1 (ph_ne k).2
    rw [hf]; unfold del; rw [if_pos hk]; exact hps _ (hM.lt _ (hbd k hk)) this.1 this.2
  have hM' : Mt n f := by
    refine ⟨hflt, fun k hk e => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · exact hM.ne _ (hbd k hk) (by rw [hs k hk, e])
    · apply ph_inj; rw [← hs _ (hflt k hk), ← hs k hk, hM.inv _ (hbd k hk)]
    · rw [hf]; unfold del; rw [if_neg (by omega)]
  have hoff : ∀ k, k < n + 1 → 1 ≤ k → c k ≠ 0 ∧ c k ≠ 2 := by
    intro k hk hk1
    have h1 : ∀ (e : c k = c 0 ∨ c k = g (c 0)), False := fun e => by
      have := hL.inj k 0 hk (by omega) e; omega
    have c0 := hL.lt 0 (by omega)
    refine ⟨fun e => h1 (hx.imp (fun h => e.trans h) (fun h => e.trans h)), fun e => h1 ?_⟩
    rcases hx with h | h
    · right; rw [e, ← h, h2]
    · left; have h' := congrArg g h; rw [hM.inv _ c0, h2] at h'; exact e.trans h'
  have hc : ∀ u, u < n → ph (ps (c (u + 1))) = c (u + 1) ∧ ps (c (u + 1)) < 2 * n := fun u hu =>
    ⟨ph_ps _ (hoff _ (by omega) (by omega)).1 (hoff _ (by omega) (by omega)).2,
      hps _ (hL.lt _ (by omega)) (hoff _ (by omega) (by omega)).1 (hoff _ (by omega) (by omega)).2⟩
  refine ⟨⟨hM', fun u => ps (c (u + 1)), ⟨fun u hu => (hc u hu).2, fun x hx1 => ?_, fun u v hu hv e => ?_,
    fun u v hu hv => ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨u, hu, h⟩ := hL.sur (ph x) (hbd x hx1)
    have hu0 : u ≠ 0 := by
      rintro rfl
      have hp := ph_ne x
      rcases hx with h5 | h5 <;> rcases h with h | h
      · exact hp.1 (h.trans h5.symm)
      · exact hp.2 (by rw [h, ← h5, h2])
      · exact hp.2 (by
          have h' := congrArg g h5; rw [hM.inv _ (hL.lt 0 (by omega)), h2] at h'; exact h.trans h'.symm)
      · exact hp.1 (h.trans h5.symm)
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu0
    have hw := hc w (by omega)
    refine ⟨w, by omega, ?_⟩
    rcases h with h | h
    · left; apply ph_inj; rw [hw.1]; exact h
    · right; apply ph_inj; rw [← hs _ hw.2, hw.1]; exact h
  · have := hL.inj (u + 1) (v + 1) (by omega) (by omega) (by
      rcases e with e | e
      · left; rw [← (hc u hu).1, e, (hc v hv).1]
      · right; rw [← (hc u hu).1, e, ← hs _ (hc v hv).2, (hc v hv).1])
    omega
  · rw [← hE.cr (hc u hu).2 (hc v hv).2, (hc u hu).1, (hc v hv).1, hL.cr _ _ (by omega) (by omega)]; omega
  · have h1 := (hL.cr 0 1 (by omega) (by omega)).2 (Or.inl rfl)
    rw [← hE.cr0 hM' (hc 0 (by omega)).2, (hc 0 (by omega)).1]
    rcases hx with h | h
    · rw [← h] at h1; exact h1
    · rw [← Cr_left hM (hL.lt 0 (by omega)), ← h] at h1; exact h1
  · funext x
    unfold ins
    by_cases h0 : x = 0
    · rw [if_pos h0, h0, h2]
    by_cases h3 : x = 2
    · rw [if_neg h0, if_pos h3, h3, ht]
    by_cases h4 : x < 2 * (n + 1)
    · rw [if_neg h0, if_neg h3, if_pos h4, ← hs _ (hps x h4 h0 h3), ph_ps x h0 h3]
    · rw [if_neg h0, if_neg h3, if_neg h4, hM.out x (by omega)]

lemma D_two (hn : 1 ≤ n) : {g | g ∈ D (n + 1) 0 ∧ g 0 = 2}.ncard = (D n 0).ncard := by
  symm
  refine Set.ncard_congr (fun f _ => ins n f) (fun f hf => ins_mem hn hf) ?_ ?_
  · intro f g hf hg e
    funext k
    by_cases hk : k < 2 * n
    · have := congrFun e (ph k)
      simp only [(ins_ext (f := f)).s k hk, (ins_ext (f := g)).s k hk] at this
      exact ph_inj this
    · rw [hf.1.out k (by omega), hg.1.out k (by omega)]
  · rintro g ⟨hg, h2⟩
    exact ⟨del n g, (del_mem hn hg h2).1, (del_mem hn hg h2).2⟩

/-- A pairing of Fin (2n) as a function on ℕ. -/
def ex (n : ℕ) (σ : Equiv.Perm (Fin (2 * n))) (x : ℕ) : ℕ := if h : x < 2 * n then (σ ⟨x, h⟩).val else x

lemma ex_val (σ : Equiv.Perm (Fin (2 * n))) (x : Fin (2 * n)) : ex n σ x.val = (σ x).val := by
  unfold ex; rw [dif_pos x.2]

lemma ex_inj : Function.Injective (ex n) := by
  intro σ τ h
  ext x
  rw [← ex_val, ← ex_val, h]

lemma ex_Mt (σ : Equiv.Perm (Fin (2 * n))) : Mt n (ex n σ) ↔ ∀ i, σ i ≠ i ∧ σ (σ i) = i := by
  constructor
  · intro h i
    have h1 := h.ne i.val i.2
    have h2 := h.inv i.val i.2
    rw [ex_val] at h1
    rw [ex_val, ex_val] at h2
    exact ⟨fun e => h1 (congrArg Fin.val e), Fin.ext h2⟩
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · unfold ex; rw [dif_pos hx]; exact (σ _).2
    · rw [ex_val σ ⟨x, hx⟩]; exact fun e => (h ⟨x, hx⟩).1 (Fin.ext e)
    · rw [ex_val σ ⟨x, hx⟩, ex_val, (h ⟨x, hx⟩).2]
    · unfold ex; rw [dif_neg (by omega)]

lemma ex_surj (h : Mt n f) : ∃ σ, ex n σ = f := by
  let g : Fin (2 * n) → Fin (2 * n) := fun x => ⟨f x.val, h.lt x.val x.2⟩
  have hg : Function.Involutive g := fun x => Fin.ext (h.inv x.val x.2)
  refine ⟨hg.toPerm, ?_⟩
  funext x
  by_cases hx : x < 2 * n
  · rw [ex_val hg.toPerm ⟨x, hx⟩]; rfl
  · unfold ex; rw [dif_neg hx, h.out x (by omega)]

lemma fin_Mt (n : ℕ) : {f | Mt n f}.Finite :=
  (Set.toFinite (Set.range (ex n))).subset (fun _ hf => ex_surj hf)

lemma fin_D (n x : ℕ) : (D n x).Finite := (fin_Mt n).subset (fun _ hf => hf.1)

lemma D_succ (hn : 2 ≤ n) : (D (n + 1) 0).ncard = 2 * (D n 0).ncard := by
  have e : D (n + 1) 0 = {g | g ∈ D (n + 1) 0 ∧ g 0 = 2} ∪ {g | g ∈ D (n + 1) 0 ∧ g 0 = 2 * (n + 1) - 2} := by
    ext g
    constructor
    · intro hg
      exact (leaf (by omega) hg).imp (fun h => ⟨hg, h⟩) (fun h => ⟨hg, h⟩)
    · rintro (h | h) <;> exact h.1
  rw [e, Set.ncard_union_eq ?_ ((fin_D _ _).subset fun _ h => h.1) ((fin_D _ _).subset fun _ h => h.1),
    D_reflect (n + 1) (by omega), D_two (by omega)]
  · ring
  · rw [Set.disjoint_left]
    rintro g ⟨_, h1⟩ ⟨_, h2⟩
    omega

lemma D_base : (D 2 0).ncard = 1 := by
  have e : D 2 0 = {g | g ∈ D (1 + 1) 0 ∧ g 0 = 2} := by
    ext g
    constructor
    · intro hg
      exact ⟨hg, by rcases leaf le_rfl hg with h | h <;> omega⟩
    · intro h; exact h.1
  rw [e, D_two le_rfl, Set.ncard_eq_one]
  refine ⟨fun x => if x = 0 then 1 else if x = 1 then 0 else x, ?_⟩
  ext g
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hM, _⟩
    have h0 := hM.lt 0 (by omega); have h1 := hM.ne 0 (by omega)
    have h2 := hM.lt 1 (by omega); have h3 := hM.ne 1 (by omega)
    funext x
    by_cases hx : x = 0
    · subst hx; simp; omega
    by_cases hx1 : x = 1
    · subst hx1; simp; omega
    · simp only [if_neg hx, if_neg hx1]; exact hM.out x (by omega)
  · rintro rfl
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩, fun _ => 0, ⟨fun u hu => by omega,
      fun x hx => ⟨0, by omega, ?_⟩, fun u v hu hv _ => by omega, fun u v hu hv => ?_⟩, Or.inl rfl⟩
    · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · simp
      · simp
    · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · simp
      · simp
    · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · simp
      · simp
    · rw [if_neg (by omega), if_neg (by omega)]
    · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · simp
      · simp
    · exact iff_of_false (Cr_self 0) (by omega)

lemma D_card (n : ℕ) (hn : 2 ≤ n) : (D n 0).ncard = 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => rw [D_base]; rfl
  | succ n hn ih => rw [D_succ hn, ih, ← pow_succ']; congr 1; omega

/-- A path with at least two arcs has two end arcs, with four ends. -/
lemma fiber (hn : 2 ≤ n) (hf : f ∈ All n) : {x | x < 2 * n ∧ f ∈ D n x}.ncard = 4 := by
  obtain ⟨hM, c, hL⟩ := hf
  have h0 := hL.lt 0 (by omega)
  have h1 := hL.lt (n - 1) (by omega)
  have hne : ∀ e : c 0 = c (n - 1) ∨ c 0 = f (c (n - 1)), False := fun e => by
    have := hL.inj 0 (n - 1) (by omega) (by omega) e; omega
  have e : {x | x < 2 * n ∧ f ∈ D n x}
      = ↑({c 0, f (c 0), c (n - 1), f (c (n - 1))} : Finset ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, _, c', hL', hx'⟩
      obtain ⟨u, hu, h⟩ := hL.sur x hx
      have c'0 := hL'.lt 0 (by omega)
      -- the arc of x crosses only one arc
      have hdeg : ∀ v, v < n → Cr f x (c v) → c v = c' 1 ∨ c v = f (c' 1) := by
        intro v hv hc
        obtain ⟨w, hw, h2⟩ := hL'.sur (c v) (hL.lt v hv)
        have h3 : Cr f (c' 0) (c' w) := by
          have h4 : Cr f (c' 0) (c v) := by
            rcases hx' with h5 | h5
            · rwa [← h5]
            · rwa [h5, Cr_left hM c'0] at hc
          rcases h2 with h5 | h5
          · rwa [← h5]
          · rwa [h5, Cr_right hM _ (hL'.lt w hw)] at h4
        have := (hL'.cr 0 w (by omega) hw).1 h3
        obtain rfl : w = 1 := by omega
        exact h2
      have hxu : ∀ v, v < n → (Cr f x (c v) ↔ (u + 1 = v ∨ v + 1 = u)) := by
        intro v hv
        rw [← hL.cr u v hu hv]
        rcases h with h | h
        · rw [h]
        · rw [h, Cr_left hM (hL.lt u hu)]
      by_cases hu0 : u = 0
      · subst hu0; tauto
      by_cases hu1 : u = n - 1
      · subst hu1; tauto
      exfalso
      have a1 := hdeg (u - 1) (by omega) ((hxu _ (by omega)).2 (by omega))
      have a2 := hdeg (u + 1) (by omega) ((hxu _ (by omega)).2 (by omega))
      have c1 := hL'.lt 1 (by omega)
      have := hL.inj (u - 1) (u + 1) (by omega) (by omega) (by
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
        · exact Or.inl (a1.trans a2.symm)
        · right; rw [a2, hM.inv _ c1, a1]
        · right; rw [a1, a2]
        · exact Or.inl (a1.trans a2.symm))
      omega
    · intro h
      have hr : Li n f (fun u => c (n - 1 - u)) := by
        refine ⟨fun u hu => hL.lt _ (by omega), fun x hx => ?_, fun u v hu hv e => ?_, fun u v hu hv => ?_⟩
        · obtain ⟨u, hu, h⟩ := hL.sur x hx
          exact ⟨n - 1 - u, by omega, by rwa [show n - 1 - (n - 1 - u) = u by omega]⟩
        · have := hL.inj _ _ (by omega) (by omega) e; omega
        · rw [hL.cr _ _ (by omega) (by omega)]; omega
      rcases h with h | h | h | h
      · exact ⟨h ▸ h0, hM, c, hL, Or.inl h⟩
      · exact ⟨h ▸ hM.lt _ h0, hM, c, hL, Or.inr h⟩
      · exact ⟨h ▸ h1, hM, _, hr, Or.inl h⟩
      · exact ⟨h ▸ hM.lt _ h1, hM, _, hr, Or.inr h⟩
  rw [e, Set.ncard_coe_finset]
  have n1 := hM.ne _ h0
  have n2 := hM.ne _ h1
  have n3 : f (c 0) ≠ c (n - 1) := fun e => hne (Or.inr (by rw [← e, hM.inv _ h0]))
  have n4 : f (c 0) ≠ f (c (n - 1)) := fun e => hne (Or.inl (hM.inj h0 h1 e))
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using n2.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact n1 h.symm
    · exact hne (Or.inl h)
    · exact hne (Or.inr h)

lemma All_card (n : ℕ) (hn : 2 ≤ n) : 8 * (All n).ncard = n * 2 ^ n := by
  classical
  have hfin : (All n).Finite := (fin_Mt n).subset (fun _ hf => hf.1)
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Finset.range (2 * n)) (t := hfin.toFinset)
    (fun x f => f ∈ D n x)
  have h1 : ∀ x ∈ Finset.range (2 * n), (Finset.bipartiteAbove (fun x f => f ∈ D n x) hfin.toFinset x).card
      = 2 ^ (n - 2) := by
    intro x hx
    rw [← D_card n hn, ← D_const n x (Finset.mem_range.1 hx), ← Set.ncard_coe_finset]
    congr 1
    ext g
    simp only [Finset.bipartiteAbove, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.1, by obtain ⟨_, c, hc, _⟩ := h; exact ⟨c, hc⟩⟩, h⟩⟩
  have h2 : ∀ g ∈ hfin.toFinset, (Finset.bipartiteBelow (fun x f => f ∈ D n x) (Finset.range (2 * n)) g).card = 4 := by
    intro g hg
    rw [← fiber hn (hfin.mem_toFinset.1 hg), ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Finset.bipartiteBelow]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const, Finset.card_range,
    smul_eq_mul, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left] at h
  rw [pow_add]
  linarith

lemma All_one : (All 1).ncard = 1 := by
  have hb := D_base
  have e : D 2 0 = {g | g ∈ D (1 + 1) 0 ∧ g 0 = 2} := by
    ext g
    constructor
    · intro hg
      exact ⟨hg, by rcases leaf le_rfl hg with h | h <;> omega⟩
    · intro h; exact h.1
  rw [e, D_two le_rfl] at hb
  refine Eq.trans ?_ hb
  congr 1
  ext f
  constructor
  · rintro ⟨hM, c, hL⟩
    refine ⟨hM, c, hL, ?_⟩
    obtain ⟨u, hu, h⟩ := hL.sur 0 (by omega)
    obtain rfl : u = 0 := by omega
    exact h
  · rintro ⟨hM, c, hL, _⟩
    exact ⟨hM, c, hL⟩

end A008909c2

namespace OMA.S_oeis_a008909_c2
open PowerSeries

lemma headD_cons' (b : ℕ) (l : List ℕ) : (b :: l).headD 0 = b := rfl

/-- The lists l of positive integers with steps (j :: l) = m. -/
def E : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | j, m + 1 => (Finset.Icc 1 (j + m)).biUnion fun b => (E b (m - (b - j))).image (List.cons b)
termination_by _ m => m
decreasing_by omega

lemma mem_E (m : ℕ) : ∀ (j : ℕ) (l : List ℕ), l ∈ E j m ↔ (∀ x ∈ l, 1 ≤ x) ∧ steps (j :: l) = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j l
    cases m with
    | zero =>
      rw [E]
      cases l with
      | nil => simp [steps]
      | cons b l => simp [steps]
    | succ m =>
      rw [E]
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨hb1, hb2⟩, l', hl', rfl⟩
        obtain ⟨h1, h2⟩ := (ih _ (by omega) b l').1 hl'
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hb1
          · exact h1 x hx
        · simp only [steps]; omega
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp [steps] at h2
        | cons b l =>
          simp only [steps] at h2
          refine ⟨b, ⟨h1 b (by simp), by omega⟩, l, (ih _ (by omega) b l).2 ⟨fun x hx => h1 x (by simp [hx]), by omega⟩, rfl⟩

/-- The number of lists in E. -/
def t (j m : ℕ) : ℤ := ((E j m).card : ℤ)

lemma t_zero (j : ℕ) : t j 0 = 1 := by unfold t; rw [E]; simp

lemma t_succ (j m : ℕ) : t j (m + 1) = ∑ b ∈ Finset.Icc 1 (j + m), t b (m - (b - j)) := by
  unfold t
  rw [E, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.card_image_of_injective _ (List.cons_injective)]
  · intro b _ c _ hbc
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hl'
    exact hbc (List.cons.inj hv).1.symm

/-- u j m = ∑ over b > j of the number of lists starting with b with total m - (b - j). -/
def u (j m : ℕ) : ℤ := ∑ b ∈ Finset.Icc (j + 1) (j + m), t b (m - (b - j))

noncomputable def T (j : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (t j)
noncomputable def U (j : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (u j)

lemma U_rec (j : ℕ) : U j = X * (T (j + 1) + U (j + 1)) := by
  ext m
  cases m with
  | zero => simp [U, u]
  | succ m =>
    rw [mul_comm, coeff_succ_mul_X, map_add]
    unfold U T
    rw [coeff_mk, coeff_mk, coeff_mk]
    unfold u
    rw [show j + (m + 1) = j + 1 + m by ring, ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : j + 1 ≤ j + 1 + m)]
    congr 1
    · congr 1; omega
    · rw [show Finset.Ioc (j + 1) (j + 1 + m) = Finset.Icc (j + 1 + 1) (j + 1 + m) by
        ext; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Finset.mem_Icc] at hb
      congr 1; omega

lemma T_rec (j : ℕ) : T (j + 1) = T j + (1 - X) * U j := by
  ext m
  rw [sub_mul, one_mul, map_add, map_sub]
  cases m with
  | zero => simp [T, U, u, t_zero]
  | succ m =>
    rw [mul_comm X, coeff_succ_mul_X]
    unfold U T
    rw [coeff_mk, coeff_mk, coeff_mk, coeff_mk, t_succ, t_succ]
    unfold u
    have h1 : ∀ (f : ℕ → ℤ) (N : ℕ), j ≤ N → ∑ b ∈ Finset.Icc 1 N, f b
        = ∑ b ∈ Finset.Icc 1 j, f b + ∑ b ∈ Finset.Icc (j + 1) N, f b := by
      intro f N hN
      rw [← Finset.sum_union]
      · congr 1; ext; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro b; simp only [Finset.mem_Icc]; omega
    rw [h1 _ (j + 1 + m) (by omega), h1 _ (j + m) (by omega)]
    have h2 : ∑ b ∈ Finset.Icc 1 j, t b (m - (b - (j + 1))) = ∑ b ∈ Finset.Icc 1 j, t b (m - (b - j)) := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Finset.mem_Icc] at hb; congr 1; omega
    have h3 : ∑ b ∈ Finset.Icc (j + 1) (j + 1 + m), t b (m - (b - (j + 1)))
        = ∑ b ∈ Finset.Icc (j + 1) (j + (m + 1)), t b (m + 1 - (b - j)) := by
      rw [show j + (m + 1) = j + 1 + m by ring]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Finset.mem_Icc] at hb; congr 1; omega
    rw [h2, h3]; ring

lemma T_zero : T 0 = 1 + X * U 0 := by
  ext m
  rw [map_add]
  cases m with
  | zero => simp [T, t_zero]
  | succ m =>
    rw [mul_comm X, coeff_succ_mul_X, coeff_one, if_neg (by omega), zero_add]
    unfold U T
    rw [coeff_mk, coeff_mk, t_succ]
    unfold u
    simp

/-- The generating function of nonempty lists by weight. -/
noncomputable def W : ℤ⟦X⟧ := U 0

lemma det_dvd (k : ℕ) : ∀ j, (X : ℤ⟦X⟧) ^ k ∣ U j * T (j + 1) - U (j + 1) * T j := by
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    obtain ⟨q, hq⟩ := ih (j + 1)
    refine ⟨q, ?_⟩
    have e1 := U_rec j
    have e2 := U_rec (j + 1)
    have e3 := T_rec j
    have e4 := T_rec (j + 1)
    have : U j * T (j + 1) - U (j + 1) * T j
        = X * (U (j + 1) * T (j + 1 + 1) - U (j + 1 + 1) * T (j + 1)) := by
      linear_combination (T (j+1) + (1 - X) * U (j+1)) * e1 - T (j+1) * e2 + U (j+1) * e3 - X * (T (j+1) + U (j+1)) * e4
    rw [this, hq]; ring

lemma det_zero : U 0 * T 1 = U 1 * T 0 := by
  rw [← sub_eq_zero]
  ext m
  rw [map_zero]
  exact X_pow_dvd_iff.1 (det_dvd (m + 1) 0) m (by omega)

/-- The quadratic equation. -/
lemma W_quad : (X : ℤ⟦X⟧) - W * (1 - 2 * X - X ^ 2) + X ^ 2 * W ^ 2 = 0 := by
  have h := det_zero
  have h0 := T_zero
  have h1 := T_rec 0
  have h2 := U_rec 0
  simp only [zero_add] at h1 h2
  change W = _ at h2
  change W * _ = _ at h
  change _ = 1 + X * W at h0
  change _ = _ + (1 - X) * W at h1
  have h3 : W * T 0 = X * T 1 * (T 0 + W) := by linear_combination T 0 * h2 - X * h
  rw [h1, h0] at h3
  linear_combination -h3

lemma coeff_W (m : ℕ) : coeff m W = ∑ b ∈ Finset.Icc 1 m, t b (m - b) := by
  unfold W U; rw [coeff_mk]; unfold u; simp

lemma ncard_seqs (n : ℕ) : ((seqs n).ncard : ℤ) = ∑ m ∈ Finset.range (n + 1), coeff m W := by
  have e : seqs n = ↑((Finset.range (n + 1)).biUnion fun m => (Finset.Icc 1 m).biUnion fun b =>
      (E b (m - b)).image (List.cons b)) := by
    ext l
    simp only [seqs, Set.mem_ofPred_eq, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range,
      Finset.mem_Icc, exists_prop, Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨h0, h1, h2⟩
      cases l with
      | nil => exact absurd rfl h0
      | cons b l =>
        rw [headD_cons'] at h2
        refine ⟨b + steps (b :: l), by omega, b, ⟨h1 b (by simp), by omega⟩, l, (mem_E _ _ _).2
          ⟨fun x hx => h1 x (by simp [hx]), by omega⟩, rfl⟩
    · rintro ⟨m, hm, b, ⟨hb1, hb2⟩, l', hl', rfl⟩
      obtain ⟨h1, h2⟩ := (mem_E _ _ _).1 hl'
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hb1
        · exact h1 x hx
      · rw [headD_cons']; omega
  rw [e, Set.ncard_coe_finset, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [coeff_W, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.card_image_of_injective _ (List.cons_injective)]; rfl
    · intro b _ c _ hbc
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hl'
      exact hbc (List.cons.inj hv).1.symm
  · intro m _ m' _ hmm
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hl hl'
    obtain ⟨b, hb, l1, h1, rfl⟩ := hl
    obtain ⟨c, hc, l2, h2, h3⟩ := hl'
    obtain ⟨rfl, rfl⟩ := List.cons.inj h3
    have := ((mem_E _ _ _).1 h1).2
    have := ((mem_E _ _ _).1 h2).2
    omega

lemma coeff_W_zero : coeff 0 W = 0 := by rw [coeff_W]; simp

/-- (1 - X) A = X (1 - X) + X W. -/
lemma gf_eq : (1 - X) * PowerSeries.mk (fun n => (a n : ℤ)) = X * (1 - X) + X * W := by
  have ha : ∀ n, 1 ≤ n → (a (n + 1) : ℤ) = ∑ m ∈ Finset.range (n + 1), coeff m W := by
    intro n hn; unfold a; rw [if_neg (by omega), Nat.add_sub_cancel, ncard_seqs]
  ext m
  rw [sub_mul, one_mul, map_sub, map_add, coeff_mk]
  match m with
  | 0 => simp [a]
  | 0 + 1 =>
    rw [mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X, coeff_W_zero]
    simp [a]
  | 2 =>
    rw [ha 1 le_rfl, mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X,
      coeff_mk, Finset.sum_range_succ, Finset.sum_range_succ, coeff_W_zero]
    simp only [a, coeff_one, coeff_X, map_sub]
    norm_num
    ring
  | m + 3 =>
    rw [ha (m + 2) (by omega), mul_comm X, coeff_succ_mul_X, mul_comm X, coeff_succ_mul_X, mul_comm X,
      coeff_succ_mul_X, coeff_mk, ha (m + 1) (by omega), Finset.sum_range_succ]
    simp [coeff_one, coeff_X]

/-- Weiner's formula: with R the square root of 1 - 4x + 2x^2 + x^4 with constant term 1. -/
lemma weiner : ∃ R : ℤ⟦X⟧, constantCoeff R = 1 ∧ R ^ 2 = X ^ 4 + 2 * X ^ 2 - 4 * X + 1 ∧
    (2 * X ^ 2 - 2 * X) * PowerSeries.mk (fun n => (a n : ℤ)) = 2 * X ^ 3 - X ^ 2 + 2 * X - 1 + R := by
  refine ⟨1 - 2 * X - X ^ 2 - 2 * X ^ 2 * W, by simp, ?_, ?_⟩
  · linear_combination 4 * X ^ 2 * W_quad
  · linear_combination (-2 * X) * gf_eq

/-- W over ℚ. -/
noncomputable def Wq : ℚ⟦X⟧ := PowerSeries.map (Int.castRingHom ℚ) W

lemma Wq_quad : (X : ℚ⟦X⟧) - Wq * (1 - 2 * X - X ^ 2) + X ^ 2 * Wq ^ 2 = 0 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) W_quad
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_X, map_one, map_zero, map_ofNat] at h
  exact h

/-- The denominator of one level after clearing fractions. -/
noncomputable def den (S : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 - X) * (1 - X + X ^ 2 * S) - X

noncomputable def step (S : ℚ⟦X⟧) : ℚ⟦X⟧ := -(X * (1 - X + X ^ 2 * S)) * (den S)⁻¹

lemma den_const (S : ℚ⟦X⟧) : constantCoeff (den S) ≠ 0 := by unfold den; simp

lemma step_mul (S : ℚ⟦X⟧) : step S * den S = -(X * (1 - X + X ^ 2 * S)) := by
  unfold step; rw [mul_assoc, PowerSeries.inv_mul_cancel _ (den_const S), mul_one]

lemma den_ne (S : ℚ⟦X⟧) : den S ≠ 0 := fun h => den_const S (by rw [h, map_zero])

lemma step_fix : step (-Wq) = -Wq := by
  apply mul_right_cancel₀ (den_ne (-Wq))
  rw [step_mul]; unfold den
  linear_combination (-(1 - X)) * Wq_quad

lemma step_contr (S S' : ℚ⟦X⟧) (k : ℕ) (h : X ^ k ∣ S - S') : X ^ (k + 1) ∣ step S - step S' := by
  obtain ⟨q, hq⟩ := h
  have hu : IsUnit (den S * den S') := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul]
    exact (isUnit_iff_ne_zero.2 (mul_ne_zero (den_const S) (den_const S')))
  rw [← hu.dvd_mul_right]
  refine ⟨X ^ 3 * q, ?_⟩
  have e : (step S - step S') * (den S * den S')
      = -(X * (1 - X + X ^ 2 * S)) * den S' + (X * (1 - X + X ^ 2 * S')) * den S := by
    linear_combination den S' * step_mul S - den S * step_mul S'
  rw [e]; unfold den
  linear_combination X ^ 4 * hq

lemma step_ne (S : ℚ⟦X⟧) : step S ≠ 0 := by
  intro h
  have h1 := step_mul S
  rw [h, zero_mul] at h1
  have h2 : (X : ℚ⟦X⟧) * (1 - X + X ^ 2 * S) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact X_ne_zero h3
  · have := congrArg constantCoeff h3
    simp at this

/-- One level of the fraction, on power series. -/
lemma level_coe (S : ℚ⟦X⟧) (hS : S ≠ 0) : level (S : LaurentSeries ℚ) = ((step S : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  have inj : ∀ f : ℚ⟦X⟧, f ≠ 0 → (f : LaurentSeries ℚ) ≠ 0 := by
    intro f hf
    exact (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ))).2 hf
  have ne1 : ∀ f : ℚ⟦X⟧, constantCoeff f ≠ 0 → (f : LaurentSeries ℚ) ≠ 0 :=
    fun f hf => inj f (fun h => hf (by rw [h, map_zero]))
  have hS' := inj S hS
  have hx := inj X X_ne_zero
  have d0 := ne1 (X * S - 1) (by simp)
  have d1 := ne1 (1 - X + X ^ 2 * S) (by simp)
  have d2 := ne1 (1 - X + X ^ 2 * S - X) (by simp)
  have d3 := ne1 (den S) (den_const S)
  have hs := congrArg (fun f : ℚ⟦X⟧ => (f : LaurentSeries ℚ)) (step_mul S)
  unfold den at d3 hs
  unfold level
  push_cast at d0 d1 d2 d3 hs ⊢
  set x : LaurentSeries ℚ := ((X : ℚ⟦X⟧) : LaurentSeries ℚ)
  set s : LaurentSeries ℚ := (S : LaurentSeries ℚ)
  have e1 : x - 1 / s = (x * s - 1) / s := by field_simp
  have e2 : 1 - x / (x - 1 / s) = -1 / (x * s - 1) := by rw [e1]; field_simp; ring
  have e3 : 1 - x / (-1 / (x * s - 1)) = 1 - x + x ^ 2 * s := by field_simp; ring
  have e4 : 1 - x / (1 - x + x ^ 2 * s) = (1 - x + x ^ 2 * s - x) / (1 - x + x ^ 2 * s) := by field_simp
  have e5 : 1 - x / ((1 - x + x ^ 2 * s - x) / (1 - x + x ^ 2 * s))
      = ((1 - x) * (1 - x + x ^ 2 * s) - x) / (1 - x + x ^ 2 * s - x) := by field_simp; ring
  rw [e2, e3, e4, e5]
  apply mul_right_cancel₀ d3
  rw [hs]
  field_simp
  ring

lemma iter (N : ℕ) (S : ℚ⟦X⟧) (hS : S ≠ 0) : ∃ Q : ℚ⟦X⟧, Q ≠ 0 ∧ X ^ N ∣ Q + Wq ∧
    level^[N] (S : LaurentSeries ℚ) = (Q : LaurentSeries ℚ) := by
  induction N with
  | zero => exact ⟨S, hS, by simp, rfl⟩
  | succ N ih =>
    obtain ⟨Q, h0, h1, h2⟩ := ih
    refine ⟨step Q, step_ne Q, ?_, ?_⟩
    · have := step_contr Q (-Wq) N (by rwa [sub_neg_eq_add])
      rwa [step_fix, sub_neg_eq_add] at this
    · rw [Function.iterate_succ_apply', h2, level_coe Q h0]

/-- Gladkovskii's fraction. -/
lemma gladkovskii (S : ℚ⟦X⟧) (hS : S ≠ 0) (N m : ℕ) (hm : m < N) :
    (1 - level^[N] (S : LaurentSeries ℚ) / (1 - ((X : ℚ⟦X⟧) : LaurentSeries ℚ))).coeff (m : ℤ)
      = (a (m + 1) : ℚ) := by
  obtain ⟨Q, _, ⟨q, hq⟩, h2⟩ := iter N S hS
  set B : ℚ⟦X⟧ := PowerSeries.mk (fun m => (a (m + 1) : ℚ)) with hB
  have hBq : (1 - X) * B = (1 - X) + Wq := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) gf_eq
    simp only [map_add, map_sub, map_mul, PowerSeries.map_X, map_one] at h
    have e : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk (fun n => (a n : ℤ))) = X * B := by
      ext k
      rw [coeff_map, coeff_mk, mul_comm]
      cases k with
      | zero => simp [a]
      | succ k => rw [coeff_succ_mul_X, hB, coeff_mk]; simp
    rw [e] at h
    apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
    change _ = X * (1 - X) + X * Wq at h
    linear_combination h
  have h1 : (1 - X : ℚ⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have hne : (1 : LaurentSeries ℚ) - ((X : ℚ⟦X⟧) : LaurentSeries ℚ) ≠ 0 := by
    have h3 : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    have := (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ))).2 h3
    simpa using this
  have key : 1 - level^[N] (S : LaurentSeries ℚ) / (1 - ((X : ℚ⟦X⟧) : LaurentSeries ℚ))
      = ((B - X ^ N * (q * (1 - X)⁻¹) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
    have h4 : (1 - X) * (B - X ^ N * (q * (1 - X)⁻¹)) = (1 - X) - Q := by
      linear_combination hBq + hq - X ^ N * q * h1
    have h5 := congrArg (fun f : ℚ⟦X⟧ => (f : LaurentSeries ℚ)) h4
    rw [PowerSeries.coe_mul, PowerSeries.coe_sub (1 - X) Q, PowerSeries.coe_sub 1 X, PowerSeries.coe_one] at h5
    rw [h2]
    apply mul_left_cancel₀ hne
    rw [h5]
    field_simp
  rw [key, LaurentSeries.coeff_coe_powerSeries, map_sub, X_pow_mul, coeff_mul_X_pow', if_neg (by omega), sub_zero,
    hB, coeff_mk]

lemma a_values : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 8 ∧ a 5 = 21 := by
  have h : ∀ n, 1 ≤ n → ((a (n + 1) : ℕ) : ℤ) = ∑ m ∈ Finset.range (n + 1), coeff m W := by
    intro n hn; unfold a; rw [if_neg (by omega), Nat.add_sub_cancel, ncard_seqs]
  refine ⟨by simp [a], ?_, ?_, ?_, ?_⟩
  · have := h 1 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_W] at this
    simp [t_zero] at this; exact_mod_cast this
  · have := h 2 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_W] at this
    simp [Finset.sum_Icc_succ_top, t_succ, t_zero] at this; exact_mod_cast this
  · have := h 3 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_W] at this
    simp [Finset.sum_Icc_succ_top, t_succ, t_zero] at this; exact_mod_cast this
  · have := h 4 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_W] at this
    simp [Finset.sum_Icc_succ_top, t_succ, t_zero] at this; exact_mod_cast this

lemma Wq_ne : (-Wq : ℚ⟦X⟧) ≠ 0 := by rw [← step_fix]; exact step_ne _

lemma B_eq : (1 - X) * (PowerSeries.mk (fun m => (a (m + 1) : ℚ)) : ℚ⟦X⟧) = (1 - X) + Wq := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) gf_eq
  simp only [map_add, map_sub, map_mul, PowerSeries.map_X, map_one] at h
  have e : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk (fun n => (a n : ℤ)))
      = X * PowerSeries.mk (fun m => (a (m + 1) : ℚ)) := by
    ext k
    rw [coeff_map, coeff_mk, mul_comm]
    cases k with
    | zero => simp [a]
    | succ k => rw [coeff_succ_mul_X, coeff_mk]; simp
  rw [e] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  change _ = X * (1 - X) + X * Wq at h
  linear_combination h

/-- The tail of the infinite fraction. -/
lemma gladkovskii_tail : ∃ G : ℚ⟦X⟧, G ≠ 0 ∧ level (G : LaurentSeries ℚ) = (G : LaurentSeries ℚ) ∧
    (∀ G' : ℚ⟦X⟧, G' ≠ 0 → level (G' : LaurentSeries ℚ) = (G' : LaurentSeries ℚ) → G' = G) ∧
    1 - (G : LaurentSeries ℚ) / (1 - ((X : ℚ⟦X⟧) : LaurentSeries ℚ))
      = ((PowerSeries.mk (fun m => (a (m + 1) : ℚ)) : ℚ⟦X⟧) : LaurentSeries ℚ) := by
  have inj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)
  refine ⟨-Wq, Wq_ne, by rw [level_coe _ Wq_ne, step_fix], fun G hG h => ?_, ?_⟩
  · rw [level_coe _ hG] at h
    have h1 : step G = G := inj h
    rw [← sub_eq_zero]
    have h2 : ∀ k, (X : ℚ⟦X⟧) ^ k ∣ G - -Wq := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => have := step_contr _ _ k ih; rwa [h1, step_fix] at this
    ext m
    rw [map_zero]
    exact X_pow_dvd_iff.1 (h2 (m + 1)) m (by omega)
  · have hne : (1 : LaurentSeries ℚ) - ((X : ℚ⟦X⟧) : LaurentSeries ℚ) ≠ 0 := by
      have h3 : (1 - X : ℚ⟦X⟧) ≠ 0 := fun h => by simpa using congrArg constantCoeff h
      simpa using (map_ne_zero_iff _ inj).2 h3
    have h5 := congrArg (fun f : ℚ⟦X⟧ => (f : LaurentSeries ℚ)) B_eq
    rw [PowerSeries.coe_mul, PowerSeries.coe_add, PowerSeries.coe_sub, PowerSeries.coe_one] at h5
    apply mul_left_cancel₀ hne
    rw [h5, PowerSeries.coe_neg]
    field_simp
    ring

/-- Weiner's formula determines the sequence. -/
lemma weiner_unique (f g : ℕ → ℕ) (hf : IsWeiner f) (hg : IsWeiner g) (n : ℕ) : f n = g n := by
  obtain ⟨R, h1, h2, h3⟩ := hf
  obtain ⟨R', h1', h2', h3'⟩ := hg
  have h4 : (R - R') * (R + R') = 0 := by linear_combination h2 - h2'
  have h5 : R = R' := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact sub_eq_zero.1 h
    · have := congrArg constantCoeff h
      rw [map_add, h1, h1', map_zero] at this; omega
  have h6 : (2 * X ^ 2 - 2 * X : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff (0 + 1)) h
    rw [show (2 * X ^ 2 - 2 * X : ℤ⟦X⟧) = (2 * X - 2) * X by ring, coeff_succ_mul_X] at this
    simp at this
    rw [map_ofNat] at this
    exact absurd this (by norm_num)
  have h7 := mul_left_cancel₀ h6 (h3.trans (by rw [h5]; exact h3'.symm))
  have := congrArg (coeff n) h7
  rw [coeff_mk, coeff_mk] at this
  exact_mod_cast this

open _root_.A008909c2 in
/-- The matchings of the statement are those counted in `All_card`. -/
lemma pathJoins_iff {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : σ ∈ pathJoins n ↔ ex n σ ∈ All n := by
  have hw : ∀ x : Fin (2 * n), ex n σ x.val = (σ x).val := ex_val σ
  constructor
  · rintro ⟨h1, c, hc, h2, h3⟩
    have hM := (ex_Mt σ).2 h1
    have hl : ∀ u, (c u).val < (σ (c u)).val := fun u => (h2 _).2 ⟨u, rfl⟩
    refine ⟨hM, fun u => if h : u < n then (c ⟨u, h⟩).val else 0, ⟨fun u hu => ?_, fun x hx => ?_,
      fun u v hu hv e => ?_, fun u v hu hv => ?_⟩⟩
    · simp only [dif_pos hu]; exact (c _).2
    · rcases lt_or_gt_of_ne (hM.ne x hx).symm with h | h
      · obtain ⟨u, hu⟩ := (h2 ⟨x, hx⟩).1 (by rw [Fin.lt_def, ← hw]; exact h)
        exact ⟨u.val, u.2, Or.inl (by simp only [dif_pos u.2]; rw [hu])⟩
      · have h4 := (h1 ⟨x, hx⟩).2
        obtain ⟨u, hu⟩ := (h2 (σ ⟨x, hx⟩)).1 (by rw [h4, Fin.lt_def, ← hw]; exact h)
        refine ⟨u.val, u.2, Or.inr ?_⟩
        simp only [dif_pos u.2]
        rw [hw, hu, h4]
    · simp only [dif_pos hu, dif_pos hv] at e
      rw [hw] at e
      have a1 := hl ⟨u, hu⟩; have a2 := hl ⟨v, hv⟩
      rcases e with e | e
      · exact congrArg Fin.val (hc (Fin.ext e))
      · have e' : c ⟨u, hu⟩ = σ (c ⟨v, hv⟩) := Fin.ext e
        rw [e', (h1 _).2] at a1; omega
    · simp only [dif_pos hu, dif_pos hv]
      rw [← h3 ⟨u, hu⟩ ⟨v, hv⟩]
      by_cases huv : u = v
      · subst huv
        exact iff_of_false (Cr_self _) (by unfold Cross; rintro (h | h) <;> exact lt_irrefl _ h.1)
      have a1 := hl ⟨u, hu⟩; have a2 := hl ⟨v, hv⟩
      have b1 : (c ⟨u, hu⟩).val ≠ (c ⟨v, hv⟩).val := fun e => huv (congrArg Fin.val (hc (Fin.ext e)))
      have b2 : (σ (c ⟨u, hu⟩)).val ≠ (σ (c ⟨v, hv⟩)).val := fun e =>
        b1 (congrArg Fin.val (σ.injective (Fin.ext e)))
      have b3 : (c ⟨u, hu⟩).val ≠ (σ (c ⟨v, hv⟩)).val := fun e => by
        have e' : c ⟨u, hu⟩ = σ (c ⟨v, hv⟩) := Fin.ext e
        rw [e', (h1 _).2] at a1; omega
      have b4 : (σ (c ⟨u, hu⟩)).val ≠ (c ⟨v, hv⟩).val := fun e => by
        have e' : c ⟨v, hv⟩ = σ (c ⟨u, hu⟩) := (Fin.ext e).symm
        rw [e', (h1 _).2] at a2; omega
      unfold Cr Bt Cross
      simp only [Fin.lt_def]
      rw [hw, hw]
      omega
  · rintro ⟨hM, c, hL⟩
    have h1 := (ex_Mt σ).1 hM
    have hm : ∀ u, u < n → min (c u) (ex n σ (c u)) < 2 * n := fun u hu =>
      lt_of_le_of_lt (min_le_left _ _) (hL.lt u hu)
    have hs : ∀ u (hu : u < n), (min (c u) (ex n σ (c u)) = c u ∧ c u < ex n σ (c u)) ∨
        (min (c u) (ex n σ (c u)) = ex n σ (c u) ∧ ex n σ (c u) < c u) := by
      intro u hu
      rcases lt_or_gt_of_ne (hM.ne _ (hL.lt u hu)).symm with h | h
      · exact Or.inl ⟨min_eq_left h.le, h⟩
      · exact Or.inr ⟨min_eq_right h.le, h⟩
    have hl : ∀ u (hu : u < n), min (c u) (ex n σ (c u)) < ex n σ (min (c u) (ex n σ (c u))) := by
      intro u hu
      rcases hs u hu with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
      · exact h'
      · rw [hM.inv _ (hL.lt u hu)]; exact h'
    have hC : ∀ u v, u < n → v < n → (Cr (ex n σ) (min (c u) (ex n σ (c u))) (min (c v) (ex n σ (c v))) ↔
        (u + 1 = v ∨ v + 1 = u)) := by
      intro u v hu hv
      rw [← hL.cr u v hu hv]
      rcases hs u hu with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hs v hv with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
      · exact Cr_right hM _ (hL.lt v hv)
      · exact Cr_left hM (hL.lt u hu) _
      · rw [Cr_left hM (hL.lt u hu), Cr_right hM _ (hL.lt v hv)]
    have hinj : ∀ u v, u < n → v < n → min (c u) (ex n σ (c u)) = min (c v) (ex n σ (c v)) → u = v := by
      intro u v hu hv e
      rcases hs u hu with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases hs v hv with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] at e
      · exact hL.inj u v hu hv (Or.inl e)
      · exact hL.inj u v hu hv (Or.inr e)
      · exact (hL.inj v u hv hu (Or.inr e.symm)).symm
      · exact hL.inj u v hu hv (Or.inl (hM.inj (hL.lt u hu) (hL.lt v hv) e))
    refine ⟨h1, fun u => ⟨_, hm u.val u.2⟩, fun u v e => Fin.ext (hinj _ _ u.2 v.2 (congrArg Fin.val e)), fun i => ?_,
      fun u v => ?_⟩
    · constructor
      · intro hi
        rw [Fin.lt_def, ← hw] at hi
        obtain ⟨u, hu, h⟩ := hL.sur i.val i.2
        refine ⟨⟨u, hu⟩, Fin.ext ?_⟩
        simp only
        rcases h with h | h
        · rw [← h]; exact min_eq_left hi.le
        · rw [h, hM.inv _ (hL.lt u hu)] at hi
          rw [h]; exact min_eq_right hi.le
      · rintro ⟨u, rfl⟩
        rw [Fin.lt_def, ← hw]; exact hl u.val u.2
    · rw [← hC _ _ u.2 v.2]
      have a1 := hl u.val u.2; have a2 := hl v.val v.2
      by_cases huv : u = v
      · subst huv
        exact iff_of_false (by unfold Cross; rintro (h | h) <;> exact lt_irrefl _ h.1) (Cr_self _)
      have b1 : min (c u) (ex n σ (c u)) ≠ min (c v) (ex n σ (c v)) := fun e => huv (Fin.ext (hinj _ _ u.2 v.2 e))
      have b2 : ex n σ (min (c u) (ex n σ (c u))) ≠ ex n σ (min (c v) (ex n σ (c v))) := fun e =>
        b1 (hM.inj (hm _ u.2) (hm _ v.2) e)
      have b3 : min (c u) (ex n σ (c u)) ≠ ex n σ (min (c v) (ex n σ (c v))) := fun e => by
        rw [e, hM.inv _ (hm _ v.2)] at a1; omega
      have b4 : ex n σ (min (c u) (ex n σ (c u))) ≠ min (c v) (ex n σ (c v)) := fun e => by
        rw [← e, hM.inv _ (hm _ u.2)] at a2; omega
      unfold Cross
      simp only [Fin.lt_def, ← hw]
      unfold Cr Bt
      omega

open _root_.A008909c2 in
lemma ncard_pathJoins (n : ℕ) : (pathJoins n).ncard = (All n).ncard := by
  rw [← Set.ncard_image_of_injective _ (ex_inj (n := n))]
  congr 1
  ext f
  constructor
  · rintro ⟨σ, hσ, rfl⟩; exact (pathJoins_iff σ).1 hσ
  · intro hf
    obtain ⟨σ, rfl⟩ := ex_surj hf.1
    exact ⟨σ, (pathJoins_iff σ).2 hf, rfl⟩

lemma count_one : count 1 = 1 := by
  unfold count; rw [if_neg one_ne_zero, ncard_pathJoins, _root_.A008909c2.All_one]

lemma count_formula (n : ℕ) (hn : 2 ≤ n) : 8 * count n = n * 2 ^ n := by
  unfold count; rw [if_neg (by omega), ncard_pathJoins, _root_.A008909c2.All_card n hn]

lemma a_five : a 5 = 21 := by
  obtain ⟨_, _, _, _, h⟩ := a_values
  exact h

lemma count_five : count 5 = 20 := by have := count_formula 5 (by omega); omega

lemma isWeiner_a : IsWeiner a := weiner
lemma isGladkovskii_a : IsGladkovskii a := gladkovskii_tail
lemma isGladkovskiiLimit_a : IsGladkovskiiLimit a := gladkovskii

lemma not_weiner : ¬ IsWeiner count := fun h => by
  have := weiner_unique _ _ h isWeiner_a 5
  rw [count_five, a_five] at this; omega

lemma not_gladkovskii : ¬ IsGladkovskii count := by
  rintro ⟨G, h0, h1, _, h3⟩
  obtain ⟨G', _, _, h2', h3'⟩ := isGladkovskii_a
  rw [h2' G h0 h1, h3'] at h3
  have h4 := congrArg (coeff 4) (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ) h3)
  rw [coeff_mk, coeff_mk] at h4
  have h5 : a 5 = count 5 := by exact_mod_cast h4
  rw [count_five, a_five] at h5; omega

lemma not_gladkovskiiLimit : ¬ IsGladkovskiiLimit count := fun h => by
  have h1 := h 1 one_ne_zero 5 4 (by omega)
  rw [gladkovskii 1 one_ne_zero 5 4 (by omega)] at h1
  have h3 : a 5 = count 5 := by exact_mod_cast h1
  rw [count_five, a_five] at h3; omega

end OMA.S_oeis_a008909_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a008909_c2.main :=
  ⟨⟨OMA.S_oeis_a008909_c2.count_one, OMA.S_oeis_a008909_c2.count_formula⟩,
    ⟨OMA.S_oeis_a008909_c2.not_weiner, OMA.S_oeis_a008909_c2.not_gladkovskii,
      OMA.S_oeis_a008909_c2.not_gladkovskiiLimit⟩,
    OMA.S_oeis_a008909_c2.isWeiner_a, OMA.S_oeis_a008909_c2.isGladkovskii_a,
    OMA.S_oeis_a008909_c2.isGladkovskiiLimit_a⟩
