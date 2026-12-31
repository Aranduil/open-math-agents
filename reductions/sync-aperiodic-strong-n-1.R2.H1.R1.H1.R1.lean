import OMAReductions.R_sync_aperiodic_strong_n_1_R2_H1_R1

-- Reduction sync-aperiodic-strong-n-1.R2.H1.R1.H1.R1 of step sync-aperiodic-strong-n-1.R2.H1.R1.H1
-- Credit: @winsid96

/-!
# Missing directions between three fixed outputs

For question B2 of https://arxiv.org/abs/2508.15655, let u project onto
three outputs. Draw x → y if some v sends x into the y fiber and
u ++ v ++ u does not reset. The graph has no directed triangle.
Indeed, reversing a two-edge chain forces a constant map by aperiodicity.

Thus some arc of each orientation is missing. Every path realizing a
missing arc gives a reset at a cost of two copies of u in addition to
the path. If there is no short reset, these paths must also cross many
singleton distance layers. The two missing arcs share a source, share
a target, or are reverses of each other.
-/

namespace OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1

open OMA.S_sync_aperiodic_strong_n_1 OMA.R_sync_aperiodic_strong_n_1_R2
open OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1 Finset

variable {n k : ℕ} {δ : Aut n k}

/-- The two missing arcs have a common source. Its fiber has at least n - 2s states. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 5 * u.length →
    (∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c) →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    act δ u p = p → act δ u q = q → act δ u r = r →
    (∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      act δ u x = x → act δ u y = y → act δ u z = z →
      ∀ v, act δ (v ++ u) x = y →
        n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = z).card) →
    (n ≤ 2 * u.length + (univ.filter fun t => act δ u t = p).card) →
    (let blocked (x y : Fin n) :=
      (∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u)) ∧
        n ≤ 2 * u.length + v.length) ∧
      (univ.filter fun z => act δ u z = y).card ≤ 2 * u.length ∧
      ∃ B : ℕ → Finset (Fin n),
        (∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z) ∧
        n + (univ.filter fun z => act δ u z = y).card ≤ 4 * u.length + 1 +
          ((range (n - (2 * u.length + 1))).filter fun i =>
            (B (i+1)).card = (B i).card + 1).card
     blocked p q ∧ blocked p r) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- The two missing arcs lead to the same fiber, of size at most 2s. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 5 * u.length →
    (∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c) →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    act δ u p = p → act δ u q = q → act δ u r = r →
    (∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      act δ u x = x → act δ u y = y → act δ u z = z →
      ∀ v, act δ (v ++ u) x = y →
        n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = z).card) →
    (let blocked (x y : Fin n) :=
      (∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u)) ∧
        n ≤ 2 * u.length + v.length) ∧
      (univ.filter fun z => act δ u z = y).card ≤ 2 * u.length ∧
      ∃ B : ℕ → Finset (Fin n),
        (∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z) ∧
        n + (univ.filter fun z => act δ u z = y).card ≤ 4 * u.length + 1 +
          ((range (n - (2 * u.length + 1))).filter fun i =>
            (B (i+1)).card = (B i).card + 1).card
     blocked p q ∧ blocked r q) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Both directions between two outputs are missing. Each of their fibers has size at most 2s. -/
def H3 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k), 1 ≤ n → Strong δ → Aperiodic δ →
    (∀ v : List (Fin k), 4 * v.length < n → ∀ x y, ∃ z, act δ v z ≠ x ∧ act δ v z ≠ y) →
    ∀ (u : List (Fin k)) (p q r : Fin n),
    4 * u.length < n → n ≤ 7 * u.length →
    (∀ v : List (Fin k), v.length < u.length → ∀ a b c, ∃ z,
      act δ v z ≠ a ∧ act δ v z ≠ b ∧ act δ v z ≠ c) →
    (∀ x, act δ u x = p ∨ act δ u x = q ∨ act δ u x = r) →
    act δ u p = p → act δ u q = q → act δ u r = r →
    (∀ y, (univ.filter fun x => act δ u x = y).card ≤ 3 * u.length) →
    (∀ x y z, x ≠ y → x ≠ z → y ≠ z →
      act δ u x = x → act δ u y = y → act δ u z = z →
      ∀ v, act δ (v ++ u) x = y →
        n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = z).card) →
    (let blocked (x y : Fin n) :=
      (∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u)) ∧
        n ≤ 2 * u.length + v.length) ∧
      (univ.filter fun z => act δ u z = y).card ≤ 2 * u.length ∧
      ∃ B : ℕ → Finset (Fin n),
        (∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z) ∧
        n + (univ.filter fun z => act δ u z = y).card ≤ 4 * u.length + 1 +
          ((range (n - (2 * u.length + 1))).filter fun i =>
            (B (i+1)).card = (B i).card + 1).card
     blocked p q ∧ blocked q p) →
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧ Reset δ w

/-- Reversing a chain x → y → z with a map taking z to x forces
that map to be constant on the three outputs. -/
lemma reverse_chain (ha : Aperiodic δ) (u f g : List (Fin k))
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cov : ∀ t, act δ u t = x ∨ act δ u t = y ∨ act δ u t = z)
    (cf : ∀ t, act δ f t = x ∨ act δ f t = y ∨ act δ f t = z)
    (cg : ∀ t, act δ g t = x ∨ act δ g t = y ∨ act δ g t = z)
    (fx : act δ f x = y) (fy : act δ f y = z) (gz : act δ g z = x) :
    Reset δ (u ++ g) := by
  have fz : act δ f z = z := by
    rcases cf z with e | e | e
    · exact (hxy (no_triangle ha f x y z fx fy e)).elim
    · exact (hyz (no_swap ha f y z fy e)).elim
    · exact e
  have gy : act δ g y = x := by
    have ns := no_swap ha (g ++ f) z y (by rw [act_append, gz, fx])
    rw [act_append] at ns
    rcases cg y with e | e | e
    · exact e
    · exact (hyz.symm (ns (by rw [e, fy]))).elim
    · exact (hyz.symm (ns (by rw [e, fz]))).elim
  have gx : act δ g x = x := by
    rcases cg x with e | e | e
    · exact e
    · exact (hxy (no_swap ha g x y e gy)).elim
    · exact (hxz (no_swap ha g x z e gz)).elim
  exact reset_triple u g x y z cov (gx.trans gy.symm) (gx.trans gz.symm)

/-- If three nonconstant maps could realize the three arcs, the
first would have to fix the other two points. -/
lemma forced_fixes (ha : Aperiodic δ) (u f g h : List (Fin k))
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cov : ∀ t, act δ u t = x ∨ act δ u t = y ∨ act δ u t = z)
    (cf : ∀ t, act δ f t = x ∨ act δ f t = y ∨ act δ f t = z)
    (cg : ∀ t, act δ g t = x ∨ act δ g t = y ∨ act δ g t = z)
    (ch : ∀ t, act δ h t = x ∨ act δ h t = y ∨ act δ h t = z)
    (fx : act δ f x = y) (gy : act δ g y = z) (hz : act δ h z = x)
    (nf : ¬ Reset δ (u ++ f)) (ng : ¬ Reset δ (u ++ g)) (nh : ¬ Reset δ (u ++ h)) :
    act δ f y = y ∧ act δ f z = z := by
  have fy : act δ f y = y := by
    rcases cf y with e | e | e
    · exact (hxy (no_swap ha f x y fx e)).elim
    · exact e
    · exact (nh (reverse_chain ha u f h x y z hxy hxz hyz cov cf ch fx e hz)).elim
  refine ⟨fy, ?_⟩
  rcases cf z with e | e | e
  · apply False.elim
    apply ng
    exact reverse_chain ha u f g z x y hxz.symm hyz.symm hxy
      (by intro t; have := cov t; tauto)
      (by intro t; have := cf t; tauto) (by intro t; have := cg t; tauto) e fx gy
  · exact (nf (reset_triple u f x y z cov (fx.trans fy.symm) (fx.trans e.symm))).elim
  · exact e

/-- For three bridges in cyclic order one of the three individual
sandwiches u ++ v ++ u is already a reset. -/
lemma cycle_reset (ha : Aperiodic δ) (u v w l : List (Fin k))
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (cov : ∀ t, act δ u t = x ∨ act δ u t = y ∨ act δ u t = z)
    (fx : act δ (v ++ u) x = y) (gy : act δ (w ++ u) y = z) (hz : act δ (l ++ u) z = x) :
    Reset δ (u ++ (v ++ u)) ∨ Reset δ (u ++ (w ++ u)) ∨ Reset δ (u ++ (l ++ u)) := by
  by_contra! none
  obtain ⟨nf, ng, nh⟩ := none
  have cover (b : List (Fin k)) (t) :
      act δ (b ++ u) t = x ∨ act δ (b ++ u) t = y ∨ act δ (b ++ u) t = z := by
    simp only [act_append]
    exact cov _
  obtain ⟨_, fz⟩ := forced_fixes ha u _ _ _ x y z hxy hxz hyz cov
    (cover v) (cover w) (cover l) fx gy hz nf ng nh
  obtain ⟨_, gx⟩ := forced_fixes ha u (w ++ u) (l ++ u) (v ++ u) y z x hyz hxy.symm hxz.symm
    (by intro t; have := cov t; tauto) (by intro t; have := cover w t; tauto)
    (by intro t; have := cover l t; tauto) (by intro t; have := cover v t; tauto) gy hz fx ng nh nf
  apply nh
  exact reverse_chain ha u ((w ++ u) ++ (v ++ u)) (l ++ u) x y z hxy hxz hyz cov
    (by intro t; simp only [act_append]; exact cov _) (cover l)
    (by rw [act_append, gx, fx]) (by rw [act_append, gy, fz]) hz

/-- A ball that omits a reachable state must grow at the next step. -/
lemma grows (hs : Strong δ) (x y : Fin n)
    (B : ℕ → Finset (Fin n))
    (mem : ∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z)
    (i : ℕ) (miss : y ∉ B i) : (B i).card < (B (i+1)).card := by
  have inc : B i ⊆ B (i+1) := by
    intro z hz
    obtain ⟨w, hw, e⟩ := (mem i z).mp hz
    exact (mem _ _).mpr ⟨w, by omega, e⟩
  by_contra! small
  have eq := eq_of_subset_of_card_le inc small
  have closed (z) (hz : z ∈ B i) (a) : δ z a ∈ B i := by
    obtain ⟨w, hw, rfl⟩ := (mem i z).mp hz
    rw [eq]
    exact (mem _ _).mpr ⟨w ++ [a], by simpa using hw, by rw [act_append]; rfl⟩
  have all (w : List (Fin k)) (z) (hz : z ∈ B i) : act δ w z ∈ B i := by
    induction w generalizing z with
    | nil => exact hz
    | cons a w ih => exact ih _ (closed z hz a)
  obtain ⟨v, hv⟩ := hs x y
  exact miss (hv ▸ all v x ((mem i x).mpr ⟨[], Nat.zero_le _, rfl⟩))

/-- In the first t steps we pay at least two states per layer,
with one state refunded for each singleton layer. -/
lemma layer_count (B : ℕ → Finset (Fin n)) (t : ℕ) (start : 1 ≤ (B 0).card)
    (step : ∀ i < t, (B i).card < (B (i+1)).card) :
    1 + 2*t ≤ (B t).card +
      ((range t).filter fun i => (B (i+1)).card = (B i).card + 1).card := by
  induction t with
  | zero => simpa using start
  | succ t ih =>
    have prev := ih fun i hi => step i (by omega)
    have gain := step t (by omega)
    rw [range_add_one, filter_insert]
    split
    · rw [card_insert_of_notMem (by simp)]
      omega
    · omega

/-- At least n + |fiber y| - 4s - 1 singleton layers separate x
from the y fiber. This number is positive since 4s < n and y is fixed. -/
lemma thin_layers (hs : Strong δ) (u : List (Fin k)) (x y : Fin n) (ey : act δ u y = y)
    (hu : 4 * u.length < n)
    (far : ∀ v, act δ (v ++ u) x = y → n ≤ 2 * u.length + v.length) :
    (univ.filter fun z => act δ u z = y).card ≤ 2 * u.length ∧
      ∃ B : ℕ → Finset (Fin n),
        (∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z) ∧
        n + (univ.filter fun z => act δ u z = y).card ≤ 4 * u.length + 1 +
          ((range (n - (2 * u.length + 1))).filter fun i =>
            (B (i+1)).card = (B i).card + 1).card := by
  classical
  let F := univ.filter fun z => act δ u z = y
  have fy : y ∈ F := by simp [F, ey]
  let t := n - (2 * u.length + 1)
  let B (i : ℕ) :=
    univ.filter fun z => ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z
  have mem (i z) : z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z := by
    simp [B]
  have disj (i) (hi : i ≤ t) : Disjoint (B i) F := by
    apply disjoint_left.mpr
    intro z hz hf
    obtain ⟨w, hw, rfl⟩ := (mem i z).mp hz
    have := far w (by rw [act_append]; exact (mem_filter.mp hf).2)
    unfold t at hi
    omega
  have step (i) (hi : i < t) : (B i).card < (B (i+1)).card :=
    grows hs x y B mem i (fun hy => disjoint_left.mp (disj i hi.le) hy fy)
  have start : 1 ≤ (B 0).card :=
    card_pos.mpr ⟨x, (mem 0 x).mpr ⟨[], le_rfl, rfl⟩⟩
  have count := layer_count B t start step
  have cap : (B t).card + F.card ≤ n := by
    rw [← card_union_of_disjoint (disj t le_rfl)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have upper := card_le_univ F
  rw [Fintype.card_fin] at upper
  obtain ⟨v, hv, hit⟩ := shortest_path_len_le hs x F ⟨y, fy⟩
  have lower := far v (by rw [act_append]; exact (mem_filter.mp hit).2)
  refine ⟨show F.card ≤ 2 * u.length by omega, B, mem, ?_⟩
  change n + F.card ≤ 4 * u.length + 1 + ((range t).filter fun i =>
    (B (i+1)).card = (B i).card + 1).card
  have et : t + (2 * u.length + 1) = n := by unfold t; omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/reductions/sync-aperiodic-strong-n-1.R2.H1.R1.lean#L181-L234 (via LTS Wiki)
/-- Adapt the two-path argument of reset_via_fiber. When both routes
to y are long, we can charge one to a reset using just two copies of u.
The other is either long too, or pays for a crossing between x and z. -/
lemma common_target (hs : Strong δ) (bad : ∀ w, Reset δ w → n ≤ w.length)
    (u : List (Fin k)) (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : act δ u x = x) (ey : act δ u y = y) (ez : act δ u z = z)
    (cover : ∀ a, act δ u a = x ∨ act δ u a = y ∨ act δ u a = z)
    (bridges : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      act δ u a = a → act δ u b = b → act δ u c = c →
      ∀ v, act δ (v ++ u) a = b →
        n ≤ 3 * u.length + v.length + (univ.filter fun t => act δ u t = c).card)
    (mx : ∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u)))
    (mz : ∀ v, act δ (v ++ u) z = y → Reset δ (u ++ (v ++ u))) :
    n ≤ 5 * u.length := by
  obtain ⟨v, w, size, hit, dest⟩ := two_paths hs (univ.filter fun a => act δ u a = y)
    ⟨y, by simp [ey]⟩ x z
  have vy : act δ (v ++ u) x = y := by rw [act_append]; exact (mem_filter.mp hit).2
  have vx := bad _ (mx v vy)
  simp only [List.length_append] at vx
  have endw : act δ (w ++ u) z = x ∨ act δ (w ++ u) z = y ∨ act δ (w ++ u) z = z := by
    simp only [act_append]
    exact cover _
  rcases endw with wx | wy | wz
  · have := bridges z x y hxz.symm hyz.symm hxy ez ex ey w wx
    omega
  · have b := bad _ (mz w wy)
    simp only [List.length_append] at b
    omega
  · obtain ⟨i, hi, meet⟩ := dest.resolve_left (by
      intro h
      rw [act_append] at wz
      exact hyz.symm (wz.symm.trans (mem_filter.mp h).2))
    have xz : act δ (v.take i ++ u) x = z := by
      rw [act_append, ← meet, ← act_append, wz]
    have zy : act δ ((w ++ v.drop i) ++ u) z = y := by
      rw [act_append, act_append, meet, ← act_append δ (v.take i) (v.drop i),
        List.take_append_drop, ← act_append, vy]
    have a := bridges x z y hxz hxy hyz.symm ex ez ey _ xz
    have b := bad _ (mz _ zy)
    simp only [List.length_take, List.length_drop, List.length_append] at a b
    omega

theorem main : H1 → H2 → H3 → OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1.H1 := by
  classical
  intro source target opposite n k δ hn hs ha rank u p q r hu _ short cov ep eq er fibers bridges
  by_contra no
  have bad (w) (hw : Reset δ w) : n ≤ w.length := by
    by_contra! lt
    exact no ⟨w, by omega, hw⟩
  have hpq : p ≠ q := by
    obtain ⟨t, ht, ht'⟩ := rank u hu q r
    have := cov t
    grind
  have hpr : p ≠ r := by
    obtain ⟨t, ht, ht'⟩ := rank u hu q r
    have := cov t
    grind
  have hqr : q ≠ r := by
    obtain ⟨t, ht, ht'⟩ := rank u hu p r
    have := cov t
    grind
  let M (x y : Fin n) := ∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u))
  have missing (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (cover : ∀ a, act δ u a = x ∨ act δ u a = y ∨ act δ u a = z) :
      M x y ∨ M y z ∨ M z x := by
    unfold M
    by_contra! h
    obtain ⟨⟨v, hv, nv⟩, ⟨w, hw, nw⟩, l, hl, nl⟩ := h
    exact (cycle_reset ha u v w l x y z hxy hxz hyz cover hv hw hl).elim nv
      (fun e => e.elim nw nl)
  have block (x y : Fin n) (ey : act δ u y = y) (m : M x y) :
      (∀ v, act δ (v ++ u) x = y → Reset δ (u ++ (v ++ u)) ∧
        n ≤ 2 * u.length + v.length) ∧
      (univ.filter fun z => act δ u z = y).card ≤ 2 * u.length ∧
      ∃ B : ℕ → Finset (Fin n),
        (∀ i z, z ∈ B i ↔ ∃ w : List (Fin k), w.length ≤ i ∧ act δ w x = z) ∧
        n + (univ.filter fun z => act δ u z = y).card ≤ 4 * u.length + 1 +
          ((range (n - (2 * u.length + 1))).filter fun i =>
            (B (i+1)).card = (B i).card + 1).card := by
    have far (v) (hv : act δ (v ++ u) x = y) : n ≤ 2 * u.length + v.length := by
      have b := bad _ (m v hv)
      simp only [List.length_append] at b
      omega
    exact ⟨fun v hv => ⟨m v hv, far v hv⟩, thin_layers hs u x y ey hu far⟩
  have handle (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (ex : act δ u x = x)
      (ey : act δ u y = y) (ez : act δ u z = z)
      (cover : ∀ a, act δ u a = x ∨ act δ u a = y ∨ act δ u a = z)
      (m : M x y) (back : M x z ∨ M z y ∨ M y x) : False := by
    let F (b : Fin n) := univ.filter fun t => act δ u t = b
    have total : n ≤ (F x).card + (F y).card + (F z).card := by
      have all : F x ∪ F y ∪ F z = univ := by
        ext t
        simp only [F, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact or_assoc.mpr (cover t)
      have le := card_union_le (F x ∪ F y) (F z)
      rw [all, card_univ, Fintype.card_fin] at le
      have := card_union_le (F x) (F y)
      omega
    have small : (F y).card ≤ 2 * u.length := (block x y ey m).2.1
    have cap (b) : (F b).card ≤ 3 * u.length := fibers b
    rcases back with mxz | mzy | myx
    · obtain ⟨v, hv, exit⟩ := exit_fiber hs u x ⟨y, fun e => hxy (e.symm.trans ey)⟩
      have hit : act δ (v ++ u) x = y ∨ act δ (v ++ u) x = z := by
        rw [act_append] at exit ⊢
        exact (cover _).resolve_left exit
      have reset := hit.elim (m v) (mxz v)
      have lb := bad _ reset
      simp only [List.length_append] at lb
      have := fibers x
      exact no (source n k δ hn hs ha rank u x y z hu (by omega) short cover ex ey ez
        fibers bridges (by omega) ⟨block x y ey m, block x z ez mxz⟩)
    · have bound := common_target hs bad u x y z hxy hxz hyz ex ey ez cover bridges m mzy
      exact no (target n k δ hn hs ha rank u x y z hu bound short cover ex ey ez
        fibers bridges ⟨block x y ey m, block z y ey mzy⟩)
    · have cx : (F x).card ≤ 2 * u.length := (block y x ex myx).2.1
      have cz := cap z
      exact no (opposite n k δ hn hs ha rank u x y z hu (by omega) short cover ex ey ez
        fibers bridges ⟨block x y ey m, block y x ex myx⟩)
  have back := missing p r q hpr hpq hqr.symm (fun a => (cov a).imp_right Or.symm)
  rcases missing p q r hpq hpr hqr cov with m | m | m
  · exact handle p q r hpq hpr hqr ep eq er cov m back
  · exact handle q r p hqr hpq.symm hpr.symm eq er ep
      (by intro a; have := cov a; tauto) m (by tauto)
  · exact handle r p q hpr.symm hqr.symm hpq er ep eq
      (by intro a; have := cov a; tauto) m (by tauto)

end OMA.R_sync_aperiodic_strong_n_1_R2_H1_R1_H1_R1
