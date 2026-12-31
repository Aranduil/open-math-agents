import OMAStatements.S_mo_313327
-- Earlier partial proof by: claude-opus-5-6
open OMA.S_mo_313327

theorem h1_right_up (a b c e : ℝ) :
    (ray a b .right ∩ ray c e .up).Nonempty ↔ a ≤ c ∧ e ≤ b := by
  constructor
  · rintro ⟨⟨p, q⟩, h1, h2⟩
    simp only [ray, Set.mem_ofPred_eq] at h1 h2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(c, b), ⟨h1, rfl⟩, ⟨rfl, h2⟩⟩

theorem h1_left_up (a b c e : ℝ) :
    (ray a b .left ∩ ray c e .up).Nonempty ↔ c ≤ a ∧ e ≤ b := by
  constructor
  · rintro ⟨⟨p, q⟩, h1, h2⟩
    simp only [ray, Set.mem_ofPred_eq] at h1 h2
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(c, b), ⟨h1, rfl⟩, ⟨rfl, h2⟩⟩

theorem h1_up_right (a b c e : ℝ) :
    (ray a b .up ∩ ray c e .right).Nonempty ↔ c ≤ a ∧ b ≤ e := by
  rw [Set.inter_comm]
  exact h1_right_up c e a b

theorem h1_up_left (a b c e : ℝ) :
    (ray a b .up ∩ ray c e .left).Nonempty ↔ a ≤ c ∧ b ≤ e := by
  rw [Set.inter_comm]
  exact h1_left_up c e a b

/-- Points of a horizontal ray lie at its height. -/
theorem h1_height (a b : ℝ) (d : Direction) (hd : d ≠ .up) (p : ℝ × ℝ)
    (hp : p ∈ ray a b d) : p.2 = b := by
  cases d
  · exact hp.2
  · exact hp.2
  · exact absurd rfl hd

theorem h1_horizontal_disjoint (a b c e : ℝ) (d d' : Direction)
    (hd : d ≠ .up) (hd' : d' ≠ .up) (hbe : b ≠ e) :
    ¬ (ray a b d ∩ ray c e d').Nonempty := by
  rintro ⟨p, h1, h2⟩
  exact hbe ((h1_height a b d hd p h1).symm.trans (h1_height c e d' hd' p h2))

theorem h1_up_disjoint (a b c e : ℝ) (hac : a ≠ c) :
    ¬ (ray a b .up ∩ ray c e .up).Nonempty := by
  rintro ⟨p, h1, h2⟩
  exact hac (h1.1.symm.trans h2.1)

/-- Combinatorial adjacency of two rays with distinct coordinates. -/
def h1Meets (xi yi : ℝ) (di : Direction) (xj yj : ℝ) (dj : Direction) : Prop :=
  match di, dj with
  | .right, .up => xi ≤ xj ∧ yj ≤ yi
  | .left, .up => xj ≤ xi ∧ yj ≤ yi
  | .up, .right => xj ≤ xi ∧ yi ≤ yj
  | .up, .left => xi ≤ xj ∧ yi ≤ yj
  | .right, .right => False
  | .right, .left => False
  | .left, .right => False
  | .left, .left => False
  | .up, .up => False

theorem h1_nonempty_iff_meets (xi yi : ℝ) (di : Direction) (xj yj : ℝ) (dj : Direction)
    (hx : xi ≠ xj) (hy : yi ≠ yj) :
    (ray xi yi di ∩ ray xj yj dj).Nonempty ↔ h1Meets xi yi di xj yj dj := by
  cases di <;> cases dj
  · exact iff_of_false (h1_horizontal_disjoint _ _ _ _ _ _ nofun nofun hy) id
  · exact iff_of_false (h1_horizontal_disjoint _ _ _ _ _ _ nofun nofun hy) id
  · exact h1_right_up _ _ _ _
  · exact iff_of_false (h1_horizontal_disjoint _ _ _ _ _ _ nofun nofun hy) id
  · exact iff_of_false (h1_horizontal_disjoint _ _ _ _ _ _ nofun nofun hy) id
  · exact h1_left_up _ _ _ _
  · exact h1_up_right _ _ _ _
  · exact h1_up_left _ _ _ _
  · exact iff_of_false (h1_up_disjoint _ _ _ _ hx) id

theorem h1_threeDirectional_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    ThreeDirectional G ↔ ∃ (x y : Fin n → ℝ) (d : Fin n → Direction),
      Function.Injective x ∧ Function.Injective y ∧
      ∀ i j, i ≠ j → (G.Adj i j ↔ h1Meets (x i) (y i) (d i) (x j) (y j) (d j)) := by
  constructor
  · rintro ⟨x, y, d, hx, hy, h⟩
    exact ⟨x, y, d, hx, hy, fun i j hij =>
      (h i j hij).trans (h1_nonempty_iff_meets _ _ _ _ _ _ (hx.ne hij) (hy.ne hij))⟩
  · rintro ⟨x, y, d, hx, hy, h⟩
    exact ⟨x, y, d, hx, hy, fun i j hij =>
      (h i j hij).trans (h1_nonempty_iff_meets _ _ _ _ _ _ (hx.ne hij) (hy.ne hij)).symm⟩

theorem h1_meets_up_iff (xi yi : ℝ) (di : Direction) (xj yj : ℝ) (dj : Direction)
    (h : h1Meets xi yi di xj yj dj) : di = .up ↔ dj ≠ .up := by
  cases di <;> cases dj <;> simp_all [h1Meets]

/-- For any witness of the combinatorial form, edges join up vertices to non-up vertices. -/
theorem h1_adj_up_iff {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ)
    (d : Fin n → Direction)
    (h : ∀ i j, i ≠ j → (G.Adj i j ↔ h1Meets (x i) (y i) (d i) (x j) (y j) (d j)))
    (i j : Fin n) (hij : G.Adj i j) : d i = .up ↔ d j ≠ .up :=
  h1_meets_up_iff _ _ _ _ _ _ ((h i j hij.ne).1 hij)

/-- The same for a witness of the original geometric form. -/
theorem h1_adj_up_iff_of_rays {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → ℝ)
    (d : Fin n → Direction) (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, i ≠ j →
      (G.Adj i j ↔ (ray (x i) (y i) (d i) ∩ ray (x j) (y j) (d j)).Nonempty))
    (i j : Fin n) (hij : G.Adj i j) : d i = .up ↔ d j ≠ .up :=
  h1_adj_up_iff G x y d (fun i j hne =>
    (h i j hne).trans (h1_nonempty_iff_meets _ _ _ _ _ _ (hx.ne hne) (hy.ne hne))) i j hij

theorem h1_threeDirectional_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : ThreeDirectional G) : G.Colorable 2 := by
  classical
  obtain ⟨x, y, d, hx, hy, h⟩ := hG
  refine ⟨SimpleGraph.Coloring.mk (fun i => if d i = .up then (0 : Fin 2) else 1) ?_⟩
  intro i j hij
  have hup := h1_adj_up_iff_of_rays G x y d hx hy h i j hij
  by_cases hi : d i = .up <;> by_cases hj : d j = .up <;> simp_all


theorem h3_length_flatMap {α : Type*} (n : ℕ) (f : α → List Bool)
    (hf : ∀ a, (f a).length = n) (l : List α) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem h3_getElem_flatMap {α : Type*} (n : ℕ) (f : α → List Bool)
    (hf : ∀ a, (f a).length = n) (l : List α) (i j : ℕ) (hj : j < n) :
    (l.flatMap f)[i * n + j]? = (l[i]?).bind (fun a => (f a)[j]?) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [List.getElem?_append_left (by rw [hf]; omega)]
      simp
    | succ i =>
      have h1 : (i + 1) * n + j = n + (i * n + j) := by rw [Nat.succ_mul]; omega
      rw [h1, List.getElem?_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel_left, ih]
      simp

/-- The encoding has one bit per ordered pair of vertices. -/
theorem h3_length {n : ℕ} (G : SimpleGraph (Fin n)) : (encodeGraph G).length = n * n := by
  unfold encodeGraph
  rw [h3_length_flatMap n _ (fun a => by simp)]
  simp

open Classical in
/-- Bit `u * n + v` of the encoding is the adjacency of `u` and `v`. -/
theorem h3_getElem {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (encodeGraph G)[u.val * n + v.val]? = some (decide (G.Adj u v)) := by
  unfold encodeGraph
  rw [h3_getElem_flatMap n _ (fun a => by simp) _ _ _ v.isLt]
  simp

theorem h3_getElem_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (encodeGraph G)[u.val * n + v.val]? = some true ↔ G.Adj u v := by
  rw [h3_getElem]
  simp

theorem h3_injective {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (h : encodeGraph G = encodeGraph G') : G = G' := by
  ext u v
  rw [← h3_getElem_iff G, ← h3_getElem_iff G', h]

theorem h3_size_eq {n m : ℕ} {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin m)}
    (h : encodeGraph G = encodeGraph G') : n = m := by
  have h1 := congrArg List.length h
  rw [h3_length, h3_length] at h1
  exact Nat.mul_self_inj.mp h1

/-- `input` is the row-major matrix of a symmetric relation on `n` points with false diagonal. -/
def h3_WellFormed (input : List Bool) (n : ℕ) : Prop :=
  input.length = n * n ∧
  (∀ i < n, ∀ j < n, input[i * n + j]? = input[j * n + i]?) ∧
  ∀ i < n, input[i * n + i]? = some false

def h3_decode (input : List Bool) (n : ℕ) (h : h3_WellFormed input n) :
    SimpleGraph (Fin n) where
  Adj u v := input[u.val * n + v.val]? = some true
  symm := by
    constructor
    intro u v huv
    exact (h.2.1 v.val v.isLt u.val u.isLt).trans huv
  loopless := by
    constructor
    intro u hu
    have h1 := (h.2.2 u.val u.isLt).symm.trans hu
    simp at h1

theorem h3_decode_adj (input : List Bool) (n : ℕ) (h : h3_WellFormed input n) (u v : Fin n) :
    (h3_decode input n h).Adj u v ↔ input[u.val * n + v.val]? = some true := Iff.rfl

theorem h3_wellFormed_encode {n : ℕ} (G : SimpleGraph (Fin n)) :
    h3_WellFormed (encodeGraph G) n := by
  refine ⟨h3_length G, fun i hi j hj => ?_, fun i hi => ?_⟩
  · have h1 := h3_getElem G ⟨i, hi⟩ ⟨j, hj⟩
    have h2 := h3_getElem G ⟨j, hj⟩ ⟨i, hi⟩
    exact h1.trans ((congrArg some (decide_eq_decide.mpr (G.adj_comm _ _))).trans h2.symm)
  · have h1 := h3_getElem G ⟨i, hi⟩ ⟨i, hi⟩
    simpa using h1

theorem h3_wellFormed_size_unique {input : List Bool} {n m : ℕ}
    (hn : h3_WellFormed input n) (hm : h3_WellFormed input m) : n = m :=
  Nat.mul_self_inj.mp (hn.1.symm.trans hm.1)

theorem h3_decode_encode {n : ℕ} (G : SimpleGraph (Fin n))
    (h : h3_WellFormed (encodeGraph G) n) : h3_decode (encodeGraph G) n h = G := by
  ext u v
  rw [h3_decode_adj, h3_getElem_iff]

theorem h3_encode_decode (input : List Bool) (n : ℕ) (h : h3_WellFormed input n) :
    encodeGraph (h3_decode input n h) = input := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n * n
  · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hu : k / n < n := Nat.div_lt_of_lt_mul hk
    have hv : k % n < n := Nat.mod_lt _ hn
    have hkey := h3_getElem_iff (h3_decode input n h) ⟨k / n, hu⟩ ⟨k % n, hv⟩
    rw [h3_decode_adj] at hkey
    have hkk : k / n * n + k % n = k := Nat.div_add_mod' k n
    simp only [hkk] at hkey
    have h1 : k < (encodeGraph (h3_decode input n h)).length := by rw [h3_length]; exact hk
    have h2 : k < input.length := by rw [h.1]; exact hk
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hkey ⊢
    simp only [Option.some.injEq] at hkey ⊢
    exact Bool.eq_iff_iff.mpr hkey
  · rw [List.getElem?_eq_none (by rw [h3_length]; omega),
      List.getElem?_eq_none (by rw [h.1]; omega)]

/-- Recognition is a well-formedness check followed by a question on the decoded graph. -/
theorem h3_recognition_iff (input : List Bool) :
    Recognition input ↔
      ∃ n, ∃ h : h3_WellFormed input n, ThreeDirectional (h3_decode input n h) := by
  constructor
  · rintro ⟨n, G, rfl, hG⟩
    refine ⟨n, h3_wellFormed_encode G, ?_⟩
    rw [h3_decode_encode]
    exact hG
  · rintro ⟨n, h, hG⟩
    exact ⟨n, h3_decode input n h, h3_encode_decode input n h, hG⟩

/-- Only the four coordinate comparisons matter. -/
theorem h4_meets_congr {xi yi xj yj xi' yi' xj' yj' : ℝ} (di dj : Direction)
    (hx1 : xi ≤ xj ↔ xi' ≤ xj') (hx2 : xj ≤ xi ↔ xj' ≤ xi')
    (hy1 : yi ≤ yj ↔ yi' ≤ yj') (hy2 : yj ≤ yi ↔ yj' ≤ yi') :
    h1Meets xi yi di xj yj dj ↔ h1Meets xi' yi' di xj' yj' dj := by
  cases di <;> cases dj
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_congr hx1 hy2
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_congr hx2 hy2
  · exact and_congr hx2 hy1
  · exact and_congr hx1 hy1
  · exact Iff.rfl

theorem h4_meets_comp {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (xi yi : ℝ) (di : Direction) (xj yj : ℝ) (dj : Direction) :
    h1Meets (f xi) (g yi) di (f xj) (g yj) dj ↔ h1Meets xi yi di xj yj dj :=
  h4_meets_congr di dj hf.le_iff_le hf.le_iff_le hg.le_iff_le hg.le_iff_le

/-- The number of indices with a strictly smaller value. -/
noncomputable def h4_rank {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Fin n :=
  ⟨(Finset.univ.filter fun k => x k < x i).card, by
    have h : (Finset.univ.filter fun k => x k < x i) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ i, lt_irrefl _⟩
    simpa using Finset.card_lt_card h⟩

theorem h4_rank_le_iff {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    h4_rank x i ≤ h4_rank x j ↔ x i ≤ x j := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hss : (Finset.univ.filter fun k => x k < x j) ⊂
        (Finset.univ.filter fun k => x k < x i) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨j, by simpa using hlt, by simp⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans hlt
    exact absurd (Finset.card_lt_card hss) (not_lt.mpr h)
  · intro h
    refine Fin.mk_le_mk.mpr (Finset.card_le_card ?_)
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans_le h

theorem h4_rank_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    Function.Injective (h4_rank x) := fun i j hij =>
  hx (le_antisymm ((h4_rank_le_iff x i j).1 hij.le) ((h4_rank_le_iff x j i).1 hij.ge))

/-- Every injective real vector is ordered like a permutation. -/
theorem h4_exists_perm {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j,
      x i ≤ x j ↔ ((σ i : ℕ) : ℝ) ≤ ((σ j : ℕ) : ℝ) :=
  ⟨Equiv.ofBijective (h4_rank x) (Finite.injective_iff_bijective.1 (h4_rank_injective hx)),
    fun i j => (h4_rank_le_iff x i j).symm.trans (Fin.le_def.trans Nat.cast_le.symm)⟩

theorem h4_perm_cast_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective fun i => ((σ i : ℕ) : ℝ) := fun _ _ h =>
  σ.injective (Fin.val_injective (Nat.cast_injective h))

theorem h4_iff_perm {n : ℕ} (G : SimpleGraph (Fin n)) :
    ThreeDirectional G ↔ ∃ (σ τ : Equiv.Perm (Fin n)) (d : Fin n → Direction),
      ∀ i j, i ≠ j → (G.Adj i j ↔
        h1Meets ((σ i : ℕ) : ℝ) ((τ i : ℕ) : ℝ) (d i)
          ((σ j : ℕ) : ℝ) ((τ j : ℕ) : ℝ) (d j)) := by
  rw [h1_threeDirectional_iff]
  constructor
  · rintro ⟨x, y, d, hx, hy, h⟩
    obtain ⟨σ, hσ⟩ := h4_exists_perm hx
    obtain ⟨τ, hτ⟩ := h4_exists_perm hy
    exact ⟨σ, τ, d, fun i j hij => (h i j hij).trans
      (h4_meets_congr _ _ (hσ i j) (hσ j i) (hτ i j) (hτ j i))⟩
  · rintro ⟨σ, τ, d, h⟩
    exact ⟨_, _, d, h4_perm_cast_injective σ, h4_perm_cast_injective τ, h⟩

def h4_dirEquiv : Direction ≃ Fin 3 where
  toFun
    | .right => 0
    | .left => 1
    | .up => 2
  invFun
    | 0 => .right
    | 1 => .left
    | 2 => .up
  left_inv d := by cases d <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance h4_decidableEqDirection : DecidableEq Direction := h4_dirEquiv.decidableEq

instance h4_fintypeDirection : Fintype Direction := Fintype.ofEquiv (Fin 3) h4_dirEquiv.symm

/-- The computable adjacency test on natural coordinates. -/
def h4_meetsNat (xi yi : ℕ) (di : Direction) (xj yj : ℕ) (dj : Direction) : Bool :=
  match di, dj with
  | .right, .up => decide (xi ≤ xj ∧ yj ≤ yi)
  | .left, .up => decide (xj ≤ xi ∧ yj ≤ yi)
  | .up, .right => decide (xj ≤ xi ∧ yi ≤ yj)
  | .up, .left => decide (xi ≤ xj ∧ yi ≤ yj)
  | .right, .right => false
  | .right, .left => false
  | .left, .right => false
  | .left, .left => false
  | .up, .up => false

theorem h4_meetsNat_iff (xi yi : ℕ) (di : Direction) (xj yj : ℕ) (dj : Direction) :
    h1Meets (xi : ℝ) (yi : ℝ) di (xj : ℝ) (yj : ℝ) dj ↔
      h4_meetsNat xi yi di xj yj dj = true := by
  cases di <;> cases dj <;> simp [h1Meets, h4_meetsNat]

/-- The finite model without real numbers. -/
theorem h4_iff_nat {n : ℕ} (G : SimpleGraph (Fin n)) :
    ThreeDirectional G ↔ ∃ (σ τ : Equiv.Perm (Fin n)) (d : Fin n → Direction),
      ∀ i j, i ≠ j → (G.Adj i j ↔
        h4_meetsNat (σ i) (τ i) (d i) (σ j) (τ j) (d j) = true) := by
  rw [h4_iff_perm]
  simp only [h4_meetsNat_iff]

/-- Exhaustive search over the finite model decides the property. -/
instance h4_decidable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Decidable (ThreeDirectional G) :=
  decidable_of_iff _ (h4_iff_nat G).symm

/-- A graph fits into the length of its matrix. -/
theorem h5_size_bound {input : List Bool} {n : ℕ} (h : h3_WellFormed input n) :
    n ≤ input.length := by
  rw [h.1]
  cases n with
  | zero => simp
  | succ n => rw [Nat.mul_succ]; omega

theorem h5_bounded_recognition (input : List Bool) :
    Recognition input ↔
      ∃ n : Fin (input.length + 1), ∃ h : h3_WellFormed input n,
        ThreeDirectional (h3_decode input n h) := by
  rw [h3_recognition_iff]
  constructor
  · rintro ⟨n, h, hG⟩
    exact ⟨⟨n, Nat.lt_succ_of_le (h5_size_bound h)⟩, h, hG⟩
  · rintro ⟨n, h, hG⟩
    exact ⟨n, h, hG⟩

instance h5_wf_dec (input : List Bool) (n : ℕ) : Decidable (h3_WellFormed input n) := by
  unfold h3_WellFormed
  infer_instance

instance h5_decode_dec (input : List Bool) (n : ℕ) (h : h3_WellFormed input n) :
    DecidableRel (h3_decode input n h).Adj := by
  intro u v
  rw [h3_decode_adj]
  infer_instance

def h5_dec_graph (input : List Bool) (n : ℕ) :
    Decidable (∃ h : h3_WellFormed input n, ThreeDirectional (h3_decode input n h)) := by
  by_cases h : h3_WellFormed input n
  · exact decidable_of_iff (ThreeDirectional (h3_decode input n h))
      ⟨fun q => ⟨h, q⟩, by rintro ⟨_, q⟩; exact q⟩
  · exact isFalse (fun ⟨h', _⟩ => h h')

def finiteRecognition (input : List Bool) : Decidable (Recognition input) := by
  letI := h5_dec_graph input
  exact decidable_of_iff _ (h5_bounded_recognition input).symm

def finiteDecision (input : List Bool) : Bool := @decide _ (finiteRecognition input)

theorem finiteDecision_correct (input : List Bool) :
    finiteDecision input = true ↔ Recognition input := by
  let _ := finiteRecognition input
  exact decide_eq_true_iff

namespace RayOrder

variable {n : ℕ}
abbrev V (n : ℕ) := Fin n

/-- A cut at each horizontal vertex with constraints on the vertical vertices. -/
def Forced (H : V n → Prop) (L R : V n → V n → Prop) (a b : V n) : Prop :=
  ∃ h, H h ∧ L h a ∧ R h b

theorem real_refine (f : V n → ℕ) :
    ∃ x : V n → ℝ, Function.Injective x ∧ ∀ i j, f i < f j → x i < x j := by
  let x (i : V n) := f i * n + i.val
  have sep : ∀ i j, f i < f j → x i < x j := by
    intro i j hij
    have h := Nat.mul_le_mul_right n hij
    rw [Nat.succ_mul] at h
    unfold x
    omega
  refine ⟨fun i => (x i : ℝ), ?_, fun i j h => Nat.cast_lt.mpr (sep i j h)⟩
  intro i j hij
  have he : x i = x j := Nat.cast_injective hij
  have hef : f i = f j := le_antisymm
    (le_of_not_gt (fun h => (sep j i h).ne he.symm))
    (le_of_not_gt (fun h => (sep i j h).ne he))
  unfold x at he
  rw [hef] at he
  exact Fin.ext (Nat.add_left_cancel he)

/-- Realize all cuts at once by counting strict predecessors. -/
theorem realize (H : V n → Prop) (L R : V n → V n → Prop)
    (irr : ∀ v, ¬ Forced H L R v v)
    (tr : ∀ a b c, Forced H L R a b → Forced H L R b c → Forced H L R a c) :
    ∃ x : V n → ℝ, Function.Injective x ∧
      ∀ h, H h → ∀ v, ¬ H v → (L h v → x v < x h) ∧ (R h v → x h < x v) := by
  classical
  let pred (v : V n) := Finset.univ.filter fun a => Forced H L R a v
  let down (h : V n) := Finset.univ.filter fun a =>
    ∃ b, L h b ∧ (a = b ∨ Forced H L R a b)
  let f (v : V n) := if H v then 2 * (down v).card else 2 * (pred v).card + 1
  obtain ⟨x, hinj, hx⟩ := real_refine f
  refine ⟨x, hinj, fun h hh v hv => ⟨?_, ?_⟩⟩
  · intro hl
    have sub : pred v ⊂ down h := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hl, .inl rfl⟩,
          fun hm => irr v (Finset.mem_filter.mp hm).2⟩
      · intro a ha
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, v, hl, .inr (Finset.mem_filter.mp ha).2⟩
    apply hx
    simp only [f, if_pos hh, if_neg hv]
    have := Finset.card_lt_card sub
    omega
  · intro hr
    have sub : down h ⊆ pred v := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := (Finset.mem_filter.mp ha).2
      have hbv : Forced H L R b v := ⟨h, hh, hb, hr⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hab with rfl | hab
      · exact hbv
      · exact tr a b v hab hbv
    apply hx
    simp only [f, if_pos hh, if_neg hv]
    have := Finset.card_le_card sub
    omega

variable (H : V n → Prop) (A : V n → V n → Prop) (t : V n → ℕ) (s : V n → Prop)

/-- The columns which still have a neighbor at this row or below. -/
def Active (h v : V n) : Prop := ∃ k, H k ∧ t h ≤ t k ∧ A k v

theorem active_mono {g h v : V n} (le : t g ≤ t h) (av : Active H A t h v) :
    Active H A t g v := by
  obtain ⟨k, hk, hle, hv⟩ := av
  exact ⟨k, hk, le.trans hle, hv⟩

theorem active_self {h v : V n} (hh : H h) (hv : A h v) :
    Active H A t h v := ⟨h, hh, le_rfl, hv⟩

/-- Two cuts on the surviving columns may not require opposite orders. -/
def Compatible : Prop :=
  ∀ g, H g → ∀ h, H h → t g ≤ t h →
    ∀ u v, A g u → ¬ A g v →
      ((s g ↔ s h) → ¬ A h u → A h v → ¬ Active H A t h u) ∧
      (¬ (s g ↔ s h) → A h u → ¬ A h v → ¬ Active H A t h v)

/-- A true sign means the neighbors form the left part of the active columns. -/
def IsLeft (h v : V n) : Prop := s h ↔ A h v

def LeftPart (h v : V n) : Prop := Active H A t h v ∧ IsLeft A s h v
def RightPart (h v : V n) : Prop := Active H A t h v ∧ ¬ IsLeft A s h v

theorem opposite_forbidden (ok : Compatible H A t s)
    {g h a b : V n} (hg : H g) (hh : H h) (le : t g ≤ t h)
    (la : IsLeft A s g a) (rb : ¬ IsLeft A s g b)
    (lb : LeftPart H A t s h b) (ra : RightPart H A t s h a) : False := by
  obtain ⟨ab, hb⟩ := lb
  obtain ⟨aa, ha⟩ := ra
  unfold IsLeft at *
  by_cases sg : s g
  · have ag : A g a := la.mp sg
    have bg : ¬ A g b := fun hgb => rb (iff_of_true sg hgb)
    obtain ⟨hs, ho⟩ := ok g hg h hh le a b ag bg
    by_cases sh : s h
    · exact hs (iff_of_true sg sh) (fun he => ha (iff_of_true sh he)) (hb.mp sh) aa
    · exact ho (fun e => sh (e.mp sg)) (by tauto) (fun e => sh (hb.mpr e)) ab
  · have ag : ¬ A g a := fun e => sg (la.mpr e)
    have bg : A g b := by tauto
    obtain ⟨hs, ho⟩ := ok g hg h hh le b a bg ag
    by_cases sh : s h
    · exact ho (fun e => sg (e.mpr sh)) (hb.mp sh) (fun he => ha (iff_of_true sh he)) aa
    · exact hs (iff_of_false sg sh) (fun e => sh (hb.mpr e)) (by tauto) ab

theorem x_realize (ok : Compatible H A t s) :
    ∃ x : V n → ℝ, Function.Injective x ∧
      ∀ h, H h → ∀ v, ¬ H v →
        (LeftPart H A t s h v → x v < x h) ∧ (RightPart H A t s h v → x h < x v) := by
  apply realize
  · rintro v ⟨h, _, hv, hv'⟩
    exact hv'.2 hv.2
  · rintro a b c ⟨g, hg, la, rb⟩ ⟨h, hh, lb, rc⟩
    rcases le_total (t g) (t h) with le | le
    · refine ⟨g, hg, la, active_mono H A t le rc.1, fun lc => ?_⟩
      exact opposite_forbidden H A t s ok hg hh le lc rb.2 lb rc
    · refine ⟨h, hh, ⟨active_mono H A t le la.1, ?_⟩, rc⟩
      by_contra ra
      exact opposite_forbidden H A t s ok hh hg le lb.2 ra la rb

theorem y_realize :
    ∃ y : V n → ℝ, Function.Injective y ∧
      ∀ h, H h → ∀ v, ¬ H v →
        (A h v → y v < y h) ∧ (¬ Active H A t h v → y h < y v) := by
  apply realize H A (fun h v => ¬ Active H A t h v)
  · rintro v ⟨h, hh, hv, he⟩
    exact he (active_self H A t hh hv)
  · rintro a b c ⟨g, hg, ha, hna⟩ ⟨h, hh, hb, hnb⟩
    have le : t h ≤ t g := le_of_not_gt fun hgt => hna ⟨h, hh, hgt.le, hb⟩
    exact ⟨g, hg, ha, fun he => hnb (active_mono H A t le he)⟩

def Bipart (G : SimpleGraph (V n)) (H : V n → Prop) : Prop :=
  ∀ i j, G.Adj i j → (H i ↔ ¬ H j)

theorem other {G : SimpleGraph (V n)} {H : V n → Prop}
    (hb : Bipart G H) {i j : V n} (hi : H i) (e : G.Adj i j) : ¬ H j :=
  (hb i j e).mp hi

def Cross (G : SimpleGraph (V n)) (H s : V n → Prop) (x y : V n → ℝ) : Prop :=
  ∀ h, H h → ∀ v, ¬ H v →
    (G.Adj h v ↔ y v < y h ∧ (s h → x v < x h) ∧ (¬ s h → x h < x v))

theorem compatible_cross (G : SimpleGraph (V n)) (ok : Compatible H G.Adj t s) :
    ∃ x y, Function.Injective x ∧ Function.Injective y ∧ Cross G H s x y := by
  obtain ⟨x, hx, hx'⟩ := x_realize H G.Adj t s ok
  obtain ⟨y, hy, hy'⟩ := y_realize H G.Adj t
  refine ⟨x, y, hx, hy, fun h hh v hv => ?_⟩
  obtain ⟨l, r⟩ := hx' h hh v hv
  obtain ⟨d, u⟩ := hy' h hh v hv
  constructor
  · intro e
    have ac := active_self H G.Adj t hh e
    exact ⟨d e, fun hs => l ⟨ac, iff_of_true hs e⟩, fun ns => r ⟨ac, fun eq => ns (eq.mpr e)⟩⟩
  · rintro ⟨hgt, hl, hr⟩
    have ac : Active H G.Adj t h v := by
      by_contra ha
      exact (u ha).not_ge hgt.le
    by_contra ne
    by_cases hs : s h
    · exact (hl hs).not_ge (r ⟨ac, fun e => ne (e.mp hs)⟩).le
    · exact (hr hs).not_ge (l ⟨ac, iff_of_false hs ne⟩).le

theorem cross_compatible {G : SimpleGraph (V n)}
    {x y : V n → ℝ} (hb : Bipart G H) (hx : Function.Injective x) (hc : Cross G H s x y)
    (height : ∀ g, H g → ∀ v, Active H G.Adj t g v → y v < y g) :
    Compatible H G.Adj t s := by
  have hb' : ∀ i j, H i → Active H G.Adj t i j → ¬ H j := by
    rintro i j _ ⟨k, hk, _, he⟩
    exact other hb hk he
  have cut : ∀ g, H g → ∀ u v, G.Adj g u → ¬ G.Adj g v → Active H G.Adj t g v →
      (s g ↔ x u < x v) := by
    intro g hg u v hu hv ac
    obtain ⟨_, hl, hr⟩ := (hc g hg u (other hb hg hu)).mp hu
    have hy := height g hg v ac
    have hn := mt (hc g hg v (hb' g v hg ac)).mpr hv
    constructor
    · intro sg
      have h' : x g ≤ x v := le_of_not_gt fun h =>
        hn ⟨hy, fun _ => h, fun sn => False.elim (sn sg)⟩
      exact (hl sg).trans_le h'
    · intro huv
      by_contra sn
      exact hn ⟨hy, fun sg => False.elim (sn sg), fun _ => (hr sn).trans huv⟩
  intro g hg h hh le u v gu gv
  constructor
  · intro same hu hv au
    have eg := cut g hg u v gu gv (active_mono H G.Adj t le (active_self H G.Adj t hh hv))
    have eh := cut h hh v u hv hu au
    have ne : x u ≠ x v := hx.ne (by rintro rfl; exact gv gu)
    rcases ne.lt_or_gt with lt | gt
    · exact lt.not_ge (eh.mp (same.mp (eg.mpr lt))).le
    · exact gt.not_ge (eg.mp (same.mpr (eh.mpr gt))).le
  · intro opp hu hv av
    exact opp ((cut g hg u v gu gv (active_mono H G.Adj t le av)).trans
      (cut h hh u v hu hv av).symm)

theorem draw_of_cross {G : SimpleGraph (V n)} {x y : V n → ℝ}
    (hb : Bipart G H) (hx : Function.Injective x) (hy : Function.Injective y)
    (hc : Cross G H s x y) : ThreeDirectional G := by
  classical
  let d (i : V n) : Direction := if H i then (if s i then .left else .right) else .up
  have horiz : ∀ i, H i → d i ≠ .up := by
    intro i hi
    by_cases si : s i <;> simp [d, hi, si]
  have meet : ∀ i, H i → ∀ j, ¬ H j →
      (G.Adj i j ↔ (ray (x i) (y i) (d i) ∩ ray (x j) (y j) (d j)).Nonempty) := by
    intro i hi j hj
    have ne : i ≠ j := by rintro rfl; exact hj hi
    rw [hc i hi j hj]
    by_cases si : s i
    · simp only [d, if_pos hi, if_neg hj, if_pos si, h1_left_up]
      exact ⟨fun h => ⟨(h.2.1 si).le, h.1.le⟩, fun h =>
        ⟨h.2.lt_of_ne (hy.ne ne.symm), fun _ => h.1.lt_of_ne (hx.ne ne.symm),
          fun h' => False.elim (h' si)⟩⟩
    · simp only [d, if_pos hi, if_neg hj, if_neg si, h1_right_up]
      exact ⟨fun h => ⟨(h.2.2 si).le, h.1.le⟩, fun h =>
        ⟨h.2.lt_of_ne (hy.ne ne.symm), fun h' => False.elim (si h'),
          fun _ => h.1.lt_of_ne (hx.ne ne)⟩⟩
  refine ⟨x, y, d, hx, hy, fun i j hij => ?_⟩
  by_cases hi : H i
  · by_cases hj : H j
    · exact iff_of_false (fun he => other hb hi he hj)
        (h1_horizontal_disjoint _ _ _ _ _ _ (horiz i hi) (horiz j hj) (hy.ne hij))
    · exact meet i hi j hj
  · by_cases hj : H j
    · rw [Set.inter_comm, G.adj_comm]
      exact meet j hj i hi
    · simp only [d, if_neg hi, if_neg hj]
      exact iff_of_false (fun e => hi ((hb i j e).mpr hj))
        (h1_up_disjoint _ _ _ _ (hx.ne hij))

theorem cross_of_draw {G : SimpleGraph (V n)} (hd : ThreeDirectional G) :
    ∃ (H s : V n → Prop) (x y : V n → ℝ),
      Bipart G H ∧ Function.Injective x ∧ Function.Injective y ∧ Cross G H s x y := by
  obtain ⟨x, y, d, hx, hy, h⟩ := hd
  refine ⟨fun i => d i ≠ .up, fun i => d i = .left, x, y, ?_, hx, hy, ?_⟩
  · intro i j e
    exact (h1_adj_up_iff_of_rays G x y d hx hy h i j e).not
  intro i hi j hj
  change d i ≠ .up at hi
  have uj : d j = .up := by simpa using hj
  have ne : i ≠ j := by rintro rfl; exact hi uj
  rw [h i j ne, uj]
  cases ei : d i with
  | up => exact False.elim (hi ei)
  | left =>
    simp [ei, h1_left_up, (hx.ne ne.symm).le_iff_lt, (hy.ne ne.symm).le_iff_lt, and_comm]
  | right =>
    simp [ei, h1_right_up, (hx.ne ne).le_iff_lt, (hy.ne ne.symm).le_iff_lt, and_comm]

def Subrow (A : V n → V n → Prop) (g h : V n) : Prop := ∀ a, A g a → A h a
def Apart (A : V n → V n → Prop) (g h : V n) : Prop := ¬ Subrow A g h ∧ ¬ Subrow A h g

def Dom (A : V n → V n → Prop) (i j : V n) : Prop :=
  Subrow A j i ∧ (¬ Subrow A i j ∨ j < i)

def Normal : Prop :=
  Function.Injective t ∧ ∀ i j, Dom A j i → t j < t i

theorem norm_of_cross {G : SimpleGraph (V n)} {x y : V n → ℝ}
    (hb : Bipart G H) (hx : Function.Injective x) (hc : Cross G H s x y) :
    ∃ t, Normal G.Adj t ∧ Compatible H G.Adj t s := by
  classical
  let D (h : V n) := Finset.univ.filter fun u => ∃ v, G.Adj h v ∧ y u ≤ y v
  let N (h : V n) := Finset.univ.filter (G.Adj h)
  let f (h : V n) := (D h).card * (n+1) + (N h).card
  let f' (h : V n) := f h * n + h.val
  obtain ⟨z, hz, hf'⟩ := real_refine f'
  have hf : ∀ i j, f i < f j → z i < z j := by
    intro i j hij
    apply hf'
    have he := Nat.mul_le_mul_right n hij
    rw [Nat.succ_mul] at he
    unfold f'
    omega
  let t (h : V n) := (h4_rank (fun i => -z i) h).val
  have ht : ∀ i j, t i ≤ t j → f j ≤ f i := by
    intro i j le
    have hneg := (h4_rank_le_iff (fun i => -z i) i j).mp le
    exact le_of_not_gt fun h => (hf i j h).not_ge (neg_le_neg_iff.mp hneg)
  refine ⟨t, ⟨?_, ?_⟩, cross_compatible H t s hb hx hc ?_⟩
  · have inj : Function.Injective fun i => -z i := fun _ _ e => hz (neg_injective e)
    exact fun _ _ h => h4_rank_injective inj (Fin.ext h)
  · rintro i j ⟨hij, hji⟩
    by_cases sub : Subrow G.Adj j i
    · have htie := hji.resolve_left (not_not.mpr sub)
      have he : G.Adj i = G.Adj j := funext fun a => propext ⟨hij a, sub a⟩
      have eq : f i = f j := by simp only [f, D, N, he]
      have hlt : f' i < f' j := by
        unfold f'
        rw [eq]
        exact Nat.add_lt_add_left htie _
      exact lt_of_not_ge fun le => (hf' i j hlt).not_ge
        (neg_le_neg_iff.mp ((h4_rank_le_iff (fun k => -z k) i j).mp le))
    clear hji
    have hji := sub
    have sd : D i ⊆ D j := by
      intro a ha
      obtain ⟨v, hv, hy⟩ := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hij v hv, hy⟩
    have sn : N i ⊂ N j := by
      rw [Finset.ssubset_iff_of_subset]
      · unfold Subrow at hji
        push Not at hji
        obtain ⟨a, ha, ha'⟩ := hji
        exact ⟨a, by simp [N, ha], by simp [N, ha']⟩
      · exact fun a ha => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hij a (Finset.mem_filter.mp ha).2⟩
    exact lt_of_not_ge fun le =>
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right (n+1) (Finset.card_le_card sd))
        (Finset.card_lt_card sn)).not_ge (ht i j le)
  · rintro g hg v ⟨k, hk, le, hv⟩
    by_contra! bad
    have sd : D g ⊂ D k := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, le_rfl⟩, ?_⟩
        intro hm
        obtain ⟨u, hu, hle⟩ := (Finset.mem_filter.mp hm).2
        exact ((hc g hg u (other hb hg hu)).mp hu).1.not_ge (bad.trans hle)
      · intro a ha
        obtain ⟨u, hu, hle⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv,
          hle.trans (((hc g hg u (other hb hg hu)).mp hu).1.le.trans bad)⟩
    have size : (N g).card ≤ n := by simpa using Finset.card_le_univ (N g)
    have hd := Nat.mul_le_mul_right (n+1) (Finset.card_lt_card sd)
    rw [Nat.succ_mul] at hd
    have hl := ht g k le
    unfold f at hl
    omega

theorem three_iff_compatible (G : SimpleGraph (V n)) :
    ThreeDirectional G ↔ ∃ H s t, Bipart G H ∧ Normal G.Adj t ∧ Compatible H G.Adj t s := by
  constructor
  · intro h
    obtain ⟨H, s, x, y, hb, hx, _, hc⟩ := cross_of_draw h
    obtain ⟨t, nt, ok⟩ := norm_of_cross H s hb hx hc
    exact ⟨H, s, t, hb, nt, ok⟩
  · rintro ⟨H, s, t, hb, _, ok⟩
    obtain ⟨x, y, hx, hy, hc⟩ := compatible_cross H t s G ok
    exact draw_of_cross H s hb hx hy hc

variable {H A t s} {g h k a b c : V n}

theorem Subrow.trans (p : Subrow A g h) (q : Subrow A h k) :
    Subrow A g k := fun i e => q i (p i e)

theorem diff (p : ¬ Subrow A g h) : ∃ u, A g u ∧ ¬ A h u := by
  unfold Subrow at p
  push Not at p
  exact p

theorem Apart.symm (p : Apart A g h) : Apart A h g := ⟨p.2, p.1⟩
theorem Apart.ne (p : Apart A g h) : g ≠ h := by
  rintro rfl
  exact p.1 fun _ => id

theorem Dom.trans (p : Dom A g h) (q : Dom A h k) : Dom A g k := by
  refine ⟨q.1.trans p.1, or_iff_not_imp_left.mpr ?_⟩
  intro h
  have u := not_not.mp h
  exact lt_trans (q.2.resolve_left (not_not.mpr (p.1.trans u)))
    (p.2.resolve_left (not_not.mpr (u.trans q.1)))

theorem Dom.ne (p : Dom A g h) : g ≠ h := by
  rintro rfl
  exact (p.2.resolve_left (not_not.mpr p.1)).false

theorem dom_or (ne : g ≠ h) : Dom A g h ∨ Dom A h g ∨ Apart A g h := by
  by_cases p : Subrow A h g
  · by_cases q : Subrow A g h
    · rcases ne.lt_or_gt with lt | gt
      · exact .inr (.inl ⟨q, .inr lt⟩)
      · exact .inl ⟨p, .inr gt⟩
    · exact .inl ⟨p, .inl q⟩
  · by_cases q : Subrow A g h
    · exact .inr (.inl ⟨q, .inl p⟩)
    · exact .inr (.inr ⟨q, p⟩)

/-- The two independent edges g-a and h-b, with both crossed incidences missing. -/
def Box (A : V n → V n → Prop) (g h a b : V n) : Prop :=
  A g a ∧ ¬ A g b ∧ A h b ∧ ¬ A h a

theorem Box.flip (p : Box A g h a b) : Box A h g b a :=
  ⟨p.2.2.1, p.2.2.2, p.1, p.2.1⟩

theorem Box.apart (p : Box A g h a b) : Apart A g h :=
  ⟨fun f => p.2.2.2 (f a p.1), fun f => p.2.1 (f b p.2.2.1)⟩

theorem Apart.box (p : Apart A g h) : ∃ a b, Box A g h a b := by
  obtain ⟨u, hu, hu'⟩ := diff p.1
  obtain ⟨v, hv, hv'⟩ := diff p.2
  exact ⟨u,v,hu,hv',hv,hu'⟩

/-- The earlier horizontal ray of an incomparable pair fixes its comparison. -/
def Induced (H : V n → Prop) (A : V n → V n → Prop)
    (t : V n → ℕ) (s : V n → Prop) (g h : V n) : Prop :=
  H g ∧ H h ∧ Apart A g h ∧ ((t g < t h ∧ s g) ∨ (t h < t g ∧ ¬ s h))

structure Orientation (H : V n → Prop) (A R : V n → V n → Prop) : Prop where
  valid : ∀ {g h}, R g h → H g ∧ H h ∧ Apart A g h
  asymm : ∀ {g h}, R g h → ¬ R h g
  total : ∀ {g h}, H g → H h → Apart A g h → R g h ∨ R h g
  trans : ∀ {g h k}, R g h → R h k → R g k
  force : ∀ {g h i j a b}, R g h → H i → H j → Box A g h a b → Box A i j a b → R i j

theorem cut_forces
    (r : Induced H A t s g h) (p : Box A g h a b) :
    Forced H (LeftPart H A t s) (RightPart H A t s) a b := by
  obtain ⟨hg, hh, _, e⟩ := r
  rcases e with ⟨lt, sg⟩ | ⟨lt, sh⟩
  · exact ⟨g, hg, ⟨active_self H A t hg p.1, iff_of_true sg p.1⟩,
      ⟨⟨h, hh, lt.le, p.2.2.1⟩, fun z => p.2.1 (z.mp sg)⟩⟩
  · exact ⟨h, hh, ⟨⟨g, hg, lt.le, p.1⟩, iff_of_false sh p.2.2.2⟩,
      ⟨active_self H A t hh p.2.2.1, fun z => sh (z.mpr p.2.2.1)⟩⟩

theorem induced_total (inj : ∀ i, H i → ∀ j, H j → t i = t j → i = j) (hg : H g) (hh : H h) (ap : Apart A g h) :
    Induced H A t s g h ∨ Induced H A t s h g := by
  rcases (show t g ≠ t h from fun e => ap.ne (inj g hg h hh e)).lt_or_gt with lt | gt
  · by_cases sg : s g
    · exact .inl ⟨hg, hh, ap, .inl ⟨lt, sg⟩⟩
    · exact .inr ⟨hh, hg, ap.symm, .inr ⟨lt, sg⟩⟩
  · by_cases sh : s h
    · exact .inr ⟨hh, hg, ap.symm, .inl ⟨gt, sh⟩⟩
    · exact .inl ⟨hg, hh, ap, .inr ⟨gt, sh⟩⟩

theorem induced_force (inj : ∀ i, H i → ∀ j, H j → t i = t j → i = j) (ok : Compatible H A t s)
    {i j : V n} (r : Induced H A t s g h) (hi : H i) (hj : H j)
    (p : Box A g h a b) (q : Box A i j a b) : Induced H A t s i j := by
  rcases induced_total (s := s) inj hi hj q.apart with u | u
  · exact u
  obtain ⟨g', hg, la, rb⟩ := cut_forces r p
  obtain ⟨h', hh, lb, ra⟩ := cut_forces u q.flip
  rcases le_total (t g') (t h') with le | le
  · exact False.elim (opposite_forbidden H A t s ok hg hh le la.2 rb.2 lb ra)
  · exact False.elim (opposite_forbidden H A t s ok hh hg le lb.2 ra.2 la rb)

theorem induced_asymm (p : Induced H A t s g h) (q : Induced H A t s h g) : False := by
  rcases p.2.2.2 with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases q.2.2.2 with ⟨m, l⟩ | ⟨m, l⟩
  · exact e.not_ge m.le
  · exact l f
  · exact f l
  · exact e.not_ge m.le

theorem induced_orientation (inj : ∀ i, H i → ∀ j, H j → t i = t j → i = j) (ok : Compatible H A t s) :
    Orientation H A (Induced H A t s) := by
  refine ⟨fun p => ⟨p.1, p.2.1, p.2.2.1⟩, induced_asymm, induced_total inj,
    ?_, induced_force inj ok⟩
  intro g h k gh hk
  have ap : Apart A g k := by
    have no : ∀ a b, Box A g h a b → Box A k h a b → False :=
      fun _ _ p q => induced_asymm hk (induced_force inj ok gh hk.2.1 gh.2.1 p q)
    constructor
    · intro sub
      obtain ⟨a, ha, na⟩ := diff gh.2.2.1.1
      obtain ⟨b, hb, nb⟩ := diff hk.2.2.1.1
      exact no a b ⟨ha, fun e => nb (sub b e), hb, na⟩ ⟨sub a ha, nb, hb, na⟩
    · intro sub
      obtain ⟨a, ha, na⟩ := diff hk.2.2.1.2
      obtain ⟨b, hb, nb⟩ := diff gh.2.2.1.2
      exact no a b ⟨sub a ha, nb, hb, na⟩ ⟨ha, fun e => nb (sub b e), hb, na⟩
  refine ⟨gh.1, hk.2.1, ap, ?_⟩
  rcases gh.2.2.2 with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases hk.2.2.2 with ⟨m, l⟩ | ⟨m, l⟩
  · exact .inl ⟨e.trans m, f⟩
  · rcases (show t g ≠ t k from fun he => ap.ne (inj g gh.1 k hk.2.1 he)).lt_or_gt with lt | gt
    · exact .inl ⟨lt, f⟩
    · exact .inr ⟨gt, l⟩
  · exact False.elim (f l)
  · exact .inr ⟨m.trans e, l⟩

variable {R : V n → V n → Prop}
theorem Orientation.flip (o : Orientation H A R) : Orientation H A (fun i j => R j i) where
  valid e := ⟨(o.valid e).2.1, (o.valid e).1, (o.valid e).2.2.symm⟩
  asymm := o.asymm
  total hg hh ap := o.total hh hg ap.symm
  trans p q := o.trans q p
  force r hi hj p q := o.force r hj hi p.flip q.flip

/-- The left order extends containment by the chosen orientation. -/
def Front (A R : V n → V n → Prop) (i j : V n) : Prop := Dom A i j ∨ R i j

theorem Orientation.front_ne (o : Orientation H A R) (e : Front A R g h) : g ≠ h :=
  e.elim Dom.ne (fun q => (o.valid q).2.2.ne)

theorem Orientation.front_total (o : Orientation H A R) (hg : H g) (hh : H h) (ne : g ≠ h) :
    Front A R g h ∨ Front A R h g := by
  rcases dom_or (A := A) ne with p | p | p
  · exact .inl (.inl p)
  · exact .inr (.inl p)
  · exact (o.total hg hh p).imp Or.inr Or.inr

theorem Orientation.front_trans (o : Orientation H A R) (hg : H g) (hk : H k)
    (p : Front A R g h) (q : Front A R h k) : Front A R g k := by
  rcases p with p | p <;> rcases q with q | q
  · exact .inl (p.trans q)
  · have ap := (o.valid q).2.2
    by_cases ks : Subrow A k g
    · exact .inl ⟨ks, .inl fun gs => ap.1 (p.1.trans gs)⟩
    obtain ⟨a, ha, na⟩ := diff ap.1
    obtain ⟨b, hb, nb⟩ := diff ks
    exact .inr (o.force q hg hk (a := a) (b := b)
      ⟨ha, fun he => nb (p.1 b he), hb, na⟩ ⟨p.1 a ha, nb, hb, na⟩)
  · have ap := (o.valid p).2.2
    by_cases ks : Subrow A k g
    · exact .inl ⟨ks, .inl fun gs => ap.1 (gs.trans q.1)⟩
    obtain ⟨a, ha, na⟩ := diff ap.1
    obtain ⟨b, hb, nb⟩ := diff ks
    exact .inr (o.force p hg hk (a := a) (b := b)
      ⟨ha, nb, q.1 b hb, na⟩ ⟨ha, nb, hb, fun he => na (q.1 a he)⟩)
  · exact .inr (o.trans p q)

/-- A legal deletion relative to the set B of rows still present. -/
structure Step (H : V n → Prop) (A R : V n → V n → Prop) (B : V n → Prop)
    (i : V n) (q : Prop) : Prop where
  mem : B i
  top : ∀ j, B j → i ≠ j → Dom A i j ∨ (Apart A i j ∧ (R i j ↔ q))
  same : ∀ g, H g → ¬ B g → ∀ k, B k → ∀ a b, Box A g i a b → A k a → ¬ (R g i ↔ q)
  opp : ∀ g, H g → ¬ B g → ∀ k, B k → ∀ a b, A g a → ¬ A g b → A i a → ¬ A i b →
    A k b → (R g k ↔ q)

def Tail (H : V n → Prop) (t : V n → ℕ) (i j : V n) : Prop := H j ∧ t i ≤ t j

structure Plan (H : V n → Prop) (A R : V n → V n → Prop) (t : V n → ℕ) (s : V n → Prop) : Prop where
  inj : ∀ i, H i → ∀ j, H j → t i = t j → i = j
  step : ∀ i, H i → Step H A R (Tail H t i) i (s i)

theorem Normal.earlier (norm : Normal A t) (lt : t g < t h) :
    Dom A g h ∨ Apart A g h := by
  have ne : g ≠ h := by rintro rfl; exact lt.false
  rcases dom_or (A := A) ne with p | p | p
  · exact .inl p
  · exact False.elim (lt.not_ge (norm.2 g h p).le)
  · exact .inr p

theorem induced_iff (hg : H g) (hh : H h) (ap : Apart A g h) (lt : t g < t h) :
    Induced H A t s g h ↔ s g := by
  refine ⟨fun r => ?_, fun sg => ⟨hg, hh, ap, .inl ⟨lt, sg⟩⟩⟩
  exact (r.2.2.2.resolve_right (fun p => lt.not_ge p.1.le)).2

theorem plan_of_compatible (norm : Normal A t) (ok : Compatible H A t s) :
    Plan H A (Induced H A t s) t s := by
  refine ⟨fun _ _ _ _ e => norm.1 e, fun i hi => ⟨⟨hi, le_rfl⟩, ?_, ?_, ?_⟩⟩
  · rintro j ⟨hj, le⟩ ne
    have lt := le.lt_of_ne (norm.1.ne ne)
    exact (norm.earlier lt).imp_right fun ap => ⟨ap, induced_iff hi hj ap lt⟩
  · rintro g hg ng k ⟨hk, lek⟩ a b p ka same
    have lt : t g < t i := lt_of_not_ge fun he => ng ⟨hg, he⟩
    have eq := (induced_iff hg hi p.apart lt).symm.trans same
    exact (ok g hg i hi lt.le a b p.1 p.2.1).1 eq p.2.2.2 p.2.2.1 ⟨k, hk, lek, ka⟩
  · rintro g hg ng k ⟨hk, lek⟩ a b ga gb ia ib kb
    have lt : t g < t i := lt_of_not_ge fun he => ng ⟨hg, he⟩
    have lt' := lt.trans_le lek
    have ap := (norm.earlier lt').resolve_left (fun d => gb (d.1 b kb))
    refine (induced_iff hg hk ap lt').trans ?_
    by_contra opp
    exact (ok g hg i hi lt.le a b ga gb).2 opp ia ib ⟨k, hk, lek, kb⟩

theorem Plan.known (p : Plan H A R t s) (hg : H g) (hk : H k) (lt : t g < t k)
    (nsub : ¬ Subrow A k g) : R g k ↔ s g := by
  have ne : g ≠ k := by rintro rfl; exact lt.false
  exact ((p.step g hg |>.top k ⟨hk, lt.le⟩ ne).resolve_left (fun d => nsub d.1)).2

theorem Plan.compatible (p : Plan H A R t s) : Compatible H A t s := by
  intro g hg h hh le a b ga gb
  rcases le.eq_or_lt with e | lt
  · obtain rfl := p.inj g hg h hh e
    exact ⟨fun _ na => False.elim (na ga), fun he => False.elim (he Iff.rfl)⟩
  have ng : ¬ Tail H t h g := fun e => lt.not_ge e.2
  constructor
  · rintro same ha hb ⟨k, hk, lek, ka⟩
    have eq := p.known hg hh lt (fun sub => gb (sub b hb))
    exact (p.step h hh).same g hg ng k ⟨hk,lek⟩ a b ⟨ga, gb, hb, ha⟩ ka (eq.trans same)
  · rintro opp ha hb ⟨k, hk, lek, kb⟩
    have eq := p.known hg hk (lt.trans_le lek) (fun sub => gb (sub b kb))
    exact opp (eq.symm.trans ((p.step h hh).opp g hg ng k ⟨hk,lek⟩ a b ga gb ha hb kb))

theorem Plan.dom (p : Plan H A R t s) (hg : H g) (hh : H h) (d : Dom A g h) :
    t g < t h := by
  by_contra! le
  rcases (p.step h hh).top g ⟨hg, le⟩ d.ne.symm with v | v
  · exact (d.trans v).ne rfl
  · exact v.1.1 d.1

/-- Build a deletion sequence by checking one legal row at a time. -/
inductive Path (H : V n → Prop) (A R : V n → V n → Prop) : (V n → Prop) → Prop where
  | done {B} : (∀ i, ¬ B i) → Path H A R B
  | next {B i q} : Step H A R B i q →
      Path H A R (fun j => B j ∧ j ≠ i) → Path H A R B

theorem Path.extract {B : V n → Prop} (p : Path H A R B) :
    ∃ (t : V n → ℕ) (s : V n → Prop),
      (∀ i, B i → ∀ j, B j → t i = t j → i = j) ∧
      ∀ i, B i → Step H A R (Tail B t i) i (s i) := by
  classical
  induction p with
  | @done B emp =>
    exact ⟨fun _ => 0, fun _ => False, fun i bi => (emp i bi).elim, fun i bi => (emp i bi).elim⟩
  | @next B r q st _ ih =>
    obtain ⟨t, s, inj, ok⟩ := ih
    let t' (j : V n) := if j = r then 0 else t j + 1
    let s' (j : V n) := if j = r then q else s j
    refine ⟨t', s', ?_, ?_⟩
    · intro i bi j bj eq
      by_cases e : i = r <;> by_cases f : j = r <;> simp [t', e, f] at eq
      · exact e.trans f.symm
      · exact inj i ⟨bi, e⟩ j ⟨bj, f⟩ eq
    · intro i bi
      by_cases e : i = r
      · subst i
        have he : Tail B t' r = B := by funext j; simp [Tail, t']
        rw [he]
        simpa [s'] using st
      · have he : Tail B t' i = Tail (fun j => B j ∧ j ≠ r) t i := by
          funext j
          by_cases f : j = r <;> simp [Tail, t', e, f]
        rw [he]
        simpa [s', e] using ok i ⟨bi, e⟩

theorem path_of_plan (p : Plan H A R t s) : Path H A R H := by
  classical
  let B (d : ℕ) (j : V n) := H j ∧ d ≤ t j
  have aux (m d : ℕ) (bound : ∀ j, H j → t j < d + m) : Path H A R (B d) := by
    induction m generalizing d with
    | zero =>
      exact .done (fun j h => (show t j < d by simpa using bound j h.1).not_ge h.2)
    | succ m ih =>
      have later := ih (d+1) (by intro j hj; specialize bound j hj; omega)
      by_cases hit : ∃ i, H i ∧ t i = d
      · obtain ⟨i, hi, eq⟩ := hit
        have h1 : Tail H t i = B d := by rw [← eq]; rfl
        have h2 : (fun j => B d j ∧ j ≠ i) = B (d+1) := by
          funext j
          apply propext
          constructor
          · rintro ⟨⟨hj, le⟩, ne⟩
            exact ⟨hj, lt_of_le_of_ne le fun e => ne (p.inj j hj i hi (e.symm.trans eq.symm))⟩
          · rintro ⟨hj, lt⟩
            exact ⟨⟨hj, Nat.le_of_succ_le lt⟩, by rintro rfl; omega⟩
        have si := p.step i hi
        rw [h1] at si
        exact .next si (h2.symm ▸ later)
      · have he : B d = B (d+1) := by
          funext j
          exact propext ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2
            (fun e => hit ⟨j, h.1, e.symm⟩)⟩, fun h => ⟨h.1, Nat.le_of_succ_le h.2⟩⟩
        exact he.symm ▸ later
  have h0 : B 0 = H := by funext j; simp [B]
  apply h0 ▸ (show Path H A R (B 0) from ?_)
  exact aux (Finset.univ.sup t + 1) 0 (by
    intro j _
    simpa only [zero_add] using Nat.lt_succ_of_le
      (Finset.le_sup (f := t) (Finset.mem_univ j)))

theorem path_iff : Path H A R H ↔ ∃ t s, Plan H A R t s := by
  refine ⟨fun p => ?_, fun ⟨_, _, pl⟩ => path_of_plan pl⟩
  obtain ⟨t, s, hinj, st⟩ := p.extract
  exact ⟨t, s, hinj, st⟩
section

/-- Two optional pointers suffice for the set of remaining rows. -/
abbrev Cell (n : ℕ) := Option (V n) × Option (V n)

theorem cell_count (n : ℕ) : Fintype.card (Cell n) = (n+1)^2 := by
  simp [Cell, V, sq]

def After (A R : V n → V n → Prop) (p : Option (V n)) (i : V n) : Prop :=
  ∀ j, p = some j → Front A R j i

def Remaining (H : V n → Prop) (A R : V n → V n → Prop) (p : Cell n) (i : V n) : Prop :=
  H i ∧ After A R p.1 i ∧ After A (fun a b => R b a) p.2 i

def Proper (H : V n → Prop) (p : Cell n) : Prop :=
  (∀ i, p.1 = some i → H i) ∧ ∀ i, p.2 = some i → H i

def Edge (H : V n → Prop) (A R : V n → V n → Prop) (p p' : Cell n) : Prop :=
  (∃ i, Step H A R (Remaining H A R p) i True ∧ p' = (some i,p.2)) ∨
  (∃ i, Step H A R (Remaining H A R p) i False ∧ p' = (p.1,some i))

def Traversal (H : V n → Prop) (A R : V n → V n → Prop) : Prop :=
  ∃ p, Relation.ReflTransGen (Edge H A R) (none,none) p ∧
    ∀ i, ¬ Remaining H A R p i

variable {p p' : Cell n}

theorem after_some {i j : V n} : After A R (some i) j ↔ Front A R i j := by
  simp [After]

theorem remaining_start : Remaining H A R (none, none) = H := by
  funext i
  simp [Remaining, After]

theorem edge_step (o : Orientation H A R) (hp : Proper H p) (e : Edge H A R p p') :
    Proper H p' ∧ ∃ i q, Step H A R (Remaining H A R p) i q ∧
      Remaining H A R p' = (fun j => Remaining H A R p j ∧ j ≠ i) := by
  rcases e with ⟨i, st, rfl⟩ | ⟨i, st, rfl⟩
  · have hi := st.mem
    refine ⟨⟨?_, hp.2⟩, i, True, st, ?_⟩
    · intro j eq
      have h : i = j := Option.some.inj eq
      exact h ▸ hi.1
    · funext j
      apply propext
      simp only [Remaining, after_some]
      constructor
      · rintro ⟨hj, ij, past⟩
        exact ⟨⟨hj, fun a ha => o.front_trans (hp.1 a ha) hj (hi.2.1 a ha) ij, past⟩,
          (o.front_ne ij).symm⟩
      · rintro ⟨hj, ne⟩
        refine ⟨hj.1, ?_, hj.2.2⟩
        exact (st.top j hj ne.symm).imp_right fun r => r.2.mpr trivial
  · have hi := st.mem
    refine ⟨⟨hp.1, ?_⟩, i, False, st, ?_⟩
    · intro j eq
      have h : i = j := Option.some.inj eq
      exact h ▸ hi.1
    · funext j
      apply propext
      simp only [Remaining, after_some]
      constructor
      · rintro ⟨hj, past, ij⟩
        exact ⟨⟨hj, past, fun a ha => o.flip.front_trans (hp.2 a ha) hj (hi.2.2 a ha) ij⟩,
          (o.flip.front_ne ij).symm⟩
      · rintro ⟨hj, ne⟩
        refine ⟨hj.1, hj.2.1, ?_⟩
        exact (st.top j hj ne.symm).imp_right fun r =>
          (o.total hi.1 hj.1 r.1).resolve_left r.2.mp

theorem proper_start : Proper H (none, none) := by simp [Proper]

theorem traversal_iff (o : Orientation H A R) : Traversal H A R ↔ Path H A R H := by
  constructor
  · rintro ⟨p, reach, emp⟩
    have chain : Proper H p ∧ (Path H A R (Remaining H A R p) → Path H A R H) := by
      clear emp
      induction reach with
      | refl => exact ⟨proper_start, by rw [remaining_start]; exact id⟩
      | tail _ e ih =>
        obtain ⟨hp, i, q, st, he⟩ := edge_step o ih.1 e
        refine ⟨hp, fun rest => ih.2 (.next st ?_)⟩
        rwa [← he]
    exact chain.2 (.done emp)
  · intro path
    suffices ∀ B, Path H A R B → ∀ p, Proper H p → Remaining H A R p = B →
        Relation.ReflTransGen (Edge H A R) (none,none) p → Traversal H A R from
      this H path _ proper_start remaining_start .refl
    intro B pa
    induction pa with
    | done emp =>
      rintro p _ h r
      exact ⟨p, r, by rwa [h]⟩
    | @next B i q st _ ih =>
      intro p hp he r
      subst B
      have move : ∃ p'', Edge H A R p p'' ∧
          Remaining H A R p'' = (fun j => Remaining H A R p j ∧ j ≠ i) := by
        by_cases hq : q
        · have se : Step H A R (Remaining H A R p) i True := by simpa only [hq] using st
          have ee : Edge H A R p (some i,p.2) := .inl ⟨i,se,rfl⟩
          refine ⟨_, ee, ?_⟩
          funext j
          apply propext
          simp only [Remaining, after_some]
          constructor
          · rintro ⟨hj, ij, past⟩
            exact ⟨⟨hj, fun a ha => o.front_trans (hp.1 a ha) hj (st.mem.2.1 a ha) ij, past⟩,
              (o.front_ne ij).symm⟩
          · rintro ⟨hj, ne⟩
            exact ⟨hj.1, (se.top j hj ne.symm).imp_right (fun rr => rr.2.mpr trivial), hj.2.2⟩
        · have se : Step H A R (Remaining H A R p) i False := by simpa only [hq] using st
          have ee : Edge H A R p (p.1,some i) := .inr ⟨i,se,rfl⟩
          refine ⟨_, ee, ?_⟩
          funext j
          apply propext
          simp only [Remaining, after_some]
          constructor
          · rintro ⟨hj, past, ij⟩
            exact ⟨⟨hj, past, fun a ha => o.flip.front_trans (hp.2 a ha) hj
              (st.mem.2.2 a ha) ij⟩, (o.flip.front_ne ij).symm⟩
          · rintro ⟨hj, ne⟩
            exact ⟨hj.1, hj.2.1, (se.top j hj ne.symm).imp_right
              (fun rr => (o.total st.mem.1 hj.1 rr.1).resolve_left rr.2.mp)⟩
      obtain ⟨p'', ee, he'⟩ := move
      exact ih p'' (edge_step o hp ee).1 he' (r.tail ee)

end

theorem three_iff_traversal (G : SimpleGraph (V n)) :
    ThreeDirectional G ↔ ∃ H R, Bipart G H ∧ Orientation H G.Adj R ∧ Traversal H G.Adj R := by
  constructor
  · intro hd
    obtain ⟨H, s, t, hb, nt, ok⟩ := (three_iff_compatible G).mp hd
    have o := induced_orientation (fun _ _ _ _ e => nt.1 e) ok
    exact ⟨H, _, hb, o, (traversal_iff o).mpr (path_of_plan (plan_of_compatible nt ok))⟩
  · rintro ⟨H, R, hb, o, tr⟩
    obtain ⟨t, s, p⟩ := path_iff.mp ((traversal_iff o).mp tr)
    obtain ⟨x, y, hx, hy, hc⟩ := compatible_cross H t s G p.compatible
    exact draw_of_cross H s hb hx hy hc

/-- A six-cycle in the incidence matrix, witnessed by three rows and three columns. -/
def Six (H : V n → Prop) (A : V n → V n → Prop) : Prop :=
  ∃ i j k, H i ∧ H j ∧ H k ∧
    (∃ a, A i a ∧ A k a ∧ ¬ A j a) ∧
    (∃ b, A i b ∧ A j b ∧ ¬ A k b) ∧
    (∃ c, A j c ∧ A k c ∧ ¬ A i c)

theorem Orientation.no_gap (o : Orientation H A R) (no : ¬ Six H A)
    (gh : R g h) (hk : R h k) (ga : A g a) (ka : A k a) (ha : ¬ A h a) : False := by
  obtain ⟨b, hb, nb⟩ := diff (o.valid hk).2.2.1
  obtain ⟨c, hc, nc⟩ := diff (o.valid gh).2.2.2
  have cover : ∀ u, A h u → ¬ A g u → A k u := by
    intro u hu ngu
    by_contra nku
    exact o.asymm hk (o.force gh (o.valid hk).2.1 (o.valid gh).2.1
      (a := a) (b := u) ⟨ga, ngu, hu, ha⟩ ⟨ka, nku, hu, ha⟩)
  have gb : A g b := by by_contra ngb; exact nb (cover b hb ngb)
  exact no ⟨g,h,k,(o.valid gh).1,(o.valid gh).2.1,(o.valid hk).2.1,
    ⟨a,ga,ka,ha⟩,⟨b,gb,hb,nb⟩,⟨c,hc,cover c hc nc,nc⟩⟩

noncomputable def frontIndex (H : V n → Prop) (A R : V n → V n → Prop) (i : V n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => H j ∧ Front A R j i).card

theorem Orientation.index_lt (o : Orientation H A R) (hg : H g) (hh : H h)
    (r : Front A R g h) : frontIndex H A R g < frontIndex H A R h := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, r⟩,
      fun e => (o.front_ne (Finset.mem_filter.mp e).2.2) rfl⟩
  · intro a ha
    obtain ⟨u, ha', p⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨u,ha',o.front_trans ha' hh p r⟩

theorem Orientation.index_iff (o : Orientation H A R) (hg : H g) (hh : H h) :
    frontIndex H A R g < frontIndex H A R h ↔ Front A R g h := by
  refine ⟨fun lt => ?_, o.index_lt hg hh⟩
  have ne : g ≠ h := by rintro rfl; exact lt.false
  exact (o.front_total hg hh ne).resolve_right fun e => lt.not_ge (o.index_lt hh hg e).le

theorem Orientation.index_inj (o : Orientation H A R) (hg : H g) (hh : H h)
    (e : frontIndex H A R g = frontIndex H A R h) : g = h := by
  by_contra ne
  rcases o.front_total hg hh ne with r | r
  · exact (o.index_lt hg hh r).ne e
  · exact (o.index_lt hh hg r).ne e.symm

theorem Orientation.single_side (o : Orientation H A R) (no : ¬ Six H A) :
    Plan H A R (frontIndex H A R) (fun _ => True) := by
  refine ⟨fun _ hg _ hh => o.index_inj hg hh, fun i hi => ⟨⟨hi, le_rfl⟩, ?_, ?_, ?_⟩⟩
  · rintro j ⟨hj, le⟩ ne
    have lt := le.lt_of_ne fun eq => ne (o.index_inj hi hj eq)
    exact ((o.index_iff hi hj).mp lt).imp_right fun r =>
      ⟨(o.valid r).2.2, iff_true_intro r⟩
  · rintro g hg ng k ⟨hk, le⟩ a b box ka _
    have lt : frontIndex H A R g < frontIndex H A R i :=
      lt_of_not_ge fun he => ng ⟨hg, he⟩
    have gi := ((o.index_iff hg hi).mp lt).resolve_left (fun d => box.apart.2 d.1)
    have ne : i ≠ k := by rintro rfl; exact box.2.2.2 ka
    have ik := (o.index_iff hi hk).mp (le.lt_of_ne fun e => ne (o.index_inj hi hk e))
    exact o.no_gap no gi (ik.resolve_left fun d => box.2.2.2 (d.1 a ka)) box.1 ka box.2.2.2
  · rintro g hg ng k ⟨hk, le⟩ a b _ gb _ _ kb
    have lt : frontIndex H A R g < frontIndex H A R i :=
      lt_of_not_ge fun he => ng ⟨hg, he⟩
    exact iff_true_intro (((o.index_iff hg hk).mp (lt.trans_le le)).resolve_left
      fun d => gb (d.1 b kb))

variable {W : V n → Prop} {i j u v : V n} {d : Prop}

theorem Plan.first (p : Plan H A R t s) (hg : H g) (hh : H h) (lt : t g < t h) :
    Dom A g h ∨ (Apart A g h ∧ (R g h ↔ s g)) :=
  (p.step g hg).top h ⟨hh, lt.le⟩ (by rintro rfl; exact lt.false)

theorem Plan.same (p : Plan H A R t s) (hg : H g) (hh : H h) (hk : H k)
    (lt : t g < t h) (le : t h ≤ t k) (box : Box A g h a b) (ka : A k a) :
    ¬ (s g ↔ s h) := fun eq =>
  (p.compatible g hg h hh lt.le a b box.1 box.2.1).1 eq box.2.2.2 box.2.2.1 ⟨k,hk,le,ka⟩

theorem Plan.overlap (p : Plan H A R t s) (hg : H g) (hh : H h) (hk : H k)
    (lg : t g ≤ t k) (lh : t h ≤ t k) (ga : A g a) (gb : ¬ A g b)
    (ha : A h a) (hb : ¬ A h b) (kb : A k b) : s g ↔ s h := by
  rcases le_total (t g) (t h) with le | le
  · exact of_not_not fun ne =>
      (p.compatible g hg h hh le a b ga gb).2 ne ha hb ⟨k,hk,lh,kb⟩
  · exact Iff.symm (of_not_not fun ne =>
      (p.compatible h hh g hg le a b ha hb).2 ne ga gb ⟨k,hk,lg,kb⟩)

theorem assemble
    (inj : ∀ i, H i → ∀ j, H j → t i = t j → i = j)
    (top : ∀ {g h}, H g → H h → t g < t h → Dom A g h ∨ (Apart A g h ∧ (R g h ↔ s g)))
    (same : ∀ {g h k a b}, H g → H h → H k → t g < t h → t h ≤ t k →
      Box A g h a b → A k a → ¬ (s g ↔ s h))
    (ov : ∀ {g h k a b}, H g → H h → H k → t g < t h → t h ≤ t k →
      A g a → ¬ A g b → A h a → ¬ A h b → A k b → (s g ↔ s h)) :
    Plan H A R t s := by
  refine ⟨inj, fun h hh => ⟨⟨hh, le_rfl⟩, ?_, ?_, ?_⟩⟩
  · rintro k ⟨hk, le⟩ ne
    exact top hh hk (le.lt_of_ne fun e => ne (inj h hh k hk e))
  · rintro g hg ng k ⟨hk, le⟩ a b box ka eq
    have lt : t g < t h := lt_of_not_ge fun e => ng ⟨hg,e⟩
    have sg := ((top hg hh lt).resolve_left fun r => box.apart.2 r.1).2
    exact same hg hh hk lt le box ka (sg.symm.trans eq)
  · rintro g hg ng k ⟨hk, le⟩ a b ga gb ha hb kb
    have lt : t g < t h := lt_of_not_ge fun e => ng ⟨hg,e⟩
    have sg := ((top hg hk (lt.trans_le le)).resolve_left fun r => gb (r.1 b kb)).2
    exact sg.trans (ov hg hh hk lt le ga gb ha hb kb)

theorem Plan.restrict (p : Plan H A R t s) (sub : ∀ i, W i → H i) :
    Plan W A R t s :=
  assemble (fun i hi j hj => p.inj i (sub i hi) j (sub j hj))
    (fun hg hh => p.first (sub _ hg) (sub _ hh))
    (fun hg hh hk => p.same (sub _ hg) (sub _ hh) (sub _ hk))
    (fun hg hh hk lt le => p.overlap (sub _ hg) (sub _ hh) (sub _ hk) (lt.le.trans le) le)

theorem Orientation.restrict (o : Orientation H A R) (sub : ∀ i, W i → H i) :
    Orientation W A (fun g h => W g ∧ W h ∧ R g h) where
  valid p := ⟨p.1,p.2.1,(o.valid p.2.2).2.2⟩
  asymm p q := o.asymm p.2.2 q.2.2
  total hg hh ap := (o.total (sub _ hg) (sub _ hh) ap).imp
    (fun p => ⟨hg,hh,p⟩) (fun p => ⟨hh,hg,p⟩)
  trans p q := ⟨p.1,q.2.1,o.trans p.2.2 q.2.2⟩
  force p hi hj w z := ⟨hi,hj,o.force p.2.2 (sub _ hi) (sub _ hj) w z⟩

theorem Plan.congr {R' : V n → V n → Prop} (p : Plan H A R t s)
    (eq : ∀ i j, H i → H j → (R i j ↔ R' i j)) : Plan H A R' t s := by
  refine assemble p.inj ?_ p.same (fun hg hh hk lt le => p.overlap hg hh hk (lt.le.trans le) le)
  intro g h hg hh lt
  exact (p.first hg hh lt).imp_right fun r => ⟨r.1,(eq g h hg hh).symm.trans r.2⟩

theorem Plan.flip (p : Plan H A R t s) (o : Orientation H A R) :
    Plan H A (fun i j => R j i) t (fun i => ¬ s i) := by
  refine assemble p.inj ?_ ?_ ?_
  · intro g h hg hh lt
    refine (p.first hg hh lt).imp_right fun r => ⟨r.1, ?_⟩
    exact ⟨fun e z => o.asymm e (r.2.mpr z),
      fun z => (o.total hg hh r.1).resolve_left fun e => z (r.2.mp e)⟩
  · intro g h k a b hg hh hk lt le box ka eq
    exact p.same hg hh hk lt le box ka (not_iff_not.mp eq)
  · intro g h k a b hg hh hk lt le ga gb ha hb kb
    exact (p.overlap hg hh hk (lt.le.trans le) le ga gb ha hb kb).not

/-- A certificate for a prescribed orientation, without its particular timestamps. -/
def Fits (H : V n → Prop) (A R : V n → V n → Prop) : Prop := ∃ t s, Plan H A R t s

def Varies (W : V n → Prop) (A : V n → V n → Prop) (a : V n) : Prop :=
  ∃ i j, W i ∧ W j ∧ A i a ∧ ¬ A j a

/-- A consecutive group, with no external row distinguishing its variable columns. -/
structure Block (H : V n → Prop) (A R : V n → V n → Prop) (W : V n → Prop) : Prop where
  sub : ∀ {i}, W i → H i
  partner : ∀ {i}, W i → ∃ j, W j ∧ Apart A i j
  constant : ∀ {g a b}, H g → ¬ W g → Varies W A a → Varies W A b → A g a → A g b
  rel : ∀ {g}, H g → ¬ W g → (∀ i, W i → Dom A g i) ∨
    (∀ i, W i → Dom A i g) ∨ (∀ i, W i → Apart A g i)
  uniform : ∀ {g i j}, H g → ¬ W g → W i → W j → (R g i ↔ R g j)

structure LastIn (W : V n → Prop) (t : V n → ℕ) (q : V n) : Prop where
  mem : W q
  last : ∀ {i}, W i → t i ≤ t q

variable {q r : V n}

theorem last_exists (t : V n → ℕ) (ne : ∃ i, W i) : ∃ q, LastIn W t q := by
  classical
  let U := Finset.univ.filter W
  have hn : U.Nonempty := by
    obtain ⟨i, hi⟩ := ne
    exact ⟨i, by simp [U,hi]⟩
  obtain ⟨q, hq, hx⟩ := Finset.exists_max_image U t hn
  exact ⟨q, (Finset.mem_filter.mp hq).2, fun {_} hi =>
    hx _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

def Sample (H : V n → Prop) (A : V n → V n → Prop) (W : V n → Prop)
    (t : V n → ℕ) (s : V n → Prop) (q : V n) (d : Prop) : Prop :=
  ∃ i j, W i ∧ W j ∧ Apart A i j ∧ t i < t j ∧ (s i ↔ d) ∧
    ∀ g, H g → ¬ W g → t g < t q → t g < t j

variable (bl : Block H A R W) (p : Plan H A R t s) (o : Orientation H A R) (last : LastIn W t q)

include bl p last in
theorem has_sample : ∃ d, Sample H A W t s q d := by
  obtain ⟨i, wi, ap⟩ := bl.partner last.mem
  have lt := (last.last wi).lt_of_ne (fun eq => ap.ne (p.inj i (bl.sub wi) q (bl.sub last.mem) eq).symm)
  exact ⟨s i, i, q, wi, last.mem, ap.symm, lt, Iff.rfl, fun _ _ _ lt => lt⟩

include bl p o in
theorem uniform_sign (hg : H g) (ng : ¬ W g) (wi : W i) (wj : W j)
    (ap : Apart A g i) (ti : t i < t g) (tj : t j < t g) : s i ↔ s j := by
  have ap' : Apart A g j := by
    rcases bl.rel hg ng with sup | sub | inc
    · exact False.elim (ap.2 (sup i wi).1)
    · exact False.elim (ap.1 (sub i wi).1)
    · exact inc j wj
  have ri := p.known (bl.sub wi) hg ti ap.1
  have rj := p.known (bl.sub wj) hg tj ap'.1
  have ri' : R g i ↔ ¬ s i := ⟨fun v u => o.asymm v (ri.mpr u),
    fun u => (o.total hg (bl.sub wi) ap).resolve_right fun v => u (ri.mp v)⟩
  have rj' : R g j ↔ ¬ s j := ⟨fun v u => o.asymm v (rj.mpr u),
    fun u => (o.total hg (bl.sub wj) ap').resolve_right fun v => u (rj.mp v)⟩
  exact not_iff_not.mp (ri'.symm.trans ((bl.uniform hg ng wi wj).trans rj'))

include bl p o last in
theorem late_misses (hg : H g) (ng : ¬ W g) (late : t q < t g)
    (va : Varies W A a) : ¬ A g a := by
  intro ga
  obtain ⟨i,wi,ap⟩ := bl.partner last.mem
  have hi := bl.sub wi
  have hq := bl.sub last.mem
  have ti := (last.last wi).lt_of_ne (fun eq => ap.ne (p.inj q hq i hi eq.symm))
  obtain ⟨u,v,box⟩ := ap.symm.box
  have vu : Varies W A u := ⟨i,q,wi,last.mem,box.1,box.2.2.2⟩
  have gu := bl.constant hg ng va vu ga
  have ag : Apart A g i := by
    rcases bl.rel hg ng with sup | sub | inc
    · exact False.elim (late.not_ge (p.dom hg hq (sup q last.mem)).le)
    · exact False.elim (box.2.2.2 ((sub q last.mem).1 u gu))
    · exact inc i wi
  exact p.same hi hq hg ti late.le box gu
    (uniform_sign bl p o hg ng wi last.mem ag (ti.trans late) late)

include bl p o last in
theorem sample_pair (wi : W i) (wj : W j) (wk : W k)
    (ai : Apart A i k) (aj : Apart A j k)
    (ti : t i < t k) (tj : t j < t k) (opp : ¬ (s i ↔ s j)) (d : Prop) :
    Sample H A W t s q d := by
  have tail : ∀ g, H g → ¬ W g → t g < t q → t g < t k := by
    intro g hg ng lt
    by_contra! le
    rcases bl.rel hg ng with sup | sub | inc
    · exact (p.dom hg (bl.sub wk) (sup k wk)).not_ge le
    · exact lt.not_ge (p.dom (bl.sub last.mem) hg (sub q last.mem)).le
    · exact opp (uniform_sign bl p o hg ng wi wj (inc i wi) (ti.trans_le le) (tj.trans_le le))
  by_cases si : s i ↔ d
  · exact ⟨i,k,wi,wk,ai,ti,si,tail⟩
  · have sj : s j ↔ d := by tauto
    exact ⟨j,k,wj,wk,aj,tj,sj,tail⟩

include bl p o last in
theorem samples_of_six (six : Six W A) (d : Prop) : Sample H A W t s q d := by
  have make : ∀ i j k, W i → W j → W k → t i ≤ t k → t j ≤ t k →
      (∃ a, A i a ∧ A k a ∧ ¬ A j a) →
      (∃ b, A i b ∧ A j b ∧ ¬ A k b) →
      (∃ c, A j c ∧ A k c ∧ ¬ A i c) → Sample H A W t s q d := by
    rintro i j k wi wj wk ti tj ⟨a,ia,ka,ja⟩ ⟨b,ib,jb,kb⟩ ⟨c,jc,kc,ic⟩
    have hi := bl.sub wi
    have hj := bl.sub wj
    have hk := bl.sub wk
    have aik : Apart A i k := Box.apart (a := b) (b := c) ⟨ib,ic,kc,kb⟩
    have ajk : Apart A j k := Box.apart (a := b) (b := a) ⟨jb,ja,ka,kb⟩
    have box : Box A i j a c := ⟨ia,ic,jc,ja⟩
    refine sample_pair bl p o last wi wj wk aik ajk
      (ti.lt_of_ne fun he => aik.ne (p.inj i hi k hk he))
      (tj.lt_of_ne fun he => ajk.ne (p.inj j hj k hk he)) ?_ d
    rcases (show t i ≠ t j from fun he => box.apart.ne (p.inj i hi j hj he)).lt_or_gt with lt | lt
    · exact p.same hi hj hk lt tj box ka
    · exact fun e => p.same hj hi hk lt ti box.flip kc e.symm
  obtain ⟨i,j,k,wi,wj,wk,x,y,z⟩ := six
  have swap : ∀ a b c, (∃ u, A a u ∧ A b u ∧ ¬ A c u) →
      ∃ u, A b u ∧ A a u ∧ ¬ A c u := by
    rintro _ _ _ ⟨u,hu,hu',nu⟩
    exact ⟨u,hu',hu,nu⟩
  rcases le_total (t i) (t j) with a | a
  · rcases le_total (t j) (t k) with b | b
    · exact make i j k wi wj wk (a.trans b) b x y z
    · exact make i k j wi wk wj a b y x (swap _ _ _ z)
  · rcases le_total (t i) (t k) with b | b
    · exact make i j k wi wj wk b (a.trans b) x y z
    · exact make j k i wj wk wi a b (swap _ _ _ y) z (swap _ _ _ x)

include bl p o last in
theorem prepare_inside {T : V n → V n → Prop}
    (ot : Orientation H A T) (fits : Fits W A T) :
    ∃ t' s', Plan W A T t' s' ∧ ∀ i, W i → Sample H A W t s q (s' i) := by
  have sub : ∀ i, W i → H i := fun _ hi => bl.sub hi
  have ot' := ot.restrict sub
  by_cases six : Six W A
  · obtain ⟨t',s',pl⟩ := fits
    exact ⟨t',s',pl,fun _ _ => samples_of_six bl p o last six _⟩
  obtain ⟨d,hs⟩ := has_sample bl p last
  by_cases hd : d
  · refine ⟨_, _, (ot'.single_side six).congr ?_, ?_⟩
    · exact fun _ _ wi wj => ⟨fun e => e.2.2, fun r => ⟨wi,wj,r⟩⟩
    · intro i _
      simpa only [hd] using hs
  · refine ⟨_, _, ((ot'.flip.single_side six).flip ot'.flip).congr ?_, ?_⟩
    · exact fun _ _ wi wj => ⟨fun e => e.2.2, fun r => ⟨wi,wj,r⟩⟩
    · intro i _
      simpa only [hd, not_true_eq_false] using hs

include bl in
theorem shared_change (hg : H g) (ng : ¬ W g) (wi : W i) (wj : W j)
    (ia : A i a) : ∃ b, A j b ∧ (A g a ↔ A g b) := by
  by_cases ja : A j a
  · exact ⟨a,ja,Iff.rfl⟩
  obtain ⟨k,wk,ap⟩ := bl.partner wj
  obtain ⟨b,jb,kb⟩ := diff ap.1
  have va : Varies W A a := ⟨i,j,wi,wj,ia,ja⟩
  have vb : Varies W A b := ⟨j,k,wj,wk,jb,kb⟩
  exact ⟨b,jb,bl.constant hg ng va vb,bl.constant hg ng vb va⟩

include bl in
theorem omits_change (hg : H g) (ng : ¬ W g) (wu : W u) (wv : W v)
    (ap : Apart A u v) (va : Varies W A a) :
    ∃ b, ¬ A u b ∧ A v b ∧ (A g a ↔ A g b) := by
  obtain ⟨b,vb,ub⟩ := diff ap.2
  have vb' : Varies W A b := ⟨v,u,wv,wu,vb,ub⟩
  exact ⟨b,ub,vb,bl.constant hg ng va vb',bl.constant hg ng vb' va⟩

include bl p o last in
theorem late_fixed (hk : H k) (nk : ¬ W k) (late : t q < t k)
    (wi : W i) (wj : W j) (ka : A k a) (ia : A i a) : A j a := by
  by_contra ja
  exact late_misses bl p o last hk nk late ⟨i,j,wi,wj,ia,ja⟩ ka

include bl p o last in
theorem before_same (hg : H g) (ng : ¬ W g) (before : t g < t q) (wi : W i)
    (hk : H k) (later : W k ∨ t q < t k)
    (sample : Sample H A W t s q d) (box : Box A g i a b) (ka : A k a) :
    ¬ (s g ↔ d) := by
  intro eq
  obtain ⟨u,v,wu,wv,ap,lt,su,tail⟩ := sample
  have hu := bl.sub wu
  have hv := bl.sub wv
  have inc : ∀ j, W j → Apart A g j := by
    rcases bl.rel hg ng with sup | sub | inc
    · exact False.elim (box.apart.2 (sup i wi).1)
    · exact False.elim (box.apart.1 (sub i wi).1)
    · exact inc
  have sg := p.known hg (bl.sub last.mem) before (inc q last.mem).2
  have gu : t g < t u := by
    by_contra! le
    have ug := le.lt_of_ne fun e => ng (p.inj u hu g hg e ▸ wu)
    have ru := p.known hu hg ug (inc u wu).1
    have rg := (bl.uniform hg ng wu last.mem).trans sg
    by_cases sd : d
    · exact o.asymm (ru.mpr (su.mpr sd)) (rg.mpr (eq.mpr sd))
    · rcases o.total hg hu (inc u wu) with r | r
      · exact sd (eq.mp (rg.mp r))
      · exact sd (su.mp (ru.mp r))
  obtain ⟨b',ub,gb⟩ := shared_change bl hg ng wi wu box.2.2.1
  have no : ∀ j, H j → t u ≤ t j → ∀ c, A g c → ¬ A u c → A j c → False :=
    fun j hj le c gc uc jc => p.same hg hu hj gu le
      (a := c) (b := b') ⟨gc, mt gb.mpr box.2.1, ub, uc⟩ jc (eq.trans su.symm)
  by_cases va : Varies W A a
  · obtain ⟨c,uc,vc,gc⟩ := omits_change bl hg ng wu wv ap va
    exact no v hv lt.le c (gc.mp box.1) uc vc
  · have nk : ¬ W k := fun wk => va ⟨k,i,wk,wi,ka,box.2.2.2⟩
    exact no k hk ((last.last wu).trans (later.resolve_left nk).le) a box.1
      (fun ua => va ⟨u,i,wu,wi,ua,box.2.2.2⟩) ka

include bl p last in
theorem before_opp (hg : H g) (ng : ¬ W g) (before : t g < t q) (wi : W i)
    (hk : H k) (later : W k ∨ t q < t k)
    (sample : Sample H A W t s q d) (ga : A g a) (gb : ¬ A g b)
    (ia : A i a) (ib : ¬ A i b) (kb : A k b) : s g ↔ d := by
  obtain ⟨u,v,wu,wv,ap,lt,su,tail⟩ := sample
  obtain ⟨a',ua,ga'⟩ := shared_change bl hg ng wi wu ia
  have hu := bl.sub wu
  suffices s g ↔ s u from this.trans su
  by_cases vb : Varies W A b
  · obtain ⟨c,uc,vc,gc⟩ := omits_change bl hg ng wu wv ap vb
    exact p.overlap hg hu (bl.sub wv) (tail g hg ng before).le lt.le (ga'.mp ga) (mt gc.mpr gb)
      ua uc vc
  · have late := later.resolve_left fun wk => vb ⟨k,i,wk,wi,kb,ib⟩
    exact p.overlap hg hu hk (before.trans late).le ((last.last wu).trans late.le) (ga'.mp ga) gb
      ua (fun ub => vb ⟨u,i,wu,wi,ub,ib⟩) kb

include bl p o last in
theorem later_top (hg : H g) (ng : ¬ W g) (lt : t q < t g) (wi : W i)
    (sample : Sample H A W t s q d) :
    Dom A i g ∨ (Apart A i g ∧ (R i g ↔ d)) := by
  have hd := (last.last wi).trans_lt lt
  rcases p.first (bl.sub wi) hg hd with e | e
  · exact .inl e
  · obtain ⟨u,_,wu,_,_,_,su,_⟩ := sample
    exact .inr ⟨e.1, e.2.trans ((uniform_sign bl p o hg ng wi wu e.1.symm hd
      ((last.last wu).trans_lt lt)).trans su)⟩

include bl p o last in
theorem late_same (wi : W i) (hg : H g) (ng : ¬ W g) (lt : t q < t g)
    (hk : H k) (nk : ¬ W k) (le : t g ≤ t k)
    (sample : Sample H A W t s q d) (box : Box A i g a b) (ka : A k a) :
    ¬ (d ↔ s g) := by
  obtain ⟨u,_,wu,_,_,_,su,_⟩ := sample
  have ua := late_fixed bl p o last hk nk (lt.trans_le le) wi wu ka box.1
  have ub : ¬ A u b := fun e => box.2.1 (late_fixed bl p o last hg ng lt wu wi box.2.2.1 e)
  exact fun eq => p.same (bl.sub wu) hg hk ((last.last wu).trans_lt lt) le
    (a := a) (b := b) ⟨ua,ub,box.2.2.1,box.2.2.2⟩ ka (su.trans eq)

include bl p o last in
theorem late_opp (wi : W i) (hg : H g) (ng : ¬ W g) (lt : t q < t g)
    (hk : H k) (nk : ¬ W k) (le : t g ≤ t k)
    (sample : Sample H A W t s q d) (ia : A i a) (ib : ¬ A i b)
    (ga : A g a) (gb : ¬ A g b) (kb : A k b) : d ↔ s g := by
  obtain ⟨u,_,wu,_,_,_,su,_⟩ := sample
  have ua := late_fixed bl p o last hg ng lt wi wu ga ia
  have ub : ¬ A u b := fun e => ib (late_fixed bl p o last hk nk (lt.trans_le le) wu wi kb e)
  exact su.symm.trans (p.overlap (bl.sub wu) hg hk ((last.last wu).trans (lt.le.trans le))
    le ua ub ga gb kb)

include bl p o last in
theorem internal_late {d' : Prop} (hg : H g) (ng : ¬ W g) (lt : t q < t g)
    (wi : W i) (ib : ¬ A i b) (gb : A g b)
    (sa : Sample H A W t s q d) (sb : Sample H A W t s q d') : d ↔ d' := by
  rcases bl.rel hg ng with sup | sub | inc
  · exact False.elim (lt.not_ge (p.dom hg (bl.sub last.mem) (sup q last.mem)).le)
  · exact False.elim (ib ((sub i wi).1 b gb))
  · obtain ⟨u,_,wu,_,_,_,su,_⟩ := sa
    obtain ⟨v,_,wv,_,_,_,sv,_⟩ := sb
    exact su.symm.trans ((uniform_sign bl p o hg ng wu wv (inc u wu)
      ((last.last wu).trans_lt lt) ((last.last wv).trans_lt lt)).trans sv)

/- Outside rows agree on any change of a variable representative. -/
include bl last in
theorem last_change (wk : W k) (ka : A k a) :
    ∃ b, A q b ∧ ∀ g, H g → ¬ W g → (A g a ↔ A g b) := by
  by_cases qa : A q a
  · exact ⟨a,qa,fun _ _ _ => Iff.rfl⟩
  obtain ⟨j,wj,ap⟩ := bl.partner last.mem
  obtain ⟨b,qb,jb⟩ := diff ap.1
  have va : Varies W A a := ⟨k,q,wk,last.mem,ka,qa⟩
  have vb : Varies W A b := ⟨q,j,last.mem,wj,qb,jb⟩
  exact ⟨b,qb,fun g hg ng => ⟨bl.constant hg ng va vb, bl.constant hg ng vb va⟩⟩

section
variable {T : V n → V n → Prop} {t' z : V n → ℕ} {s' : V n → Prop}

structure Packed (W : V n → Prop) (q : V n) (t t' z : V n → ℕ) : Prop where
  inside : ∀ {i j}, W i → W j → (z i ≤ z j ↔ t' i ≤ t' j)
  outside : ∀ {i j}, ¬ W i → ¬ W j → (z i ≤ z j ↔ t i ≤ t j)
  early : ∀ {i j}, ¬ W i → W j → (z i ≤ z j ↔ t i ≤ t q)
  late : ∀ {i j}, W i → ¬ W j → (z i ≤ z j ↔ t q < t j)

theorem pack_times (W : V n → Prop) (q : V n) (t t' : V n → ℕ) :
    ∃ z, Packed W q t t' z := by
  classical
  let m := Finset.univ.sup t' + 2
  let z (i : V n) := if W i then t q * m + (t' i + 1) else t i * m
  have a (i : V n) : t' i + 1 < m := by
    have := Finset.le_sup (f := t') (Finset.mem_univ i)
    unfold m
    omega
  have pos : 0 < m := by unfold m; omega
  have lt (i j k : V n) (e : t i < t j) : t i * m + (t' k + 1) < t j * m := by
    have hm := Nat.mul_le_mul_right m e
    rw [Nat.succ_mul] at hm
    exact (Nat.add_lt_add_left (a k) _).trans_le hm
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro i j wi wj
    simp [z, wi, wj]
  · intro i j wi wj
    simp [z, wi, wj, Nat.mul_le_mul_right_iff pos]
  · intro i j wi wj
    simp only [z, if_neg wi, if_pos wj]
    exact ⟨fun e => le_of_not_gt (fun h => (lt q i j h).not_ge e),
      fun e => (Nat.mul_le_mul_right m e).trans (Nat.le_add_right _ _)⟩
  · intro i j wi wj
    simp only [z, if_pos wi, if_neg wj]
    constructor
    · intro e
      by_contra! bad
      have := Nat.mul_le_mul_right m bad
      omega
    · exact fun e => (lt q j i e).le

variable (pack : Packed W q t t' z) (inner : Plan W A T t' s')
  (samples : ∀ i, W i → Sample H A W t s q (s' i))

include pack in
theorem Packed.in_lt (wi : W i) (wj : W j) (lt : z i < z j) : t' i < t' j :=
  lt_of_not_ge fun he => lt.not_ge ((pack.inside wj wi).mpr he)

include pack in
theorem Packed.out_lt (ni : ¬ W i) (nj : ¬ W j) (lt : z i < z j) : t i < t j :=
  lt_of_not_ge fun he => lt.not_ge ((pack.outside nj ni).mpr he)

include pack p bl last in
theorem Packed.early_lt (hi : H i) (ni : ¬ W i) (wj : W j) (le : z i ≤ z j) : t i < t q :=
  ((pack.early ni wj).mp le).lt_of_ne fun e => ni (p.inj i hi q (bl.sub last.mem) e ▸ last.mem)

include pack p inner in
theorem Packed.inj (i : V n) (hi : H i) (j : V n) (hj : H j) (e : z i = z j) : i = j := by
  by_cases wi : W i <;> by_cases wj : W j
  · exact inner.inj i wi j wj (le_antisymm ((pack.inside wi wj).mp e.le)
      ((pack.inside wj wi).mp e.ge))
  · exact False.elim (((pack.late wi wj).mp e.le).not_ge ((pack.early wj wi).mp e.ge))
  · exact False.elim (((pack.late wj wi).mp e.ge).not_ge ((pack.early wi wj).mp e.le))
  · exact p.inj i hi j hj (le_antisymm ((pack.outside wi wj).mp e.le)
      ((pack.outside wj wi).mp e.ge))

open Classical in
def Merge (W : V n → Prop) (R T : V n → V n → Prop) (g h : V n) : Prop :=
  if W g ∧ W h then T g h else R g h

open Classical in
def Put (W s s' : V n → Prop) (i : V n) : Prop := if W i then s' i else s i

include bl p o last pack inner samples in
theorem joined_plan : Plan H A (Merge W R T) z (Put W s s') := by
  refine assemble (pack.inj p inner) ?_ ?_ ?_
  · intro g h hg hh lt
    by_cases wg : W g <;> by_cases wh : W h
    · simpa [Merge, Put, wg, wh] using inner.first wg wh (pack.in_lt wg wh lt)
    · have late := (pack.late wg wh).mp lt.le
      simpa [Merge, Put, wg, wh] using later_top bl p o last hh wh late wg (samples _ wg)
    · have before := pack.early_lt bl p last hg wg wh lt.le
      have top := p.first hg (bl.sub last.mem) before
      simp only [Merge, Put, wg, false_and, if_false]
      rcases bl.rel hg wg with sup | sub | inc
      · exact .inl (sup h wh)
      · exact False.elim (before.not_ge (p.dom (bl.sub last.mem) hg (sub q last.mem)).le)
      · have eq := (top.resolve_left fun d => (inc q last.mem).2 d.1).2
        exact .inr ⟨inc h wh, (bl.uniform hg wg wh last.mem).trans eq⟩
    · simpa [Merge, Put, wg, wh] using p.first hg hh (pack.out_lt wg wh lt)
  · intro g h k a b hg hh hk lt le box ka
    by_cases wg : W g <;> by_cases wh : W h <;> simp only [Put, wg, wh, if_true, if_false]
    · by_cases wk : W k
      · exact inner.same wg wh wk (pack.in_lt wg wh lt) ((pack.inside wh wk).mp le) box ka
      · exact False.elim (late_misses bl p o last hk wk ((pack.late wh wk).mp le)
          ⟨g,h,wg,wh,box.1,box.2.2.2⟩ ka)
    · have late := (pack.late wg wh).mp lt.le
      have nk : ¬ W k := fun wk => late.not_ge ((pack.early wh wk).mp le)
      exact late_same bl p o last wg hh wh late hk nk ((pack.outside wh nk).mp le)
        (samples _ wg) box ka
    · have before := pack.early_lt bl p last hg wg wh lt.le
      have later : W k ∨ t q < t k := or_iff_not_imp_left.mpr fun nk => (pack.late wh nk).mp le
      exact before_same bl p o last hg wg before wh hk later (samples _ wh) box ka
    · by_cases wk : W k
      · obtain ⟨a',qa,change⟩ := last_change bl last wk ka
        exact p.same hg hh (bl.sub last.mem) (pack.out_lt wg wh lt)
          ((pack.early wh wk).mp le) (a := a') (b := b)
          ⟨(change g hg wg).mp box.1, box.2.1, box.2.2.1, mt (change h hh wh).mpr box.2.2.2⟩ qa
      · exact p.same hg hh hk (pack.out_lt wg wh lt) ((pack.outside wh wk).mp le) box ka
  · intro g h k a b hg hh hk lt le ga gb ha hb kb
    by_cases wg : W g <;> by_cases wh : W h <;> simp only [Put, wg, wh, if_true, if_false]
    · by_cases wk : W k
      · have le' := (pack.inside wh wk).mp le
        exact inner.overlap wg wh wk ((pack.in_lt wg wh lt).le.trans le') le' ga gb ha hb kb
      · exact internal_late bl p o last hk wk ((pack.late wh wk).mp le)
          wg gb kb (samples _ wg) (samples _ wh)
    · have late := (pack.late wg wh).mp lt.le
      have nk : ¬ W k := fun wk => late.not_ge ((pack.early wh wk).mp le)
      exact late_opp bl p o last wg hh wh late hk nk ((pack.outside wh nk).mp le)
        (samples _ wg) ga gb ha hb kb
    · have before := pack.early_lt bl p last hg wg wh lt.le
      have later : W k ∨ t q < t k := or_iff_not_imp_left.mpr fun nk => (pack.late wh nk).mp le
      exact before_opp bl p last hg wg before wh hk later (samples _ wh) ga gb ha hb kb
    · by_cases wk : W k
      · obtain ⟨b',qb,change⟩ := last_change bl last wk kb
        exact p.overlap hg hh (bl.sub last.mem)
          ((pack.early wg wk).mp (lt.le.trans le)) ((pack.early wh wk).mp le)
          ga (mt (change g hg wg).mpr gb) ha (mt (change h hh wh).mpr hb) qb
      · exact p.overlap hg hh hk ((pack.outside wg wk).mp (lt.le.trans le))
          ((pack.outside wh wk).mp le) ga gb ha hb kb

include bl p o in
theorem replace_inside (ot : Orientation H A T) (ne : ∃ i, W i) (fits : Fits W A T) :
    Fits H A (Merge W R T) := by
  obtain ⟨q, last⟩ := last_exists t ne
  obtain ⟨ti, si, inner, samples⟩ := prepare_inside bl p o last ot fits
  obtain ⟨z, pack⟩ := pack_times W q t ti
  exact ⟨z, _, joined_plan bl p o last pack inner samples⟩

end

section
variable {x y z l m : V n}

/-- Propagation along one side of two overlapping pairs of independent edges. -/
inductive Link (H : V n → Prop) (A : V n → V n → Prop) (i j : V n) :
    V n → V n → Prop where
  | refl : Link H A i j i j
  | left {g h k a b : V n} : Link H A i j g h → H g → H h → H k →
      Box A g h a b → Box A k h a b → Link H A i j k h
  | right {g h k a b : V n} : Link H A i j g h → H g → H h → H k →
      Box A g h a b → Box A g k a b → Link H A i j g k

theorem Link.trans (u : Link H A g h i j) (v : Link H A i j k l) :
    Link H A g h k l := by
  induction v with
  | refl => exact u
  | left _ a b c d e ih => exact .left ih a b c d e
  | right _ a b c d e ih => exact .right ih a b c d e

theorem Link.symm (e : Link H A i j g h) : Link H A g h i j := by
  induction e with
  | refl => exact .refl
  | left _ a b c d e ih => exact (Link.left .refl c b a e d).trans ih
  | right _ a b c d e ih => exact (Link.right .refl a c b e d).trans ih

theorem Link.flip (e : Link H A i j g h) : Link H A j i h g := by
  induction e with
  | refl => exact .refl
  | left _ a b c d e ih => exact .right ih b a c d.flip e.flip
  | right _ a b c d e ih => exact .left ih b a c d.flip e.flip

theorem Link.apart (e : Link H A i j g h) (ap : Apart A i j) : Apart A g h := by
  cases e with
  | refl => exact ap
  | left _ _ _ _ _ w => exact w.apart
  | right _ _ _ _ _ w => exact w.apart

theorem Link.members (e : Link H A i j g h) (hi : H i) (hj : H j) : H g ∧ H h := by
  cases e with
  | refl => exact ⟨hi,hj⟩
  | left _ _ b c _ _ => exact ⟨c,b⟩
  | right _ a _ c _ _ => exact ⟨a,c⟩

theorem Link.transfer (e : Link H A i j g h) (ornt : Orientation H A R) (r : R i j) : R g h := by
  induction e with
  | refl => exact r
  | left _ _ b c d e ih => exact ornt.force ih c b d e
  | right _ a _ c d e ih => exact ornt.force ih a c d e

theorem Link.both (hi : H i) (hj : H j) (hg : H g) (hh : H h)
    (e : Box A i j a b) (f : Box A g h a b) : Link H A i j g h := by
  have z : Box A g j a b := ⟨f.1,f.2.1,e.2.2⟩
  exact .right (.left .refl hi hj hg e z) hg hj hh z f

/-- In a triangle of comparisons a change of one endpoint propagates
    to the third vertex unless one of its two comparisons was already linked. -/
theorem triangle_step (hi : H i) (hj : H j) (hg : H g) (hk : H k)
    (ap : Apart A i k) (n1 : ¬ Link H A i j i k) (n2 : ¬ Link H A i j k j)
    (w : Box A i j a b) (w' : Box A g j a b) : Link H A i k g k := by
  by_cases ka : A k a
  · have kb : A k b := by
      by_contra kb
      exact n2 (.left .refl hi hj hk w ⟨ka,kb,w.2.2⟩)
    obtain ⟨z,iz,kz⟩ := diff ap.1
    have jz : A j z := by
      by_contra jz
      exact n1 (.right .refl hi hj hk (a := z) (b := b)
        ⟨iz,w.2.1,w.2.2.1,jz⟩ ⟨iz,w.2.1,kb,kz⟩)
    have gz : A g z := by
      by_contra gz
      exact n2 (.left (.left .refl hi hj hg w w') hg hj hk (a := a) (b := z)
        ⟨w'.1,gz,jz,w.2.2.2⟩ ⟨ka,kz,jz,w.2.2.2⟩)
    exact .left .refl hi hk hg (a := z) (b := b)
      ⟨iz,w.2.1,kb,kz⟩ ⟨gz,w'.2.1,kb,kz⟩
  · have kb : ¬ A k b := fun kb => n1 (.right .refl hi hj hk w ⟨w.1,w.2.1,kb,ka⟩)
    obtain ⟨z,kz,iz⟩ := diff ap.2
    have jz : ¬ A j z := fun jz => n1 (.right .refl hi hj hk (a := a) (b := z)
      ⟨w.1,iz,jz,w.2.2.2⟩ ⟨w.1,iz,kz,ka⟩)
    have gz : ¬ A g z := fun gz => n2
      (.left (.left .refl hi hj hg w w') hg hj hk (a := z) (b := b)
        ⟨gz,w'.2.1,w.2.2.1,jz⟩ ⟨kz,kb,w.2.2.1,jz⟩)
    exact .left .refl hi hk hg (a := a) (b := z)
      ⟨w.1,iz,kz,ka⟩ ⟨w'.1,gz,kz,ka⟩

theorem triangle (_hi : H i) (_hj : H j) (hk : H k) (ik : Apart A i k) (kj : Apart A k j)
    (n1 : ¬ Link H A i j i k) (n2 : ¬ Link H A i j k j)
    (e : Link H A i j g h) : Link H A i k g k ∧ Link H A k j k h := by
  induction e with
  | refl => exact ⟨.refl,.refl⟩
  | @left u v w a b e hu hv hw f f' ih =>
    have n1' : ¬ Link H A u v u k := fun d => n1 ((e.trans d).trans ih.1.symm)
    have n2' : ¬ Link H A u v k v := fun d => n2 ((e.trans d).trans ih.2.symm)
    exact ⟨ih.1.trans (triangle_step hu hv hw hk (ih.1.apart ik) n1' n2' f f'), ih.2⟩
  | @right u v w a b e hu hv hw f f' ih =>
    have n1' : ¬ Link H A v u v k := fun d => n2 ((e.trans d.flip).trans ih.2.symm)
    have n2' : ¬ Link H A v u k u := fun d => n1 ((e.trans d.flip).trans ih.1.symm)
    exact ⟨ih.1, ih.2.trans
      (triangle_step hv hu hw hk (ih.2.apart kj).symm n1' n2' f.flip f'.flip).flip⟩

def Support (H : V n → Prop) (A : V n → V n → Prop) (i j k : V n) : Prop :=
  ∃ u, Link H A i j k u ∨ Link H A i j u k

theorem triangle_out (hi : H i) (hj : H j) (hk : H k) (ik : Apart A i k) (kj : Apart A k j)
    (n1 : ¬ Link H A i j i k) (n2 : ¬ Link H A i j k j) :
    ¬ Support H A i j k := by
  rintro ⟨u,e|e⟩
  · exact ((triangle hi hj hk ik kj n1 n2 e).1.apart ik).ne rfl
  · exact ((triangle hi hj hk ik kj n1 n2 e).2.apart kj).ne rfl

theorem supp_left : Support H A i j i := ⟨j,.inl .refl⟩
theorem supp_right : Support H A i j j := ⟨i,.inr .refl⟩

theorem Support.sub (wi : H i) (wj : H j) (ws : Support H A i j k) : H k := by
  obtain ⟨_,e|e⟩ := ws
  · exact (e.members wi wj).1
  · exact (e.members wi wj).2

theorem Support.partner (ap : Apart A i j) (ws : Support H A i j k) :
    ∃ g, Support H A i j g ∧ Apart A k g := by
  obtain ⟨g,e|e⟩ := ws
  · exact ⟨g, ⟨k,.inr e⟩,e.apart ap⟩
  · exact ⟨g, ⟨k,.inl e⟩,(e.apart ap).symm⟩

theorem outside_pair (hi : H i) (hj : H j) (hk : H k) (ns : ¬ Support H A i j k)
    (e : Link H A i j g h) (w : Box A g h a b) : A k a ↔ A k b := by
  obtain ⟨hg,hh⟩ := e.members hi hj
  exact ⟨fun ka => by
    by_contra kb
    exact ns ⟨h,.inl (.left e hg hh hk w ⟨ka,kb,w.2.2⟩)⟩, fun kb => by
    by_contra ka
    exact ns ⟨g,.inr (.right e hg hh hk w ⟨w.1,w.2.1,kb,ka⟩)⟩⟩

theorem outside_chain (hi : H i) (hj : H j) (hk : H k) (ns : ¬ Support H A i j k)
    (w : Box A i j x y) (e : Link H A i j g h) :
    ∀ a b, Box A g h a b → (A k a ↔ A k x) ∧ (A k b ↔ A k x) := by
  have via : ∀ {u v l m}, Link H A i j u v → Box A u v l m → (A k l ↔ A k x) →
      ∀ a b, Box A u v a b → (A k a ↔ A k x) ∧ (A k b ↔ A k x) := by
    intro u v l m edge box eq a b box'
    have mix : Box A u v l b := ⟨box.1,box'.2.1,box'.2.2.1,box.2.2.2⟩
    have bx := (outside_pair hi hj hk ns edge mix).symm.trans eq
    exact ⟨(outside_pair hi hj hk ns edge box').trans bx,bx⟩
  induction e with
  | refl => exact via .refl w Iff.rfl
  | left edge a b c d e ih =>
    exact via (.left edge a b c d e) e (ih _ _ d).1
  | right edge a b c d e ih =>
    exact via (.right edge a b c d e) e (ih _ _ d).1

theorem outside_var (hi : H i) (hj : H j) (hk : H k) (ns : ¬ Support H A i j k)
    (w : Box A i j x y) (va : Varies (Support H A i j) A a) : A k a ↔ A k x := by
  by_contra ne
  have same : ∀ {u v}, Link H A i j u v → (A u a ↔ A v a) := by
    intro u v e
    have chain := outside_chain hi hj hk ns w e
    have ap := e.apart w.apart
    constructor
    · intro ua
      by_contra va
      obtain ⟨b,vb,ub⟩ := diff ap.2
      exact ne (chain a b ⟨ua,ub,vb,va⟩).1
    · intro va
      by_contra ua
      obtain ⟨b,ub,vb⟩ := diff ap.1
      exact ne (chain b a ⟨ub,ua,va,vb⟩).2
  have conn : ∀ {u v}, Link H A i j u v → (A u a ↔ A i a) ∧ (A v a ↔ A i a) := by
    intro u v e
    induction e with
    | refl => exact ⟨Iff.rfl,(same .refl).symm⟩
    | left edge a b c d e ih =>
      exact ⟨(same (.left edge a b c d e)).trans ih.2, ih.2⟩
    | right edge a b c d e ih =>
      exact ⟨ih.1,(same (.right edge a b c d e)).symm.trans ih.1⟩
  have fix : ∀ g, Support H A i j g → (A g a ↔ A i a) := by
    rintro u ⟨v,e|e⟩
    · exact (conn e).1
    · exact (conn e).2
  obtain ⟨u,v,wu,wv,ua,va⟩ := va
  exact va ((fix v wv).mpr ((fix u wu).mp ua))

theorem classify_outside (partners : ∀ {i}, W i → ∃ j, W j ∧ Apart A i j)
    (const : ∀ {a b}, Varies W A a → Varies W A b → A k a → A k b) :
    (∀ i, W i → Dom A k i) ∨ (∀ i, W i → Dom A i k) ∨ (∀ i, W i → Apart A k i) := by
  by_cases all : ∃ i, W i ∧ Subrow A i k
  · obtain ⟨i,wi,ik⟩ := all
    obtain ⟨j,wj,ap⟩ := partners wi
    obtain ⟨a,ia,ja⟩ := diff ap.1
    have has : ∀ {b}, Varies W A b → A k b :=
      fun vb => const ⟨i,j,wi,wj,ia,ja⟩ vb (ik a ia)
    left
    intro u wu
    obtain ⟨v,wv,ap'⟩ := partners wu
    obtain ⟨b,vb,ub⟩ := diff ap'.2
    refine ⟨fun c uc => ?_, .inl (fun ku => ub (ku b (has ⟨v,u,wv,wu,vb,ub⟩)))⟩
    by_cases ic : A i c
    · exact ik c ic
    · exact has ⟨u,i,wu,wi,uc,ic⟩
  by_cases some : ∃ i, W i ∧ Subrow A k i
  · obtain ⟨i,wi,ki⟩ := some
    obtain ⟨j,wj,ap⟩ := partners wi
    obtain ⟨a,ja,ia⟩ := diff ap.2
    have lacks : ∀ {b}, Varies W A b → ¬ A k b :=
      fun vb kb => ia (ki a (const vb ⟨j,i,wj,wi,ja,ia⟩ kb))
    right; left
    intro u wu
    refine ⟨fun c kc => ?_, .inl (fun uk => all ⟨u,wu,uk⟩)⟩
    by_contra uc
    exact lacks ⟨i,u,wi,wu,ki c kc,uc⟩ kc
  exact .inr (.inr (fun i wi => ⟨fun ki => some ⟨i,wi,ki⟩, fun ik => all ⟨i,wi,ik⟩⟩))

theorem supp_rel (hi : H i) (hj : H j) (ap : Apart A i j)
    (hk : H k) (ns : ¬ Support H A i j k) :
    (∀ u, Support H A i j u → Dom A k u) ∨
    (∀ u, Support H A i j u → Dom A u k) ∨
    (∀ u, Support H A i j u → Apart A k u) := by
  obtain ⟨a,b,w⟩ := ap.box
  apply classify_outside (Support.partner ap)
  intro x y vx vy
  exact ((outside_var hi hj hk ns w vx).trans (outside_var hi hj hk ns w vy).symm).mp

theorem class_agree {T : V n → V n → Prop} (ornt : Orientation H A R)
    (ot : Orientation H A T) (e : R i j) (bad : ¬ T i j) (u : Link H A i j g h) :
    R g h ∧ ¬ T g h :=
  ⟨u.transfer ornt e, fun f => bad (u.symm.transfer ot f)⟩

theorem Support.swap (w : Support H A i j k) : Support H A j i k := by
  obtain ⟨u,e|e⟩ := w
  · exact ⟨u,.inr e.flip⟩
  · exact ⟨u,.inl e.flip⟩

theorem Support.transport (u : Link H A i j g h) (w : Support H A g h k) :
    Support H A i j k := by
  obtain ⟨v,x|x⟩ := w
  · exact ⟨v,.inl (u.trans x)⟩
  · exact ⟨v,.inr (u.trans x)⟩

theorem sides_link (hi : H i) (hj : H j) (hk : H k) (ij : Apart A i j)
    (ik : Apart A i k) (nlink : ¬ Link H A i j i k) : Apart A j k := by
  constructor
  · intro jk
    obtain ⟨x,ix,kx⟩ := diff ik.1
    obtain ⟨y,jy,iy⟩ := diff ij.2
    exact nlink (.right .refl hi hj hk (a := x) (b := y) ⟨ix,iy,jy,mt (jk x) kx⟩
      ⟨ix,iy,jk y jy,kx⟩)
  · intro kj
    obtain ⟨x,ix,jx⟩ := diff ij.1
    obtain ⟨y,ky,iy⟩ := diff ik.2
    exact nlink (.right .refl hi hj hk (a := x) (b := y) ⟨ix,iy,kj y ky,jx⟩
      ⟨ix,iy,ky,mt (kj x) jx⟩)

theorem touch (hi : H i) (hj : H j) (hk : H k) (ij : Apart A i j) (ik : Apart A i k)
    (sk : Support H A i j k) : Link H A i j i k ∨ Link H A i j k j := by
  by_cases n1 : Link H A i j i k
  · exact .inl n1
  · have jk := sides_link hi hj hk ij ik n1
    exact .inr (of_not_not fun n2 => triangle_out hi hj hk ik jk.symm n1 n2 sk)

theorem triangle_unique (hi : H i) (hj : H j) (hk : H k) (ij : Apart A i j)
    (ik : Apart A i k) (sk : Support H A i j k) (sj : Support H A i k j) :
    Link H A i j i k ∨ Link H A i j k i := by
  rcases touch hi hj hk ij ik sk with e | e
  · exact .inl e
  rcases touch hi hk hj ik ij sj with f | f
  · exact .inl f.symm
  · exact .inr (e.trans f.flip.symm)

def Spans (H : V n → Prop) (A : V n → V n → Prop) (i j : V n) : Prop :=
  ∀ k, H k → Support H A i j k

theorem spanning_unique (hi : H i) (hj : H j) (hg : H g) (hh : H h)
    (ij : Apart A i j) (gh : Apart A g h) (si : Spans H A i j) (sg : Spans H A g h) :
    Link H A i j g h ∨ Link H A i j h g := by
  obtain ⟨u,e|e⟩ := si g hg
  · have hu := (e.members hi hj).2
    rcases triangle_unique hg hu hh (e.apart ij) gh
      (Support.transport e.symm (si h hh)) (sg u hu) with f|f
    · exact .inl (e.trans f)
    · exact .inr (e.trans f)
  · have hu := (e.members hi hj).1
    rcases triangle_unique hg hu hh (e.apart ij).symm gh
      (Support.transport e.symm (si h hh)).swap (sg u hu) with f|f
    · exact .inr (e.trans f.flip)
    · exact .inl (e.trans f.flip)

variable {T : V n → V n → Prop}

def Anchored (H : V n → Prop) (A R T : V n → V n → Prop) : Prop :=
  ∀ i j, R i j → Spans H A i j → T i j

include o in
theorem reflect_choice (ot : Orientation H A T) :
    Anchored H A R T ∨ Anchored H A (fun i j => R j i) T := by
  by_cases yes : Anchored H A R T
  · exact .inl yes
  unfold Anchored at yes
  push Not at yes
  obtain ⟨i,j,r,sp,ne⟩ := yes
  right
  intro g h rev sg
  obtain ⟨hi,hj,ij⟩ := o.valid r
  obtain ⟨hh,hg,hg'⟩ := o.valid rev
  rcases spanning_unique hi hj hg hh ij hg'.symm sp sg with link | link
  · exact False.elim (o.asymm rev (link.transfer o r))
  · exact link.flip.transfer ot ((ot.total hi hj ij).resolve_left ne)

def Discrepancy (H : V n → Prop) (A R T : V n → V n → Prop)
    (i j : V n) (m : ℕ) : Prop :=
  R i j ∧ ¬ T i j ∧
    ∀ u v, Link H A i j u v → frontIndex H A R v < frontIndex H A R u + m

theorem minimal_span (bad : ∃ i j, R i j ∧ ¬ T i j) (H : V n → Prop) (A : V n → V n → Prop) :
    ∃ m i j, Discrepancy H A R T i j m ∧
      ∀ f, f < m → ∀ g h, ¬ Discrepancy H A R T g h f := by
  classical
  have e : ∃ m i j, Discrepancy H A R T i j m := by
    obtain ⟨i,j,r,nt⟩ := bad
    refine ⟨n+1,i,j,r,nt,fun g h _ => ?_⟩
    have le : frontIndex H A R h ≤ n := by
      unfold frontIndex
      exact (Finset.card_le_univ _).trans (by simp [V])
    omega
  obtain ⟨i,j,p⟩ := Nat.find_spec e
  exact ⟨_,i,j,p,fun f lt g h d => Nat.find_min e lt ⟨g,h,d⟩⟩

include o in
theorem no_split {m : ℕ} (ot : Orientation H A T) (dis : Discrepancy H A R T i j m)
    (minim : ∀ f, f < m → ∀ g h, ¬ Discrepancy H A R T g h f)
    (link : Link H A i j g h) (nk : ¬ Support H A i j k) (gk : R g k) (kh : R k h) : False := by
  obtain ⟨rg,nt⟩ := class_agree o ot dis.1 dis.2.1 link
  obtain ⟨hg,hk,agk⟩ := o.valid gk
  obtain ⟨_,hh,akh⟩ := o.valid kh
  have agh := (o.valid rg).2.2
  have l1 : ¬ Link H A g h g k := fun e => nk ⟨g,.inr (link.trans e)⟩
  have l2 : ¬ Link H A g h k h := fun e => nk ⟨h,.inl (link.trans e)⟩
  have pos : 0 < m := by
    have a := dis.2.2 g h link
    have b := o.index_lt hg hh (.inr rg)
    omega
  have tg : T g k := by
    by_contra n
    apply minim (m-1) (by omega) g k
    refine ⟨gk,n,?_⟩
    intro u v e
    have no : ¬ Link H A g k h k := fun f => o.asymm kh (f.transfer o gk)
    obtain ⟨uh,hv⟩ := triangle hg hk hh agh akh.symm (mt Link.symm l1) no e
    have a := dis.2.2 u h (link.trans uh)
    have b := o.index_lt (e.members hg hk).2 hh (.inr (hv.flip.transfer o kh))
    omega
  have th : T k h := by
    by_contra n
    apply minim (m-1) (by omega) k h
    refine ⟨kh,n,?_⟩
    intro u v e
    have no : ¬ Link H A k h k g := fun f => o.asymm gk (f.transfer o kh)
    obtain ⟨ug,gv⟩ := triangle hk hh hg agk.symm agh no (mt Link.symm l2) e
    have a := dis.2.2 g v (link.trans gv)
    have b := o.index_lt hg (e.members hk hh).1 (.inr (ug.flip.transfer o gk))
    omega
  exact nt (ot.trans tg th)

include o in
theorem minimal_block {m : ℕ} (ot : Orientation H A T) (dis : Discrepancy H A R T i j m)
    (minim : ∀ f, f < m → ∀ g h, ¬ Discrepancy H A R T g h f) :
    Block H A R (Support H A i j) := by
  obtain ⟨hi,hj,ap⟩ := o.valid dis.1
  refine ⟨fun w => Support.sub hi hj w, Support.partner ap, ?_,
    fun hg ng => supp_rel hi hj ap hg ng, ?_⟩
  · intro g a b hg ng va vb
    obtain ⟨x,y,w⟩ := ap.box
    exact ((outside_var hi hj hg ng w va).trans (outside_var hi hj hg ng w vb).symm).mp
  intro k u v hk nk wu wv
  have edge : ∀ {x y}, Link H A i j x y → (R k x ↔ R k y) := by
    intro x y e
    have xy := e.transfer o dis.1
    refine ⟨fun kx => o.trans kx xy,fun ky => ?_⟩
    have kxa : Apart A k x := by
      rcases supp_rel hi hj ap hk nk with sup | sub | inc
      · exact False.elim ((o.valid ky).2.2.2 (sup y ⟨x,.inr e⟩).1)
      · exact False.elim ((o.valid ky).2.2.1 (sub y ⟨x,.inr e⟩).1)
      · exact inc x ⟨y,.inl e⟩
    exact (o.total hk (o.valid xy).1 kxa).resolve_right fun xk =>
      no_split o ot dis minim e nk xk ky
  have conn : ∀ {x y}, Link H A i j x y → (R k i ↔ R k x) ∧ (R k i ↔ R k y) := by
    intro x y e
    induction e with
    | refl => exact ⟨Iff.rfl,edge .refl⟩
    | left e a b c d f ih => exact ⟨ih.2.trans (edge (.left e a b c d f)).symm, ih.2⟩
    | right e a b c d f ih => exact ⟨ih.1,ih.1.trans (edge (.right e a b c d f))⟩
  have same : ∀ {x}, Support H A i j x → (R k i ↔ R k x) := by
    rintro x ⟨y,e|e⟩
    · exact (conn e).1
    · exact (conn e).2
  exact (same wu).symm.trans (same wv)

theorem Fits.orientation (fits : Fits H A R)
    (valid : ∀ {g h}, R g h → H g ∧ H h ∧ Apart A g h)
    (asymm : ∀ {g h}, R g h → ¬ R h g)
    (total : ∀ {g h}, H g → H h → Apart A g h → R g h ∨ R h g) :
    Orientation H A R := by
  obtain ⟨t,s,p⟩ := fits
  have o := induced_orientation p.inj p.compatible
  have same : ∀ i j, Induced H A t s i j → R i j := by
    rintro i j ⟨hi,hj,ap,⟨lt,si⟩|⟨lt,sj⟩⟩
    · exact (p.known hi hj lt ap.2).mpr si
    · exact (total hi hj ap).resolve_right fun r => sj ((p.known hj hi lt ap.1).mp r)
  have eq : R = Induced H A t s := by
    funext i j
    refine propext ⟨fun r => ?_, same i j⟩
    obtain ⟨hi,hj,ap⟩ := valid r
    exact (o.total hi hj ap).resolve_right fun e => asymm r (same j i e)
  rwa [eq]

include o in
theorem merged_orientation (ot : Orientation H A T) (fits : Fits H A (Merge W R T)) :
    Orientation H A (Merge W R T) := by
  classical
  apply fits.orientation
  · intro g h e
    unfold Merge at e
    split at e
    · exact ot.valid e
    · exact o.valid e
  · intro g h e f
    by_cases w : W g ∧ W h
    · exact ot.asymm (by simpa [Merge, w.1, w.2] using e : T g h)
        (by simpa [Merge, w.1, w.2] using f)
    · exact o.asymm (by simpa [Merge, w] using e : R g h)
        (by simpa [Merge, mt And.symm w] using f)
  · intro g h hg hh ap
    by_cases w : W g ∧ W h
    · simpa [Merge,w.1,w.2] using ot.total hg hh ap
    · simpa [Merge,w,mt And.symm w] using o.total hg hh ap

noncomputable def errors (R T : V n → V n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : V n × V n => R e.1 e.2 ∧ ¬ T e.1 e.2).card

theorem errors_lt (wi : W i) (wj : W j) (r : R i j) (bad : ¬ T i j) :
    errors (Merge W R T) T < errors R T := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,bad⟩, ?_⟩
    intro e
    have z : Merge W R T i j := (Finset.mem_filter.mp e).2.1
    exact bad (by simpa only [Merge,if_pos (And.intro wi wj)] using z)
  · intro e he
    obtain ⟨u,r',ne⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨u,?_,ne⟩
    unfold Merge at r'
    split at r'
    · exact (ne r').elim
    · exact r'

theorem Anchored.merge (h : Anchored H A R T) : Anchored H A (Merge W R T) T := by
  intro i j e sp
  unfold Merge at e
  split at e
  · exact e
  · exact h i j e sp

noncomputable def countRows (H : V n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter H).card

theorem count_lt (sub : ∀ i, W i → H i) (proper : ¬ ∀ i, H i → W i) :
    countRows W < countRows H := by
  classical
  push Not at proper
  obtain ⟨j,hj,nj⟩ := proper
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨j,by simp [hj],by simp [nj]⟩
  · exact fun i he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i (Finset.mem_filter.mp he).2⟩

include o in
theorem anchored_change (ot : Orientation H A T)
    (smaller : ∀ W, countRows W < countRows H → ∀ R' T', Orientation W A R' →
      Orientation W A T' → Fits W A R' → Fits W A T')
    (anch : Anchored H A R T) (fits : Fits H A R) : Fits H A T := by
  classical
  induction e : errors R T using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases any : ∃ i j, R i j ∧ ¬ T i j
    · obtain ⟨m,i,j,dis,least⟩ := minimal_span any H A
      have block := minimal_block o ot dis least
      let W := Support H A i j
      have sub : ∀ i, W i → H i := fun _ a => block.sub a
      have proper : ¬ Spans H A i j := fun sp => dis.2.1 (anch i j dis.1 sp)
      have lt : countRows W < countRows H := count_lt sub proper
      obtain ⟨t,s,p⟩ := fits
      have inside := smaller W lt _ _ (o.restrict sub) (ot.restrict sub)
        ⟨_,_,(p.restrict sub).congr (fun a b wa wb =>
          ⟨fun v => ⟨wa,wb,v⟩,fun v => v.2.2⟩)⟩
      obtain ⟨t',s',p'⟩ := inside
      have fits' : Fits W A T :=
        ⟨_,_,p'.congr (fun a b wa wb => ⟨fun v => v.2.2,fun v => ⟨wa,wb,v⟩⟩)⟩
      have newFits : Fits H A (Merge W R T) :=
        replace_inside block p o ot ⟨i,supp_left⟩ fits'
      have lt' : errors (Merge W R T) T < n := by
        rw [← e]
        exact errors_lt supp_left supp_right dis.1 dis.2.1
      exact ih _ lt' (merged_orientation o ot newFits) anch.merge newFits rfl
    · have eq : R = T := by
        funext i j
        refine propext ⟨fun r => of_not_not (fun b => any ⟨i,j,r,b⟩), fun v => ?_⟩
        obtain ⟨hi,hj,ap⟩ := ot.valid v
        exact (o.total hi hj ap).resolve_right (fun r => any ⟨j,i,r,ot.asymm v⟩)
      exact eq ▸ fits

theorem change_orientation (ornt : Orientation H A R) (ot : Orientation H A T)
    (fits : Fits H A R) : Fits H A T := by
  induction e : countRows H using Nat.strong_induction_on generalizing H R T with
  | h m ih =>
    have sub : ∀ W, countRows W < countRows H → ∀ R' T', Orientation W A R' →
        Orientation W A T' → Fits W A R' → Fits W A T' := by
      intro W lt R' T' r u f
      exact ih _ (lt.trans_eq e) r u f rfl
    rcases reflect_choice ornt ot with same | rev
    · exact anchored_change ornt ot sub same fits
    · obtain ⟨t,s,p⟩ := fits
      exact anchored_change ornt.flip ot sub rev ⟨_,_,p.flip ornt⟩

theorem traversal_invariant (ornt : Orientation H A R) (ot : Orientation H A T) :
    Traversal H A R ↔ Traversal H A T := by
  rw [traversal_iff ornt, traversal_iff ot, path_iff, path_iff]
  exact ⟨change_orientation ornt ot, change_orientation ot ornt⟩

end

section
variable {P C D : V n → V n → Prop} {l : V n}

/-- A relation closed under the forced comparisons, with an acyclic extension. -/
structure Growing (H : V n → Prop) (A P : V n → V n → Prop) : Prop where
  valid : ∀ {i j}, P i j → H i ∧ H j ∧ Apart A i j
  close : ∀ {i j g h}, P i j → Link H A i j g h → P g h
  acyclic : ∃ D : V n → V n → Prop, (∀ i, ¬ D i i) ∧
    (∀ {i j k}, D i j → D j k → D i k) ∧ ∀ {i j}, P i j → D i j

def Chain (P : V n → V n → Prop) : Prop := ∀ {g h k}, P g h → P h k → P g k

def Free (H : V n → Prop) (A P : V n → V n → Prop) (i j : V n) : Prop :=
  H i ∧ H j ∧ Apart A i j ∧ ¬ P i j ∧ ¬ P j i

variable (grow : Growing H A P)

theorem Growing.asymm (z : Growing H A P) (e : P i j) (f : P j i) : False := by
  obtain ⟨_,irr,tr,inc⟩ := z.acyclic
  exact irr i (tr (inc e) (inc f))

theorem Growing.ends (z : Growing H A P) (x : P i j) (y : P j k) : Apart A i k := by
  obtain ⟨hi,hj,ap⟩ := z.valid x
  obtain ⟨_,hk,ak⟩ := z.valid y
  exact sides_link hj hi hk ap.symm ak fun e => z.asymm y (z.close x e.flip)

def Square (P : V n → V n → Prop) (i j : V n) : Prop :=
  P i j ∨ ∃ k, P i k ∧ P k j

theorem Growing.square (z : Growing H A P) : Growing H A (Square P) where
  valid := by
    rintro i j (e|⟨k,x,y⟩)
    · exact z.valid e
    · exact ⟨(z.valid x).1,(z.valid y).2.1,z.ends x y⟩
  close := by
    rintro i j g h (e|⟨k,x,y⟩) lnk
    · exact .inl (z.close e lnk)
    by_cases e : P i j
    · exact .inl (z.close e lnk)
    obtain ⟨hi,hk,ap⟩ := z.valid x
    obtain ⟨_,hj,ak⟩ := z.valid y
    obtain ⟨u,v⟩ := triangle hi hj hk ap ak
      (fun q => e (z.close x q.symm)) (fun q => e (z.close y q.symm)) lnk
    exact .inr ⟨k,z.close x u,z.close y v⟩
  acyclic := by
    obtain ⟨D,irr,tr,inc⟩ := z.acyclic
    refine ⟨D,irr,tr,?_⟩
    rintro i j (e|⟨k,x,y⟩)
    · exact inc e
    · exact tr (inc x) (inc y)

/- One implication class has no backwards edges if any orientation exists. -/
include o in
theorem link_irrev (hi : H i) (hj : H j) (ij : Apart A i j) : ¬ Link H A i j j i := by
  intro e
  rcases o.total hi hj ij with r|r
  · exact o.asymm r (e.transfer o r)
  · exact o.asymm r (e.flip.transfer o r)

include o in
theorem link_chain (hi : H i) (hj : H j) (ij : Apart A i j) : Chain (Link H A i j) := by
  intro g h k gh hk
  have uv := gh.symm.trans hk
  obtain ⟨hg,hh⟩ := gh.members hi hj
  have hK := (hk.members hi hj).2
  have ap := gh.apart ij
  have gp : Apart A g k := by
    apply sides_link hh hg hK ap.symm (hk.apart ij)
    intro lnk
    exact link_irrev o hh hg ap.symm (lnk.trans uv.symm)
  have sk : Support H A g h k := ⟨h,.inr uv⟩
  have e := touch hg hh hK ap gp sk
  exact gh.trans (e.resolve_right fun e' =>
    link_irrev o hh hK (hk.apart ij) (uv.symm.trans e'))

def Bridge (P C : V n → V n → Prop) (i j : V n) : Prop :=
  P i j ∨ ∃ u v, (i = u ∨ P i u) ∧ C u v ∧ (v = j ∨ P v j)

theorem bridge_chain (cp : Chain P) (cc : Chain C)
    (cpc : ∀ {a b c d}, C a b → P b c → C c d → C a d) :
    Chain (Bridge P C) := by
  rintro i j k (e|⟨a,b,ia,ab,bj⟩) (f|⟨c,d,jc,cd,dk⟩)
  · exact .inl (cp e f)
  · refine .inr ⟨c,d,.inr ?_,cd,dk⟩
    rcases jc with rfl | l
    · exact e
    · exact cp e l
  · refine .inr ⟨a,b,ia,ab,.inr ?_⟩
    rcases bj with rfl | l
    · exact f
    · exact cp l f
  · refine .inr ⟨a,d,ia,?_,dk⟩
    rcases bj with rfl | l <;> rcases jc with rfl | m
    · exact cc ab cd
    · exact cpc ab m cd
    · exact cpc ab l cd
    · exact cpc ab (cp l m) cd

include grow in
theorem linked_free (f : Free H A P i j) (e : Link H A i j g h) :
    Free H A P g h := by
  obtain ⟨hi,hj,ap,n1,n2⟩ := f
  obtain ⟨hg,hh⟩ := e.members hi hj
  exact ⟨hg,hh,e.apart ap,fun v => n1 (grow.close v e.symm),
    fun v => n2 (grow.close v e.flip.symm)⟩

include o grow in
theorem add_class (tr : Chain P) (f : Free H A P i j) :
    Growing H A (fun g h => P g h ∨ Link H A i j g h) := by
  have hi := f.1
  have hj := f.2.1
  have ap := f.2.2.1
  have cc : Chain (Link H A i j) := link_chain o hi hj ap
  have cpc : ∀ {a b c d}, Link H A i j a b → P b c → Link H A i j c d → Link H A i j a d := by
    intro a b c d ab bc cd
    obtain ⟨ha,hb,ap',_,_⟩ := linked_free grow f ab
    obtain ⟨_,hc,apc⟩ := grow.valid bc
    have no : ¬ Link H A a b c b := fun lnk => (linked_free grow f (ab.trans lnk)).2.2.2.2 bc
    have ac := sides_link hb ha hc ap'.symm apc (fun e => no e.flip)
    have sc : Support H A a b c := ⟨d,.inl (ab.symm.trans cd)⟩
    exact cc (ab.trans ((touch ha hb hc ap' ac sc).resolve_right no)) cd
  refine ⟨?_,?_,Bridge P (Link H A i j),?_,bridge_chain (P := P) (C := Link H A i j) tr cc cpc,?_⟩
  · rintro a b (r|l)
    · exact grow.valid r
    · exact ⟨(l.members hi hj).1,(l.members hi hj).2,l.apart ap⟩
  · rintro a b c d (r|l) z
    · exact .inl (grow.close r z)
    · exact .inr (l.trans z)
  · rintro a (r|⟨b,c,ab,link,ca⟩)
    · exact grow.asymm r r
    have f' := linked_free grow f link
    rcases ab with rfl | ab <;> rcases ca with rfl | ca
    · exact f'.2.2.1.ne rfl
    · exact f'.2.2.2.2 ca
    · exact f'.2.2.2.2 ab
    · exact f'.2.2.2.2 (tr ca ab)
  · rintro a b (r|l)
    · exact .inl r
    · exact .inr ⟨a,b,.inl rfl,l,.inl rfl⟩

def First (H : V n → Prop) (A P : V n → V n → Prop) (i j : V n) : Prop :=
  Free H A P i j ∧ ∀ u v, Free H A P u v → i ≤ u ∧ (i = u → j ≤ v)

theorem first_exists (any : ∃ i j, Free H A P i j) : ∃ i j, First H A P i j := by
  classical
  let U := Finset.univ.filter fun i => ∃ j, Free H A P i j
  obtain ⟨a,b,ab⟩ := any
  have hu : U.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,ab⟩⟩
  let i := U.min' hu
  obtain ⟨c,hc⟩ := (Finset.mem_filter.mp (U.min'_mem hu)).2
  let D := Finset.univ.filter (Free H A P i)
  have hd : D.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  refine ⟨i,D.min' hd,(Finset.mem_filter.mp (D.min'_mem hd)).2,fun u v uv =>
    ⟨U.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,uv⟩),?_⟩⟩
  rintro rfl
  exact D.min'_le v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,uv⟩)

theorem First.unique (f : First H A P i j) (f' : First H A P g h) : i = g ∧ j = h := by
  obtain ⟨a,b⟩ := f.2 g h f'.1
  obtain ⟨u,v⟩ := f'.2 i j f.1
  have e := le_antisymm a u
  exact ⟨e,le_antisymm (b e) (v e.symm)⟩

/-- Close two-hop paths before orienting the first remaining pair. -/
def Advance (H : V n → Prop) (A P : V n → V n → Prop) (g h : V n) : Prop :=
  Square P g h ∨ (Chain P ∧ ∃ i j, First H A P i j ∧ Link H A i j g h)

include o grow in
theorem advance_grows : Growing H A (Advance H A P) := by
  by_cases ch : Chain P
  · by_cases any : ∃ i j, Free H A P i j
    · obtain ⟨i,j,f⟩ := first_exists any
      have eq : Advance H A P = fun g h => P g h ∨ Link H A i j g h := by
        funext g h
        apply propext
        constructor
        · rintro ((v|⟨_,x,y⟩)|⟨_,a,b,f',l⟩)
          · exact .inl v
          · exact .inl (ch x y)
          · obtain ⟨rfl,rfl⟩ := f.unique f'
            exact .inr l
        · rintro (v|l)
          · exact .inl (.inl v)
          · exact .inr ⟨ch,i,j,f,l⟩
      rw [eq]
      exact add_class o grow ch f.1
    · have eq : Advance H A P = Square P := by
        funext g h
        exact propext ⟨fun r => r.resolve_right (fun ⟨_,i,j,f,_⟩ => any ⟨i,j,f.1⟩), Or.inl⟩
      rw [eq]
      exact grow.square
  · have eq : Advance H A P = Square P := by
      funext g h
      exact propext ⟨fun r => r.resolve_right (fun h => ch h.1), Or.inl⟩
    rw [eq]
    exact grow.square

def EmptyRel {n : ℕ} (_ _ : V n) : Prop := False

theorem empty_grows : Growing H A EmptyRel := by
  refine ⟨fun h => h.elim, fun h => h.elim, EmptyRel, ?_, ?_, ?_⟩
  · exact fun _ h => h
  · exact fun h => h.elim
  · exact fun h => h

include grow in
theorem advance_fixed (fixed : ∀ i j, Advance H A P i j → P i j) : Orientation H A P := by
  have ch : Chain P := fun {i j k} x y => fixed i k (.inl (.inr ⟨j,x,y⟩))
  refine ⟨grow.valid,grow.asymm,?_,ch,?_⟩
  · intro i j hi hj ap
    by_contra! bad
    obtain ⟨a,b,f⟩ := first_exists (H := H) (A := A) (P := P) ⟨i,j,hi,hj,ap,bad⟩
    exact f.1.2.2.2.1 (fixed a b (.inr ⟨ch,a,b,f,.refl⟩))
  · intro i j g h a b r hg hh p q
    exact grow.close r (Link.both (grow.valid r).1 (grow.valid r).2.1 hg hh p q)

theorem advance_mono (H : V n → Prop) (A : V n → V n → Prop) (e : P i j) :
    Advance H A P i j := .inl (.inl e)

def Greedy (H : V n → Prop) (A : V n → V n → Prop) : V n → V n → Prop :=
  (Advance H A)^[n*n] EmptyRel

noncomputable def sizeRel (P : V n → V n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : V n × V n => P e.1 e.2).card

include o in
theorem greedy_orientation : Orientation H A (Greedy H A) := by
  classical
  let B (r : ℕ) := (Advance H A)^[r] EmptyRel
  have succ (r : ℕ) : B (r+1) = Advance H A (B r) := Function.iterate_succ_apply' _ _ _
  have growB (r : ℕ) : Growing H A (B r) := by
    induction r with
    | zero => exact empty_grows
    | succ r ih => rw [succ]; exact advance_grows o ih
  have progressAux (r : ℕ) : B (r+1) = B r ∨ r+1 ≤ sizeRel (B (r+1)) := by
    induction r with
    | zero =>
      by_cases eq : B 1 = B 0
      · exact .inl eq
      right
      have ne : ∃ i j, B 1 i j := by
        by_contra! no
        exact eq (funext fun i => funext fun j => propext ⟨no i j,False.elim⟩)
      obtain ⟨i,j,e⟩ := ne
      exact Finset.card_pos.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    | succ r ih =>
      rcases ih with eq | bound
      · exact .inl ((succ (r+1)).trans ((congrArg (Advance H A) eq).trans (succ r).symm))
      by_cases eq : B (r+1+1) = B (r+1)
      · exact .inl eq
      right
      have inc : ∀ i j, B (r+1) i j → B (r+1+1) i j := by
        rw [succ (r+1)]
        exact fun _ _ e => advance_mono H A e
      have lt : sizeRel (B (r+1)) < sizeRel (B (r+1+1)) := by
        apply Finset.card_lt_card
        constructor
        · exact fun i h => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,inc i.1 i.2 (Finset.mem_filter.mp h).2⟩
        · intro rev
          apply eq
          funext i j
          exact propext ⟨fun e => (Finset.mem_filter.mp
            (rev (show (i,j) ∈ _ from Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))).2, inc i j⟩
      exact Nat.succ_le_of_lt (bound.trans_lt lt)
  apply advance_fixed (growB (n*n))
  rcases progressAux (n*n) with eq | too
  · rw [succ] at eq
    rw [eq]
    exact fun _ _ h => h
  · have le : sizeRel (B (n*n+1)) ≤ n*n := by
      unfold sizeRel
      exact (Finset.card_le_univ _).trans (by simp [V])
    omega

end

section
variable {G : SimpleGraph (V n)} {x y z l m : V n}

def Connected (G : SimpleGraph (V n)) (i j : V n) :=
  Relation.ReflTransGen G.Adj i j

theorem Connected.self (G : SimpleGraph (V n)) (i : V n) : Connected G i i := .refl

theorem Connected.chain (e : Connected G i j) (f : Connected G j k) : Connected G i k :=
  Relation.ReflTransGen.trans e f

theorem Connected.add (e : Connected G i j) (f : G.Adj j k) : Connected G i k :=
  Relation.ReflTransGen.tail e f

theorem Connected.back (e : Connected G i j) : Connected G j i := by
  unfold Connected at *
  induction e with
  | refl => exact .refl
  | tail _ edge ih => exact .head edge.symm ih

theorem Connected.two (e : Connected G i j) (f : G.Adj j a) (d : G.Adj k a) :
    Connected G i k := (e.add f).add d.symm

def EvenPath (G : SimpleGraph (V n)) (i j : V n) : Prop :=
  Relation.ReflTransGen (fun u v => ∃ k, G.Adj u k ∧ G.Adj k v) i j

theorem even_color (hb : Bipart G H) (e : Connected G i j) :
    EvenPath G i j ↔ (H i ↔ H j) := by
  constructor
  · intro p
    clear e
    induction p with
    | refl => exact Iff.rfl
    | tail _ step ih =>
      obtain ⟨k,a,b⟩ := step
      exact ih.trans ((hb _ _ a).trans ((hb _ _ b).not.trans not_not))
  · have aux : ∀ u, Connected G i u →
        ((H i ↔ H u) → EvenPath G i u) ∧
        (¬ (H i ↔ H u) → ∃ v, EvenPath G i v ∧ G.Adj v u) := by
      intro u path
      induction path with
      | refl => exact ⟨fun _ => .refl,fun ne => (ne Iff.rfl).elim⟩
      | @tail x y _ xy ih =>
        have q := hb x y xy
        constructor
        · intro p
          obtain ⟨v,ev,vx⟩ := ih.2 (by tauto)
          exact Relation.ReflTransGen.tail ev ⟨x,vx,xy⟩
        · exact fun ne => ⟨x,ih.1 (by tauto),xy⟩
    exact (aux j e).1

def LocalRows (G : SimpleGraph (V n)) (r : V n) (b : Bool) (v : V n) : Prop :=
  Connected G r v ∧ (EvenPath G r v ↔ b = true)

def BOn (G : SimpleGraph (V n)) (U H : V n → Prop) : Prop :=
  ∀ i j, U i → G.Adj i j → (H i ↔ ¬ H j)

theorem local_eq (hb : Bipart G H) (r : V n) :
    ∃ b, LocalRows G r b = (fun v => Connected G r v ∧ H v) := by
  classical
  refine ⟨decide (H r),?_⟩
  funext v
  apply propext
  refine and_congr_right fun h => ?_
  rw [even_color hb h, decide_eq_true_iff]
  tauto

def TestRows (H : V n → Prop) (A : V n → V n → Prop) : Prop :=
  Orientation H A (Greedy H A) ∧ Traversal H A (Greedy H A)

theorem testRows_iff :
    TestRows H A ↔ ∃ R, Orientation H A R ∧ Fits H A R := by
  constructor
  · rintro ⟨o, tr⟩
    exact ⟨_,o,path_iff.mp ((traversal_iff o).mp tr)⟩
  · rintro ⟨R,o,f⟩
    have og := greedy_orientation o
    exact ⟨og, (traversal_iff og).mpr (path_iff.mpr (change_orientation o og f))⟩

def TestAt (G : SimpleGraph (V n)) (z r : V n) : Prop :=
  ∃ b : Bool, BOn G (Connected G r) (LocalRows G r b) ∧
    TestRows (LocalRows G r b) G.Adj ∧
    (Connected G z r ∨ ¬ Six (LocalRows G r b) G.Adj)

def TestGraph (G : SimpleGraph (V n)) : Prop :=
  (∀ _ : V n, False) ∨ ∃ z, ∀ r, TestAt G z r

theorem six_conflict {U : V n → Prop} (p : Plan H A R t s)
    (sub : ∀ i, U i → H i)
    (same : ∀ i j a, U i → U j → A i a → A j a → (s i ↔ s j)) :
    ¬ Six U A := by
  have bad : ∀ i j k, U i → U j → U k → t i ≤ t k → t j ≤ t k →
      (∃ a, A i a ∧ A k a ∧ ¬ A j a) →
      (∃ b, A i b ∧ A j b ∧ ¬ A k b) →
      (∃ c, A j c ∧ A k c ∧ ¬ A i c) → False := by
    rintro i j k wi wj wk ti tj ⟨a,ia,ka,ja⟩ ⟨b,ib,jb,_⟩ ⟨c,jc,kc,ic⟩
    have hi := sub i wi
    have hj := sub j wj
    have hk := sub k wk
    have box : Box A i j a c := ⟨ia,ic,jc,ja⟩
    rcases (show t i ≠ t j from fun he => box.apart.ne (p.inj i hi j hj he)).lt_or_gt with lt | lt
    · exact p.same hi hj hk lt tj box ka (same i j b wi wj ib jb)
    · exact p.same hj hi hk lt ti box.flip kc (same j i b wj wi jb ib)
  rintro ⟨i,j,k,wi,wj,wk,x,y,z⟩
  have swap : ∀ a b c, (∃ u, A a u ∧ A b u ∧ ¬ A c u) →
      ∃ u, A b u ∧ A a u ∧ ¬ A c u := by
    rintro _ _ _ ⟨u,hu,hu',nu⟩
    exact ⟨u,hu',hu,nu⟩
  rcases le_total (t i) (t j) with a | a
  · rcases le_total (t j) (t k) with b | b
    · exact bad i j k wi wj wk (a.trans b) b x y z
    · exact bad i k j wi wk wj a b y x (swap _ _ _ z)
  · rcases le_total (t i) (t k) with b | b
    · exact bad i j k wi wj wk b (a.trans b) x y z
    · exact bad j k i wj wk wi a b (swap _ _ _ y) z (swap _ _ _ x)

theorem choose_exception (G : SimpleGraph (V n)) (p : Plan H G.Adj R t s) (z₀ : V n) :
    ∃ z, ∀ r, Connected G z r ∨ ¬ Six (fun v => Connected G r v ∧ H v) G.Adj := by
  let U (i : V n) := H i ∧ ∃ v, G.Adj i v
  by_cases any : ∃ i, U i
  · obtain ⟨z,last⟩ := last_exists t any
    obtain ⟨hz,b,zb⟩ := last.mem
    refine ⟨z,fun r => or_iff_not_imp_left.mpr (fun nr => ?_)⟩
    apply six_conflict p (fun _ h => h.2)
    rintro i j a ⟨ri,hi⟩ ⟨rj,hj⟩ ia ja
    exact p.overlap hi hj hz (last.last ⟨hi,a,ia⟩) (last.last ⟨hj,a,ja⟩)
      ia (fun ib => nr (ri.two ib zb).back) ja (fun jb => nr (rj.two jb zb).back) zb
  · refine ⟨z₀,fun r => .inr ?_⟩
    rintro ⟨i,_,_,⟨_,hi⟩,_,_,⟨a,ia,_⟩,_⟩
    exact any ⟨i,hi,a,ia⟩

theorem testGraph_of_three (hd : ThreeDirectional G) : TestGraph G := by
  obtain ⟨H,R,hb,o,tr⟩ := (three_iff_traversal G).mp hd
  obtain ⟨t,s,p⟩ := path_iff.mp ((traversal_iff o).mp tr)
  by_cases emp : ∀ _ : V n, False
  · exact .inl emp
  push Not at emp
  obtain ⟨r₀,_⟩ := emp
  obtain ⟨z,hz⟩ := choose_exception G p r₀
  refine .inr ⟨z,fun r => ?_⟩
  obtain ⟨b,eq⟩ := local_eq hb r
  refine ⟨b,?_⟩
  rw [eq]
  refine ⟨?_,testRows_iff.mpr ?_,hz r⟩
  · intro i j ri e
    simp only [ri,ri.add e,true_and]
    exact hb _ _ e
  · let W (i : V n) := Connected G r i ∧ H i
    have sub : ∀ i, W i → H i := fun _ h => h.2
    exact ⟨_,o.restrict sub,_,_,(p.restrict sub).congr (fun _ _ wi wj =>
      ⟨fun v => ⟨wi,wj,v⟩, fun v => v.2.2⟩)⟩

theorem combine_compatible {U : V n → Prop} {t' : V n → ℕ}
    (left : Compatible H A t (fun _ => True)) (right : Compatible U A t' s)
    (dis : ∀ i, H i → ¬ U i)
    (sep : ∀ i j a, H i → U j → A i a → ¬ A j a) :
    ∃ t s, Compatible (fun i => H i ∨ U i) A t s := by
  classical
  let m := Finset.univ.sup t + 1
  let time (i : V n) := if H i then t i else m + t' i
  let sign (i : V n) := if H i then True else s i
  have bound (i : V n) : t i < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_univ i))
  have uh : ∀ i, U i → ¬ H i := fun i ui hi => dis i hi ui
  have high (i j : V n) (hi : H i) (uj : U j) : time i < time j := by
    simp only [time, if_pos hi, if_neg (uh j uj)]
    exact (bound i).trans_le (Nat.le_add_right _ _)
  have recover (h a : V n) (hu : U h)
      (e : Active (fun i => H i ∨ U i) A time h a) : Active U A t' h a := by
    obtain ⟨k,hk|uk,le,ka⟩ := e
    · exact False.elim ((high k h hk hu).not_ge le)
    · exact ⟨k,uk,by simpa [time,uh h hu,uh k uk] using le,ka⟩
  refine ⟨time,sign,?_⟩
  rintro g (hg|ug) h (hh|uh') le a b ga gb
  · have le' : t g ≤ t h := by simpa [time,hg,hh] using le
    constructor
    · rintro _ ha hb ⟨k,hk|uk,le'',ka⟩
      · exact (left g hg h hh le' a b ga gb).1 Iff.rfl ha hb
          ⟨k,hk,by simpa [time,hh,hk] using le'',ka⟩
      · exact sep g k a hg uk ga ka
    · exact fun ne => (ne (by simp [sign,hg,hh])).elim
  · constructor
    · rintro _ _ _ ⟨k,hk|uk,le',ka⟩
      · exact (high k h hk uh').not_ge le'
      · exact sep g k a hg uk ga ka
    · exact fun _ ha => (sep g h a hg uh' ga ha).elim
  · exact False.elim ((high h g hh ug).not_ge le)
  · have le' : t' g ≤ t' h := by simpa [time,uh g ug,uh h uh'] using le
    obtain ⟨hs,ho⟩ := right g ug h uh' le' a b ga gb
    simp only [sign,if_neg (uh g ug),if_neg (uh h uh')]
    exact ⟨fun e na hb act => hs e na hb (recover h a uh' act),
      fun e ha nb act => ho e ha nb (recover h b uh' act)⟩

def Covers (G : SimpleGraph (V n)) (U : V n → Prop) : Prop :=
  ∃ H t s, (∀ i, H i → U i) ∧ BOn G U H ∧ Compatible H G.Adj t s

theorem join_covers {U : V n → Prop} {B : V n → Prop}
    (sub : ∀ i, Connected G r i → U i)
    (rows : ∀ i, B i → Connected G r i)
    (hb : BOn G (Connected G r) B) (ok : Compatible B G.Adj t (fun _ => True))
    (rest : Covers G (fun i => U i ∧ ¬ Connected G r i)) : Covers G U := by
  obtain ⟨H,t',s',sh,bh,comp⟩ := rest
  have dis : ∀ i, B i → ¬ H i := fun i bi hi => (sh i hi).2 (rows i bi)
  have sep : ∀ i j a, B i → H j → G.Adj i a → ¬ G.Adj j a :=
    fun i j _ bi hj ia ja => (sh j hj).2 ((rows i bi).two ia ja)
  obtain ⟨tt,ss,cs⟩ := combine_compatible ok comp dis sep
  refine ⟨_,tt,ss,?_,?_,cs⟩
  · exact fun i e => e.elim (fun b => sub i (rows i b)) (fun h => (sh i h).1)
  · intro i j ui e
    by_cases ri : Connected G r i
    · have ni : ¬ H i := fun hi => (sh i hi).2 ri
      have nj : ¬ H j := fun hj => (sh j hj).2 (ri.add e)
      simpa [ni,nj] using hb i j ri e
    · have ni : ¬ B i := fun bi => ri (rows i bi)
      have nj : ¬ B j := fun bj => ri ((rows j bj).add e.symm)
      simpa [ni,nj] using bh i j ⟨ui,ri⟩ e

theorem covers_of_tests (tests : ∀ r, TestAt G z r)
    (U : V n → Prop) (uz : U z) (cl : ∀ i j, U i → Connected G i j → U j) :
    Covers G U := by
  induction e : countRows U using Nat.strong_induction_on generalizing U with
  | h m ih =>
    by_cases any : ∃ r, U r ∧ ¬ Connected G z r
    · obtain ⟨r,ur,nr⟩ := any
      let D (i : V n) := U i ∧ ¬ Connected G r i
      have dz : D z := ⟨uz,fun rz => nr rz.back⟩
      have dl : ∀ i j, D i → Connected G i j → D j := by
        rintro i j ⟨ui,ni⟩ ij
        exact ⟨cl i j ui ij,fun rj => ni (rj.chain ij.back)⟩
      have lt : countRows D < m := by
        rw [← e]
        exact count_lt (fun i h => h.1) (fun a => (a r ur).2 (Connected.self G r))
      have rest := ih _ lt D dz dl rfl
      obtain ⟨b,bip,test,d⟩ := tests r
      exact join_covers (fun i ri => cl r i ur ri) (fun _ h => h.1) bip
        (test.1.single_side (d.resolve_left nr)).compatible rest
    · have eq : U = Connected G z := by
        funext i
        exact propext ⟨fun ui => of_not_not fun ne => any ⟨i,ui,ne⟩, cl z i uz⟩
      rw [eq]
      obtain ⟨b,bip,test,_⟩ := tests z
      obtain ⟨R,_,t,s,p⟩ := testRows_iff.mp test
      exact ⟨_,t,s,fun _ h => h.1,bip,p.compatible⟩

theorem three_iff_test (G : SimpleGraph (V n)) : ThreeDirectional G ↔ TestGraph G := by
  refine ⟨testGraph_of_three,?_⟩
  rintro (emp|⟨z,tests⟩)
  · exact ⟨fun _ => 0,fun _ => 0,fun _ => .up,fun {i} => (emp i).elim,
      fun {i} => (emp i).elim,fun i => (emp i).elim⟩
  · obtain ⟨H,t,s,_,bip,c⟩ := covers_of_tests tests (fun _ => True) trivial
      (fun _ _ _ _ => trivial)
    obtain ⟨x,y,hx,hy,hc⟩ := compatible_cross H t s G c
    exact draw_of_cross H s (fun i j h => bip i j trivial h) hx hy hc

theorem recognition_test (input : List Bool) :
    Recognition input ↔ ∃ n, ∃ h : h3_WellFormed input n, TestGraph (h3_decode input n h) := by
  simp only [h3_recognition_iff, three_iff_test]
end

end RayOrder

namespace RayMachine

noncomputable section
open Turing
open scoped Classical

abbrev Bits := List Bool
abbrev Mem := ℕ → Bits

def write (S : Mem) (i : ℕ) (v : Bits) : Mem := Function.update S i v

@[simp] theorem get_write (S : Mem) (i : ℕ) (v : Bits) : write S i v i = v := by
  simp [write]

theorem get_other {i j : ℕ} (ne : j ≠ i) (S : Mem) (v : Bits) :
    write S i v j = S j := by simp [write,ne]

@[simp] theorem overwrite (S : Mem) (i : ℕ) (v w : Bits) :
    write (write S i v) i w = write S i w := by simp [write]

@[simp] theorem write_self (S : Mem) (i : ℕ) :
    write S i (S i) = S := by simp [write]

theorem exchange (S : Mem) {i j : ℕ} (v w : Bits) (ne : i ≠ j) :
    write (write S i v) j w = write (write S j w) i v := by
  funext k
  by_cases h : k = i
  · subst k
    simp [get_other ne]
  · simp [write,Function.update_apply,h]

inductive Code where
  | skip
  | push (i : ℕ) (b : Bool)
  | pop (i : ℕ)
  | seq (p q : Code)
  | cond (i : ℕ) (f : Option Bool → Bool) (p q : Code)
  | loop (i : ℕ) (p : Code)

open Code

/-- A bound counting a control transition for every primitive and loop test. -/
inductive Run : Code → Mem → Mem → ℕ → Prop
  | skip {S} : Run .skip S S 1
  | push {S i b} : Run (.push i b) S (write S i (b :: S i)) 1
  | pop {S i} : Run (.pop i) S (write S i (S i).tail) 1
  | seq {p q S T U a b} : Run p S T a → Run q T U b → Run (.seq p q) S U (1+a+b)
  | yes {i f p q S T a} : f (S i).head? = true → Run p S T a →
      Run (.cond i f p q) S T (1+a)
  | no {i f p q S T a} : f (S i).head? = false → Run q S T a →
      Run (.cond i f p q) S T (1+a)
  | done {i p S} : S i = [] → Run (.loop i p) S S 1
  | more {i p S T U a b} : S i ≠ [] → Run p S T a → Run (.loop i p) T U b →
      Run (.loop i p) S U (1+a+b)
  | mono {p S T a b} : Run p S T a → a ≤ b → Run p S T b

def addrs : Code → ℕ
  | .skip => 0
  | .push i _ | .pop i => i
  | .seq p q => max (addrs p) (addrs q)
  | .cond i _ p q => max i (max (addrs p) (addrs q))
  | .loop i p => max i (addrs p)

/-- The possible continuations of a structured program comprise a finite set. -/
def sites : Code → List Code → Finset (List Code)
  | .seq p q, k => insert (.seq p q :: k) (sites p (q :: k) ∪ sites q k)
  | .cond i f p q, k => insert (.cond i f p q :: k) (sites p k ∪ sites q k)
  | .loop i p, k => insert (.loop i p :: k) (sites p (.loop i p :: k))
  | .push i b, k => {[.push i b] ++ k}
  | .pop i, k => {[.pop i] ++ k}
  | .skip, k => {[.skip] ++ k}

theorem entry_site (p : Code) (k : List Code) : p :: k ∈ sites p k := by
  cases p <;> simp [sites]

abbrev Labels (c : Code) := { l // l ∈ insert ([] : List Code) (sites c []) }
abbrev Tape (c : Code) := Fin (addrs c + 1)

def label (c : Code) (k : List Code) : Labels c :=
  if h : k ∈ insert ([] : List Code) (sites c []) then ⟨k,h⟩ else ⟨[],by simp⟩

theorem label_val (c : Code) {k : List Code} (h : k ∈ insert ([] : List Code) (sites c [])) :
    (label c k).val = k := by simp [label,h]

def index (c : Code) (i : ℕ) : Tape c := if h : i ≤ addrs c then ⟨i,Nat.lt_succ_of_le h⟩ else 0

theorem index_val (c : Code) {i : ℕ} (h : i ≤ addrs c) : (index c i).val = i := by
  simp [index,h]

abbrev Instr (c : Code) := TM2.Stmt (fun _ : Tape c => Bool) (Labels c) (Option Bool)

def jump (c : Code) (k : List Code) : Instr c :=
  .load (fun _ => none) (.goto (fun _ => label c k))

def inspect (c : Code) (i : ℕ) (f : Option Bool → Bool) (a b : List Code) : Instr c :=
  .peek (index c i) (fun _ e => e) (.branch f (jump c a) (jump c b))

def codeAt (c : Code) : List Code → Instr c
  | [] => .halt
  | .skip :: k => jump c k
  | .push i b :: k => .push (index c i) (fun _ => b) (jump c k)
  | .pop i :: k => .pop (index c i) (fun v _ => v) (jump c k)
  | .seq p q :: k => jump c (p :: q :: k)
  | .cond i f p q :: k => inspect c i f (p :: k) (q :: k)
  | .loop i p :: k => inspect c i Option.isSome (p :: .loop i p :: k) k

def machine (c : Code) : FinTM2 where
  K := Tape c
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Labels c
  main := label c [c]
  σ := Option Bool
  initialState := none
  m l := codeAt c l.val

def saved (c : Code) (S : Mem) (j : Tape c) : Bits := S j.val

def pc (c : Code) (k : List Code) (S : Mem) : (machine c).Cfg :=
  ⟨some (label c k), none, saved c S⟩

theorem stacks_write (c : Code) (S : Mem) {i : ℕ} (v : Bits) (hi : i ≤ addrs c) :
    saved c (write S i v) = Function.update (saved c S) (index c i) v := by
  funext j
  by_cases h : j = index c i
  · subst j
    simp [saved,index_val c hi]
  · have h' : j.val ≠ i := fun e => h (Fin.ext (e.trans (index_val c hi).symm))
    simp [saved,write,h,h']

/-- A finite sequence of transitions between two configurations. -/
def Moves (c : Code) (a b : (machine c).Cfg) (m : ℕ) : Prop :=
  ∃ n, n ≤ m ∧ (flip Bind.bind (machine c).step)^[n] (some a) = some b

variable {c p q : Code} {S T U : Mem} {a b d : (machine c).Cfg} {m n r : ℕ}

theorem Moves.one (e : (machine c).step a = some b) : Moves c a b 1 :=
  ⟨1,le_rfl,e⟩

theorem Moves.trans (x : Moves c a b m) (y : Moves c b d n) : Moves c a d (m+n) := by
  obtain ⟨i,hi,u⟩ := x
  obtain ⟨j,hj,v⟩ := y
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,u,v]⟩

theorem Moves.mono (x : Moves c a b m) (le : m ≤ n) : Moves c a b n := by
  obtain ⟨i,hi,u⟩ := x
  exact ⟨i,hi.trans le,u⟩

theorem at_site {k : List Code} (h : k ∈ insert ([] : List Code) (sites c [])) :
    (machine c).step (pc c k S) =
      some (TM2.stepAux (codeAt c k) none (saved c S)) := by
  change some (TM2.stepAux (codeAt c (label c k).val) none (saved c S)) = _
  rw [label_val c h]

theorem inspect_true {i : ℕ} {f : Option Bool → Bool} (hi : i ≤ addrs c)
    (e : f (S i).head? = true) (k l : List Code) :
    TM2.stepAux (inspect c i f k l) none (saved c S) = pc c k S := by
  simp only [inspect,TM2.stepAux,saved,index_val c hi,e,cond_true]
  rfl

theorem inspect_false {i : ℕ} {f : Option Bool → Bool} (hi : i ≤ addrs c)
    (e : f (S i).head? = false) (k l : List Code) :
    TM2.stepAux (inspect c i f k l) none (saved c S) = pc c l S := by
  simp only [inspect,TM2.stepAux,saved,index_val c hi,e,cond_false]
  rfl

def Included (c p : Code) (k : List Code) :=
  addrs p ≤ addrs c ∧ sites p k ⊆ insert ([] : List Code) (sites c [])

theorem Included.head {k : List Code} (h : Included c p k) :
    p :: k ∈ insert ([] : List Code) (sites c []) :=
  h.2 (entry_site p k)

theorem simulate (run : Run p S T m) (k : List Code) (sub : Included c p k) :
    Moves c (pc c (p :: k) S) (pc c k T) m := by
  induction run generalizing k with
  | skip =>
    exact .one (by rw [at_site sub.head]; rfl)
  | @push S i b =>
    apply Moves.one
    have hi : i ≤ addrs c := sub.1
    rw [at_site sub.head]
    simp only [codeAt,TM2.stepAux,jump,pc,stacks_write c S _ hi]
    simp only [saved,index_val c hi]
    rfl
  | @pop S i =>
    apply Moves.one
    have hi : i ≤ addrs c := sub.1
    rw [at_site sub.head]
    simp only [codeAt,TM2.stepAux,jump,pc,stacks_write c S _ hi]
    simp only [saved,index_val c hi]
    rfl
  | @seq p q S T U a b _ _ ih jh =>
    have start : Moves c (pc c (.seq p q :: k) S) (pc c (p :: q :: k) S) 1 :=
      .one (by rw [at_site sub.head]; rfl)
    have le := max_le_iff.mp (show max (addrs p) (addrs q) ≤ addrs c from sub.1)
    have ip : Included c p (q :: k) := ⟨le.1,fun _ h =>
      sub.2 (by rw [sites]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h))⟩
    have iq : Included c q k := ⟨le.2,fun _ h =>
      sub.2 (by rw [sites]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩
    exact (start.trans (ih _ ip)).trans (jh k iq)
  | @yes i f p q S T a e _ ih =>
    have le := max_le_iff.mp (show max i (max (addrs p) (addrs q)) ≤ addrs c from sub.1)
    have ip : Included c p k := ⟨(max_le_iff.mp le.2).1,fun _ h =>
      sub.2 (by rw [sites]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h))⟩
    refine Moves.trans (b := pc c (p :: k) S) (.one ?_) (ih k ip)
    rw [at_site sub.head,codeAt,inspect_true le.1 e]
    rfl
  | @no i f p q S T a e _ ih =>
    have le := max_le_iff.mp (show max i (max (addrs p) (addrs q)) ≤ addrs c from sub.1)
    have iq : Included c q k := ⟨(max_le_iff.mp le.2).2,fun _ h =>
      sub.2 (by rw [sites]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩
    refine Moves.trans (b := pc c (q :: k) S) (.one ?_) (ih k iq)
    rw [at_site sub.head,codeAt,inspect_false le.1 e]
    rfl
  | @done i p S e =>
    have hi := (max_le_iff.mp (show max i (addrs p) ≤ addrs c from sub.1)).1
    apply Moves.one
    rw [at_site sub.head,codeAt,inspect_false hi (f := Option.isSome) (S := S) (by simp [e])]
    rfl
  | @more i p S T U a b e _ _ ih jh =>
    have le := max_le_iff.mp (show max i (addrs p) ≤ addrs c from sub.1)
    have ip : Included c p (.loop i p :: k) :=
      ⟨le.2,fun _ h => sub.2 (by rw [sites]; exact Finset.mem_insert_of_mem h)⟩
    have start : Moves c (pc c (.loop i p :: k) S) (pc c (p :: .loop i p :: k) S) 1 := by
      apply Moves.one
      rw [at_site sub.head,codeAt,inspect_true le.1 (f := Option.isSome) (S := S) (by simp [e])]
      rfl
    exact (start.trans (ih _ ip)).trans (jh k sub)
  | mono _ le ih => exact (ih k sub).mono le

def lone (s : Bits) : Mem := fun i => if i = 0 then s else []

def done (c : Code) (S : Mem) : (machine c).Cfg := ⟨none,none,saved c S⟩

theorem pc_init (c : Code) (s : Bits) :
    initList (machine c) s = pc c [c] (lone s) := by
  unfold initList pc
  congr 1
  funext i
  change Tape c at i
  by_cases e : i = 0
  · subst i
    simp [machine,saved,lone]
    rfl
  · have h : i.val ≠ 0 := fun z => e (Fin.ext z)
    simp [machine,saved,lone,e,h]

theorem pc_done (c : Code) (s : Bits) :
    haltList (machine c) s = done c (lone s) := by
  unfold haltList done
  congr 1
  funext i
  change Tape c at i
  by_cases e : i = 0
  · subst i
    simp [machine,saved,lone]
    rfl
  · have h : i.val ≠ 0 := fun z => e (Fin.ext z)
    simp [machine,saved,lone,e,h]

theorem machine_run (c : Code) (s v : Bits) (run : Run c (lone s) (lone v) m) :
    Nonempty (TM2OutputsInTime (machine c) s (some v) (m+1)) := by
  have ip : Included c c [] := ⟨le_rfl,Finset.subset_insert _ _⟩
  have finish : Moves c (pc c [] (lone v)) (done c (lone v)) 1 := by
    apply Moves.one
    rw [at_site (by simp)]
    rfl
  obtain ⟨r,le,eq⟩ := (simulate run [] ip).trans finish
  rw [← pc_init,← pc_done] at eq
  exact ⟨⟨⟨r,eq⟩,le⟩⟩

variable {i j k : ℕ} {x y : Bits}

def wipe (i : ℕ) : Code := .loop i (.pop i)

theorem run_wipe (S : Mem) (i : ℕ) :
    Run (wipe i) S (write S i []) (2 * (S i).length + 1) := by
  generalize h : S i = x
  induction x generalizing S with
  | nil =>
    rw [show write S i [] = S from h ▸ write_self S i]
    exact .done h
  | cons a x ih =>
    have p : Run (.pop i) S (write S i x) 1 := by simpa [h] using (Run.pop (S := S) (i := i))
    have r := ih (write S i x) (get_write _ _ _)
    rw [overwrite] at r
    exact (Run.more (by simp [h]) p r).mono (by simp; omega)

def transfer (i j : ℕ) : Code := .loop i
  (.cond i (fun e => e.getD false)
    (.seq (.pop i) (.push j true)) (.seq (.pop i) (.push j false)))

def splitTo (i j k : ℕ) : Code := .loop i
  (.cond i (fun e => e.getD false)
    (.seq (.seq (.pop i) (.push j true)) (.push k true))
    (.seq (.seq (.pop i) (.push j false)) (.push k false)))

theorem run_transfer (S : Mem) (ij : i ≠ j) :
    Run (transfer i j) S (write (write S i []) j ((S i).reverse ++ S j))
      (5 * (S i).length + 1) := by
  generalize h : S i = x
  induction x generalizing S with
  | nil =>
    simp only [List.reverse_nil,List.nil_append]
    rw [show write S i [] = S from h ▸ write_self S i,write_self]
    exact .done h
  | cons b x ih =>
    let T := write (write S i x) j (b :: S j)
    have p : Run (.pop i) S (write S i x) 1 := by simpa [h] using (Run.pop (S := S) (i := i))
    have r : Run (.push j b) (write S i x) T 1 := by
      simpa only [T,get_other ij.symm] using (Run.push (S := write S i x) (i := j) (b := b))
    have e : Run (.seq (.pop i) (.push j b)) S T 3 := .seq p r
    have ti : T i = x := by simp [T,get_other ij]
    have recu := ih T ti
    have tj : T j = b :: S j := get_write _ _ _
    rw [tj] at recu
    have rest : write T i [] = write (write S i []) j (b :: S j) := by
      unfold T
      rw [exchange _ _ _ ij.symm,overwrite]
    rw [rest,overwrite] at recu
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · exact (Run.more (by simp [h]) (.no (by simp [h]) e) recu :
        Run (transfer i j) S _ (1+(1+3)+(5*x.length+1))).mono (by simp; omega)
    · exact (Run.more (by simp [h]) (.yes (by simp [h]) e) recu :
        Run (transfer i j) S _ (1+(1+3)+(5*x.length+1))).mono (by simp; omega)

theorem run_split (S : Mem) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Run (splitTo i j k) S
      (write (write (write S i []) j ((S i).reverse ++ S j)) k ((S i).reverse ++ S k))
      (7 * (S i).length + 1) := by
  generalize h : S i = x
  induction x generalizing S with
  | nil =>
    simp only [List.reverse_nil,List.nil_append]
    rw [show write S i [] = S from h ▸ write_self S i,write_self,write_self]
    exact .done h
  | cons b x ih =>
    let T := write (write S i x) j (b :: S j)
    let U := write T k (b :: S k)
    have p : Run (.pop i) S (write S i x) 1 := by simpa [h] using (Run.pop (S := S) (i := i))
    have r : Run (.push j b) (write S i x) T 1 := by
      simpa only [T,get_other ij.symm] using (Run.push (S := write S i x) (i := j) (b := b))
    have w : Run (.push k b) T U 1 := by
      simpa only [U,T,get_other jk.symm,get_other ik.symm] using
        (Run.push (S := T) (i := k) (b := b))
    have e : Run (.seq (.seq (.pop i) (.push j b)) (.push k b)) S U 5 := .seq (.seq p r) w
    have ui : U i = x := by simp [U,T,get_other ik,get_other ij]
    have recu := ih U ui
    have uj : U j = b :: S j := by simp [U,T,get_other jk]
    have uk : U k = b :: S k := get_write _ _ _
    rw [uj,uk] at recu
    have rest : write U i [] = write (write (write S i []) j (b :: S j)) k (b :: S k) := by
      unfold U T
      rw [exchange _ _ _ ik.symm,exchange _ _ _ ij.symm,overwrite]
    rw [rest,exchange _ _ _ jk.symm,overwrite,overwrite] at recu
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases b
    · exact (Run.more (by simp [h]) (.no (by simp [h]) e) recu :
        Run (splitTo i j k) S _ (1+(1+5)+(7*x.length+1))).mono (by simp; omega)
    · exact (Run.more (by simp [h]) (.yes (by simp [h]) e) recu :
        Run (splitTo i j k) S _ (1+(1+5)+(7*x.length+1))).mono (by simp; omega)

theorem restore {S : Mem} {i : ℕ} {v : Bits} (h : S i = v) : write S i v = S :=
  h ▸ write_self S i

def duplicate (i j k : ℕ) : Code := .seq (transfer i k) (splitTo k i j)

theorem run_duplicate (S : Mem) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : S j = []) (hk : S k = []) :
    Run (duplicate i j k) S (write S j (S i)) (12 * (S i).length + 3) := by
  have a := run_transfer S ik
  rw [hk,List.append_nil] at a
  have b := run_split (write (write S i []) k (S i).reverse) ik.symm jk.symm ij
  simp only [get_write,get_other ik,get_other jk,get_other ij.symm,hj,List.append_nil,
    List.reverse_reverse,List.length_reverse,overwrite] at b
  rw [exchange S [] [] ik, restore hk, overwrite, write_self] at b
  exact (Run.seq a b).mono (by omega)

def shift (i j k : ℕ) : Code := .seq (transfer i k) (transfer k j)

theorem run_shift (S : Mem) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : S j = []) (hk : S k = []) :
    Run (shift i j k) S (write (write S i []) j (S i)) (10 * (S i).length + 3) := by
  have a := run_transfer S ik
  rw [hk,List.append_nil] at a
  have b := run_transfer (write (write S i []) k (S i).reverse) jk.symm
  simp only [get_write,get_other jk,get_other ij.symm,hj,List.append_nil,
    List.reverse_reverse,List.length_reverse,overwrite] at b
  rw [exchange S [] [] ik, restore hk] at b
  exact (Run.seq a b).mono (by omega)

theorem Run.length_bound (run : Run p S T m) (k : ℕ) : (T k).length ≤ (S k).length + m := by
  induction run with
  | skip => omega
  | @push S i b =>
    by_cases e : k = i
    · subst k; simp
    · simp [get_other e]
  | @pop S i =>
    by_cases e : k = i
    · subst k; simp; omega
    · simp [get_other e]
  | seq _ _ ih jh => omega
  | yes _ _ ih => omega
  | no _ _ ih => omega
  | done => omega
  | more _ _ _ ih jh => omega
  | mono _ le ih => omega

abbrev Poly := Polynomial ℕ

def Clear (S : Mem) (k : ℕ) : Prop := ∀ j, k ≤ j → S j = []

theorem Clear.set (clr : Clear S k) (v : Bits) : Clear (write S k v) (k+1) := by
  intro j le
  rw [get_other (by omega : j ≠ k)]
  exact clr _ (by omega)

theorem Clear.here (clr : Clear S k) : S k = [] := clr _ le_rfl

/-- A family of inputs presented on a fixed initial group of stacks. -/
structure World where
  I : Type
  size : I → ℕ
  depth : ℕ
  given : I → Mem → Prop
  frame : ∀ {x S k v}, given x S → depth ≤ k → given x (write S k v)
  space : ∀ x, ∃ S, given x S ∧ Clear S depth

structure Access (Δ Γ : World) where
  get : Δ.I → Γ.I
  size : ∀ x, Γ.size (get x) = Δ.size x
  depth : Γ.depth ≤ Δ.depth
  given : ∀ {x S}, Δ.given x S → Γ.given (get x) S

variable {Γ Δ Θ : World} {f g h : Γ.I → Bits}

/-- Uniform stack programs with a polynomial bound, leaving their inputs intact. -/
def Calc (Γ : World) (f : Γ.I → Bits) : Prop :=
  ∀ k, Γ.depth ≤ k → ∃ (c : Code) (p : Poly), ∀ x S,
    Γ.given x S → Clear S k → Run c S (write S k (f x)) (p.eval (Γ.size x))

def Access.comp (π : Access Δ Γ) (ρ : Access Θ Δ) : Access Θ Γ where
  get x := π.get (ρ.get x)
  size _ := (π.size _).trans (ρ.size _)
  depth := π.depth.trans ρ.depth
  given e := π.given (ρ.given e)

theorem Calc.pull (p : Calc Γ f) (π : Access Δ Γ) : Calc Δ (fun x => f (π.get x)) := by
  intro k hk
  obtain ⟨c,m,u⟩ := p k (π.depth.trans hk)
  exact ⟨c,m,fun x S giv clr => by simpa only [π.size] using u _ S (π.given giv) clr⟩

theorem Calc.congr (p : Calc Γ f) (e : ∀ x, f x = g x) : Calc Γ g :=
  funext e ▸ p

theorem Calc.stack (i : ℕ) (hi : i < Γ.depth) (p : Poly)
    (read : ∀ x S, Γ.given x S → S i = f x)
    (sized : ∀ x, (f x).length ≤ p.eval (Γ.size x)) : Calc Γ f := by
  intro k hk
  refine ⟨duplicate i k (k+1), 12*p+3, fun x S giv clr => ?_⟩
  have u := run_duplicate S (show i ≠ k by omega) (show i ≠ k+1 by omega)
    (by omega) clr.here (clr _ (by omega))
  rw [read x S giv] at u
  apply u.mono
  simp
  have := sized x
  omega

theorem Calc.nil : Calc Γ (fun _ => []) := by
  intro k _
  refine ⟨.skip,1,fun x S _ clr => ?_⟩
  rw [restore clr.here,Polynomial.eval_one]
  exact .skip

theorem Calc.cons (p : Calc Γ f) (b : Bool) : Calc Γ (fun x => b :: f x) := by
  intro k hk
  obtain ⟨c,r,u⟩ := p k hk
  refine ⟨.seq c (.push k b),r+2,fun x S giv clr => ?_⟩
  have e := Run.seq (u x S giv clr) (Run.push (i := k) (b := b))
  simp only [get_write,overwrite] at e
  exact e.mono (by simp; omega)

theorem Calc.tail (p : Calc Γ f) : Calc Γ (fun x => (f x).tail) := by
  intro k hk
  obtain ⟨c,r,u⟩ := p k hk
  refine ⟨.seq c (.pop k),r+2,fun x S giv clr => ?_⟩
  have e := Run.seq (u x S giv clr) (Run.pop (i := k))
  simp only [get_write,overwrite] at e
  exact e.mono (by simp; omega)

theorem Calc.const (s : Bits) : Calc Γ (fun _ => s) := by
  induction s with
  | nil => exact .nil
  | cons b _ ih => exact ih.cons b

theorem Run.output (run : Run p S (write S k x) m) (clr : Clear S k) : x.length ≤ m := by
  simpa [clr.here] using run.length_bound k

theorem Calc.branch (p : Calc Γ f) (q : Calc Γ g) (r : Calc Γ h) (e : Option Bool → Bool) :
    Calc Γ (fun x => if e (f x).head? then g x else h x) := by
  intro k hk
  obtain ⟨c,m,u⟩ := p k hk
  obtain ⟨d,l,v⟩ := q k hk
  obtain ⟨b,z,w⟩ := r k hk
  refine ⟨.seq c (.cond k e (.seq (wipe k) d) (.seq (wipe k) b)),
    3*m+l+z+4,fun x S giv clr => ?_⟩
  have start := u x S giv clr
  have len := start.output clr
  have clear := run_wipe (write S k (f x)) k
  rw [overwrite,restore clr.here,get_write] at clear
  dsimp only
  split
  next ht =>
    have guard : e ((write S k (f x)) k).head? = true := by simpa using ht
    exact (Run.seq start (Run.yes (q := .seq (wipe k) b) guard
      (clear.seq (v x S giv clr)))).mono (by simp; omega)
  next hf =>
    have guard : e ((write S k (f x)) k).head? = false := by simpa using hf
    exact (Run.seq start (Run.no (p := .seq (wipe k) d) guard
      (clear.seq (w x S giv clr)))).mono (by simp; omega)

def Small (Γ : World) (a : Γ.I → ℕ) : Prop := ∃ p : Poly, ∀ x, a x ≤ p.eval (Γ.size x)

variable {u v : Γ.I → ℕ}

theorem Small.pull (s : Small Γ u) (π : Access Δ Γ) :
    Small Δ (fun x => u (π.get x)) := by
  obtain ⟨p,hp⟩ := s
  exact ⟨p,fun x => by simpa only [π.size] using hp (π.get x)⟩

theorem Small.le (s : Small Γ u) (h : ∀ x, v x ≤ u x) : Small Γ v := by
  obtain ⟨p,hp⟩ := s
  exact ⟨p,fun x => (h x).trans (hp x)⟩

theorem Small.add (s : Small Γ u) (t : Small Γ v) : Small Γ (fun x => u x + v x) := by
  obtain ⟨p,hp⟩ := s
  obtain ⟨q,hq⟩ := t
  exact ⟨p+q,fun x => by rw [Polynomial.eval_add]; exact Nat.add_le_add (hp x) (hq x)⟩

theorem Small.mul (s : Small Γ u) (t : Small Γ v) : Small Γ (fun x => u x * v x) := by
  obtain ⟨p,hp⟩ := s
  obtain ⟨q,hq⟩ := t
  exact ⟨p*q,fun x => by rw [Polynomial.eval_mul]; exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem Small.const (a : ℕ) : Small Γ (fun _ => a) :=
  ⟨Polynomial.C a,fun _ => by simp⟩

theorem Calc.small (p : Calc Γ f) : Small Γ (fun x => (f x).length) := by
  obtain ⟨c,m,w⟩ := p Γ.depth le_rfl
  refine ⟨m,fun x => ?_⟩
  obtain ⟨S,e,u⟩ := Γ.space x
  exact (w x S e u).output u

def unary (i : ℕ) : Bits := List.replicate i false

@[simp] theorem unary_length (i : ℕ) : (unary i).length = i := by simp [unary]
@[simp] theorem unary_zero : unary 0 = [] := rfl
theorem unary_succ (i : ℕ) : unary (i+1) = false :: unary i := List.replicate_succ

def Num (Γ : World) (a : Γ.I → ℕ) := Calc Γ (fun x => unary (a x))

theorem Num.small (p : Num Γ u) : Small Γ u :=
  (Calc.small p).le (fun x => (unary_length (u x)).ge)

theorem Num.pull (p : Num Γ u) (π : Access Δ Γ) : Num Δ (fun x => u (π.get x)) :=
  Calc.pull p π

theorem Num.const (n : ℕ) : Num Γ (fun _ => n) := Calc.const _

theorem Num.congr (p : Num Γ u) (he : ∀ x, u x = v x) : Num Γ v := funext he ▸ p

theorem Num.succ (p : Num Γ u) : Num Γ (fun x => u x + 1) :=
  (Calc.cons p false).congr (fun _ => (unary_succ _).symm)

theorem Num.pred (p : Num Γ u) : Num Γ (fun x => u x - 1) := by
  refine (Calc.tail p).congr ?_
  intro x
  cases e : u x <;> simp [e,unary_succ]

/-- Replace the old accumulator by the result of the step program. -/
def swapIn (k : ℕ) : Code := .seq (wipe k) (shift (k+2) k (k+3))

def frameAt (S : Mem) (k : ℕ) (x : Bits) (i : ℕ) : Mem :=
  write (write S k x) (k+1) (unary i)

theorem run_swapIn (S : Mem) (clr : Clear S k) (x y : Bits) (i : ℕ) :
    Run (swapIn k) (write (frameAt S k x i) (k+2) y) (frameAt S k y i)
      (2*x.length+10*y.length+5) := by
  let T := write (frameAt S k x i) (k+2) y
  have tk : T k = x := by simp [T,frameAt,get_other (by omega : k ≠ k+1),
    get_other (by omega : k ≠ k+2)]
  have ta : T (k+3) = [] := by
    simp only [T,frameAt,get_other (by omega : k+3 ≠ k+2),get_other (by omega : k+3 ≠ k+1),
      get_other (by omega : k+3 ≠ k)]
    exact clr _ (by omega)
  have wipeT := run_wipe T k
  have mv := run_shift (write T k []) (show k+2 ≠ k by omega) (show k+2 ≠ k+3 by omega)
    (by omega) (get_write _ _ _) (by rw [get_other (by omega : k+3 ≠ k)]; exact ta)
  have out : write (write (write T k []) (k+2) []) k y = frameAt S k y i := by
    rw [exchange _ [] [] (show k ≠ k+2 by omega),overwrite]
    unfold T frameAt
    rw [overwrite,restore (show write (write S k x) (k+1) (unary i) (k+2) = [] from
      ((clr.set x).set (unary i)).here)]
    rw [exchange _ _ _ (show k+1 ≠ k by omega),overwrite]
  rw [tk] at wipeT
  rw [get_other (by omega : k+2 ≠ k),show T (k+2) = y from get_write _ _ _,out] at mv
  exact (wipeT.seq mv).mono (by omega)

def countdown (k : ℕ) (c : Code) : Code :=
  .loop (k+1) (.seq (.seq (.pop (k+1)) c) (swapIn k))

theorem run_countdown (S : Mem) (clr : Clear S k) (F : ℕ → Bits)
    (len : ∀ i ≤ n, (F i).length ≤ r)
    (step : ∀ i < n, Run c (frameAt S k (F (i+1)) i)
      (write (frameAt S k (F (i+1)) i) (k+2) (F i)) m) :
    Run (countdown k c) (frameAt S k (F n) n)
      (write S k (F 0)) (n * (m + 12*r + 9) + 1) := by
  induction n with
  | zero =>
    have he : frameAt S k (F 0) 0 = write S k (F 0) := restore (clr.set (F 0)).here
    rw [he,zero_mul,zero_add]
    exact .done (clr.set (F 0)).here
  | succ n ih =>
    have h : frameAt S k (F (n+1)) (n+1) (k+1) = unary (n+1) := get_write _ _ _
    have pop1 : Run (.pop (k+1)) (frameAt S k (F (n+1)) (n+1))
        (frameAt S k (F (n+1)) n) 1 := by
      simpa only [h,unary_succ,List.tail_cons,frameAt,get_write,overwrite] using
        (Run.pop (S := frameAt S k (F (n+1)) (n+1)) (i := k+1))
    have body := (pop1.seq (step n (by omega))).seq (run_swapIn S clr (F (n+1)) (F n) n)
    have rest := ih (fun i le => len i (by omega)) (fun i le => step i (by omega))
    refine (Run.more (by rw [h,unary_succ]; simp) body rest).mono ?_
    rw [Nat.succ_mul n]
    have := len n (by omega)
    have := len (n+1) le_rfl
    omega

def inside (Γ : World) (k : ℕ) (hk : Γ.depth ≤ k) (N : Γ.I → ℕ)
    (F : Γ.I → ℕ → Bits) : World where
  I := Σ x : Γ.I, Fin (N x)
  size x := Γ.size x.1
  depth := k+2
  given x S := Γ.given x.1 S ∧ S k = F x.1 (x.2.val+1) ∧ S (k+1) = unary x.2.val
  frame := by
    intro x S i v giv hi
    exact ⟨Γ.frame giv.1 (by omega), by rw [get_other (by omega : k ≠ i),giv.2.1],
      by rw [get_other (by omega : k+1 ≠ i),giv.2.2]⟩
  space := by
    intro x
    obtain ⟨S,g,c⟩ := Γ.space x.1
    have d : Clear S k := fun _ h => c _ (hk.trans h)
    refine ⟨frameAt S k (F x.1 (x.2.val+1)) x.2.val, ⟨Γ.frame (Γ.frame g hk) (by omega),
      ?_,get_write _ _ _⟩,(d.set _).set _⟩
    simp [frameAt,get_other (by omega : k ≠ k+1)]

def outer (Γ : World) (k : ℕ) (hk : Γ.depth ≤ k) (N : Γ.I → ℕ)
    (F : Γ.I → ℕ → Bits) : Access (inside Γ k hk N F) Γ where
  get x := x.1
  size _ := rfl
  depth := hk.trans (by simp [inside])
  given e := e.1

theorem Calc.fold {N w : Γ.I → ℕ} (F : Γ.I → ℕ → Bits)
    (hn : Num Γ N) (init : Calc Γ (fun x => F x (N x)))
    (width : Small Γ w) (len : ∀ x i, i ≤ N x → (F x i).length ≤ w x)
    (step : ∀ {Δ : World} (π : Access Δ Γ) (idx : Δ.I → ℕ), Num Δ idx →
      (∀ x, idx x < N (π.get x)) → Calc Δ (fun x => F (π.get x) (idx x+1)) →
        Calc Δ (fun x => F (π.get x) (idx x))) :
    Calc Γ (fun x => F x 0) := by
  obtain ⟨p,hp⟩ := width
  intro k hk
  obtain ⟨a,s,h⟩ := init k hk
  obtain ⟨b,t,l⟩ := hn (k+1) (by omega)
  let Δ := inside Γ k hk N F
  let π := outer Γ k hk N F
  let idx : Δ.I → ℕ := fun x => x.2.val
  have inRange : ∀ x, idx x < N (π.get x) := fun x => x.2.isLt
  have counted : Num Δ idx := by
    obtain ⟨q,hq⟩ := hn.small
    apply Calc.stack (Γ := Δ) (k+1) (show k+1 < k+2 by omega) q (fun _ _ h => h.2.2)
    intro x
    rw [unary_length]
    exact (inRange x).le.trans (hq x.1)
  have acc : Calc Δ (fun x => F (π.get x) (idx x+1)) := by
    apply Calc.stack (Γ := Δ) k (show k < k+2 by omega) p (fun _ _ h => h.2.1)
    exact fun x => (len _ _ (inRange x)).trans (hp x.1)
  obtain ⟨c,r,g⟩ := step π idx counted inRange acc (k+2) le_rfl
  refine ⟨.seq (.seq a b) (countdown k c),s+t+t*(r+12*p+9)+3,fun x S giv clr => ?_⟩
  have start := h x S giv clr
  have count := l x _ (Γ.frame giv hk) (clr.set (F x (N x)))
  have lx := count.output (clr.set _)
  rw [unary_length] at lx
  have iter := run_countdown (n := N x) (c := c) (m := r.eval (Γ.size x)) S clr (F x)
    (fun i hi => (len _ i hi).trans (hp x)) (fun i hi =>
      g ⟨x,⟨i,hi⟩⟩ (frameAt S k (F x (i+1)) i)
        ⟨Γ.frame (Γ.frame giv hk) (by omega),by simp [frameAt,get_other (by omega : k ≠ k+1)],
          get_write _ _ _⟩ ((clr.set _).set _))
  apply ((start.seq count).seq iter).mono
  simp
  have := Nat.mul_le_mul_right (r.eval (Γ.size x)+12*p.eval (Γ.size x)+9) lx
  omega

theorem Num.add (s : Num Γ u) (t : Num Γ v) : Num Γ (fun x => u x + v x) := by
  let F := fun (x : Γ.I) (i : ℕ) => unary (u x + (v x - i))
  have a : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F t ?_ (s.small.add t.small) ?_ ?_
    · simpa only [F,Nat.sub_self,Nat.add_zero] using (show Calc Γ _ from s)
    · intro x i hi
      simp [F]
    · intro Δ π idx _ lt old
      refine (old.cons false).congr ?_
      intro x
      unfold F
      rw [← unary_succ]
      have := lt x
      congr 1
      omega
  exact a

theorem Num.sub (s : Num Γ u) (t : Num Γ v) : Num Γ (fun x => u x - v x) := by
  let F := fun (x : Γ.I) (i : ℕ) => unary (u x - (v x - i))
  have a : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F t ?_ s.small ?_ ?_
    · simpa only [F,Nat.sub_self,Nat.sub_zero] using (show Calc Γ _ from s)
    · intro x i hi
      simp [F]
    · intro Δ π idx _ lt old
      have b : Num Δ (fun x => u (π.get x) - (v (π.get x) - (idx x+1))) := old
      apply Num.congr b.pred
      intro x
      have := lt x
      omega
  exact a

theorem Num.mul (s : Num Γ u) (t : Num Γ v) : Num Γ (fun x => u x * v x) := by
  let F := fun (x : Γ.I) (i : ℕ) => unary (u x * (v x - i))
  have a : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F t ?_ (s.small.mul t.small) ?_ ?_
    · simp [F]
      exact .nil
    · intro x i hi
      simp only [F,unary_length]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · intro Δ π idx _ lt old
      have b : Num Δ (fun x => u (π.get x) * (v (π.get x) - (idx x+1))) := old
      apply Num.congr (b.add (s.pull π))
      intro x
      have := lt x
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,show v (π.get x) - (idx x+1) + 1 = v (π.get x) - idx x by omega]
  exact a

def measure (i j : ℕ) : Code := .loop i (.seq (.pop i) (.push j false))

theorem run_measure (S : Mem) (ij : i ≠ j) (a : ℕ) (hj : S j = unary a) :
    Run (measure i j) S (write (write S i []) j (unary ((S i).length + a)))
      (4*(S i).length+1) := by
  generalize h : S i = x
  induction x generalizing S a with
  | nil =>
    rw [List.length_nil,Nat.zero_add,restore h,restore hj]
    exact .done h
  | cons b x ih =>
    let T := write (write S i x) j (unary (a+1))
    have p : Run (.pop i) S (write S i x) 1 := by simpa [h] using (Run.pop (S := S) (i := i))
    have r : Run (.push j false) (write S i x) T 1 := by
      simpa only [T,get_other ij.symm,hj,unary_succ] using
        (Run.push (S := write S i x) (i := j) (b := false))
    have recu := ih T (a+1) (get_write _ _ _) (by simp [T,get_other ij])
    have rest : write T i [] = write (write S i []) j (unary (a+1)) := by
      unfold T
      rw [exchange _ _ _ ij.symm,overwrite]
    rw [rest,overwrite] at recu
    rw [List.length_cons,show x.length+1+a = x.length+(a+1) by omega]
    exact (Run.more (by simp [h]) (p.seq r) recu).mono (by omega)

theorem Calc.length (s : Calc Γ f) : Num Γ (fun x => (f x).length) := by
  intro k hk
  obtain ⟨c,p,h⟩ := s (k+1) (by omega)
  refine ⟨.seq c (measure (k+1) k),5*p+2, fun x S giv clr => ?_⟩
  have d : Clear S (k+1) := fun _ he => clr _ (by omega)
  have start := h x S giv d
  have r := run_measure (write S (k+1) (f x)) (show k+1 ≠ k by omega) 0
    (by rw [get_other (by omega : k ≠ k+1)]; exact clr.here)
  rw [get_write,overwrite,restore d.here,Nat.add_zero] at r
  have := start.output d
  exact (start.seq r).mono (by simp; omega)

theorem Calc.drop (s : Calc Γ f) (t : Num Γ v) : Calc Γ (fun x => (f x).drop (v x)) := by
  let F := fun (x : Γ.I) (i : ℕ) => (f x).drop (v x - i)
  have a : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F t ?_ s.small ?_ ?_
    · simpa only [F,Nat.sub_self,List.drop_zero] using s
    · intro x i hi
      simp [F]
    · intro Δ π idx _ lt old
      refine old.tail.congr ?_
      intro x
      have := lt x
      unfold F
      rw [← List.drop_one,List.drop_drop]
      congr 1
      omega
  exact a

def bit (P : Prop) : Bool := decide P

@[simp] theorem bit_eq_true (P : Prop) : bit P = true ↔ P := by simp [bit]
@[simp] theorem bit_eq_false (P : Prop) : bit P = false ↔ ¬P := by simp [bit]
theorem bit_pos {P : Prop} (h : P) : bit P = true := (bit_eq_true P).mpr h
theorem bit_neg {P : Prop} (h : ¬P) : bit P = false := (bit_eq_false P).mpr h

def Truth (Γ : World) (P : Γ.I → Prop) := Calc Γ (fun x => [bit (P x)])

variable {P Q R : Γ.I → Prop}

theorem Truth.pull (s : Truth Γ P) (π : Access Δ Γ) : Truth Δ (fun x => P (π.get x)) :=
  Calc.pull s π

theorem Truth.const (P : Prop) : Truth Γ (fun _ => P) := Calc.const _

theorem Truth.congr (s : Truth Γ P) (he : ∀ x, P x ↔ Q x) : Truth Γ Q := by
  have : P = Q := funext fun x => propext (he x)
  exact this ▸ s

theorem Truth.choose (s : Truth Γ P) (a : Calc Γ f) (b : Calc Γ g) :
    Calc Γ (fun x => if P x then f x else g x) := by
  refine (Calc.branch s a b (fun o => o.getD false)).congr ?_
  intro x
  simp

theorem Truth.test (s : Calc Γ f) (e : Option Bool → Bool) :
    Truth Γ (fun x => e (f x).head? = true) := by
  refine (s.branch (.const [true]) (.const [false]) e).congr ?_
  intro x
  by_cases h : e (f x).head? = true
  · rw [if_pos h,bit_pos h]
  · rw [if_neg h,bit_neg h]

theorem Truth.not (s : Truth Γ P) : Truth Γ (fun x => ¬ P x) := by
  refine (s.choose (.const [false]) (.const [true])).congr ?_
  intro x
  by_cases h : P x
  · rw [if_pos h,bit_neg (not_not.mpr h)]
  · rw [if_neg h,bit_pos h]

theorem Truth.and (s : Truth Γ P) (t : Truth Γ Q) : Truth Γ (fun x => P x ∧ Q x) := by
  refine (s.choose t (.const [false])).congr ?_
  intro x
  by_cases h : P x
  · simp [h]
  · rw [if_neg h,bit_neg (fun a => h a.1)]

theorem Truth.or (s : Truth Γ P) (t : Truth Γ Q) : Truth Γ (fun x => P x ∨ Q x) :=
  (s.not.and t.not).not.congr (by intro; tauto)

theorem Truth.imp (s : Truth Γ P) (t : Truth Γ Q) : Truth Γ (fun x => P x → Q x) :=
  (s.not.or t).congr (by intro; tauto)

theorem Truth.iff (s : Truth Γ P) (t : Truth Γ Q) : Truth Γ (fun x => P x ↔ Q x) :=
  ((s.imp t).and (t.imp s)).congr (by intro; tauto)

theorem Num.le (s : Num Γ u) (t : Num Γ v) : Truth Γ (fun x => u x ≤ v x) := by
  refine (Truth.test (s.sub t) Option.isNone).congr ?_
  intro x
  simp [unary,Nat.sub_eq_zero_iff_le]

theorem Num.lt (s : Num Γ u) (t : Num Γ v) : Truth Γ (fun x => u x < v x) := s.succ.le t

theorem Num.eq (s : Num Γ u) (t : Num Γ v) : Truth Γ (fun x => u x = v x) :=
  ((s.le t).and (t.le s)).congr fun _ => le_antisymm_iff.symm

theorem Calc.read (s : Calc Γ f) (t : Num Γ u) (b : Bool) :
    Truth Γ (fun x => (f x)[u x]? = some b) := by
  refine (Truth.test (s.drop t) (fun e => e == some b)).congr ?_
  intro x
  simp [List.head?_drop]

theorem Truth.allLt {N : Γ.I → ℕ} {B : Γ.I → ℕ → Prop} (hn : Num Γ N)
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : Δ.I → ℕ), Num Δ i →
      (∀ x, i x < N (π.get x)) → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∀ i, i < N x → B x i) := by
  let F := fun (x : Γ.I) (i : ℕ) => ∀ j, i ≤ j → j < N x → B x j
  have a : Truth Γ (fun x => F x 0) := by
    refine Calc.fold (fun x i => [bit (F x i)]) hn ?_ (.const 1) ?_ ?_
    · exact (Truth.const True).congr fun x =>
        ⟨fun _ _ le lt => (lt.not_ge le).elim,fun _ => trivial⟩
    · simp
    · intro Δ π i hi lt old
      have later : Truth Δ (fun x => F (π.get x) (i x+1)) := old
      refine ((body π i hi lt).and later).congr ?_
      intro x
      constructor
      · rintro ⟨thisOne,rest⟩ j le hj
        rcases le.eq_or_lt with e | e
        · rwa [← e]
        · exact rest j e hj
      · intro h
        exact ⟨h _ le_rfl (lt x), fun j le hj => h j (by omega) hj⟩
  exact a.congr (fun _ => by simp [F])

theorem Truth.exLt {N : Γ.I → ℕ} {B : Γ.I → ℕ → Prop} (hn : Num Γ N)
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : Δ.I → ℕ), Num Δ i →
      (∀ x, i x < N (π.get x)) → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∃ i, i < N x ∧ B x i) :=
  (Truth.allLt (B := fun x i => ¬ B x i) hn
    (fun π i hi lt => (body π i hi lt).not)).not.congr (by intro; simp)

theorem Truth.allFin {N : Γ.I → ℕ} {B : ∀ x, Fin (N x) → Prop} (hn : Num Γ N)
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, Fin (N (π.get x))),
      Num Δ (fun x => (i x).val) → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∀ i, B x i) := by
  have a : Truth Γ (fun x => ∀ i, i < N x → ∀ h : i < N x, B x ⟨i,h⟩) := by
    refine Truth.allLt hn ?_
    intro Δ π i hi lt
    exact (body π (fun x => ⟨i x,lt x⟩) hi).congr
      (fun x => ⟨fun h _ => h,fun h => h (lt x)⟩)
  exact a.congr (fun x => ⟨fun h i => h i.val i.isLt i.isLt,fun h i _ hi => h ⟨i,hi⟩⟩)

theorem Truth.exFin {N : Γ.I → ℕ} {B : ∀ x, Fin (N x) → Prop} (hn : Num Γ N)
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, Fin (N (π.get x))),
      Num Δ (fun x => (i x).val) → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∃ i, B x i) :=
  (Truth.allFin (B := fun x i => ¬ B x i) hn
    (fun π i hi => (body π i hi).not)).not.congr (by intro; simp)

theorem Num.unique {N a : Γ.I → ℕ} (hn : Num Γ N) (lt : ∀ x, a x < N x)
    (test : ∀ {Δ : World} (π : Access Δ Γ) (i : Δ.I → ℕ), Num Δ i →
      (∀ x, i x < N (π.get x)) → Truth Δ (fun x => i x = a (π.get x))) :
    Num Γ a := by
  let F := fun (x : Γ.I) (i : ℕ) => if i ≤ a x then unary (a x) else []
  have b : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F hn ?_ hn.small ?_ ?_
    · refine Calc.nil.congr fun x => ?_
      simp [F,(lt x).not_ge]
    · intro x i hi
      unfold F
      split
      · exact (unary_length _).le.trans (lt x).le
      · simp
    · intro Δ π idx hs hi old
      refine ((test π idx hs hi).choose hs old).congr ?_
      intro x
      by_cases eq : idx x = a (π.get x)
      · simp [F,eq]
      · rw [if_neg eq]
        unfold F
        simp only [show idx x + 1 ≤ a (π.get x) ↔ idx x ≤ a (π.get x) by omega]
  simpa [F,Num] using b

theorem Truth.prepend (b : Truth Γ P) (t : Calc Γ f) :
    Calc Γ (fun x => bit (P x) :: f x) := by
  refine (b.choose (t.cons true) (t.cons false)).congr ?_
  intro x
  by_cases h : P x
  · rw [if_pos h,bit_pos h]
  · rw [if_neg h,bit_neg h]

theorem Calc.tabulate {N : Γ.I → ℕ} {B : ∀ x, Fin (N x) → Prop} (hn : Num Γ N)
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, Fin (N (π.get x))),
      Num Δ (fun x => (i x).val) → Truth Δ (fun x => B (π.get x) (i x))) :
    Calc Γ (fun x => List.ofFn fun i => bit (B x i)) := by
  let L := fun x => List.ofFn fun i => bit (B x i)
  have len (x : Γ.I) : (L x).length = N x := List.length_ofFn
  have t : Calc Γ (fun x => (L x).drop 0) := by
    refine Calc.fold (fun x i => (L x).drop i) hn ?_ hn.small ?_ ?_
    · refine Calc.nil.congr ?_
      intro x
      exact (List.drop_eq_nil_of_le (len x).le).symm
    · intro x i hi
      simp [len]
    · intro Δ π idx hi lt old
      refine ((body π (fun x => ⟨idx x,lt x⟩) hi).prepend old).congr ?_
      intro x
      have h : idx x < (L (π.get x)).length := by rw [len]; exact lt x
      rw [List.drop_eq_getElem_cons h]
      simp [L]
  simpa [L] using t

theorem Calc.lookup {N : Γ.I → ℕ} {B : ∀ x, Fin (N x) → Prop}
    (t : Calc Γ (fun x => List.ofFn fun i => bit (B x i)))
    (i : ∀ x, Fin (N x)) (hi : Num Γ (fun x => (i x).val)) :
    Truth Γ (fun x => B x (i x)) := by
  refine (t.read hi true).congr ?_
  intro x
  simp [(i x).isLt]

/-- Finite sets with uniformly computable sizes and canonical integer names. -/
structure Domain (Γ : World) where
  T : Γ.I → Type
  size : Γ.I → ℕ
  count : Num Γ size
  repr : ∀ x, T x ≃ Fin (size x)

def Domain.pull (D : Domain Γ) (π : Access Δ Γ) : Domain Δ where
  T x := D.T (π.get x)
  size x := D.size (π.get x)
  count := D.count.pull π
  repr x := D.repr (π.get x)

def Domain.fin {n : Γ.I → ℕ} (hn : Num Γ n) : Domain Γ where
  T x := Fin (n x)
  size := n
  count := hn
  repr _ := Equiv.refl _

def Domain.opt {n : Γ.I → ℕ} (hn : Num Γ n) : Domain Γ where
  T x := Option (Fin (n x))
  size x := n x + 1
  count := hn.succ
  repr _ := (finSuccEquiv _).symm

def Domain.prod (D E : Domain Γ) : Domain Γ where
  T x := D.T x × E.T x
  size x := D.size x * E.size x
  count := D.count.mul E.count
  repr x := (Equiv.prodCongr (D.repr x) (E.repr x)).trans finProdFinEquiv

def Val (D : Domain Γ) (a : ∀ x, D.T x) := Num Γ (fun x => (D.repr x (a x)).val)

section
variable {D E : Domain Γ} {a b : ∀ x, D.T x} {B : ∀ x, D.T x → Prop}

theorem Val.pull (p : Val D a) (π : Access Δ Γ) :
    Val (D.pull π) (fun x => a (π.get x)) := Num.pull p π

theorem Val.eq (p : Val D a) (q : Val D b) : Truth Γ (fun x => a x = b x) := by
  refine (Num.eq p q).congr ?_
  intro x
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq]

theorem Val.pair {b : ∀ x, E.T x} (p : Val D a) (q : Val E b) :
    Val (D.prod E) (fun x => (a x,b x)) := Num.add q (E.count.mul p)

theorem Val.decode (D : Domain Γ) (i : ∀ x, Fin (D.size x))
    (hi : Num Γ (fun x => (i x).val)) : Val D (fun x => (D.repr x).symm (i x)) := by
  unfold Val
  simpa only [Equiv.apply_symm_apply] using hi

theorem Truth.allD (D : Domain Γ) {B : ∀ x, D.T x → Prop}
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, D.T (π.get x)),
      Val (D.pull π) i → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∀ i, B x i) := by
  have u : Truth Γ (fun x => ∀ i, B x ((D.repr x).symm i)) :=
    Truth.allFin D.count (fun π i hi => body π _ (Val.decode (D.pull π) i hi))
  exact u.congr fun x => (D.repr x).symm.surjective.forall.symm

theorem Truth.exD (D : Domain Γ) {B : ∀ x, D.T x → Prop}
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, D.T (π.get x)),
      Val (D.pull π) i → Truth Δ (fun x => B (π.get x) (i x))) :
    Truth Γ (fun x => ∃ i, B x i) :=
  (Truth.allD D (B := fun x i => ¬ B x i)
    (fun π i hi => (body π i hi).not)).not.congr (by intro; simp)

theorem Val.unique (D : Domain Γ) (a : ∀ x, D.T x)
    (test : ∀ {Δ : World} (π : Access Δ Γ) (i : ∀ x, D.T (π.get x)),
      Val (D.pull π) i → Truth Δ (fun x => i x = a (π.get x))) :
    Val D a := by
  refine Num.unique D.count (fun x => (D.repr x (a x)).isLt) ?_
  intro Δ π i hi lt
  let t := fun x => (⟨i x,lt x⟩ : Fin (D.size (π.get x)))
  refine (test π _ (Val.decode (D.pull π) t hi)).congr ?_
  intro x
  change (D.repr (π.get x)).symm (t x) = a (π.get x) ↔ _
  rw [Equiv.symm_apply_eq,Fin.ext_iff]

theorem Val.fst {z : ∀ x, D.T x × E.T x} (p : Val (D.prod E) z) :
    Val D (fun x => (z x).1) := by
  refine Val.unique D _ ?_
  intro Δ π i hi
  have h : Truth Δ (fun x => ∃ j, (i x,j) = z (π.get x)) := by
    refine Truth.exD (E.pull π) ?_
    intro Θ ρ j hj
    exact ((hi.pull ρ).pair hj).eq (p.pull (π.comp ρ))
  exact h.congr (fun x => ⟨fun ⟨j,e⟩ => congrArg Prod.fst e, fun e =>
    ⟨(z (π.get x)).2,by rw [e]⟩⟩)

theorem Val.snd {z : ∀ x, D.T x × E.T x} (p : Val (D.prod E) z) :
    Val E (fun x => (z x).2) := by
  refine Val.unique E _ ?_
  intro Δ π i hi
  have h : Truth Δ (fun x => ∃ j, (j,i x) = z (π.get x)) := by
    refine Truth.exD (D.pull π) ?_
    intro Θ ρ j hj
    exact (hj.pair (hi.pull ρ)).eq (p.pull (π.comp ρ))
  exact h.congr (fun x => ⟨fun ⟨j,e⟩ => congrArg Prod.snd e, fun e =>
    ⟨(z (π.get x)).1,by rw [e]⟩⟩)

end

def Access.self (Γ : World) : Access Γ Γ where
  get x := x
  size _ := rfl
  depth := le_rfl
  given := id

/-- Uniform tests on a finite domain, including in extended input contexts. -/
def PredTest (D : Domain Γ) (P : ∀ x, D.T x → Prop) :=
  ∀ ⦃Δ : World⦄ (π : Access Δ Γ) (i : ∀ x, D.T (π.get x)),
    Val (D.pull π) i → Truth Δ (fun x => P (π.get x) (i x))

def RelTest (D : Domain Γ) (R : ∀ x, D.T x → D.T x → Prop) :=
  ∀ ⦃Δ : World⦄ (π : Access Δ Γ) {i j : ∀ x, D.T (π.get x)},
    Val (D.pull π) i → Val (D.pull π) j → Truth Δ (fun x => R (π.get x) (i x) (j x))

def table (D : Domain Γ) (P : ∀ x, D.T x → Prop) (x : Γ.I) : Bits :=
  List.ofFn fun i => bit (P x ((D.repr x).symm i))

section
variable {D : Domain Γ} {B : ∀ x, D.T x → Prop} {A : ∀ x, D.T x → D.T x → Prop}
  {a b : ∀ x, D.T x}

theorem PredTest.pull (h : PredTest D B) (π : Access Δ Γ) :
    PredTest (D.pull π) (fun x => B (π.get x)) :=
  fun {_} ρ i hi => h (π.comp ρ) i hi

theorem RelTest.pull (h : RelTest D A) (π : Access Δ Γ) :
    RelTest (D.pull π) (fun x => A (π.get x)) :=
  fun {_} ρ {_ _} hi hj => h (π.comp ρ) hi hj

theorem PredTest.atVal (h : PredTest D B) (v : Val D a) :
    Truth Γ (fun x => B x (a x)) := h (.self Γ) a v

theorem RelTest.atVal (h : RelTest D A) (v : Val D a) (w : Val D b) :
    Truth Γ (fun x => A x (a x) (b x)) := h (.self Γ) v w

theorem RelTest.reverse (h : RelTest D A) :
    RelTest D (fun x i j => A x j i) := fun {_} π {_ _} vi vj => h π vj vi

theorem PredTest.make (h : PredTest D B) : Calc Γ (table D B) :=
  Calc.tabulate (B := fun x i => B x ((D.repr x).symm i)) D.count
    (fun π i hi => h π _ (Val.decode (D.pull π) i hi))

theorem PredTest.ofTable (D : Domain Γ) (B : ∀ x, D.T x → Prop)
    (t : Calc Γ (table D B)) : PredTest D B := by
  intro Δ π i hi
  have u := Calc.lookup (B := fun x j => B (π.get x) ((D.repr (π.get x)).symm j))
    (t.pull π) (fun x => D.repr (π.get x) (i x)) hi
  simpa only [Equiv.symm_apply_apply] using u

theorem PredTest.iterate {N : Γ.I → ℕ} (base : PredTest D B) (hn : Num Γ N)
    (step : ∀ x, (D.T x → Prop) → D.T x → Prop)
    (step_ok : ∀ {Δ : World} (π : Access Δ Γ) (U : ∀ x, D.T (π.get x) → Prop),
      PredTest (D.pull π) U → PredTest (D.pull π) (fun x => step (π.get x) (U x))) :
    PredTest D (fun x => (step x)^[N x] (B x)) := by
  let row := fun (x : Γ.I) (i : ℕ) => (step x)^[N x-i] (B x)
  let F := fun (x : Γ.I) (i : ℕ) => table D (fun y => row y i) x
  have computed : Calc Γ (fun x => F x 0) := by
    refine Calc.fold F hn ?_ D.count.small ?_ ?_
    · refine base.make.congr ?_
      intro x
      simp [F,table,row]
    · intro x i hi
      simp [F,table]
    · intro Δ π idx _ lt old
      let U := fun x => row (π.get x) (idx x+1)
      have available : PredTest (D.pull π) U := PredTest.ofTable _ _ old
      refine (step_ok π U available).make.congr ?_
      intro x
      have h : row (π.get x) (idx x) = step (π.get x) (U x) := by
        have := lt x
        simp only [U,row]
        conv => lhs; rw [show N (π.get x) - idx x = N (π.get x) - (idx x+1) + 1 by omega,
          Function.iterate_succ_apply']
      simp only [F,table,h,Domain.pull]
      rfl
  exact PredTest.ofTable _ _ computed

theorem RelTest.pred (s : RelTest D A) :
    PredTest (D.prod D) (fun x p => A x p.1 p.2) := by
  intro Δ π i hi
  have t : Val ((D.pull π).prod (D.pull π)) i := hi
  exact s π t.fst t.snd

theorem PredTest.rel {U : ∀ x, D.T x × D.T x → Prop} (s : PredTest (D.prod D) U) :
    RelTest D (fun x i j => U x (i,j)) :=
  fun {_} π {_ _} hi hj => s π _ (hi.pair hj)

theorem RelTest.iterate {N : Γ.I → ℕ} (base : RelTest D A) (hn : Num Γ N)
    (step : ∀ x, (D.T x → D.T x → Prop) → D.T x → D.T x → Prop)
    (step_ok : ∀ {Δ : World} (π : Access Δ Γ) (U : ∀ x, D.T (π.get x) → D.T (π.get x) → Prop),
      RelTest (D.pull π) U → RelTest (D.pull π) (fun x => step (π.get x) (U x))) :
    RelTest D (fun x => (step x)^[N x] (A x)) := by
  let update := fun x (U : D.T x × D.T x → Prop) (p : D.T x × D.T x) =>
    step x (fun a b => U (a,b)) p.1 p.2
  have it := base.pred.iterate hn update (fun π U u => (step_ok π _ (PredTest.rel
    (D := D.pull π) u)).pred)
  have eq : ∀ x k, (update x)^[k] (fun p => A x p.1 p.2) =
      fun p => (step x)^[k] (A x) p.1 p.2 := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
  change PredTest (D.prod D) (fun x => (update x)^[N x] (fun p => A x p.1 p.2)) at it
  simp only [eq] at it
  exact it.rel

end

section
variable {α : Type} (r : α → α → Prop) (a : α)

def expand (U : α → Prop) (b : α) : Prop := U b ∨ ∃ c, U c ∧ r c b

def wave (k : ℕ) : α → Prop := (expand r)^[k] (fun b => b = a)

theorem wave_succ (k : ℕ) : wave r a (k+1) = expand r (wave r a k) :=
  Function.iterate_succ_apply' _ _ _

theorem wave_in (k : ℕ) : wave r a k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wave_succ]; exact .inl ih

theorem wave_grows [Fintype α] (k : ℕ) :
    wave r a (k+1) = wave r a k ∨
      k+1 ≤ (Finset.univ.filter (wave r a k)).card := by
  induction k with
  | zero =>
    exact .inr (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,wave_in r a 0⟩⟩)
  | succ k ih =>
    by_cases e : wave r a (k+1) = wave r a k
    · left
      rw [wave_succ r a (k+1), e]
      exact (wave_succ r a k).symm.trans e
    right
    apply lt_of_le_of_lt (ih.resolve_left e)
    apply Finset.card_lt_card
    refine ⟨?_,?_⟩
    · intro b h
      rw [wave_succ]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl (Finset.mem_filter.mp h).2⟩
    · intro sub
      apply e
      funext b
      apply propext
      refine ⟨fun h => (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2,?_⟩
      rw [wave_succ]
      exact Or.inl

theorem wave_iff {N : ℕ} (rep : α ≃ Fin N) (b : α) :
    wave r a N b ↔ Relation.ReflTransGen r a b := by
  let : Fintype α := Fintype.ofEquiv _ rep.symm
  have bound : (Finset.univ.filter (wave r a N)).card ≤ N := by
    have u := Finset.card_filter_le Finset.univ (wave r a N)
    rwa [Finset.card_univ,Fintype.card_congr rep,Fintype.card_fin] at u
  have fix := (wave_grows r a N).resolve_right (by omega)
  constructor
  · have sound : ∀ k c, wave r a k c → Relation.ReflTransGen r a c := by
      intro k
      induction k with
      | zero =>
        intro c e
        change c = a at e
        rw [e]
      | succ k ih =>
        rw [wave_succ]
        rintro c (e|⟨d,w,h⟩)
        · exact ih _ e
        · exact .tail (ih _ w) h
    exact sound N b
  · intro path
    induction path with
    | refl => exact wave_in _ _ _
    | @tail c d _ e ih =>
      rw [← fix,wave_succ]
      exact .inr ⟨c,ih,e⟩

end

section
variable {D : Domain Γ} {B : ∀ x, D.T x → Prop} {A : ∀ x, D.T x → D.T x → Prop}
  {a b : ∀ x, D.T x}

theorem RelTest.expand (h : RelTest D A) (s : PredTest D B) :
    PredTest D (fun x => RayMachine.expand (A x) (B x)) := by
  intro Δ π i hi
  refine (s π i hi).or ?_
  refine Truth.exD (D.pull π) ?_
  intro Θ ρ j hj
  exact (s (π.comp ρ) j hj).and (h (π.comp ρ) hj (hi.pull ρ))

theorem RelTest.wave (h : RelTest D A) (ha : Val D a) :
    PredTest D (fun x => RayMachine.wave (A x) (a x) (D.size x)) := by
  have start : PredTest D (fun x i => i = a x) := fun {_} π _ hi => hi.eq (ha.pull π)
  exact start.iterate D.count (fun x => RayMachine.expand (A x))
    (fun π _ s => (h.pull π).expand s)

theorem RelTest.reach (h : RelTest D A) :
    RelTest D (fun x => Relation.ReflTransGen (A x)) := by
  intro Δ π i j hi hj
  refine (((h.pull π).wave hi).atVal hj).congr ?_
  intro x
  exact wave_iff _ _ (D.repr (π.get x)) _

end

def restricted (Γ : World) (P : Γ.I → Prop) : World where
  I := { x // P x }
  size x := Γ.size x.val
  depth := Γ.depth
  given x := Γ.given x.val
  frame := Γ.frame
  space x := Γ.space x.val

def inclusion (Γ : World) (P : Γ.I → Prop) : Access (restricted Γ P) Γ where
  get x := x.val
  size _ := rfl
  depth := le_rfl
  given := id

theorem Truth.guard (s : Truth Γ P) {B : ∀ x, P x → Prop}
    (q : Truth (restricted Γ P) (fun x => B x.val x.property)) :
    Truth Γ (fun x => ∃ h : P x, B x h) := by
  intro k hk
  obtain ⟨c,m,u⟩ := s k hk
  obtain ⟨d,l,v⟩ := q k hk
  let test := fun (o : Option Bool) => o.getD false
  refine ⟨.seq c (.cond k test (.seq (wipe k) d) .skip),m+l+6,fun x S giv clr => ?_⟩
  have start := u x S giv clr
  have clear := run_wipe (write S k [bit (P x)]) k
  rw [overwrite,restore clr.here,get_write,List.length_singleton] at clear
  dsimp only
  by_cases hp : P x
  · have guard : test ((write S k [bit (P x)]) k).head? = true := by simp [test,hp]
    have eq : (∃ h : P x, B x h) = B x hp :=
      propext ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩
    rw [eq]
    have r : Run d S (write S k [bit (B x hp)]) (l.eval (Γ.size x)) :=
      v ⟨x,hp⟩ S giv clr
    exact (Run.seq start (Run.yes (q := .skip) guard (clear.seq r))).mono (by simp; omega)
  · have guard : test ((write S k [bit (P x)]) k).head? = false := by simp [test,hp]
    have eq : (∃ h : P x, B x h) = P x :=
      propext ⟨fun ⟨h,_⟩ => h,fun h => (hp h).elim⟩
    rw [eq]
    exact (Run.seq start (Run.no (p := .seq (wipe k) d) guard .skip)).mono (by simp; omega)

def raw : World where
  I := Bits
  size := List.length
  depth := 1
  given x S := S 0 = x
  frame := by
    intro x S i v h hi
    rw [get_other (by omega : 0 ≠ i)]
    exact h
  space := by
    intro x
    refine ⟨lone x,rfl,?_⟩
    intro j le
    simp [lone,show j ≠ 0 by omega]

theorem raw_input : Calc raw (fun x => x) := by
  refine Calc.stack 0 (by exact Nat.zero_lt_one) Polynomial.X (fun _ _ h => h) ?_
  intro x
  rw [Polynomial.eval_X]
  exact le_rfl

def finish : Code := .seq (wipe 0) (transfer 1 0)

theorem run_finish (s : Bits) (b : Bool) :
    Run finish (write (lone s) 1 [b]) (lone [b]) (2*s.length+8) := by
  let S := write (lone s) 1 [b]
  have a := run_wipe S 0
  have e : S 0 = s := rfl
  rw [e] at a
  have t := run_transfer (write S 0 []) (show 1 ≠ 0 by decide)
  have h : write S 0 [] 1 = [b] := by rfl
  have out : write (write (write S 0 []) 1 []) 0 [b] = lone [b] := by
    unfold S
    rw [exchange _ [] [] (show 0 ≠ 1 by decide),overwrite,overwrite,
      restore (show lone s 1 = [] by rfl)]
    funext j
    by_cases z : j = 0
    · subst j
      rfl
    · simp [get_other z,lone,z]
  rw [h,get_write,List.append_nil,List.reverse_singleton,out] at t
  exact (a.seq t).mono (by simp; omega)

theorem polytime {f : Bits → Bool} (s : Calc raw (fun x => [f x])) :
    ∃ m : TM2ComputableInPolyTime id (fun b : Bool => [b]) f, ∀ i, Finite (m.tm.Γ i) := by
  obtain ⟨c,p,h⟩ := s 1 le_rfl
  let comp := Code.seq c finish
  let cost : Poly := p + 2 * Polynomial.X + 10
  let aux : TM2ComputableAux Bool Bool := ⟨machine comp,Equiv.refl Bool,Equiv.refl Bool⟩
  refine ⟨⟨aux,cost,fun x => ?_⟩,fun _ => (inferInstance : Finite Bool)⟩
  have clear : Clear (lone x) 1 := by
    intro j le
    simp [lone,show j ≠ 0 by omega]
  have init : Run c (lone x) (write (lone x) 1 [f x]) (p.eval x.length) :=
    h x (lone x) rfl clear
  have all := Classical.choice (machine_run comp x [f x] (init.seq (run_finish x (f x))))
  change TM2OutputsInTime (machine comp) (@List.map Bool Bool id x) (some [f x]) (cost.eval x.length)
  rw [List.map_id,show cost.eval x.length = 1 + p.eval x.length + (2*x.length+8)+1 by
    simp [cost]; omega]
  exact all

open RayOrder
section
variable {sz : Γ.I → ℕ} {hn : Num Γ sz}
  {H B : ∀ x, V (sz x) → Prop}
  {A L : ∀ x, V (sz x) → V (sz x) → Prop}
  {aa bb cc dd : ∀ x, V (sz x)}

theorem PredTest.onV (h : PredTest (.fin hn) H) (π : Access Δ Γ)
    {a : ∀ x, V (sz (π.get x))} (ha : Val (.fin (hn.pull π)) a) :
    Truth Δ (fun x => H (π.get x) (a x)) := h π a ha

theorem Val.vlt (s : Val (.fin hn) aa) (t : Val (.fin hn) bb) :
    Truth Γ (fun x => aa x < bb x) := Num.lt s t

theorem Val.vle (s : Val (.fin hn) aa) (t : Val (.fin hn) bb) :
    Truth Γ (fun x => aa x ≤ bb x) := Num.le s t

theorem Val.some (s : Val (.fin hn) aa) :
    Val (.opt hn) (fun x => Option.some (aa x)) := by
  change Num Γ (fun x => ((finSuccEquiv _).symm (Option.some (aa x))).val)
  simp only [finSuccEquiv_symm_some,Fin.val_succ]
  exact Num.succ s

theorem Val.none (hn : Num Γ sz) : Val (.opt hn) (fun _ => Option.none) := by
  unfold Val
  exact Num.const 0

theorem RelTest.subrow (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x => Subrow (A x)) := by
  intro Δ π g h cg ch
  unfold Subrow
  refine Truth.allD (.fin (hn.pull π)) ?_
  intro Θ ρ i ci
  exact (s (π.comp ρ) (cg.pull ρ) ci).imp (s (π.comp ρ) (ch.pull ρ) ci)

theorem RelTest.apart (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x => Apart (A x)) := by
  intro Δ π g h cg ch
  exact (s.subrow π cg ch).not.and (s.subrow π ch cg).not

theorem RelTest.dom (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x => Dom (A x)) := by
  intro Δ π g h cg ch
  exact (s.subrow π ch cg).and ((s.subrow π cg ch).not.or (Num.lt ch cg))

theorem RelTest.front (s : RelTest (.fin hn) A) (t : RelTest (.fin hn) L) :
    RelTest (.fin hn) (fun x => Front (A x) (L x)) := by
  intro Δ π g h cg ch
  exact (s.dom π cg ch).or (t π cg ch)

theorem RelTest.box (s : RelTest (.fin hn) A)
    (ha : Val (.fin hn) aa) (hb : Val (.fin hn) bb) (hc : Val (.fin hn) cc)
    (hd : Val (.fin hn) dd) : Truth Γ (fun x => Box (A x) (aa x) (bb x) (cc x) (dd x)) :=
  (s.atVal ha hc).and ((s.atVal ha hd).not.and
    ((s.atVal hb hd).and (s.atVal hb hc).not))

theorem RelTest.twoSteps (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x i j => ∃ k, A x i k ∧ A x k j) := by
  intro Δ π i j ci cj
  refine Truth.exD (.fin (hn.pull π)) ?_
  intro Θ ρ k ck
  exact (s (π.comp ρ) (ci.pull ρ) ck).and (s (π.comp ρ) ck (cj.pull ρ))

theorem RelTest.square (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x => Square (A x)) := by
  intro Δ π i j ci cj
  exact (s π ci cj).or (s.twoSteps π ci cj)

theorem Truth.allPair (hn : Num Γ sz) {L : ∀ x, V (sz x) → V (sz x) → Prop}
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i j : ∀ x, V (sz (π.get x))),
      Val (.fin (hn.pull π)) i → Val (.fin (hn.pull π)) j →
      Truth Δ (fun x => L (π.get x) (i x) (j x))) :
    Truth Γ (fun x => ∀ i j, L x i j) := by
  refine Truth.allD (.fin hn) ?_
  intro Δ π i hi
  refine Truth.allD (.fin (hn.pull π)) ?_
  intro Θ ρ j hj
  exact body (π.comp ρ) _ _ (hi.pull ρ) hj

theorem Truth.exPair (hn : Num Γ sz) {L : ∀ x, V (sz x) → V (sz x) → Prop}
    (body : ∀ {Δ : World} (π : Access Δ Γ) (i j : ∀ x, V (sz (π.get x))),
      Val (.fin (hn.pull π)) i → Val (.fin (hn.pull π)) j →
      Truth Δ (fun x => L (π.get x) (i x) (j x))) :
    Truth Γ (fun x => ∃ i j, L x i j) := by
  refine Truth.exD (.fin hn) ?_
  intro Δ π i hi
  refine Truth.exD (.fin (hn.pull π)) ?_
  intro Θ ρ j hj
  exact body (π.comp ρ) _ _ (hi.pull ρ) hj

theorem RelTest.chain (s : RelTest (.fin hn) A) :
    Truth Γ (fun x => Chain (A x)) := by
  have u : Truth Γ (fun x => ∀ g h k, A x g h → A x h k → A x g k) := by
    refine Truth.allPair hn ?_
    intro Δ π g h cg ch
    refine Truth.allD (.fin (hn.pull π)) ?_
    intro Θ ρ k ck
    exact ((s π cg ch).pull ρ).imp ((s (π.comp ρ) (ch.pull ρ) ck).imp
      (s (π.comp ρ) (cg.pull ρ) ck))
  exact u

theorem PredTest.free (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) : RelTest (.fin hn) (fun x => Free (H x) (A x) (L x)) := by
  intro Δ π i j ci cj
  exact (h π i ci).and ((h π j cj).and ((s.apart π ci cj).and
    ((t π ci cj).not.and (t π cj ci).not)))

theorem PredTest.first (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) : RelTest (.fin hn) (fun x => First (H x) (A x) (L x)) := by
  intro Δ π i j ci cj
  refine (h.free s t π ci cj).and ?_
  refine Truth.allPair (hn.pull π) ?_
  intro Θ ρ g k cg ck
  exact (h.free s t (π.comp ρ) cg ck).imp ((Num.le (ci.pull ρ) cg).and
    (((ci.pull ρ).eq cg).imp (Num.le (cj.pull ρ) ck)))

/-- The graph of forced comparisons, on ordered pairs of rows. -/
def tied {k : ℕ} (H : V k → Prop) (A : V k → V k → Prop)
    (p q : V k × V k) : Prop :=
  H p.1 ∧ H p.2 ∧ H q.1 ∧ H q.2 ∧ ∃ a b, Box A p.1 p.2 a b ∧ Box A q.1 q.2 a b

theorem tied_link {k : ℕ} (H : V k → Prop) (A : V k → V k → Prop)
    (g h : V k) (p : V k × V k) :
    Relation.ReflTransGen (tied H A) (g,h) p ↔ Link H A g h p.1 p.2 := by
  constructor
  · intro w
    induction w with
    | refl => exact .refl
    | @tail u v _ e ih =>
      obtain ⟨hu,hu',hv,hv',a,b,bc,dc⟩ := e
      have mid : Box A v.1 u.2 a b := ⟨dc.1,dc.2.1,bc.2.2⟩
      exact .right (.left ih hu hu' hv bc mid) hv hu' hv' mid dc
  · obtain ⟨i,j⟩ := p
    change Link H A g h i j → _
    intro w
    induction w with
    | refl => exact .refl
    | left _ hg hh hk p q ih => exact .tail ih ⟨hg,hh,hk,hh,_,_,p,q⟩
    | right _ hg hh hk p q ih => exact .tail ih ⟨hg,hh,hg,hk,_,_,p,q⟩

theorem PredTest.tied (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A) :
    RelTest ((Domain.fin hn).prod (.fin hn)) (fun x => RayMachine.tied (H x) (A x)) := by
  intro Δ π p q cp cq
  have p' : Val ((Domain.fin (hn.pull π)).prod (.fin (hn.pull π))) p := cp
  have q' : Val ((Domain.fin (hn.pull π)).prod (.fin (hn.pull π))) q := cq
  refine (h π _ p'.fst).and ((h π _ p'.snd).and ((h π _ q'.fst).and ((h π _ q'.snd).and ?_)))
  refine Truth.exPair (hn.pull π) ?_
  intro Θ ρ a b ca cb
  have mat : RelTest (.fin (hn.pull (π.comp ρ))) (fun x => A (π.get (ρ.get x))) := s.pull (π.comp ρ)
  exact (mat.box (p'.fst.pull ρ) (p'.snd.pull ρ) ca cb).and
    (mat.box (q'.fst.pull ρ) (q'.snd.pull ρ) ca cb)

theorem PredTest.link (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (g : Val (.fin hn) aa) (j : Val (.fin hn) bb)
    (u : Val (.fin hn) cc) (w : Val (.fin hn) dd) :
    Truth Γ (fun x => Link (H x) (A x) (aa x) (bb x) (cc x) (dd x)) :=
  ((h.tied s).reach.atVal (g.pair j) (u.pair w)).congr fun x => tied_link _ _ _ _ (cc x,dd x)

theorem PredTest.atFin (h : PredTest (.fin hn) H) (π : Access Δ Γ) :
    PredTest (.fin (hn.pull π)) (fun x => H (π.get x)) := h.pull π

theorem RelTest.atFin (h : RelTest (.fin hn) A) (π : Access Δ Γ) :
    RelTest (.fin (hn.pull π)) (fun x => A (π.get x)) := h.pull π

theorem PredTest.advance (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) :
    RelTest (.fin hn) (fun x => Advance (H x) (A x) (L x)) := by
  intro Δ π i j ci cj
  refine (t.square π ci cj).or ((t.chain.pull π).and ?_)
  refine Truth.exPair (hn.pull π) ?_
  intro Θ ρ g k cg ck
  exact (h.first s t (π.comp ρ) cg ck).and
    ((h.atFin (π.comp ρ)).link (s.atFin (π.comp ρ)) cg ck (ci.pull ρ) (cj.pull ρ))

theorem PredTest.greedy (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A) :
    RelTest (.fin hn) (fun x => Greedy (H x) (A x)) := by
  have empty : RelTest (.fin hn) (fun x => @EmptyRel (sz x)) := by
    intro Δ π i j ci cj
    exact .const False
  exact empty.iterate (hn.mul hn) (fun x => Advance (H x) (A x))
    (fun π _ t => (h.atFin π).advance (s.atFin π) t)

theorem PredTest.orientation (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) : Truth Γ (fun x => Orientation (H x) (A x) (L x)) := by
  have valid : Truth Γ (fun x => ∀ g k, L x g k → H x g ∧ H x k ∧ Apart (A x) g k) := by
    refine Truth.allPair hn ?_
    intro Δ π g k cg ck
    exact (t π cg ck).imp ((h π g cg).and ((h π k ck).and (s.apart π cg ck)))
  have asymm : Truth Γ (fun x => ∀ g k, L x g k → ¬ L x k g) := by
    refine Truth.allPair hn ?_
    intro Δ π g k cg ck
    exact (t π cg ck).imp (t π ck cg).not
  have total : Truth Γ (fun x => ∀ g k, H x g → H x k → Apart (A x) g k →
      L x g k ∨ L x k g) := by
    refine Truth.allPair hn ?_
    intro Δ π g k cg ck
    exact (h π g cg).imp ((h π k ck).imp ((s.apart π cg ck).imp
      ((t π cg ck).or (t π ck cg))))
  have force : Truth Γ (fun x => ∀ g k i j a b, L x g k → H x i → H x j →
      Box (A x) g k a b → Box (A x) i j a b → L x i j) := by
    refine Truth.allPair hn ?_
    intro Δ π g k cg ck
    refine Truth.allPair (hn.pull π) ?_
    intro Θ ρ i j ci cj
    refine Truth.allPair (hn.pull (π.comp ρ)) ?_
    intro Ξ σ a b ca cb
    let τ := (π.comp ρ).comp σ
    have z := s.atFin τ
    exact ((t π cg ck).pull (ρ.comp σ)).imp (((h (π.comp ρ) i ci).pull σ).imp
      (((h (π.comp ρ) j cj).pull σ).imp
      ((z.box (cg.pull (ρ.comp σ)) (ck.pull (ρ.comp σ)) ca cb).imp
      ((z.box (ci.pull σ) (cj.pull σ) ca cb).imp ((t (π.comp ρ) ci cj).pull σ)))))
  refine (valid.and (asymm.and (total.and (t.chain.and force)))).congr ?_
  intro x
  constructor
  · rintro ⟨v,a,w,c,f⟩
    exact ⟨@v,@a,@w,@c,@f⟩
  · intro o
    exact ⟨@o.valid,@o.asymm,@o.total,@o.trans,@o.force⟩

theorem PredTest.step (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) (w : PredTest (.fin hn) B)
    (ci : Val (.fin hn) aa) (q : Prop) :
    Truth Γ (fun x => Step (H x) (A x) (L x) (B x) (aa x) q) := by
  have top : Truth Γ (fun x => ∀ j, B x j → aa x ≠ j →
      Dom (A x) (aa x) j ∨ (Apart (A x) (aa x) j ∧ (L x (aa x) j ↔ q))) := by
    refine Truth.allD (.fin hn) ?_
    intro Δ π j cj
    exact (w π j cj).imp (((ci.pull π).eq cj).not.imp
      ((s.dom π (ci.pull π) cj).or ((s.apart π (ci.pull π) cj).and
        ((t π (ci.pull π) cj).iff (.const q)))))
  have same : Truth Γ (fun x => ∀ g, H x g → ¬ B x g → ∀ k, B x k → ∀ a b,
      Box (A x) g (aa x) a b → A x k a → ¬ (L x g (aa x) ↔ q)) := by
    refine Truth.allD (.fin hn) ?_
    intro Δ π g cg
    refine (h π g cg).imp ((w π g cg).not.imp ?_)
    refine Truth.allD (.fin (hn.pull π)) ?_
    intro Θ ρ k ck
    refine (w (π.comp ρ) k ck).imp ?_
    refine Truth.allPair (hn.pull (π.comp ρ)) ?_
    intro Ξ σ a b ca cb
    let τ := (π.comp ρ).comp σ
    exact ((s.atFin τ).box (cg.pull (ρ.comp σ)) (ci.pull τ) ca cb).imp
      ((s τ (ck.pull σ) ca).imp (((t π cg (ci.pull π)).pull (ρ.comp σ)).iff (.const q)).not)
  have opp : Truth Γ (fun x => ∀ g, H x g → ¬ B x g → ∀ k, B x k → ∀ a b,
      A x g a → ¬ A x g b → A x (aa x) a → ¬ A x (aa x) b → A x k b → (L x g k ↔ q)) := by
    refine Truth.allD (.fin hn) ?_
    intro Δ π g cg
    refine (h π g cg).imp ((w π g cg).not.imp ?_)
    refine Truth.allD (.fin (hn.pull π)) ?_
    intro Θ ρ k ck
    refine (w (π.comp ρ) k ck).imp ?_
    refine Truth.allPair (hn.pull (π.comp ρ)) ?_
    intro Ξ σ a b ca cb
    let τ := (π.comp ρ).comp σ
    have g' := cg.pull (ρ.comp σ)
    exact (s τ g' ca).imp ((s τ g' cb).not.imp ((s τ (ci.pull τ) ca).imp
      ((s τ (ci.pull τ) cb).not.imp ((s τ (ck.pull σ) cb).imp
      ((t τ g' (ck.pull σ)).iff (.const q))))))
  refine ((w.atVal ci).and (top.and (same.and opp))).congr ?_
  intro x
  exact ⟨fun ⟨i,a,b,c⟩ => ⟨i,a,b,c⟩, fun e => ⟨e.mem,e.top,e.same,e.opp⟩⟩

abbrev cells (hn : Num Γ sz) := (Domain.opt hn).prod (.opt hn)

theorem RelTest.after {ptr : ∀ x, Option (V (sz x))} (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) (p : Val (.opt hn) ptr) :
    PredTest (.fin hn) (fun x => After (A x) (L x) (ptr x)) := by
  intro Δ π i ci
  unfold After
  refine Truth.allD (.fin (hn.pull π)) ?_
  intro Θ ρ j cj
  have vj : Val (.fin (hn.pull (π.comp ρ))) j := cj
  exact ((p.pull (π.comp ρ)).eq vj.some).imp (s.front t (π.comp ρ) cj (ci.pull ρ))

theorem PredTest.remaining {ptr : ∀ x, Cell (sz x)} (h : PredTest (.fin hn) H)
    (s : RelTest (.fin hn) A) (t : RelTest (.fin hn) L) (p : Val (cells hn) ptr) :
    PredTest (.fin hn) (fun x => Remaining (H x) (A x) (L x) (ptr x)) := by
  intro Δ π i ci
  exact (h π i ci).and ((s.after t p.fst π i ci).and (s.after t.reverse p.snd π i ci))

theorem PredTest.edge (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) : RelTest (cells hn) (fun x => Edge (H x) (A x) (L x)) := by
  intro Δ π p q cp cq
  have p' : Val (cells (hn.pull π)) p := cp
  have w := (h.atFin π).remaining (s.atFin π) (t.atFin π) p'
  unfold Edge
  refine Truth.or ?_ ?_
  · refine Truth.exD (.fin (hn.pull π)) ?_
    intro Θ ρ i ci
    let τ := π.comp ρ
    have vi : Val (.fin (hn.pull τ)) i := ci
    exact ((h.atFin τ).step (s.atFin τ) (t.atFin τ) (w.atFin ρ) vi True).and
      ((cq.pull ρ).eq (vi.some.pair (p'.snd.pull ρ)))
  · refine Truth.exD (.fin (hn.pull π)) ?_
    intro Θ ρ i ci
    let τ := π.comp ρ
    have vi : Val (.fin (hn.pull τ)) i := ci
    exact ((h.atFin τ).step (s.atFin τ) (t.atFin τ) (w.atFin ρ) vi False).and
      ((cq.pull ρ).eq ((p'.fst.pull ρ).pair vi.some))

theorem PredTest.traversal (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A)
    (t : RelTest (.fin hn) L) : Truth Γ (fun x => Traversal (H x) (A x) (L x)) := by
  unfold Traversal
  refine Truth.exD (cells hn) ?_
  intro Δ π p cp
  have init := (Val.none hn).pair (Val.none hn)
  refine ((h.edge s t).reach π (init.pull π) cp).and ?_
  refine Truth.allD (.fin (hn.pull π)) ?_
  intro Θ ρ i ci
  exact ((h.atFin π).remaining (s.atFin π) (t.atFin π) cp ρ i ci).not

theorem PredTest.rows (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A) :
    Truth Γ (fun x => TestRows (H x) (A x)) :=
  (h.orientation s (h.greedy s)).and (h.traversal s (h.greedy s))

theorem RelTest.corner (s : RelTest (.fin hn) A)
    (ca : Val (.fin hn) aa) (cb : Val (.fin hn) bb) (cc' : Val (.fin hn) cc) :
    Truth Γ (fun x => ∃ a, A x (aa x) a ∧ A x (bb x) a ∧ ¬ A x (cc x) a) := by
  refine Truth.exD (.fin hn) ?_
  intro Δ π i ci
  exact (s π (ca.pull π) ci).and ((s π (cb.pull π) ci).and (s π (cc'.pull π) ci).not)

theorem PredTest.six (h : PredTest (.fin hn) H) (s : RelTest (.fin hn) A) :
    Truth Γ (fun x => Six (H x) (A x)) := by
  unfold Six
  refine Truth.exPair hn ?_
  intro Δ π i j ci cj
  refine Truth.exD (.fin (hn.pull π)) ?_
  intro Θ ρ k ck
  have t := s.atFin (π.comp ρ)
  have vi := ci.pull ρ
  have vj := cj.pull ρ
  exact ((h π i ci).pull ρ).and (((h π j cj).pull ρ).and ((h (π.comp ρ) k ck).and
    ((t.corner vi ck vj).and ((t.corner vi vj ck).and (t.corner vj ck vi)))))

variable {G : ∀ x, SimpleGraph (V (sz x))}

theorem RelTest.localRows (s : RelTest (.fin hn) (fun x => (G x).Adj))
    (cr : Val (.fin hn) aa) (b : Bool) :
    PredTest (.fin hn) (fun x => LocalRows (G x) (aa x) b) := by
  intro Δ π i ci
  exact (s.reach π (cr.pull π) ci).and
    ((s.twoSteps.reach π (cr.pull π) ci).iff (.const (b = true)))

theorem RelTest.bOn (s : RelTest (.fin hn) (fun x => (G x).Adj))
    (cr : Val (.fin hn) aa) (h : PredTest (.fin hn) H) :
    Truth Γ (fun x => BOn (G x) (Connected (G x) (aa x)) (H x)) := by
  unfold BOn
  refine Truth.allPair hn ?_
  intro Δ π i j ci cj
  exact (s.reach π (cr.pull π) ci).imp
    ((s π ci cj).imp ((h π i ci).iff (h π j cj).not))

theorem Truth.exBool {B : Γ.I → Bool → Prop} (s : ∀ b, Truth Γ (fun x => B x b)) :
    Truth Γ (fun x => ∃ b, B x b) := by
  refine ((s false).or (s true)).congr ?_
  intro x
  exact ⟨fun e => e.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),
    by rintro ⟨(_|_),h⟩; exact .inl h; exact .inr h⟩

theorem RelTest.atRoot (s : RelTest (.fin hn) (fun x => (G x).Adj))
    (cz : Val (.fin hn) aa) (cr : Val (.fin hn) bb) :
    Truth Γ (fun x => TestAt (G x) (aa x) (bb x)) := by
  unfold TestAt
  refine Truth.exBool ?_
  intro b
  have u := s.localRows cr b
  exact (s.bOn cr u).and ((u.rows s).and ((s.reach.atVal cz cr).or (u.six s).not))

theorem RelTest.graph (s : RelTest (.fin hn) (fun x => (G x).Adj)) :
    Truth Γ (fun x => TestGraph (G x)) := by
  unfold TestGraph
  refine Truth.or ?_ ?_
  · refine Truth.allD (.fin hn) ?_
    intro Δ π i ci
    exact .const False
  · refine Truth.exD (.fin hn) ?_
    intro Δ π z cz
    refine Truth.allD (.fin (hn.pull π)) ?_
    intro Θ ρ r cr
    exact RelTest.atRoot (G := fun x => G (π.get (ρ.get x))) (s.atFin (π.comp ρ))
      (cz.pull ρ) cr

end

theorem sameBit (s : Calc Γ f) (p : Num Γ u) (q : Num Γ v) :
    Truth Γ (fun x => (f x)[u x]? = (f x)[v x]?) := by
  refine (((s.read p true).iff (s.read q true)).and
    ((s.read p false).iff (s.read q false))).congr ?_
  intro x
  generalize (f x)[u x]? = a
  generalize (f x)[v x]? = b
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> simp

theorem wellFormed {sz : Γ.I → ℕ} (s : Calc Γ f) (hn : Num Γ sz) :
    Truth Γ (fun x => h3_WellFormed (f x) (sz x)) := by
  unfold h3_WellFormed
  refine (s.length.eq (hn.mul hn)).and (Truth.and ?_ ?_)
  · refine Truth.allLt hn ?_
    intro Δ π i ci _
    refine Truth.allLt (hn.pull π) ?_
    intro Θ ρ j cj _
    have num := hn.pull (π.comp ρ)
    have vi := ci.pull ρ
    exact sameBit (s.pull (π.comp ρ)) ((vi.mul num).add cj) ((cj.mul num).add vi)
  · refine Truth.allLt hn ?_
    intro Δ π i ci _
    exact (s.pull π).read ((ci.mul (hn.pull π)).add ci) false

theorem decodedTest {sz : Γ.I → ℕ} (s : Calc Γ f) (hn : Num Γ sz)
    (wf : ∀ x, h3_WellFormed (f x) (sz x)) :
    Truth Γ (fun x => TestGraph (h3_decode (f x) (sz x) (wf x))) := by
  refine RelTest.graph (hn := hn) (G := fun x => h3_decode (f x) (sz x) (wf x)) ?_
  intro Δ π i j ci cj
  have vi : Num Δ (fun x => (i x).val) := ci
  have vj : Num Δ (fun x => (j x).val) := cj
  exact (s.pull π).read ((vi.mul (hn.pull π)).add vj) true

theorem matrixTest {sz : Γ.I → ℕ} (s : Calc Γ f) (hn : Num Γ sz) :
    Truth Γ (fun x => ∃ h : h3_WellFormed (f x) (sz x), TestGraph (h3_decode (f x) (sz x) h)) := by
  refine (wellFormed s hn).guard ?_
  let π := inclusion Γ (fun x => h3_WellFormed (f x) (sz x))
  exact decodedTest (s.pull π) (hn.pull π) (fun x => x.property)

theorem boundedTest (s : Calc Γ f) :
    Truth Γ (fun x => ∃ n, n < (f x).length + 1 ∧
      ∃ h : h3_WellFormed (f x) n, TestGraph (h3_decode (f x) n h)) := by
  refine Truth.exLt s.length.succ ?_
  intro Δ π n hn _
  exact matrixTest (s.pull π) hn

theorem recognition_calc : Truth raw (fun x => Recognition x) := by
  refine (boundedTest raw_input).congr ?_
  intro x
  refine Iff.trans ?_ (recognition_test x).symm
  constructor
  · rintro ⟨n,_,h,t⟩
    exact ⟨n,h,t⟩
  · rintro ⟨n,h,t⟩
    exact ⟨n,Nat.lt_succ_of_le (h5_size_bound h),h,t⟩

end

end RayMachine

open RayMachine

theorem OMA.solution : type_of% @OMA.S_mo_313327.main := by
  have correct : ∀ input, finiteDecision input = true ↔ Recognition input :=
    finiteDecision_correct
  have computed : Calc raw (fun x => [finiteDecision x]) := by
    refine Calc.congr recognition_calc ?_
    intro x
    have eq : bit (Recognition x) = finiteDecision x :=
      Bool.eq_iff_iff.mpr ((bit_eq_true _).trans (correct x).symm)
    dsimp only
    rw [eq]
  have bounded : ∃ m : Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) finiteDecision,
      ∀ i, Finite (m.tm.Γ i) := polytime computed
  exact ⟨finiteDecision,bounded,correct⟩
