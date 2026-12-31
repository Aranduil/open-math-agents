import OMAStatements.S_mo_259430_c2
import Mathlib

/-!
The space is a product of finite sets `V n`. An element of `V n` is a pair of a group number and either a
centre, which carries a sign, or a leaf. All centres are adjacent to each other, and a leaf is adjacent to the
centres of its own group. Points that first differ at coordinate `n` have distance `2^-(n+1)` if the two
entries are adjacent and `2^-n` if they are not. So every small ball fixes the first coordinates and restricts
the next one to the closed neighbourhood of a vertex. That neighbourhood consists mostly of centres, half of
each sign. The set `A` contains the points whose last centre has sign plus.
-/

namespace OMA.P_mo_259430_c2

open MeasureTheory Filter Topology Set ProbabilityTheory

/-- The vertices at level `n`: a group number, and a signed centre or a leaf. -/
abbrev V (n : ℕ) : Type := Fin (4 ^ n) × ((Bool × Fin (2 ^ n)) ⊕ Fin (4 ^ n))

/-- Equal or adjacent vertices. -/
def Nb {n : ℕ} (v w : V n) : Prop :=
  match v.2, w.2 with
  | .inl _, .inl _ => True
  | .inr a, .inr b => v.1 = w.1 ∧ a = b
  | .inl _, .inr _ => v.1 = w.1
  | .inr _, .inl _ => v.1 = w.1

lemma nb_refl {n : ℕ} (v : V n) : Nb v v := by
  obtain ⟨i, _ | _⟩ := v <;> simp [Nb]

lemma nb_symm {n : ℕ} {v w : V n} (h : Nb v w) : Nb w v := by
  obtain ⟨i, _ | _⟩ := v <;> obtain ⟨j, _ | _⟩ := w <;> simp_all [Nb]

instance {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] : MeasurableSingletonClass (α ⊕ β) := ⟨by
  rintro (a | b)
  · rw [← image_singleton]; exact (measurableSet_singleton a).inl_image
  · rw [← image_singleton]; exact (measurableSet_singleton b).inr_image⟩

instance (n : ℕ) : DiscreteMeasurableSpace (V n) := inferInstance

instance (n : ℕ) : BorelSpace (V n) := inferInstance

instance (n : ℕ) : Nonempty (V n) := ⟨(0, .inr 0)⟩

/-- The space. -/
abbrev X : Type := ∀ n, V n

/-- The points that agree with `x` before `n` and have an entry in `S` at `n`. -/
def box (x : X) (n : ℕ) (S : Set (V n)) : Set X := {y | (∀ k < n, y k = x k) ∧ y n ∈ S}

open Classical in
/-- The distance. -/
noncomputable def D (x y : X) : ℝ :=
  if x = y then 0 else
    if Nb (x (PiNat.firstDiff x y)) (y (PiNat.firstDiff x y)) then (1 / 2) ^ (PiNat.firstDiff x y + 1)
    else (1 / 2) ^ (PiNat.firstDiff x y)

lemma half_le {m n : ℕ} : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ n ↔ n ≤ m :=
  pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

lemma D_le {x y : X} {n : ℕ} : D x y ≤ (1 / 2) ^ (n + 1) ↔ y ∈ box x n {w | Nb (x n) w} := by
  unfold D box
  by_cases h : x = y
  · subst h; simp [nb_refl]
  · rw [if_neg h]
    have h1 := PiNat.apply_firstDiff_ne h
    have h2 : ∀ k < PiNat.firstDiff x y, x k = y k := fun k hk => PiNat.apply_eq_of_lt_firstDiff hk
    generalize PiNat.firstDiff x y = m at h1 h2 ⊢
    simp only [mem_ofPred_eq]
    constructor
    · intro h3
      rcases lt_trichotomy m n with h4 | h4 | h4
      · exfalso
        split_ifs at h3 <;> rw [half_le] at h3 <;> omega
      · subst h4
        refine ⟨fun k hk => (h2 k hk).symm, ?_⟩
        by_contra h5
        rw [if_neg h5, half_le] at h3; omega
      · exact ⟨fun k hk => (h2 k (hk.trans h4)).symm, h2 n h4 ▸ nb_refl _⟩
    · rintro ⟨h3, h4⟩
      have h5 : n ≤ m := by
        by_contra h5
        exact h1 (h3 m (by omega)).symm
      rcases h5.eq_or_lt with h6 | h6
      · subst h6; rw [if_pos h4]
      · split_ifs <;> rw [half_le] <;> omega

lemma D_val {x y : X} (h : x ≠ y) : ∃ m : ℕ, D x y = (1 / 2) ^ m := by
  unfold D; rw [if_neg h]; split_ifs
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

lemma D_self (x : X) : D x x = 0 := by simp [D]

lemma D_pos {x y : X} (h : x ≠ y) : 0 < D x y := by
  obtain ⟨m, hm⟩ := D_val h; rw [hm]; positivity

lemma D_nonneg (x y : X) : 0 ≤ D x y := by
  by_cases h : x = y
  · rw [h, D_self]
  · exact (D_pos h).le

lemma D_comm (x y : X) : D x y = D y x := by
  unfold D
  rw [PiNat.firstDiff_comm y x]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]
    congr 1
    exact propext ⟨nb_symm, nb_symm⟩

lemma D_lt {x y : X} {n : ℕ} : D x y < (1 / 2) ^ n ↔ D x y ≤ (1 / 2) ^ (n + 1) := by
  constructor
  · intro h
    by_cases hxy : x = y
    · rw [hxy, D_self]; positivity
    · obtain ⟨m, hm⟩ := D_val hxy
      rw [hm] at h ⊢
      have : ¬ m ≤ n := fun h' => h.not_ge (half_le.2 h')
      rw [half_le]; omega
  · intro h
    refine h.trans_lt ?_
    rw [pow_succ]; have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith

lemma D_triangle (x y z : X) : D x z ≤ D x y + D y z := by
  by_cases h1 : x = y
  · subst h1; rw [D_self]; linarith
  by_cases h2 : y = z
  · subst h2; rw [D_self]; linarith
  by_cases h0 : x = z
  · subst h0; rw [D_self]; linarith [D_nonneg x y, D_nonneg y x]
  -- agreement before `n` gives distance at most `2^-n`
  have key : ∀ n : ℕ, (∀ k < n, x k = z k) → D x z ≤ (1 / 2) ^ n := by
    intro n hn
    cases n with
    | zero =>
      obtain ⟨m, hm⟩ := D_val h0
      rw [hm]; exact half_le.2 (Nat.zero_le _)
    | succ n => exact D_le.2 ⟨fun k hk => (hn k (by omega)).symm, by
        show Nb (x n) (z n); rw [hn n (by omega)]; exact nb_refl _⟩
  obtain ⟨m, hm⟩ := D_val h1
  obtain ⟨l, hl⟩ := D_val h2
  have agree : ∀ {u v : X} {j : ℕ}, D u v = (1 / 2) ^ j → ∀ k, k + 1 < j → u k = v k := by
    intro u v j hj k hk
    have : D u v ≤ (1 / 2) ^ (k + 1 + 1) := by rw [hj]; exact half_le.2 (by omega)
    exact ((D_le.1 this).1 k (by omega)).symm
  have nbr : ∀ {u v : X} {j : ℕ}, D u v = (1 / 2) ^ (j + 1) → Nb (u j) (v j) := by
    intro u v j hj
    exact (D_le.1 hj.le).2
  rcases lt_trichotomy m l with h | h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (D_nonneg y z))
    rw [hm]
    cases m with
    | zero => exact key 0 (by simp)
    | succ m =>
      refine D_le.2 ⟨fun k hk => ?_, ?_⟩
      · rw [agree hm k (by omega), agree hl k (by omega)]
      · show Nb (x m) (z m)
        rw [← agree hl m (by omega)]; exact nbr hm
  · subst h
    rw [hm, hl]
    cases m with
    | zero => exact (key 0 (by simp)).trans (by norm_num)
    | succ m =>
      refine (key m fun k hk => ?_).trans (by rw [pow_succ]; linarith)
      rw [agree hm k (by omega), agree hl k (by omega)]
  · refine le_trans ?_ (le_add_of_nonneg_left (D_nonneg x y))
    rw [hl]
    cases l with
    | zero => exact key 0 (by simp)
    | succ l =>
      refine D_le.2 ⟨fun k hk => ?_, ?_⟩
      · rw [agree hm k (by omega), agree hl k (by omega)]
      · show Nb (x l) (z l)
        rw [agree hm l (by omega)]; exact nbr hl

lemma D_open (s : Set X) : IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, D x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨u, ⟨z, n, rfl⟩, hxu, hus⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun n => V n)).exists_subset_of_mem_open hx hs
    refine ⟨(1 / 2) ^ n, by positivity, fun y hy => hus ?_⟩
    have h1 := (D_le.1 (D_lt.1 hy)).1
    rw [PiNat.mem_cylinder_iff] at hxu ⊢
    exact fun i hi => (h1 i hi).trans (hxu i hi)
  · intro h
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, h1⟩ := h x hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
    refine ⟨PiNat.cylinder x (n + 1), fun y hy => h1 y ?_, PiNat.isOpen_cylinder _ x _,
      PiNat.self_mem_cylinder x _⟩
    rw [PiNat.mem_cylinder_iff] at hy
    refine lt_of_le_of_lt (D_le.2 ⟨fun k hk => hy k (by omega), ?_⟩)
      (lt_of_le_of_lt (half_le.2 (Nat.le_succ n)) hn)
    show Nb (x n) (y n)
    rw [hy n (by omega)]; exact nb_refl _

/-- The metric, with the product topology. -/
noncomputable abbrev met : MetricSpace X :=
  MetricSpace.ofDistTopology D D_self D_comm D_triangle D_open
    (fun x y h => by by_contra h1; exact (D_pos h1).ne' h)

/-! ### The measure -/

/-- The uniform probability measure on the vertices of level `n`. -/
noncomputable def u (n : ℕ) : Measure (V n) := uniformOn univ

instance (n : ℕ) : IsProbabilityMeasure (u n) := by unfold u; infer_instance

lemma u_real {n : ℕ} (S : Set (V n)) : (u n).real S = S.ncard / Fintype.card (V n) := by
  rw [Measure.real, u, uniformOn_univ, Measure.count_apply_finite _ (toFinite S),
    ENNReal.toReal_div, ncard_eq_toFinset_card S (toFinite S),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The product measure. -/
noncomputable def μ : Measure X := Measure.infinitePi u

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

lemma mem_box_meas (x : X) (n : ℕ) (S : Set (V n)) : MeasurableSet (box x n S) := by
  have : box x n S = (⋂ k ∈ Finset.range n, (fun y : X => y k) ⁻¹' {x k}) ∩ (fun y : X => y n) ⁻¹' S := by
    ext y; simp [box]
  rw [this]
  exact (Finset.measurableSet_biInter _ fun k _ => measurable_pi_apply k (measurableSet_singleton _)).inter
    (measurable_pi_apply n S.toFinite.measurableSet)

lemma box_real (x : X) (n : ℕ) (S : Set (V n)) :
    μ.real (box x n S) = (∏ k ∈ Finset.range n, (u k).real {x k}) * (u n).real S := by
  classical
  let t : ∀ k, Set (V k) := fun k => if h : k = n then h ▸ S else {x k}
  have ht : ∀ k ∈ Finset.range n, t k = {x k} := fun k hk => by
    simp only [t]; rw [dif_neg (Finset.mem_range.1 hk).ne]
  have htn : t n = S := by simp [t]
  have : box x n S = Set.pi (Finset.range (n + 1) : Set ℕ) t := by
    ext y
    simp only [box, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · rw [ht k (Finset.mem_range.2 h)]; exact h1 k h
      · subst h; rw [htn]; exact h2
    · intro h
      exact ⟨fun k hk => by simpa [ht k (Finset.mem_range.2 hk)] using h k (by omega),
        htn ▸ h n (by omega)⟩
  rw [Measure.real, this, μ, Measure.infinitePi_pi _ (fun i _ => (toFinite _).measurableSet),
    ENNReal.toReal_prod, Finset.prod_range_succ, htn]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [ht k hk]; rfl

/-! ### Centres and leaves -/

/-- The centres. -/
def Cen (n : ℕ) : Set (V n) := {v | v.2.isLeft}

lemma ncard_centres_group {n : ℕ} (i : Fin (4 ^ n)) :
    ({w : V n | w.1 = i ∧ w ∈ Cen n}).ncard = 2 * 2 ^ n := by
  have : {w : V n | w.1 = i ∧ w ∈ Cen n} =
      (fun b : Bool × Fin (2 ^ n) => ((i, Sum.inl b) : V n)) '' univ := by
    ext ⟨j, a | a⟩ <;> simp [Cen, @eq_comm _ i]
  rw [this, ncard_image_of_injective _ (fun a b h => by simpa using h), ncard_univ]
  simp

lemma ncard_cen (n : ℕ) : (Cen n).ncard = 4 ^ n * (2 * 2 ^ n) := by
  have : Cen n = (fun p : Fin (4 ^ n) × (Bool × Fin (2 ^ n)) => ((p.1, Sum.inl p.2) : V n)) '' univ := by
    ext ⟨j, a | a⟩ <;> simp [Cen]
  rw [this, ncard_image_of_injective _ (fun a b h => by simpa [Prod.ext_iff] using h), ncard_univ]
  simp

lemma nb_leaves {n : ℕ} (v : V n) :
    2 ^ n * ({w | Nb v w} \ Cen n).ncard ≤ ({w | Nb v w}).ncard := by
  obtain ⟨i, a | a⟩ := v
  · have h1 : ({w : V n | Nb (i, .inl a) w} \ Cen n).ncard ≤ 4 ^ n := by
      have : {w : V n | Nb (i, .inl a) w} \ Cen n =
          (fun b : Fin (4 ^ n) => ((i, Sum.inr b) : V n)) '' univ := by
        ext ⟨j, b | b⟩ <;> simp [Cen, Nb]
      rw [this, ncard_image_of_injective _ (fun a b h => by simpa using h), ncard_univ]
      simp
    have h2 : (Cen n).ncard ≤ ({w : V n | Nb (i, .inl a) w}).ncard := by
      refine ncard_le_ncard ?_ (toFinite _)
      rintro ⟨j, b | b⟩ <;> simp [Cen, Nb]
    rw [ncard_cen] at h2
    calc _ ≤ 2 ^ n * 4 ^ n := Nat.mul_le_mul_left _ h1
      _ ≤ 4 ^ n * (2 * 2 ^ n) := by nlinarith [Nat.zero_le (2 ^ n * 4 ^ n)]
      _ ≤ _ := h2
  · have h1 : ({w : V n | Nb (i, .inr a) w} \ Cen n).ncard ≤ 1 := by
      have : {w : V n | Nb (i, .inr a) w} \ Cen n = {(i, Sum.inr a)} := by
        ext ⟨j, b | b⟩ <;> simp [Cen, Nb, @eq_comm _ i, @eq_comm _ a]
      rw [this, ncard_singleton]
    have h2 : ({w : V n | w.1 = i ∧ w ∈ Cen n}).ncard ≤ ({w : V n | Nb (i, .inr a) w}).ncard := by
      refine ncard_le_ncard ?_ (toFinite _)
      rintro ⟨j, b | b⟩ <;> simp [Cen, Nb, @eq_comm _ i]
    rw [ncard_centres_group] at h2
    calc _ ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * 2 ^ n := by omega
      _ ≤ _ := h2

lemma u_leaves {n : ℕ} (v : V n) :
    (u n).real ({w | Nb v w} \ Cen n) ≤ (1 / 2) ^ n * (u n).real {w | Nb v w} := by
  have h := nb_leaves v
  have h' : (2 : ℝ) ^ n * (({w | Nb v w} \ Cen n).ncard : ℝ) ≤ (({w | Nb v w}).ncard : ℝ) := by
    exact_mod_cast h
  rw [u_real, u_real, ← mul_div_assoc]
  gcongr
  rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

lemma u_pos {n : ℕ} {S : Set (V n)} (h : S.Nonempty) : 0 < (u n).real S := by
  rw [u_real]
  have := (ncard_pos (toFinite S)).2 h
  have : 0 < Fintype.card (V n) := Fintype.card_pos
  positivity

lemma u_cen (n : ℕ) : (u n).real (Cen n) ≤ 2 * (1 / 2) ^ n := by
  rw [u_real, ncard_cen]
  have : Fintype.card (V n) = 4 ^ n * (2 * 2 ^ n + 4 ^ n) := by simp
  rw [this, div_le_iff₀ (by positivity)]
  push_cast
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h2 : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hq : (0 : ℝ) < (1 / 2) ^ n := by positivity
  rw [h4]
  have : 2 * ((1 : ℝ) / 2) ^ n * (2 ^ n * 2 ^ n * (2 * 2 ^ n + 2 ^ n * 2 ^ n))
      = 2 * (((1 : ℝ) / 2) ^ n * 2 ^ n) * (2 ^ n * (2 * 2 ^ n + 2 ^ n * 2 ^ n)) := by ring
  rw [this, h2]
  nlinarith [mul_pos hp hp]

/-! ### The set and the sign change -/

/-- The points that have a last centre, and its sign is `b`. -/
def A (b : Bool) : Set X := {y | ∃ n, (∃ l, (y n).2 = .inl (b, l)) ∧ ∀ k, n < k → y k ∉ Cen k}

lemma A_meas (b : Bool) : MeasurableSet (A b) := by
  have : A b = ⋃ n, ((fun y : X => y n) ⁻¹' {v | ∃ l, v.2 = .inl (b, l)} ∩
      ⋂ k, ⋂ (_ : n < k), (fun y : X => y k) ⁻¹' (Cen k)ᶜ) := by
    ext y; simp [A]
  rw [this]
  exact MeasurableSet.iUnion fun n => (measurable_pi_apply n (toFinite _).measurableSet).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurable_pi_apply k (toFinite _).measurableSet)

lemma A_disj : Disjoint (A true) (A false) := by
  rw [Set.disjoint_left]
  rintro y ⟨n, ⟨l, hl⟩, hn⟩ ⟨m, ⟨l', hl'⟩, hm⟩
  rcases lt_trichotomy n m with h | h | h
  · exact hn m h (by simp [Cen, hl'])
  · subst h; rw [hl] at hl'; simp at hl'
  · exact hm n h (by simp [Cen, hl])

/-- Change the sign of a centre. -/
def fl {n : ℕ} (v : V n) : V n := (v.1, v.2.map (Prod.map not id) id)

lemma fl_fl {n : ℕ} (v : V n) : fl (fl v) = v := by
  obtain ⟨i, ⟨b, l⟩ | a⟩ := v <;> simp [fl]

lemma fl_cen {n : ℕ} (v : V n) : fl v ∈ Cen n ↔ v ∈ Cen n := by
  obtain ⟨i, ⟨b, l⟩ | a⟩ := v <;> simp [fl, Cen]

lemma fl_nb {n : ℕ} (v w : V n) : w ∈ Cen n → (Nb v (fl w) ↔ Nb v w) := by
  obtain ⟨i, _ | _⟩ := v <;> obtain ⟨j, ⟨b, l⟩ | a⟩ := w <;> simp [fl, Cen, Nb]

/-- Change the sign of the centres from level `n` on. -/
def Fl (n : ℕ) (y : X) : X := fun k => if n ≤ k then fl (y k) else y k

lemma u_map (n : ℕ) : (u n).map fl = u n := by
  ext S _
  rw [Measure.map_apply (measurable_of_finite _) (toFinite S).measurableSet]
  have h : ((u n).real (fl ⁻¹' S)) = (u n).real S := by
    rw [u_real, u_real]
    congr 2
    have : fl ⁻¹' S = fl '' S := by
      ext v
      exact ⟨fun h => ⟨fl v, h, fl_fl v⟩, by rintro ⟨w, hw, rfl⟩; show fl (fl w) ∈ S; rwa [fl_fl]⟩
    rw [this, ncard_image_of_injective _ (Function.LeftInverse.injective fl_fl)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h

lemma Fl_mp (n : ℕ) : MeasurePreserving (Fl n) μ μ := by
  have h := Measure.infinitePi_map_pi u (Y := V)
    (f := fun k (v : V k) => if n ≤ k then fl v else v) (fun k => measurable_of_finite _)
  refine ⟨measurable_pi_lambda _ fun k => ?_, ?_⟩
  · exact (measurable_of_finite (fun v : V k => if n ≤ k then fl v else v)).comp (measurable_pi_apply k)
  · refine h.trans ?_
    rw [μ]
    congr 1
    funext k
    by_cases hk : n ≤ k
    · simp only [hk, if_true]; exact u_map k
    · simp only [hk, if_false]; exact Measure.map_id

lemma Fl_A {n : ℕ} {y : X} (hy : y n ∈ Cen n) (b : Bool) : Fl n y ∈ A b ↔ y ∈ A (!b) := by
  have hc : ∀ k, Fl n y k ∈ Cen k ↔ y k ∈ Cen k := by
    intro k; unfold Fl; split_ifs
    exacts [fl_cen _, Iff.rfl]
  have hs : ∀ m, n ≤ m → ((∃ l, (Fl n y m).2 = .inl (b, l)) ↔ ∃ l, (y m).2 = .inl (!b, l)) := by
    intro m hm
    simp only [Fl, if_pos hm]
    rcases y m with ⟨i, ⟨c, l⟩ | a⟩
    · cases b <;> cases c <;> simp [fl]
    · simp [fl]
  constructor
  · rintro ⟨m, h1, h2⟩
    have hm : n ≤ m := by
      by_contra h
      exact h2 n (by omega) ((hc n).2 hy)
    exact ⟨m, (hs m hm).1 h1, fun k hk h => h2 k hk ((hc k).2 h)⟩
  · rintro ⟨m, h1, h2⟩
    have hm : n ≤ m := by
      by_contra h
      exact h2 n (by omega) hy
    exact ⟨m, (hs m hm).2 h1, fun k hk h => h2 k hk ((hc k).1 h)⟩

/-- Almost every point has only finitely many centres. -/
lemma fin_cen : ∀ᵐ y ∂μ, ∃ N, ∀ k, N < k → y k ∉ Cen k := by
  have hval : ∀ k, μ {y : X | y k ∈ Cen k} = ENNReal.ofReal ((u k).real (Cen k)) := by
    intro k
    rw [ofReal_measureReal]
    exact (measurePreserving_eval_infinitePi u k).measure_preimage (toFinite _).measurableSet.nullMeasurableSet
  have h := ae_eventually_notMem (μ := μ) (s := fun k => {y : X | y k ∈ Cen k}) (by
    have hs : Summable fun k : ℕ => (u k).real (Cen k) :=
      Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) u_cen
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    simp_rw [hval]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
    exact ENNReal.ofReal_ne_top)
  filter_upwards [h] with y hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  exact ⟨N, fun k hk => hN k hk.le⟩

/-- On the part of a small ball with a centre at level `n`, the set has exactly half of the measure. -/
lemma half_part (x : X) (n : ℕ) (v : V n) :
    μ.real (A true ∩ box x n ({w | Nb v w} ∩ Cen n)) = μ.real (box x n ({w | Nb v w} ∩ Cen n)) / 2 := by
  set B := box x n ({w | Nb v w} ∩ Cen n) with hB
  have hBm : MeasurableSet B := mem_box_meas _ _ _
  have h1 : μ.real (A true ∩ B) = μ.real (A false ∩ B) := by
    have h := (Fl_mp n).measure_preimage ((A_meas true).inter hBm).nullMeasurableSet
    have h2 : Fl n ⁻¹' (A true ∩ B) = A false ∩ B := by
      ext y
      have h3 : Fl n y ∈ B ↔ y ∈ B := by
        have h4 : ∀ k < n, Fl n y k = y k := fun k hk => by simp [Fl, not_le.2 hk]
        have h5 : Fl n y n = fl (y n) := by simp [Fl]
        simp only [hB, box, mem_ofPred_eq, mem_inter_iff, h5, fl_cen]
        constructor
        · rintro ⟨h6, h7, h8⟩
          exact ⟨fun k hk => (h4 k hk).symm.trans (h6 k hk), (fl_nb _ _ h8).1 h7, h8⟩
        · rintro ⟨h6, h7, h8⟩
          exact ⟨fun k hk => (h4 k hk).trans (h6 k hk), (fl_nb _ _ h8).2 h7, h8⟩
      simp only [mem_preimage, mem_inter_iff, h3]
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨(Fl_A h5.2.2 true).1 h4, h5⟩
      · rintro ⟨h4, h5⟩; exact ⟨(Fl_A h5.2.2 true).2 h4, h5⟩
    rw [h2] at h
    rw [Measure.real, Measure.real, h]
  have h2 : μ.real B = μ.real (A true ∩ B) + μ.real (A false ∩ B) := by
    rw [← measureReal_union (A_disj.mono inter_subset_left inter_subset_left) ((A_meas false).inter hBm)]
    refine measureReal_congr ?_
    filter_upwards [fin_cen] with y hy
    refine propext ⟨fun hyB => ?_, by rintro (h | h) <;> exact h.2⟩
    obtain ⟨N, hN⟩ := hy
    -- the last centre
    classical
    have hex : ∃ m, ∀ k, m < k → y k ∉ Cen k := ⟨N, hN⟩
    have hm := Nat.find_spec hex
    have hmin := fun j => Nat.find_min (m := j) hex
    generalize Nat.find hex = m at hm hmin
    have hmc : y m ∈ Cen m := by
      by_contra h
      cases m with
      | zero =>
        cases n with
        | zero => exact h hyB.2.2
        | succ n => exact hm (n + 1) (by omega) hyB.2.2
      | succ m =>
        refine hmin m (by omega) fun k hk => ?_
        rcases Nat.lt_or_ge (m + 1) k with h' | h'
        · exact hm k h'
        · obtain rfl : k = m + 1 := by omega
          exact h
    rcases hv : y m with ⟨i, ⟨b, l⟩ | a⟩
    · cases b
      · exact Or.inr ⟨⟨m, ⟨l, by rw [hv]⟩, hm⟩, hyB⟩
      · exact Or.inl ⟨⟨m, ⟨l, by rw [hv]⟩, hm⟩, hyB⟩
    · rw [hv] at hmc; simp [Cen] at hmc
  linarith

lemma box_pos (x : X) (n : ℕ) : 0 < μ.real (box x n {w | Nb (x n) w}) := by
  rw [box_real]
  exact mul_pos (Finset.prod_pos fun k _ => u_pos (singleton_nonempty _)) (u_pos ⟨x n, nb_refl _⟩)

lemma ratio (x : X) (n : ℕ) :
    |μ.real (A true ∩ box x n {w | Nb (x n) w}) / μ.real (box x n {w | Nb (x n) w}) - 1 / 2| ≤
      (1 / 2) ^ n := by
  set S : Set (V n) := {w | Nb (x n) w} with hS
  have hpos := box_pos x n
  rw [← hS] at hpos
  have hsplit : box x n S = box x n (S ∩ Cen n) ∪ box x n (S \ Cen n) := by
    ext y; simp only [box, mem_union, mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff]; tauto
  have hdis : Disjoint (box x n (S ∩ Cen n)) (box x n (S \ Cen n)) := by
    rw [Set.disjoint_left]; rintro y hy hy'; exact hy'.2.2 hy.2.2
  have h1 : μ.real (box x n S) = μ.real (box x n (S ∩ Cen n)) + μ.real (box x n (S \ Cen n)) := by
    rw [hsplit]; exact measureReal_union hdis (mem_box_meas _ _ _)
  have h2 : μ.real (A true ∩ box x n S) =
      μ.real (A true ∩ box x n (S ∩ Cen n)) + μ.real (A true ∩ box x n (S \ Cen n)) := by
    rw [hsplit, inter_union_distrib_left]
    exact measureReal_union (hdis.mono inter_subset_right inter_subset_right)
      ((A_meas _).inter (mem_box_meas _ _ _))
  have h3 : μ.real (box x n (S \ Cen n)) ≤ (1 / 2) ^ n * μ.real (box x n S) := by
    rw [box_real, box_real, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u_leaves _) (Finset.prod_nonneg fun _ _ => measureReal_nonneg)
  have h4 : μ.real (A true ∩ box x n (S \ Cen n)) ≤ μ.real (box x n (S \ Cen n)) :=
    measureReal_mono inter_subset_right
  have h5 : 0 ≤ μ.real (A true ∩ box x n (S \ Cen n)) := measureReal_nonneg
  have h6 := half_part x n (x n)
  rw [← hS] at h6
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_le]
  constructor <;> linarith

/-- Small balls are boxes far out, so a function of balls converges when it does on boxes. -/
lemma tends (x : X) (B : ℝ → Set X)
    (hB : ∀ N : ℕ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n ≥ N, B r = box x n {w | Nb (x n) w}) :
    Tendsto (fun r => μ.real (A true ∩ B r) / μ.real (B r)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
  filter_upwards [hB N] with r ⟨n, hn, h⟩
  rw [h, Real.dist_eq]
  exact ((ratio x n).trans (half_le.2 hn)).trans_lt hN

lemma ball_box (x : X) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n ≥ N, {y | D y x < r} = box x n {w | Nb (x n) w} := by
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < (1 / 2) ^ N by positivity)] with r hr
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one hr.1
    (hr.2.trans (pow_le_one₀ (by norm_num) (by norm_num))) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨n, ?_, ?_⟩
  · have := h1.trans_le hr.2
    by_contra h
    exact this.not_ge (half_le.2 (by omega))
  · ext y
    rw [mem_ofPred_eq, D_comm y x, ← D_le]
    exact ⟨fun h => D_lt.1 (h.trans_le h2), fun h => h.trans_lt h1⟩

lemma closedBall_box (x : X) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ n ≥ N, {y | D y x ≤ r} = box x n {w | Nb (x n) w} := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 2) ^ N by positivity)] with r hr
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr.1 (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨n, (half_le.2 (Nat.le_succ n)).trans hn.le⟩
  classical
  have h1 := Nat.find_spec hex
  have hmin := fun j => Nat.find_min (m := j) hex
  generalize Nat.find hex = n at h1 hmin
  have hr1 : r < 1 := hr.2.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  have h2 : r < (1 / 2) ^ n := by
    cases n with
    | zero => simpa using hr1
    | succ n => exact not_le.1 (hmin n (by omega))
  refine ⟨n, ?_, ?_⟩
  · have := h1.trans_lt hr.2
    by_contra h
    exact this.not_ge (half_le.2 (by omega))
  · ext y
    rw [mem_ofPred_eq, D_comm y x, ← D_le]
    exact ⟨fun h => D_lt.1 (h.trans_lt h2), fun h => h.trans h1⟩

end OMA.P_mo_259430_c2

open OMA.P_mo_259430_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_259430_c2.main := by
  have hb := fun x => tends x _ (ball_box x)
  refine ⟨X, met, inferInstance, inferInstance, inferInstance, μ, inferInstance, A true, A_meas true, ?_,
    fun x => ⟨fun r hr => ?_, tends x _ (closedBall_box x), hb x⟩⟩
  · let x : X := fun n => Classical.arbitrary (V n)
    have h := (hb x).eventually (lt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨r, hr⟩ := h.exists
    rw [pos_iff_ne_zero]
    intro h0
    have h1 : μ.real (A true ∩ {y | D y x < r}) = 0 := by
      rw [MeasureTheory.Measure.real, MeasureTheory.measure_mono_null Set.inter_subset_left h0]; rfl
    rw [h1, zero_div] at hr
    exact lt_irrefl _ hr
  · obtain ⟨s, ⟨n, -, hn⟩, hs⟩ := ((ball_box x 0).and (Ioc_mem_nhdsGT hr)).exists
    have h1 := box_pos x n
    rw [← hn] at h1
    have h2 : 0 < μ {y | D y x < s} := by
      rw [pos_iff_ne_zero]; intro h0; rw [MeasureTheory.Measure.real, h0] at h1; simp at h1
    exact h2.trans_le (MeasureTheory.measure_mono fun y hy => (lt_of_lt_of_le hy hs.2 : D y x < r))
