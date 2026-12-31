import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Zac0dev

/- First reconstruct the number of vertices for each pair of total degree
and indegree. Then compare degree thresholds on corresponding cards to
recover the numbers of neighbours in each total-degree class. Uniformity
makes these counts determine adjacency, and the indegrees fix the orientation. -/

noncomputable section

open Finset Classical OMA.S_mo_105613

variable {V W : Type} {n : ℕ}

def inc (R : V → V → Prop) (x : V) := Nat.card {y // R y x}

def deg (R : V → V → Prop) (x : V) := inc R x + Nat.card {y // R x y}

def edge (R : V → V → Prop) (x y : V) := R x y ∨ R y x

lemma lose [Fintype V] (p : V → Prop) (v : V) :
    Nat.card {x : {x // x ≠ v} // p x} + (if p v then 1 else 0) = Nat.card {x // p x} := by
  have := Fintype.sum_eq_add_sum_subtype_ne (fun x => if p x then 1 else 0) v
  simp [sum_boole] at this
  simp [Fintype.card_subtype, this, add_comm]

def tally [Fintype V] (R : V → V → Prop) (g : ℕ → ℕ → ℤ) := ∑ x, g (deg R x) (inc R x)

lemma isoTally [Fintype V] [Fintype W] {R : V → V → Prop} {S : W → W → Prop}
    (h : Isomorphic R S) (g : ℕ → ℕ → ℤ) : tally R g = tally S g := by
  obtain ⟨e, he⟩ := h
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hi : inc R x = inc S (e x) := Nat.card_congr (e.subtypeEquiv fun y => he y x)
  have ho : Nat.card {y // R x y} = Nat.card {y // S (e x) y} :=
    Nat.card_congr (e.subtypeEquiv fun y => he x y)
  rw [deg, deg, hi, ho]

variable {A B : Fin n → Fin n → Prop}

def afterDel (A : Fin n → Fin n → Prop) (g : ℕ → ℕ → ℤ) (v x : Fin n) : ℤ :=
  let d := deg A x
  let i := inc A x
  g d i + (if A v x then g (d-1) (i-1) - g d i else 0) + (if A x v then g (d-1) i - g d i else 0)

lemma sumAfter (wa : WellFounded A) (g : ℕ → ℕ → ℤ) (v : Fin n) :
    ∑ x, afterDel A g v x = tally (deleteVertex A v) g + g (deg A v) (inc A v) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ v, add_comm]
  congr 1
  · refine sum_congr rfl fun x _ => ?_
    have hi := lose (fun y => A y x.1) v
    have ho := lose (fun y => A x.1 y) v
    unfold afterDel deg inc deleteVertex
    rw [← hi, ← ho]
    by_cases h : A v x.1
    · simp [h, wa.asymmetric _ _ h]
    · by_cases k : A x.1 v <;> simp [h, k, ← add_assoc]
  · simp [afterDel, wa.irrefl.irrefl v]

def cell (d i D I : ℕ) : ℤ := if D = d ∧ I = i then 1 else 0

def freq (A : Fin n → Fin n → Prop) (d i : ℕ) := tally A (cell d i)

/- Count surviving vertices of a fixed degree pair in the entire deck. -/
lemma deckCount (wa : WellFounded A) (d i : ℕ) :
    ∑ v, tally (deleteVertex A v) (cell d i) = ((n : ℤ) - 1 - d) * freq A d i +
      ((i : ℤ) + 1) * freq A (d+1) (i+1) + ((d : ℤ) + 1 - i) * freq A (d+1) i := by
  rw [sum_congr rfl fun v _ => eq_sub_of_add_eq (sumAfter wa (cell d i) v).symm, sum_sub_distrib,
    sum_comm]
  simp only [freq, tally, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp [afterDel, sum_add_distrib, sum_ite, deg, inc, Fintype.card_subtype, cell]
  split_ifs <;> push_cast <;> omega

def diff (A B : Fin n → Fin n → Prop) (d i : ℕ) := freq A d i - freq B d i

lemma recurrence (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B) (d i : ℕ) :
    ((n : ℤ) - 1 - d) * diff A B d i + ((i : ℤ) + 1) * diff A B (d+1) (i+1) +
      ((d : ℤ) + 1 - i) * diff A B (d+1) i = 0 := by
  obtain ⟨f, hf⟩ := deck
  have h := (sum_congr rfl fun v _ => isoTally (hf v) (cell d i)).trans
    (Equiv.sum_comp f fun v => tally (deleteVertex B v) (cell d i))
  rw [deckCount wa, deckCount wb] at h
  unfold diff
  linear_combination h

def mass (A B : Fin n → Fin n → Prop) (d : ℕ) := ∑ i ∈ range (d+1), |diff A B d i|

lemma freqZero (d i : ℕ) (h : d < i) : freq A d i = 0 := by
  unfold freq tally cell deg
  exact sum_eq_zero fun x _ => by split <;> omega

/- At the first different total degree, consecutive discrepancies have
absolute values in the same ratio as consecutive binomial coefficients. -/
lemma massLower (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B)
    (d : ℕ) (prev : ∀ k < d, ∀ i, diff A B k i = 0)
    (nz : ∃ i, diff A B d i ≠ 0) : (2 : ℤ)^d ≤ mass A B d := by
  have coeff (i : ℕ) (hi : i ≤ d) : diff A B d i = (-1)^i * d.choose i * diff A B d 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain _|k := d
      · omega
      have h := recurrence wa wb deck k i
      have c := congrArg (Nat.cast (R := ℤ)) ((k+1).choose_succ_right_eq i)
      rw [prev k (by omega), ih (by omega)] at h
      push_cast [Nat.cast_sub (by omega : i ≤ k+1)] at c
      apply mul_left_cancel₀ (by positivity : (i:ℤ)+1 ≠ 0)
      linear_combination h + (-1)^i * diff A B (k+1) 0 * c
  have h0 : diff A B d 0 ≠ 0 := fun h => by
    obtain ⟨j, hj⟩ := nz
    by_cases hjd : j ≤ d
    · exact hj (by rw [coeff j hjd, h, mul_zero])
    · exact hj (by simp [diff, freqZero d j (by omega)])
  rw [show (2:ℤ)^d = ∑ i ∈ range (d+1), (d.choose i : ℤ) by
    exact_mod_cast (Nat.sum_range_choose d).symm]
  refine sum_le_sum fun i hi => ?_
  rw [coeff i (mem_range_succ_iff.mp hi)]
  simp [abs_mul]
  exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h0)

lemma massStep (wa : WellFounded A) (wb : WellFounded B) (deck : HaveSameDeck A B)
    (d : ℕ) : ((n : ℤ)-1-d) * mass A B d ≤ ((d : ℤ)+1) * mass A B (d+1) := by
  have e : ((d : ℤ)+1) * mass A B (d+1) = ∑ i ∈ range (d+2),
      ((i : ℤ) * |diff A B (d+1) i| + ((d : ℤ)+1-i) * |diff A B (d+1) i|) := by
    simp [mass, mul_sum, ← add_mul]
  rw [e, sum_add_distrib, sum_range_succ' _ (d+1), sum_range_succ _ (d+1)]
  simp [← sum_add_distrib, mass, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := recurrence wa wb deck d i
  rw [add_assoc] at h
  have := abs_add_le (((i : ℤ)+1) * diff A B (d+1) (i+1)) (((d : ℤ)+1-i) * diff A B (d+1) i)
  rw [eq_neg_of_add_eq_zero_right h, abs_neg] at this
  simp (disch := (simp at hi; omega)) only [abs_mul, abs_of_nonneg] at this
  exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) this

lemma massBound (d : ℕ) : mass A B d + mass A B (d+1) + mass A B (d+2) ≤ 2 * n := by
  have le (e : ℕ) : mass A B e ≤
      ∑ x, ((if deg A x = e then 1 else 0) + if deg B x = e then 1 else 0) := by
    have key (R : Fin n → Fin n → Prop) :
        ∑ i ∈ range (e+1), freq R e i = ∑ x, if deg R x = e then 1 else 0 := by
      simp only [freq, tally, cell]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp [ite_and, deg]
      split_ifs <;> omega
    have nn (R : Fin n → Fin n → Prop) (i) : 0 ≤ freq R e i := by
      unfold freq tally cell; positivity
    rw [sum_add_distrib, ← key, ← key, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (abs_sub _ _).trans (by simp [abs_of_nonneg, nn])
  refine (add_le_add (add_le_add (le d) (le (d+1))) (le (d+2))).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 2 fun x _ => ?_).trans (by simp [mul_comm])
  split_ifs <;> omega

lemma powLarge (d : ℕ) (hd : 4 ≤ d) : 2*((d : ℤ)+1) < 2^d := by
  induction hd with
  | refl => norm_num
  | step _ ih => rw [pow_succ]; push_cast; omega

/- The first three rows starting at a discrepancy would together have
absolute difference greater than the combined number of vertices. -/
theorem sameFreq (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (deck : HaveSameDeck A B) (d i : ℕ) : freq A d i = freq B d i := by
  suffices ∀ d i, diff A B d i = 0 from sub_eq_zero.mp (this d i)
  intro d
  induction d using Nat.strong_induction_on with
  | h d prev =>
    intro i
    by_contra hi
    have a := massLower wa wb deck d prev ⟨i, hi⟩
    have s := massStep wa wb deck d
    have t := massStep wa wb deck (d+1)
    push_cast at t
    have u := massBound (A := A) (B := B) d
    have z (e) : 0 ≤ mass A B e := sum_nonneg fun _ _ => abs_nonneg _
    have b := z (d+1)
    have c := z (d+2)
    have le : mass A B d ≤ 2*(d+1) := le_of_mul_le_mul_left
      (show (n:ℤ) * mass A B d ≤ n * (2*(d+1)) by
        nlinarith [mul_le_mul_of_nonneg_left (show mass A B d + mass A B (d+1) ≤ 2*n by linarith)
          (show (0:ℤ) ≤ d+1 by omega)])
      (by omega)
    have : d ≤ 3 := by
      by_contra! h
      linarith [powLarge d h]
    have v := mul_le_mul_of_nonneg_left a (show (0:ℤ) ≤ n-1-d by omega)
    have w := mul_le_mul_of_nonneg_right (show (7:ℤ)-d ≤ n-2-d by omega) b
    interval_cases d <;> norm_num at * <;> linarith

lemma matching (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (deck : HaveSameDeck A B) :
    ∃ e : Equiv.Perm (Fin n), ∀ x, deg B (e x) = deg A x ∧ inc B (e x) = inc A x := by
  have h (p : ℕ × ℕ) : Fintype.card {x // (deg A x, inc A x) = p} =
      Fintype.card {x // (deg B x, inc B x) = p} := by
    simpa [freq, tally, cell, Fintype.card_subtype, Prod.ext_iff] using
      sameFreq hn wa wb deck p.1 p.2
  let E p := Fintype.equivOfCardEq (h p)
  exact ⟨Equiv.ofFiberEquiv E, fun x => Prod.mk.inj (Equiv.ofFiberEquiv_map E x)⟩

lemma edgeCount (wa : WellFounded A) (v : Fin n) : deg A v = {x | edge A x v}.ncard :=
  (Set.ncard_union_eq (Set.disjoint_left.mpr fun _ => wa.asymmetric _ _)).symm

lemma edgePos (wa : WellFounded A) {v x : Fin n} (h : edge A x v) : 0 < deg A x :=
  edgeCount wa x ▸ (Set.ncard_pos).mpr ⟨v, Or.symm h⟩

/- The change in a sum of functions of total degree records the
neighbours of the deleted vertex, weighted by first differences. -/
lemma loss (wa : WellFounded A) (g : ℕ → ℤ) (v : Fin n) :
    ∑ x, g (deg A x) = tally (deleteVertex A v) (fun d _ => g d) + g (deg A v) +
      ∑ x, if edge A x v then g (deg A x) - g (deg A x - 1) else 0 := by
  rw [← sumAfter wa (fun d _ => g d) v, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : A v x
  · simp [edge, afterDel, h, wa.asymmetric _ _ h]
  · by_cases k : A x v <;> simp [edge, afterDel, h, k]

lemma lossId (wa : WellFounded A) (v : Fin n) :
    ∑ x, (deg A x : ℤ) = tally (deleteVertex A v) (fun d _ => (d : ℤ)) + deg A v + deg A v := by
  rw [loss wa (fun d => d) v]
  congr 1
  have h (x) (k : edge A x v) : (deg A x : ℤ) - (deg A x - 1 : ℕ) = 1 := by
    have := edgePos wa k
    omega
  simp +contextual [h, edgeCount wa v, Set.ncard_eq_toFinset_card']

lemma lossCut (wa : WellFounded A) (v : Fin n) (k : ℕ) :
    ∑ x, (if k ≤ deg A x then (1 : ℤ) else 0) =
      tally (deleteVertex A v) (fun d _ => if k ≤ d then 1 else 0) +
      (if k ≤ deg A v then 1 else 0) + ∑ x, if deg A x = k ∧ edge A x v then 1 else 0 := by
  rw [loss wa (fun d => if k ≤ d then 1 else 0) v]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases h : edge A x v
  · have := edgePos wa h
    simp only [h, if_true, and_true]
    split_ifs <;> omega
  · simp [h]

lemma edgeNe (wa : WellFounded A) {x y : Fin n} (h : edge A x y) : x ≠ y := by
  rintro rfl
  exact h.elim (wa.irrefl.irrefl _) (wa.irrefl.irrefl _)

lemma matchEdges (wa : WellFounded A) (wb : WellFounded B)
    (sat : ∀ x y u v, x ≠ y → u ≠ v → deg A x = deg A u → deg A y = deg A v →
      (edge A x y ↔ edge A u v))
    (e f : Equiv.Perm (Fin n)) (de : ∀ x, deg B (e x) = deg A x)
    (cards : ∀ v, Isomorphic (deleteVertex A v) (deleteVertex B (f v))) :
    ∀ x y, edge A x y ↔ edge B (e x) (e y) := by
  have full (g : ℕ → ℤ) : ∑ x, g (deg A x) = ∑ x, g (deg B x) :=
    Fintype.sum_equiv e _ _ fun x => by rw [de]
  have df (v) : deg B (f v) = deg A v := by
    have h := full fun d => d
    rw [lossId wa v, lossId wb (f v), isoTally (cards v)] at h
    omega
  have counts (v k) : {x | deg A x = k ∧ edge A x v}.ncard =
      {x | deg A x = k ∧ edge B (f x) (f v)}.ncard := by
    have h := full fun d => if k ≤ d then 1 else 0
    rw [lossCut wa v k, lossCut wb (f v) k, isoTally (cards v), df, add_left_cancel_iff] at h
    simpa [df, sum_boole, Set.ncard_eq_toFinset_card'] using h.trans (Equiv.sum_comp f _).symm
  have aligned (v w) : edge A w v ↔ edge B (f w) (f v) := by
    by_cases ne : w = v
    · simp [ne, edge, wa.irrefl.irrefl, wb.irrefl.irrefl]
    have h := counts v (deg A w)
    have u (x) (hx : deg A x = deg A w) (nx : x ≠ v) : edge A x v ↔ edge A w v :=
      sat x v w v nx ne hx rfl
    have nb (x) (hx : edge B (f x) (f v)) : x ≠ v := fun eq => edgeNe wb hx (congrArg f eq)
    refine ⟨fun he => ?_, fun he => by_contra fun no => ?_⟩
    · refine ((Set.eq_of_subset_of_ncard_le ?_ h.le).ge ⟨rfl, he⟩).2
      exact fun x hx => ⟨hx.1, (u x hx.1 (nb x hx.2)).mpr he⟩
    · refine no ((Set.eq_of_subset_of_ncard_le ?_ h.ge).ge ⟨rfl, he⟩).2
      exact fun x hx => (no ((u x hx.1 (edgeNe wa hx.2)).mp hx.2)).elim
  intro x y
  by_cases h : x = y
  · simp [h, edge, wa.irrefl.irrefl, wb.irrefl.irrefl]
  have d (x) : deg A x = deg A (f.symm (e x)) := by
    rw [← df (f.symm _), f.apply_symm_apply, de]
  exact (sat x y _ _ h (f.symm.injective.ne (e.injective.ne h)) (d x) (d y)).trans
    (by simp [aligned])

/- In an acyclic orientation, the indegrees determine all directions.
Once every predecessor has been processed, the incoming arcs already
account for the entire indegree, so every other edge points out. -/
lemma orient (wa : WellFounded A) (wb : WellFounded B) (e : Equiv.Perm (Fin n))
    (hi : ∀ x, inc B (e x) = inc A x) (he : ∀ x y, edge A x y ↔ edge B (e x) (e y)) :
    ∀ x y, A x y ↔ B (e x) (e y) := by
  have forward (x) : ∀ y, A x y → B (e x) (e y) := by
    induction x using wa.induction with
    | h x ih =>
      intro y hy
      refine ((he x y).mp (Or.inl hy)).resolve_right fun h => wa.asymmetric _ _ hy ?_
      exact (Set.eq_of_subset_of_ncard_le (s := {z | A z x}) (t := {z | B (e z) (e x)})
        (fun z hz => ih z hz x hz) (((Set.ncard_congr' (e.subtypeEquiv fun _ => Iff.rfl) :
          _ = {y | B y (e x)}.ncard).trans (hi x)).le)).ge h
  exact fun x y => ⟨forward x y, fun h => ((he x y).mpr (Or.inl h)).resolve_right
    fun hy => wb.asymmetric _ _ h (forward y x hy)⟩

end

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B wa wb sat deck
  obtain ⟨e, he⟩ := matching hn wa wb deck
  obtain ⟨f, cards⟩ := deck
  exact ⟨e, orient wa wb e (fun x => (he x).2)
    (matchEdges wa wb sat e f (fun x => (he x).1) cards)⟩
