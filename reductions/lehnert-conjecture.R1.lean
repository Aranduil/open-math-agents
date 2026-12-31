import OMAStatements.S_lehnert_conjecture

-- Reduction lehnert-conjecture.R1
-- Credit: @winsid96
-- Source: Bishop, Bodart, Issini and Perego, https://arxiv.org/abs/2601.13058

/-!
# Lehnert's conjecture via finite prefix substitutions

At depth d a generator replaces the first d bits by at most 2d bits.
Only the values on inputs of length d matter. We apply a word from right
to left. The test for a word of length n uses all blocks of length d*n.

H1 allows new tables for each radius and each word to separate. H2
allows us to lower the depth, again changing tables. At a common depth
there are only finitely many assignments. Each assignment that violates
a relation has a shortest such violation. Beyond the maximum of those
lengths the surviving assignments give genuine actions. We combine
them by tagging disjoint copies of the sequence space.

Conversely, `necessary` derives both conditions from the conjecture.
Neither a depth bound nor the cutoff radius is claimed to be computable.
-/

namespace OMA.R_lehnert_conjecture_R1

open OMA.S_lehnert_conjecture

variable {G : Type} [Group G] {k : ℕ}

/-- Local separation. A test at radius r fixes the strings for all
identity words of length at most r and moves a string for just one
specified nonidentity word. Depth can be arbitrarily large. Tables
need not be invertible. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G),
    Submonoid.closure (Set.range s) = ⊤ → (coWordProblem s).IsContextFree →
    let fits := fun (r : ℕ) (w : List (Fin k)) (d : ℕ) =>
      ∃ t : Fin k → List Bool → List Bool,
        (∀ i (x : List Bool), x.length = d → (t i x).length ≤ 2 * d) ∧
        (∀ v : List (Fin k), v.length ≤ r → (v.map s).prod = 1 →
          ∀ x : List Bool, x.length = d * v.length →
            v.foldr (fun i z => t i (z.take d) ++ z.drop d) x = x) ∧
        ∃ x : List Bool, x.length = d * w.length ∧
          w.foldr (fun i z => t i (z.take d) ++ z.drop d) x ≠ x
    ∀ r (w : List (Fin k)), w.length ≤ r → (w.map s).prod ≠ 1 → ∀ m, ∃ d ≥ m, fits r w d

/-- Depth compression. Beyond one threshold for this generating
family, a feasible test stays feasible one level lower. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (s : Fin k → G),
    Submonoid.closure (Set.range s) = ⊤ → (coWordProblem s).IsContextFree →
    let fits := fun (r : ℕ) (w : List (Fin k)) (d : ℕ) =>
      ∃ t : Fin k → List Bool → List Bool,
        (∀ i (x : List Bool), x.length = d → (t i x).length ≤ 2 * d) ∧
        (∀ v : List (Fin k), v.length ≤ r → (v.map s).prod = 1 →
          ∀ x : List Bool, x.length = d * v.length →
            v.foldr (fun i z => t i (z.take d) ++ z.drop d) x = x) ∧
        ∃ x : List Bool, x.length = d * w.length ∧
          w.foldr (fun i z => t i (z.take d) ++ z.drop d) x ≠ x
    ∃ D, ∀ r (w : List (Fin k)), w.length ≤ r → ∀ d ≥ D, fits r w (d + 1) → fits r w d

/-- Recover the input block and the unused stream, without choosing a
particular infinite extension of the block. -/
lemma split_stream (n : ℕ) (ξ : ℕ → Bool) :
    ∃ x : List Bool, x.length = n ∧ ∃ η, prepend x η = ξ := by
  refine ⟨List.ofFn fun i : Fin n => ξ i, List.length_ofFn, fun j => ξ (j + n), ?_⟩
  funext i
  by_cases h : i < n
  · simp [prepend, h]
  · simp [prepend, h, Nat.sub_add_cancel (le_of_not_gt h)]

lemma tail_unique (x : List Bool) {ξ η} (h : prepend x ξ = prepend x η) : ξ = η := by
  funext i
  have hi : ¬ i + x.length < x.length := by omega
  simpa [prepend, hi] using congrFun h (i + x.length)

lemma block_unique {x y : List Bool} {ξ η} (len : x.length = y.length)
    (h : prepend x ξ = prepend y η) : x = y := by
  apply List.ext_getElem len
  intro i hi hj
  simpa [prepend, hi, hj] using congrFun h i

lemma append_block (x y : List Bool) (ξ) :
    prepend (x ++ y) ξ = prepend x (prepend y ξ) := by
  funext i
  by_cases hx : i < x.length
  · have h : i < (x ++ y).length := by simp; omega
    simp only [prepend, dif_pos h, dif_pos hx, List.getElem_append_left hx]
  · by_cases hy : i - x.length < y.length
    · have h : i < (x ++ y).length := by simp; omega
      simp only [prepend, dif_pos h, dif_neg hx, dif_pos hy,
        List.getElem_append_right (le_of_not_gt hx)]
    · have h : ¬ i < x.length + y.length := by omega
      simp only [prepend, dif_neg h, dif_neg hx, dif_neg hy, List.length_append, Nat.sub_sub]

/-- If all extensions agree, even the lengths must agree. Using just
one fixed tail here would lose changes of length. -/
lemma all_tails {x y : List Bool} (h : ∀ ξ, prepend x ξ = prepend y ξ) : x = y := by
  have le {u v : List Bool} (eq : ∀ ξ, prepend u ξ = prepend v ξ) :
      v.length ≤ u.length := by
    by_contra lt
    have hv : u.length < v.length := by omega
    have a := congrFun (eq (fun _ => false)) u.length
    have b := congrFun (eq (fun _ => true)) u.length
    have s : false = v[u.length] := by
      simpa only [prepend, dif_neg (Nat.lt_irrefl _), dif_pos hv] using a
    have t : true = v[u.length] := by
      simpa only [prepend, dif_neg (Nat.lt_irrefl _), dif_pos hv] using b
    exact Bool.false_ne_true (s.trans t.symm)
  exact block_unique (le_antisymm (le (fun ξ => (h ξ).symm)) (le h)) (h (fun _ => false))

/-- A word of length n needs only dn input bits. After the inner
letters have acted, at least d bits remain for the outer letter. -/
lemma run_table (d : ℕ) (t : Fin k → List Bool → List Bool)
    (A : Fin k → Function.End (ℕ → Bool))
    (table : ∀ i (x : List Bool), x.length = d → ∀ ξ,
      A i (prepend x ξ) = prepend (t i x) ξ)
    (w : List (Fin k)) (x : List Bool) (len : d * w.length ≤ x.length) :
    let y := w.foldr (fun i z => t i (z.take d) ++ z.drop d) x
    x.length ≤ y.length + d * w.length ∧
      ∀ ξ, (w.map A).prod (prepend x ξ) = prepend y ξ := by
  induction w with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons i w ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at len ⊢
    obtain ⟨bound, act⟩ := ih (by omega)
    let y := w.foldr (fun j z => t j (z.take d) ++ z.drop d) x
    change x.length ≤ y.length + d * w.length at bound
    have enough : d ≤ y.length := by omega
    have eq (ξ) : prepend y ξ = prepend (y.take d) (prepend (y.drop d) ξ) := by
      rw [← append_block, List.take_append_drop]
    constructor
    · change x.length ≤ (t i (y.take d) ++ y.drop d).length + (d * w.length + d)
      rw [List.length_append, List.length_drop]
      omega
    · intro ξ
      change A i ((w.map A).prod (prepend x ξ)) = prepend (t i (y.take d) ++ y.drop d) ξ
      rw [act]
      change A i (prepend y ξ) = _
      rw [eq, table i _ (by simp [enough]), append_block]

lemma test_iff (d : ℕ) (t : Fin k → List Bool → List Bool)
    (A : Fin k → Function.End (ℕ → Bool))
    (table : ∀ i (x : List Bool), x.length = d → ∀ ξ,
      A i (prepend x ξ) = prepend (t i x) ξ)
    (w : List (Fin k)) :
    (w.map A).prod = 1 ↔
      ∀ x : List Bool, x.length = d * w.length →
        w.foldr (fun i z => t i (z.take d) ++ z.drop d) x = x := by
  constructor
  · intro unit x hx
    apply all_tails
    intro ξ
    have h := (run_table d t A table w x hx.ge).2 ξ
    rw [unit] at h
    exact h.symm
  · intro tests
    funext ξ
    obtain ⟨x, hx, η, rfl⟩ := split_stream (d * w.length) ξ
    have h := (run_table d t A table w x hx.ge).2 η
    rw [tests x hx] at h
    exact h

/-- The space of generator tables at fixed depth is finite, even
though the resulting endomorphisms act on infinite streams. -/
lemma finite_tables (k d : ℕ) :
    ∃ M : Set (Fin k → Function.End (ℕ → Bool)), M.Finite ∧
      (∀ t : Fin k → List Bool → List Bool,
        (∀ i (x : List Bool), x.length = d → (t i x).length ≤ 2 * d) →
        ∃ A ∈ M, ∀ i (x : List Bool), x.length = d → ∀ ξ,
          A i (prepend x ξ) = prepend (t i x) ξ) ∧
      (∀ A ∈ M, ∃ t : Fin k → List Bool → List Bool,
        ∀ i (x : List Bool), x.length = d → ∀ ξ, A i (prepend x ξ) = prepend (t i x) ξ) := by
  classical
  let X := {x : List Bool // x.length = d}
  let Y := {y : List Bool // y.length ≤ 2 * d}
  let _ : Fintype X := (List.finite_length_eq Bool d).fintype
  let _ : Fintype Y := (List.finite_length_le Bool (2 * d)).fintype
  choose front len rest split using split_stream d
  let make (b : Fin k → X → Y) (i : Fin k) : Function.End (ℕ → Bool) :=
    fun ξ => prepend (b i ⟨front ξ, len ξ⟩).val (rest ξ)
  have act (b : Fin k → X → Y) (i) (x : X) (ξ) :
      make b i (prepend x.val ξ) = prepend (b i x).val ξ := by
    let η := prepend x.val ξ
    have eq : (⟨front η, len η⟩ : X) = x :=
      Subtype.ext (block_unique ((len η).trans x.property.symm) (split η))
    have tails : rest η = ξ := by
      apply tail_unique x.val
      have hf : front η = x.val := congrArg Subtype.val eq
      exact (congrArg (fun p => prepend p (rest η)) hf.symm).trans (split η)
    exact congrArg₂ prepend (congrArg (fun u => (b i u).val) eq) tails
  refine ⟨Set.range make, Set.finite_range _, ?_, ?_⟩
  · intro t bound
    let b (i) (x : X) : Y := ⟨t i x.val, bound i _ x.property⟩
    exact ⟨make b, ⟨b, rfl⟩, fun i x h ξ => act b i ⟨x, h⟩ ξ⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨fun i x => if h : x.length = d then (b i ⟨x, h⟩).val else [], ?_⟩
    intro i x h ξ
    simp only [dif_pos h]
    exact act b i ⟨x, h⟩ ξ

/-- A bijective stream transformation given by one row for every
input block of size d automatically has a complete output code. -/
lemma uniform_code (p : Equiv.Perm (ℕ → Bool)) (d : ℕ)
    (rule : ∀ x : List Bool, x.length = d → ∃ y, ∀ ξ, p (prepend x ξ) = prepend y ξ) :
    IsThompsonV p := by
  classical
  let X := {x : List Bool // x.length = d}
  let _ : Fintype X := (List.finite_length_eq Bool d).fintype
  let e := (Fintype.equivFin X).symm
  let u (i) := (e i).val
  choose v act using fun i => rule (u i) (e i).property
  have full : IsCompleteCode u := by
    intro ξ
    obtain ⟨x, hx, η, rfl⟩ := split_stream d ξ
    obtain ⟨i, hi⟩ := e.surjective (⟨x, hx⟩ : X)
    have eqx : u i = x := congrArg Subtype.val hi
    refine ⟨i, ⟨η, by rw [eqx]⟩, ?_⟩
    rintro j ⟨ζ, eq⟩
    apply e.injective
    rw [hi]
    exact Subtype.ext (block_unique ((e j).property.trans hx.symm) eq)
  refine ⟨_, u, v, full, ?_, act⟩
  intro ξ
  obtain ⟨η, rfl⟩ := p.surjective ξ
  obtain ⟨i, ⟨ζ, rfl⟩, unique⟩ := full η
  refine ⟨i, ⟨ζ, (act i ζ).symm⟩, ?_⟩
  rintro j ⟨δ, eq⟩
  exact unique j ⟨δ, p.injective ((act j δ).trans eq)⟩

/-- At fixed depth there is a finite test radius beyond which no
candidate can still fail a new identity. This bound is existential. -/
lemma cutoff {I : Type} (M : Set I) (hM : M.Finite)
    (bad : I → ℕ → Prop) :
    ∃ r, ∀ i ∈ M, (∀ n ≤ r, ¬ bad i n) → ∀ n, ¬ bad i n := by
  classical
  let first (i : I) := if h : ∃ n, bad i n then Nat.find h else 0
  obtain ⟨r, hr⟩ := (hM.image first).bddAbove
  refine ⟨r, ?_⟩
  intro i hi passes n hn
  have h : ∃ m, bad i m := ⟨n, hn⟩
  have bound : first i ≤ r := hr ⟨i, hi, rfl⟩
  rw [show first i = Nat.find h by simp [first, h]] at bound
  exact passes _ bound (Nat.find_spec h)

lemma spell (s : Fin k → G) (top : Submonoid.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : List (Fin k), (w.map s).prod = g := by
  have mem : g ∈ Submonoid.closure (Set.range s) := by rw [top]; trivial
  induction mem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp⟩

/-- Killing all identity words suffices. Words spelling inverses
supply the inverse maps, even though the tables were arbitrary. -/
lemma descend (s : Fin k → G) (top : Submonoid.closure (Set.range s) = ⊤)
    (A : Fin k → Function.End (ℕ → Bool))
    (kill : ∀ w : List (Fin k), (w.map s).prod = 1 → (w.map A).prod = 1) :
    ∃ h : G →* Function.End (ℕ → Bool),
      ∀ w : List (Fin k), h (w.map s).prod = (w.map A).prod := by
  choose rep represents using spell s top
  have agree (u v : List (Fin k)) (eq : (u.map s).prod = (v.map s).prod) :
      (u.map A).prod = (v.map A).prod := by
    let z := rep (v.map s).prod⁻¹
    have hz : (z.map s).prod = (v.map s).prod⁻¹ := represents _
    have left : (u.map A).prod * (z.map A).prod = 1 := by
      simpa only [List.map_append, List.prod_append] using
        kill (u ++ z) (by simp [eq, hz])
    have right : (z.map A).prod * (v.map A).prod = 1 := by
      simpa only [List.map_append, List.prod_append] using
        kill (z ++ v) (by simp [hz])
    rw [← one_mul (v.map A).prod, ← left, mul_assoc, right, mul_one]
  let h (g : G) := ((rep g).map A).prod
  have mul (a b : G) : h (a * b) = h a * h b := by
    have eq := agree (rep (a * b)) (rep a ++ rep b) (by simp [represents])
    simpa only [List.map_append, List.prod_append] using eq
  exact ⟨⟨⟨h, kill (rep 1) (represents 1)⟩, mul⟩,
    fun w => agree _ w (represents _)⟩

/-- A transformation defined by arbitrary complete codes can read
a uniform number d of input bits by retaining the unused suffix. -/
lemma refine_rows (p : Equiv.Perm (ℕ → Bool)) (hp : IsThompsonV p) :
    ∃ b : ℕ, ∀ d ≥ b, ∀ x : List Bool, x.length = d →
      ∃ y : List Bool, y.length ≤ 2 * d ∧ ∀ ξ, p (prepend x ξ) = prepend y ξ := by
  obtain ⟨n, u, v, full, _, act⟩ := hp
  obtain ⟨b, bound⟩ := (Set.finite_range fun i => (u i).length + (v i).length).bddAbove
  refine ⟨b, ?_⟩
  intro d hd x len
  obtain ⟨i, ⟨η, eq⟩, _⟩ := full (prepend x (fun _ => false))
  have le : (u i).length + (v i).length ≤ b := bound ⟨i, rfl⟩
  have fit : (u i).length ≤ x.length := by omega
  have head : u i = x.take (u i).length := by
    have cut : prepend x (fun _ => false) =
        prepend (x.take (u i).length) (prepend (x.drop (u i).length) (fun _ => false)) := by
      rw [← append_block, List.take_append_drop]
    exact block_unique (by simp [fit]) (eq.trans cut)
  refine ⟨v i ++ x.drop (u i).length, ?_, ?_⟩
  · rw [List.length_append, List.length_drop]
    omega
  · intro ξ
    have block : prepend x ξ = prepend (u i) (prepend (x.drop (u i).length) ξ) := by
      rw [← append_block, show u i ++ x.drop (u i).length = x by
        exact (congrArg (· ++ x.drop (u i).length) head).trans (List.take_append_drop _ _)]
    rw [block, act, append_block]

/-- Put two actions in disjoint cylinders. Their kernels intersect.
Refine the two input codes to a common depth before adding a tag bit. -/
lemma join_actions (p q : G →* Equiv.Perm (ℕ → Bool))
    (hp : ∀ a, IsThompsonV (p a)) (hq : ∀ a, IsThompsonV (q a)) :
    ∃ h : G →* Equiv.Perm (ℕ → Bool), (∀ a, IsThompsonV (h a)) ∧
      ∀ a, h a = 1 → p a = 1 ∧ q a = 1 := by
  let side (b : Bool) := if b then p else q
  let mix (a : G) : Function.End (ℕ → Bool) := fun ξ =>
    prepend [ξ 0] (side (ξ 0) a (fun i => ξ (i + 1)))
  have row (a : G) (b : Bool) (ξ) :
      mix a (prepend [b] ξ) = prepend [b] (side b a ξ) := by
    have tail : (fun i => prepend [b] ξ (i + 1)) = ξ := by
      funext i
      simp [prepend]
    change prepend [prepend [b] ξ 0] (side (prepend [b] ξ 0) a _) = _
    rw [tail, show prepend [b] ξ 0 = b by simp [prepend]]
  have cases' (ξ : ℕ → Bool) : ∃ b η, prepend [b] η = ξ := by
    obtain ⟨x, hx, η, rfl⟩ := split_stream 1 ξ
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hx
    exact ⟨b, η, rfl⟩
  let h : G →* Function.End (ℕ → Bool) :=
    { toFun := mix
      map_one' := by
        funext ξ
        obtain ⟨b, η, rfl⟩ := cases' ξ
        rw [row, map_one]
        rfl
      map_mul' := by
        intro a c
        funext ξ
        obtain ⟨b, η, rfl⟩ := cases' ξ
        change mix (a * c) _ = mix a (mix c _)
        refine (row (a * c) b η).trans ?_
        rw [map_mul]
        exact ((congrArg (mix a) (row c b η)).trans (row a b _)).symm }
  refine ⟨h.toHomPerm, ?_, ?_⟩
  · intro a
    have rows (b : Bool) : IsThompsonV (side b a) := by
      cases b
      · exact hq a
      · exact hp a
    choose depth rule using fun b => refine_rows _ (rows b)
    let d := max (depth false) (depth true)
    apply uniform_code _ (d + 1)
    rintro (_ | ⟨b, x⟩) len
    · simp at len
    have ok : depth b ≤ d := by cases b <;> simp [d]
    obtain ⟨y, _, act⟩ := rule b d ok x (Nat.succ.inj len)
    refine ⟨b :: y, fun ξ => ?_⟩
    change mix a (prepend ([b] ++ x) ξ) = prepend ([b] ++ y) ξ
    rw [append_block, row, act, append_block]
  · intro a ha
    have trivialSide (b) : side b a = 1 := by
      ext ξ : 1
      apply tail_unique [b]
      change prepend [b] (side b a ξ) = prepend [b] ξ
      rw [← row]
      exact DFunLike.congr_fun ha _
    exact ⟨trivialSide true, trivialSide false⟩

lemma collect (s : Fin k → G) (top : Submonoid.closure (Set.range s) = ⊤)
    (M : Set (Fin k → Function.End (ℕ → Bool))) (fin : M.Finite)
    (kill : ∀ A ∈ M, ∀ v : List (Fin k), (v.map s).prod = 1 → (v.map A).prod = 1)
    (rows : ∀ A ∈ M, ∃ (d : ℕ) (t : Fin k → List Bool → List Bool),
      ∀ i (x : List Bool), x.length = d → ∀ ξ, A i (prepend x ξ) = prepend (t i x) ξ) :
    ∃ h : G →* Equiv.Perm (ℕ → Bool), (∀ a, IsThompsonV (h a)) ∧
      ∀ w : List (Fin k), h (w.map s).prod = 1 → ∀ A ∈ M, (w.map A).prod = 1 := by
  induction M, fin using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, fun a => ?_, fun _ _ _ h => False.elim h⟩
    exact uniform_code _ 0 fun x _ => ⟨x, fun _ => rfl⟩
  | @insert A M _ _ ih =>
    have mem : A ∈ insert A M := Set.mem_insert _ _
    obtain ⟨d, t, table⟩ := rows A mem
    obtain ⟨f, act⟩ := descend s top A (kill A mem)
    have valid (a) : IsThompsonV (f.toHomPerm a) := by
      obtain ⟨w, rfl⟩ := spell s top a
      apply uniform_code _ (d * w.length)
      intro x len
      refine ⟨w.foldr (fun i z => t i (z.take d) ++ z.drop d) x, fun ξ => ?_⟩
      change f (w.map s).prod (prepend x ξ) = _
      rw [act]
      exact (run_table d t A table w x len.ge).2 ξ
    obtain ⟨p, vp, rest⟩ := ih (fun B h => kill B (Set.mem_insert_of_mem _ h))
      (fun B h => rows B (Set.mem_insert_of_mem _ h))
    obtain ⟨q, vq, kernels⟩ := join_actions f.toHomPerm p valid vp
    refine ⟨q, vq, ?_⟩
    intro w hw B hb
    obtain ⟨hf, hp⟩ := kernels _ hw
    rcases hb with rfl | hb
    · rw [← act]
      funext ξ
      exact DFunLike.congr_fun hf ξ
    · exact rest w hp B hb

/-- Necessity. An embedding gives, at every sufficiently large
depth, a table that works at every radius for every nonidentity word.
In particular both of the separate test conditions are necessary. -/
lemma necessary
    (embed : ∀ (G : Type) [Group G], IsCoContextFree G →
      ∃ ψ : G →* Equiv.Perm (ℕ → Bool), Function.Injective ψ ∧ ∀ g : G, IsThompsonV (ψ g)) :
    H1 ∧ H2 := by
  classical
  have both (G : Type) [Group G] (k : ℕ) (s : Fin k → G)
      (top : Submonoid.closure (Set.range s) = ⊤) (cf : (coWordProblem s).IsContextFree) :
      let fits := fun (r : ℕ) (w : List (Fin k)) (d : ℕ) =>
        ∃ t : Fin k → List Bool → List Bool,
          (∀ i (x : List Bool), x.length = d → (t i x).length ≤ 2 * d) ∧
          (∀ v : List (Fin k), v.length ≤ r → (v.map s).prod = 1 →
            ∀ x : List Bool, x.length = d * v.length →
              v.foldr (fun i z => t i (z.take d) ++ z.drop d) x = x) ∧
          ∃ x : List Bool, x.length = d * w.length ∧
            w.foldr (fun i z => t i (z.take d) ++ z.drop d) x ≠ x
      ∃ D, ∀ r (w : List (Fin k)), w.length ≤ r → ∀ d ≥ D,
        fits r w d ↔ (w.map s).prod ≠ 1 := by
    obtain ⟨p, inj, valid⟩ := embed G ⟨k, s, top, cf⟩
    let A (i : Fin k) : Function.End (ℕ → Bool) := fun ξ => p (s i) ξ
    have image (v : List (Fin k)) (ξ) :
        (v.map A).prod ξ = p (v.map s).prod ξ := by
      induction v with
      | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
      | cons i v ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        change p (s i) ((v.map A).prod ξ) = p (s i) (p (v.map s).prod ξ)
        rw [ih]
    have identity (v : List (Fin k)) : (v.map A).prod = 1 ↔ (v.map s).prod = 1 := by
      constructor
      · intro h
        apply inj
        rw [map_one]
        ext ξ : 1
        rw [← image, h]
        rfl
      · intro h
        funext ξ
        rw [image, h, map_one]
        rfl
    choose depth act using fun i => refine_rows _ (valid (s i))
    obtain ⟨D, bound⟩ := (Set.finite_range depth).bddAbove
    refine ⟨D, ?_⟩
    intro r w len d hd
    constructor
    · rintro ⟨_, _, fixed, x, hx, moved⟩ eq
      exact moved (fixed w len eq x hx)
    intro ne
    have rows (i : Fin k) (x : List Bool) :
        ∃ y : List Bool, x.length = d → y.length ≤ 2 * d ∧
          ∀ ξ, A i (prepend x ξ) = prepend y ξ := by
      by_cases hx : x.length = d
      · obtain ⟨y, hy⟩ := act i d ((bound ⟨i, rfl⟩).trans hd) x hx
        exact ⟨y, fun _ => hy⟩
      exact ⟨[], fun h => False.elim (hx h)⟩
    choose t rule using rows
    have table := fun i x h => (rule i x h).2
    refine ⟨t, fun i x h => (rule i x h).1, ?_, ?_⟩
    · intro v _ hv
      exact (test_iff d t A table v).mp ((identity v).mpr hv)
    · apply Classical.byContradiction
      intro no
      push Not at no
      exact ne ((identity w).mp ((test_iff d t A table w).mpr no))
  constructor
  · intro G inst k s top cf fits r w len ne m
    obtain ⟨D, tests⟩ := both G k s top cf
    exact ⟨max D m, le_max_right _ _, (tests r w len _ (le_max_left _ _)).mpr ne⟩
  · intro G inst k s top cf
    obtain ⟨D, tests⟩ := both G k s top cf
    exact ⟨D, fun r w len d hd h =>
      (tests r w len d hd).mpr ((tests r w len (d + 1) (by omega)).mp h)⟩

theorem main : H1 → H2 → type_of% @OMA.S_lehnert_conjecture.main := by
  intro localTest compress G inst co
  obtain ⟨k, s, top, cf⟩ := co
  let fits := fun (r : ℕ) (w : List (Fin k)) (d : ℕ) =>
      ∃ t : Fin k → List Bool → List Bool,
        (∀ i (x : List Bool), x.length = d → (t i x).length ≤ 2 * d) ∧
        (∀ v : List (Fin k), v.length ≤ r → (v.map s).prod = 1 →
          ∀ x : List Bool, x.length = d * v.length →
            v.foldr (fun i z => t i (z.take d) ++ z.drop d) x = x) ∧
        ∃ x : List Bool, x.length = d * w.length ∧
          w.foldr (fun i z => t i (z.take d) ++ z.drop d) x ≠ x
  obtain ⟨d, shrink⟩ := compress G k s top cf
  have common (r : ℕ) (w : List (Fin k)) (len : w.length ≤ r) (ne : (w.map s).prod ≠ 1) :
      fits r w d := by
    obtain ⟨m, hm, test⟩ := localTest G k s top cf r w len ne d
    have down (j : ℕ) : d ≤ j → fits r w j → fits r w d := by
      intro le
      induction le with
      | refl => exact id
      | step le ih => exact fun h => ih (shrink r w len _ le h)
    exact down m hm test
  obtain ⟨M, fin, build, read⟩ := finite_tables k d
  let bad (A : Fin k → Function.End (ℕ → Bool)) (n : ℕ) :=
    ∃ v : List (Fin k), v.length = n ∧ (v.map s).prod = 1 ∧ (v.map A).prod ≠ 1
  obtain ⟨R, bound⟩ := cutoff M fin bad
  let good := {A ∈ M | ∀ v : List (Fin k), (v.map s).prod = 1 → (v.map A).prod = 1}
  have sub : good ⊆ M := fun _ h => h.1
  obtain ⟨h, valid, detects⟩ := collect s top good (fin.subset sub)
    (fun _ ha => ha.2) (fun A ha => ⟨d, read A (sub ha)⟩)
  refine ⟨h, (injective_iff_map_eq_one h).mpr ?_, valid⟩
  intro a ha
  obtain ⟨w, rfl⟩ := spell s top a
  by_contra ne
  obtain ⟨t, size, rel, x, len, moved⟩ := common (max R w.length) w (le_max_right _ _) ne
  obtain ⟨A, mem, table⟩ := build t size
  have short : ∀ n ≤ R, ¬ bad A n := by
    rintro n hn ⟨v, hv, eq, fail⟩
    exact fail ((test_iff d t A table v).mpr (rel v (by omega) eq))
  have ok : A ∈ good := by
    refine ⟨mem, ?_⟩
    intro v hv
    by_contra fail
    exact bound A mem short v.length ⟨v, rfl, hv, fail⟩
  exact moved ((test_iff d t A table w).mp (detects w ha A ok) x len)

end OMA.R_lehnert_conjecture_R1
