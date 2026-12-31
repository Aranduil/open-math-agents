import OMAStatements.S_formulas_vs_linear_circuits

-- Reduction formulas-vs-linear-circuits.R1 of Linear-size circuits but superpolynomial formulas?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_formulas_vs_linear_circuits_R1

open OMA.S_formulas_vs_linear_circuits

/-
We use the strong composition game of Karchmer-Wigderson relations, as in
O. Meir, arXiv:2306.00615, Definition 1.5, and N. Chukhin, A. Kulikov and
I. Mihajlin, STACS 2025, article 26. The estimates below are conjectural.

At a fixed level d, b = 2^r and m = 16r. An outer truth table on m bits
receives m answers from disjoint copies of an inner function on m^d bits.
A restriction is a vector of optional constants. Call a function critical
at a leaf threshold if it reaches the threshold and every restriction
still reaching it leaves the function unchanged.

The first estimate asks for a measure subadditive under either rectangle
split. A terminal rectangle must separate both a cell and its row answer.
Only critical pairs are tested. The required mass is a factor b^6 below
the product of the two leaf thresholds.
-/
def H1 : Prop :=
  ∀ d : ℕ, 8 ≤ d → ∃ R : ℕ, ∀ r ≥ R,
    let b := 2 ^ r
    let m := 16 * r
    let n := m ^ d
    let X := Fin m × Fin n → Bool
    ∀ g : (Fin n → Bool) → Bool,
    (∀ G : Formula (Fin n), (∀ x, G.eval x = g x) → b ^ d ≤ G.leaves) →
    (∀ z : Fin n → Option Bool,
      (∀ G : Formula (Fin n), (∀ x, G.eval x = g (fun i => (z i).getD (x i))) → b ^ d ≤ G.leaves) →
      ∀ x, g (fun i => (z i).getD (x i)) = g x) →
    ∀ f : (Fin m → Bool) → Bool,
    (∀ G : Formula (Fin m), (∀ x, G.eval x = f x) → b ^ 8 ≤ G.leaves) →
    (∀ z : Fin m → Option Bool,
      (∀ G : Formula (Fin m), (∀ x, G.eval x = f (fun i => (z i).getD (x i))) → b ^ 8 ≤ G.leaves) →
      ∀ x, f (fun i => (z i).getD (x i)) = f x) →
    let row := fun (x : X) (i : Fin m) => g (fun j => x (i, j))
    ∃ μ : Set X → Set X → ℕ,
      (∀ A B C, μ (A ∪ B) C ≤ μ A C + μ B C) ∧
      (∀ A B C, μ A (B ∪ C) ≤ μ A B + μ A C) ∧
      (∀ A B, (∃ i j, ∀ x ∈ A, ∀ y ∈ B,
        row x i ≠ row y i ∧ x (i, j) ≠ y (i, j)) → μ A B ≤ 1) ∧
      b ^ (d + 2) ≤ μ {x | f (row x) = true} {x | f (row x) = false}

/--
The second estimate concerns conversion on a large set of outer tables,
which can depend on the inner function. A leaf in the new tree has a cell
and a tag. On a positive instance, a tag mismatch forces the literal false.
On a negative instance, a tag match forces it true. A leaf separating such
instances must therefore witness a row disagreement as well as a bit
disagreement. The tree can be rebuilt and a factor b in size is allowed.
-/
def H2 : Prop :=
  ∀ d : ℕ, 8 ≤ d → ∃ R : ℕ, ∀ r ≥ R,
    let b := 2 ^ r
    let m := 16 * r
    let n := m ^ d
    let X := Fin m × Fin n → Bool
    ∀ g : (Fin n → Bool) → Bool,
    (∀ G : Formula (Fin n), (∀ x, G.eval x = g x) → b ^ d ≤ G.leaves) →
    (∀ z : Fin n → Option Bool,
      (∀ G : Formula (Fin n), (∀ x, G.eval x = g (fun i => (z i).getD (x i))) → b ^ d ≤ G.leaves) →
      ∀ x, g (fun i => (z i).getD (x i)) = g x) →
    let row := fun (x : X) (i : Fin m) => g (fun j => x (i, j))
    ∃ S : Finset ((Fin m → Bool) → Bool), 2 ^ (b ^ 12) ≤ S.card ∧
      ∀ f ∈ S, ∀ F : Formula (Fin m × Fin n), (∀ x, F.eval x = f (row x)) →
      ∃ T : Formula ((Fin m × Fin n) × Bool), T.leaves ≤ b * F.leaves ∧
        ∀ x : X, let a := f (row x)
        Formula.rec (motive := fun _ => Bool) id
          (fun v pos => if (row x v.1.1 == v.2) = a then
            (if pos then x v.1 else !(x v.1)) else !a)
          (fun _ _ u v => u && v) (fun _ _ u v => u || v) T = a

-- The preorder code has one token per node and is padded to a common length.
lemma hard_in_set (m s : ℕ) (S : Finset ((Fin m → Bool) → Bool))
    (bound : (2 + (2 + m * 2)) ^ (2*s) < S.card) :
    ∃ f ∈ S, ∀ F : Formula (Fin m), (∀ x, F.eval x = f x) → s ≤ F.leaves := by
  classical
  let code : Formula (Fin m) → List (Bool ⊕ Bool ⊕ (Fin m × Bool)) :=
    Formula.rec (motive := fun _ => List (Bool ⊕ Bool ⊕ (Fin m × Bool)))
      (fun b => [.inr (.inl b)]) (fun v s => [.inr (.inr (v,s))])
      (fun _ _ u v => .inl true :: (u ++ v)) (fun _ _ u v => .inl false :: (u ++ v))
  have code_len (f : Formula (Fin m)) : (code f).length + 1 = 2 * f.leaves := by
    induction f <;> simp [code, Formula.leaves] at * <;> omega

  have code_unique (f t : Formula (Fin m)) (a b : List (Bool ⊕ Bool ⊕ (Fin m × Bool)))
      (h : code f ++ a = code t ++ b) : f = t ∧ a = b := by
    induction f generalizing t a b with
    | const c =>
      cases t <;> simp [code] at h ⊢
      exact h
    | lit v s =>
      cases t <;> simp [code] at h ⊢
      tauto
    | and f g ih jh =>
      cases t with
      | and u v =>
        simp [code] at h
        obtain ⟨rfl, h'⟩ := ih u _ _ h
        obtain ⟨rfl, rfl⟩ := jh v _ _ h'
        exact ⟨rfl, rfl⟩
      | _ => simp [code] at h
    | or f g ih jh =>
      cases t with
      | or u v =>
        simp [code] at h
        obtain ⟨rfl, h'⟩ := ih u _ _ h
        obtain ⟨rfl, rfl⟩ := jh v _ _ h'
        exact ⟨rfl, rfl⟩
      | _ => simp [code] at h

  by_contra! h
  have tiny (f : ↥S) : ∃ G : Formula (Fin m), (∀ x, G.eval x = f.val x) ∧ G.leaves < s :=
    h f.val f.property
  choose F hF hs using tiny
  let pad (f : ↥S) := List.replicate (2*s - (code (F f)).length) (Sum.inl false : (Bool ⊕ Bool ⊕ (Fin m × Bool)))
  have len (f) : (code (F f) ++ pad f).length = 2*s := by
    have := code_len (F f)
    have := hs f
    simp only [List.length_append, pad, List.length_replicate]
    omega
  let E (f : ↥S) (i : Fin (2*s)) := (code (F f) ++ pad f).get (i.cast (len f).symm)
  have recov (f) : List.ofFn (E f) = code (F f) ++ pad f :=
    (List.ofFn_congr (len f) (code (F f) ++ pad f).get).symm.trans (List.ofFn_get _)
  have inj : Function.Injective E := by
    intro f g he
    have eq := congrArg List.ofFn he
    rw [recov, recov] at eq
    have hh := (code_unique _ _ _ _ eq).1
    apply Subtype.ext
    funext x
    rw [← hF f, ← hF g, hh]
  have hc := Fintype.card_le_of_injective _ inj
  simp at hc
  exact (Nat.not_le.mpr bound) hc
-- Each AND splits the negative inputs and each OR splits the positive ones.
lemma charge {I J : Type} [Nonempty I] [Nonempty J]
    (row : (I × J → Bool) → I → Bool) (μ : Set ((I × J → Bool)) → Set ((I × J → Bool)) → ℕ)
    (h₁ : ∀ A B C, μ (A ∪ B) C ≤ μ A C + μ B C)
    (h₂ : ∀ A B C, μ A (B ∪ C) ≤ μ A B + μ A C)
    (h₃ : ∀ A B, (∃ i j, ∀ x ∈ A, ∀ y ∈ B,
      row x i ≠ row y i ∧ x (i,j) ≠ y (i,j)) → μ A B ≤ 1)
    (T : Formula ((I × J) × Bool)) (A B : Set (I × J → Bool)) :
    let guarded := fun (a : Bool) (x : I × J → Bool) (G : Formula ((I × J) × Bool)) =>
      Formula.rec (motive := fun _ => Bool) id
        (fun v pos => if (row x v.1.1 == v.2) = a then
          (if pos then x v.1 else !(x v.1)) else !a)
        (fun _ _ u v => u && v) (fun _ _ u v => u || v) G
    (∀ x ∈ A, guarded true x T = true) →
    (∀ y ∈ B, guarded false y T = false) → μ A B ≤ T.leaves := by
  intro guarded ha hb
  induction T generalizing A B with
  | const b =>
    apply h₃
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j⟩ := ‹Nonempty J›
    refine ⟨i, j, fun x hx y hy => ?_⟩
    exact absurd ((ha x hx).symm.trans (hb y hy)) (by decide : true ≠ false)
  | lit v pos =>
    obtain ⟨⟨i,j⟩,c⟩ := v
    apply h₃
    refine ⟨i,j,fun x hx y hy => ?_⟩
    have e := ha x hx
    have e' := hb y hy
    change (if (row x i == c) = true then (if pos then x (i,j) else !(x (i,j))) else false) = true at e
    change (if (row y i == c) = false then (if pos then y (i,j) else !(y (i,j))) else true) = false at e'
    have check : ∀ r t u v c p : Bool,
        (if (r == c) = true then (if p then u else !u) else false) = true →
        (if (t == c) = false then (if p then v else !v) else true) = false →
        r ≠ t ∧ u ≠ v := by decide
    exact check _ _ _ _ c pos e e'
  | and F G ih jh =>
    have ht (x) (hx : x ∈ A) : guarded true x F = true ∧ guarded true x G = true :=
      Bool.and_eq_true _ _ |>.mp (ha x hx)
    let U := {y ∈ B | guarded false y F = false}
    let V := {y ∈ B | guarded false y G = false}
    have h : B = U ∪ V := by
      ext y
      constructor
      · intro hy
        have e : (guarded false y F && guarded false y G) = false := hb y hy
        simp [U,V,hy]
        cases hF : guarded false y F
        · exact Or.inl rfl
        · exact Or.inr (by simpa [hF] using e)
      · rintro (⟨hy,_⟩ | ⟨hy,_⟩) <;> exact hy
    calc
      μ A B = μ A (U ∪ V) := by rw [h]
      _ ≤ μ A U + μ A V := h₂ _ _ _
      _ ≤ _ := Nat.add_le_add (ih A U (fun x hx => (ht x hx).1) (fun _ hy => hy.2))
        (jh A V (fun x hx => (ht x hx).2) (fun _ hy => hy.2))
  | or F G ih jh =>
    have ht (y) (hy : y ∈ B) : guarded false y F = false ∧ guarded false y G = false := by
      have e : (guarded false y F || guarded false y G) = false := hb y hy
      simpa using e
    let U := {x ∈ A | guarded true x F = true}
    let V := {x ∈ A | guarded true x G = true}
    have h : A = U ∪ V := by
      ext x
      constructor
      · intro hx
        have e : (guarded true x F || guarded true x G) = true := ha x hx
        simp [U,V,hx]
        simpa using e
      · rintro (⟨hx,_⟩ | ⟨hx,_⟩) <;> exact hx
    calc
      μ A B = μ (U ∪ V) B := by rw [h]
      _ ≤ μ U B + μ V B := h₁ _ _ _
      _ ≤ _ := Nat.add_le_add (ih U B (fun _ hx => hx.2) (fun y hy => (ht y hy).1))
        (jh V B (fun _ hx => hx.2) (fun y hy => (ht y hy).2))

-- Even the smaller set in the conversion estimate contains a hard table.
lemma code_budget (r : ℕ) (hr : 1 ≤ r) :
    let b := 2 ^ r
    let m := 16 * r
    (2 + (2 + m * 2)) ^ (2 * b^8) < 2 ^ (b^12) := by
  intro b m
  have h : r < b := Nat.lt_two_pow_self
  have he : 2 + (2 + m * 2) ≤ 2^(r+6) := by
    rw [pow_add]
    change 2 + (2 + 16 * r * 2) ≤ b * 64
    omega
  have hb : 2 ≤ b := by omega
  have h8 : 8 ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
  have hd : 2 * (r+6) < b^4 := by
    have := Nat.mul_le_mul_left b h8
    rw [show 4 = 3+1 by decide, pow_succ' b 3]
    omega
  refine lt_of_le_of_lt (Nat.pow_le_pow_left he _) ?_
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    _ = 2 * (r+6) * b^8 := by ring
    _ < b^4 * b^8 := Nat.mul_lt_mul_of_pos_right hd (by positivity)
    _ = b^12 := (pow_add b 4 8).symm

-- Keep the fewest free coordinates consistent with the lower bound.
lemma critical {V : Type} [Fintype V] (f : (V → Bool) → Bool) {s : ℕ}
    (hf : ∀ F : Formula V, (∀ x, F.eval x = f x) → s ≤ F.leaves) :
    ∃ z : V → Option Bool,
      let g := fun x : V → Bool => f (fun i => (z i).getD (x i))
      (∀ G : Formula V, (∀ x, G.eval x = g x) → s ≤ G.leaves) ∧
      ∀ w : V → Option Bool,
        (∀ G : Formula V, (∀ x, G.eval x = g (fun i => (w i).getD (x i))) → s ≤ G.leaves) →
        ∀ x, g (fun i => (w i).getD (x i)) = g x := by
  classical
  let free (z : V → Option Bool) := Finset.univ.filter fun i => z i = none
  let good (z : V → Option Bool) :=
    ∀ F : Formula V, (∀ x, F.eval x = f (fun i => (z i).getD (x i))) → s ≤ F.leaves
  let S := Finset.univ.filter good
  have he : S.Nonempty :=
    ⟨fun _ => none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
  obtain ⟨z,hz,hmin⟩ := S.exists_min_image (fun z => (free z).card) he
  refine ⟨z, (Finset.mem_filter.mp hz).2, ?_⟩
  intro w hw x
  let u := fun i => (z i).or (w i)
  have hu (y : V → Bool) :
      (fun i => (u i).getD (y i)) = fun i => (z i).getD ((w i).getD (y i)) := by
    funext i
    unfold u
    cases z i <;> rfl
  have hm : u ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun F hF => hw F (fun y => ?_)⟩
    exact (hF y).trans (congrArg f (hu y))
  have hs : free u ⊆ free z := by
    intro i hi
    simp [free,u] at hi ⊢
    exact hi.1
  have eq := Finset.eq_of_subset_of_card_le hs (hmin u hm)
  change f (fun i => (z i).getD ((w i).getD (x i))) = f (fun i => (z i).getD (x i))
  rw [← hu]
  apply congrArg f
  funext i
  cases hi : z i with
  | none =>
    have e : i ∈ free u := eq ▸ (show i ∈ free z by simp [free,hi])
    rw [(Finset.mem_filter.mp e).2]
  | some b => simp [u,hi]

-- Keep constants as leaves so restriction preserves the exact count.
lemma restrict_formula {V : Type} (z : V → Option Bool) (F : Formula V) :
    ∃ G : Formula V, G.leaves = F.leaves ∧
      ∀ x, G.eval x = F.eval (fun i => (z i).getD (x i)) := by
  induction F with
  | const b => exact ⟨.const b, rfl, fun _ => rfl⟩
  | lit i b =>
    cases h : z i with
    | none => exact ⟨.lit i b, rfl, fun x => by simp [Formula.eval,h]⟩
    | some c => exact ⟨.const (if b then c else !c), rfl, fun x => by simp [Formula.eval,h]⟩
  | and F G hf hg =>
    obtain ⟨F',ef,hf'⟩ := hf
    obtain ⟨G',eg,hg'⟩ := hg
    exact ⟨.and F' G', congrArg₂ Nat.add ef eg,
      fun x => congrArg₂ Bool.and (hf' x) (hg' x)⟩
  | or F G hf hg =>
    obtain ⟨F',ef,hf'⟩ := hf
    obtain ⟨G',eg,hg'⟩ := hg
    exact ⟨.or F' G', congrArg₂ Nat.add ef eg,
      fun x => congrArg₂ Bool.or (hf' x) (hg' x)⟩

-- First restrict the inner function, then choose and restrict the outer one.
-- Pull the measure back along the map that fills fixed rows with witnesses.
set_option maxHeartbeats 600000 in
lemma gain (h₁ : H1) (h₂ : H2) (d : ℕ) (hd : 8 ≤ d) :
    ∃ R : ℕ, ∀ r ≥ R,
      let b := 2^r
      let m := 16*r
      let n := m^d
      ∀ g : (Fin n → Bool) → Bool,
      (∀ G : Formula (Fin n), (∀ x, G.eval x = g x) → b^d ≤ G.leaves) →
      ∃ f : (Fin m → Bool) → Bool, ∀ F : Formula (Fin m × Fin n),
        (∀ x, F.eval x = f (fun i => g (fun j => x (i,j)))) → b^(d+1) ≤ F.leaves := by
  obtain ⟨R₁,hR₁⟩ := h₁ d hd
  obtain ⟨R₂,hR₂⟩ := h₂ d hd
  refine ⟨R₁ + R₂ + 1, ?_⟩
  intro r hr b m n g₀ hg₀
  have hr' : 1 ≤ r := by omega
  have hm : 0 < m := by unfold m; omega
  have hn : 0 < n := pow_pos hm _
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨w,hg,hgc⟩ := critical g₀ hg₀
  let g (x : Fin n → Bool) := g₀ (fun j => (w j).getD (x j))
  obtain ⟨S,hS,hguard⟩ := hR₂ r (by omega) g hg hgc
  obtain ⟨f,hf,hard⟩ := hard_in_set m (b^8) S (lt_of_lt_of_le (code_budget r hr') hS)
  obtain ⟨z,hf',hfc⟩ := critical f hard
  let f' (x : Fin m → Bool) := f (fun i => (z i).getD (x i))
  obtain ⟨μ,hu,hv,hw,hμ⟩ := hR₁ r (by omega) g hg hgc f' hf' hfc
  have onto (a : Bool) : ∃ x, g x = a := by
    by_contra! con
    have hconst (x) : (Formula.const (!a) : Formula (Fin n)).eval x = g x := by
      have neq := con x
      revert neq
      change g x ≠ a → (!a) = g x
      cases a <;> cases g x <;> decide
    have hle : b^d ≤ 1 := hg _ hconst
    have hlt : r < b := Nat.lt_two_pow_self
    have := Nat.le_self_pow (show d ≠ 0 by omega) b
    omega
  choose pick epick using onto
  let X := Fin m × Fin n → Bool
  let row (x : X) (i : Fin m) := g (fun j => x (i,j))
  let liftX (x : X) (p : Fin m × Fin n) := ((z p.1).map pick).getD (fun j => x (p.1,j)) p.2
  have row_lift (x : X) : row (liftX x) = fun i => (z i).getD (row x i) := by
    funext i
    cases h : z i <;> simp [row,liftX,h,epick]
  let ν (A B : Set X) := μ (liftX ⁻¹' A) (liftX ⁻¹' B)
  have hlit (A B : Set X) (hab : ∃ i j, ∀ x ∈ A, ∀ y ∈ B,
      row x i ≠ row y i ∧ x (i,j) ≠ y (i,j)) : ν A B ≤ 1 := by
    obtain ⟨i,j,hij⟩ := hab
    apply hw
    refine ⟨i,j,fun x hx y hy => ?_⟩
    have e := hij (liftX x) hx (liftX y) hy
    rw [row_lift,row_lift] at e
    cases hi : z i with
    | none => simpa [hi,liftX] using e
    | some a => simp [hi] at e
  have hν : b^(d+2) ≤ ν {x | f (row x) = true} {x | f (row x) = false} := by
    have pre (a : Bool) : liftX ⁻¹' {x | f (row x) = a} = {x | f' (row x) = a} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, row_lift, f']
    unfold ν
    rw [pre,pre]
    exact hμ
  refine ⟨f, fun F hF => ?_⟩
  obtain ⟨G,hG,evG⟩ := restrict_formula (fun p : Fin m × Fin n => w p.2) F
  have ec (x : X) : G.eval x = f (row x) := (evG x).trans (hF _)
  obtain ⟨T,hT,ht⟩ := hguard f hf G ec
  rw [hG] at hT
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b by unfold b; positivity)
  rw [← pow_succ']
  apply hν.trans
  apply le_trans _ hT
  apply charge row ν (fun _ _ _ => hu _ _ _) (fun _ _ _ => hv _ _ _) hlit T
  · intro x hx
    change f (row x) = true at hx
    have h := ht x
    change (let a := f (row x); _) at h
    rw [hx] at h
    exact h
  · intro y hy
    change f (row y) = false at hy
    have h := ht y
    change (let a := f (row y); _) at h
    rw [hy] at h
    exact h

-- Construct a cost predicate for programs extending arbitrary wire lists.
-- Sharing is accounted for by keeping every old wire when a block is added.
set_option maxHeartbeats 800000 in
lemma circuit_calculus :
    ∃ B : {V : Type} → ((V → Bool) → Bool) → ℕ → Prop,
    (∀ {V : Type} {f : (V → Bool) → Bool} {s t : ℕ}, B f s → s ≤ t → B f t) ∧
    (∀ {V W : Type} {f : (V → Bool) → Bool} {s : ℕ} (e : V → W),
      B f s → B (fun x => f (x ∘ e)) s) ∧
    (∀ {n s : ℕ} {f : (Fin n → Bool) → Bool}, B f s →
      ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ s ∧
        ∀ x : Fin n → Bool, K.eval (List.ofFn x) = f x) ∧
    (∀ {m : ℕ} (f : (Fin m → Bool) → Bool), B f (4^(m+1))) ∧
    (∀ {m n s : ℕ} (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool),
      B g s → B (fun x : Fin m × Fin n → Bool => f (fun i => g (fun j => x (i,j))))
        (m*s+4^(m+1))) := by
  let Fn (V : Type) := (V → Bool) → Bool

  let readWire (v : List Bool) (i : ℕ) : Bool := v.getD i false

  let run (gs : List Gate) (u : List Bool) :=
    gs.foldl (fun v g => v ++ [g.eval v]) u

  let OK (p : ℕ) (gs : List Gate) : Prop :=
    ∀ k : Fin gs.length, ∀ w ∈ gs[k].wires, w < p + k.val

  have ok_append {p : ℕ} {gs hs : List Gate} (g : OK p gs) (h : OK (p+gs.length) hs) :
      OK p (gs ++ hs) := by
    rintro ⟨k, hn⟩ w hw
    change w ∈ (gs ++ hs)[k].wires at hw
    change w < p + k
    by_cases hk : k < gs.length
    · rw [List.getElem_append_left hk] at hw
      exact g ⟨k,hk⟩ w hw
    · have hn' : k < gs.length + hs.length := by simpa using hn
      have he : gs.length ≤ k := by omega
      rw [List.getElem_append_right he] at hw
      have ht := h ⟨k - gs.length, by omega⟩ w hw
      dsimp at ht
      omega

  have read_append {u : List Bool} (v : List Bool) {i : ℕ} (hi : i < u.length) :
      readWire (u ++ v) i = readWire u i := by
    simp [readWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

  have run_len (gs : List Gate) (u : List Bool) : (run gs u).length = u.length + gs.length := by
    induction gs generalizing u with
    | nil => simp [run]
    | cons g gs ih =>
      change (run gs (u ++ [g.eval u])).length = _
      rw [ih]
      simp
      omega

  have run_keeps (gs : List Gate) {u : List Bool} {i : ℕ} (hi : i < u.length) :
      readWire (run gs u) i = readWire u i := by
    induction gs generalizing u with
    | nil => rfl
    | cons g gs ih =>
      change readWire (run gs (u ++ [g.eval u])) i = _
      exact (ih (by simp; omega)).trans (read_append _ hi)

  let afterGates {A : Type} (gs : List Gate) (u : A → List Bool) : A → List Bool := fun a => run gs (u a)
  let Has {A : Type} (u : A → List Bool) (p : ℕ) (y : A → Bool) : Prop :=
    ∃ i < p, ∀ a, readWire (u a) i = y a
  let Ready {A : Type} (u : A → List Bool) (p : ℕ) : Prop :=
    (∀ a, (u a).length = p) ∧ ∀ b : Bool, Has u p (fun _ => b)

  have preserve {A : Type} {u : A → List Bool} {p : ℕ} {y : A → Bool} (hy : Has u p y) (hu : Ready u p) (gs : List Gate) :
      Has (afterGates gs u) (p + gs.length) y := by
    obtain ⟨i, hi, e⟩ := hy
    exact ⟨i, by omega, fun a => (run_keeps gs (show i < (u a).length by rw [hu.1]; exact hi)).trans (e a)⟩

  have extend {A : Type} {u : A → List Bool} {p : ℕ} (hu : Ready u p) (gs : List Gate) :
      Ready (afterGates gs u) (p + gs.length) :=
    ⟨fun a => by simp [afterGates,run_len,hu.1], fun b => preserve (hu.2 b) hu gs⟩

  let Makes {A : Type} (u : A → List Bool) (p s : ℕ) (y : A → Bool) : Prop :=
    ∃ gs, OK p gs ∧ gs.length ≤ s ∧ Has (afterGates gs u) (p+gs.length) y

  let Builds {V : Type} (f : Fn V) (s : ℕ) : Prop :=
    ∀ {A : Type} {u : A → List Bool} {p : ℕ}, Ready u p →
      ∀ x : V → A → Bool, (∀ i, Has u p (x i)) →
        Makes u p s (fun a => f (fun i => x i a))

  have after_append {A : Type} (gs hs : List Gate) (u : A → List Bool) :
      afterGates (gs ++ hs) u = afterGates hs (afterGates gs u) := by
    funext a
    simp [afterGates, run, List.foldl_append]

  have makes_nil {A : Type} {u : A → List Bool} {p : ℕ} {y : A → Bool} (h : Has u p y) (s : ℕ) : Makes u p s y :=
    ⟨[], by simp [OK], by simp, h⟩

  have single {A : Type} {u : A → List Bool} {p : ℕ} (hu : Ready u p) (g : Gate) (hw : ∀ i ∈ g.wires, i < p)
      {y : A → Bool} (hy : ∀ a, g.eval (u a) = y a) : Makes u p 1 y := by
    refine ⟨[g], ?_, le_rfl, p, by simp, fun a => ?_⟩
    · intro k
      have hk : k = ⟨0, by simp⟩ := by
        apply Fin.ext
        have hh : k.val < 1 := k.isLt
        change k.val = 0
        omega
      subst k
      exact hw
    · change readWire (u a ++ [g.eval (u a)]) p = y a
      unfold readWire
      rw [List.getD_eq_getElem?_getD, ← hu.1 a]
      simp [hy]

  have makes_append {A : Type} {u : A → List Bool} {p s t : ℕ} {y : A → Bool} {gs : List Gate}
      (h : OK p gs) (hs : gs.length ≤ s)
      (hy : Makes (afterGates gs u) (p + gs.length) t y) :
      Makes u p (s+t) y := by
    obtain ⟨ls, o, b, r⟩ := hy
    refine ⟨gs ++ ls, ok_append h o, by simpa using Nat.add_le_add hs b, ?_⟩
    rwa [after_append, List.length_append, ← Nat.add_assoc]

  let sub {V : Type} {m : ℕ} (f : Fn (Fin m)) (g : Fin m → Fn V) : Fn V :=
    fun x => f (fun i => g i x)

  have parallel {A V : Type} {u : A → List Bool} {p m s : ℕ} (hu : Ready u p) (x : V → A → Bool)
      (hx : ∀ i, Has u p (x i)) (g : Fin m → Fn V) (hg : ∀ i, Builds (g i) s) :
      ∃ gs, OK p gs ∧ gs.length ≤ m*s ∧
        ∀ i, Has (afterGates gs u) (p+gs.length) (fun a => g i (fun j => x j a)) := by
    induction m with
    | zero => exact ⟨[], by simp [OK], by simp, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨gs, o, b, r⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      obtain ⟨ls, lo, lb, lr⟩ := hg 0 (extend hu gs) x (fun j => preserve (hx j) hu gs)
      refine ⟨gs ++ ls, ok_append o lo, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]
        exact Nat.add_le_add b lb
      · rw [after_append, List.length_append, ← Nat.add_assoc]
        intro i
        cases i using Fin.cases with
        | zero => exact lr
        | succ j => exact preserve (r j) (extend hu gs) ls

  have build_sub {V : Type} {m s t : ℕ} {f : Fn (Fin m)} {g : Fin m → Fn V}
      (hf : Builds f t) (hg : ∀ i, Builds (g i) s) : Builds (sub f g) (m*s+t) := by
    intro A u p hu x hx
    obtain ⟨gs, o, b, r⟩ := parallel hu x hx g hg
    exact makes_append o b (hf (extend hu gs) _ r)

  -- Compile a truth table by splitting on its first bit and using four gates.
  let mux : Fn (Fin 3) := fun x => (x 0 && x 1) || ((!x 0) && x 2)

  have build_mux : Builds mux 4 := by
    intro A u p hu x hx
    obtain ⟨i, hi, ei⟩ := hx 0
    have hn : Makes u p 1 (fun a => !(x 0 a)) :=
      single hu (.not i) (by simp [Gate.wires,hi]) (fun a => congrArg Bool.not (ei a))
    obtain ⟨ns,no,nb,nr⟩ := hn
    apply makes_append (s := 1) (t := 3) no nb
    have h₁ := extend hu ns
    obtain ⟨i',hi',ei'⟩ := preserve (hx 0) hu ns
    obtain ⟨j',hj',ej'⟩ := preserve (hx 1) hu ns
    have hl : Makes (afterGates ns u) (p+ns.length) 1 (fun a => x 0 a && x 1 a) :=
      single h₁ (.and i' j') (by simp [Gate.wires,hi',hj']) (fun a => congrArg₂ Bool.and (ei' a) (ej' a))
    obtain ⟨ls,lo,lb,lr⟩ := hl
    apply makes_append (s := 1) (t := 2) lo lb
    have h₂ := extend h₁ ls
    obtain ⟨a,ha,ea⟩ := preserve nr h₁ ls
    obtain ⟨b,hb,eb⟩ := preserve (preserve (hx 2) hu ns) h₁ ls
    have hr : Makes _ _ 1 (fun t => (!(x 0 t)) && x 2 t) :=
      single h₂ (.and a b) (by simp [Gate.wires,ha,hb]) (fun t => congrArg₂ Bool.and (ea t) (eb t))
    obtain ⟨rs,ro,rb,rr⟩ := hr
    apply makes_append (s := 1) (t := 1) ro rb
    obtain ⟨c,hc,ec⟩ := preserve lr h₂ rs
    obtain ⟨d,hd,ed⟩ := rr
    exact single (extend h₂ rs) (.or c d) (by simp [Gate.wires,hc,hd])
      (fun t => congrArg₂ Bool.or (ec t) (ed t))

  have mono {V : Type} {f : Fn V} {s t : ℕ} (h : Builds f s) (le : s ≤ t) : Builds f t := by
    intro A u p hu x hx
    obtain ⟨gs,ho,hl,hr⟩ := h hu x hx
    exact ⟨gs,ho,hl.trans le,hr⟩

  let cost (m : ℕ) := 4^(m+1)
  have any_build {m : ℕ} (f : Fn (Fin m)) : Builds f (cost m) := by
    induction m with
    | zero =>
      intro A u p hu x hx
      have h : (fun a => f (fun i => x i a)) = (fun _ => f Fin.elim0) := by
        funext a
        exact congrArg f (Subsingleton.elim _ _)
      rw [h]
      exact makes_nil (hu.2 _) _
    | succ m ih =>
      let g : Fin 3 → Fn (Fin (m+1)) :=
        ![fun x => x 0, fun x => f (Fin.cons true (fun i => x i.succ)),
          fun x => f (Fin.cons false (fun i => x i.succ))]
      have hh (b : Bool) : Builds (fun x : Fin (m+1) → Bool =>
          f (Fin.cons b (fun i => x i.succ))) (cost m) := by
        intro A u p hu x hx
        exact ih (fun y => f (Fin.cons b y)) hu (fun i => x i.succ) (fun i => hx i.succ)
      have hg (i) : Builds (g i) (cost m) := by
        fin_cases i
        · intro A u p hu x hx
          exact makes_nil (hx 0) _
        · exact hh true
        · exact hh false
      have he : f = sub mux g := by
        funext x
        have ex : Fin.cons (x 0) (fun i => x i.succ) = x := by
          funext i
          cases i using Fin.cases <;> simp
        change f x = ((x 0 && f (Fin.cons true (fun i => x i.succ))) ||
          ((!x 0) && f (Fin.cons false (fun i => x i.succ))))
        cases e : x 0 <;> rw [e] at ex <;> simp only [ex] <;> cases f x <;> rfl
      rw [he]
      refine @mono _ (sub mux g) (3 * cost m + 4) (cost (m+1)) ?_ ?_
      · intro A u p hu
        exact @build_sub (Fin (m+1)) 3 (cost m) 4 mux g (fun {_ _ _} => build_mux) hg A u p hu
      · have hh : 4 ≤ 4 ^ (m+1) := Nat.le_self_pow (by omega) 4
        unfold cost
        rw [pow_succ 4 (m+1)]
        omega

  have build_rename {V W : Type} {f : Fn V} {s : ℕ} (e : V → W) (h : Builds f s) :
      Builds (fun x : W → Bool => f (x ∘ e)) s := by
    intro A u p hu x hx
    exact h hu (fun i => x (e i)) (fun i => hx (e i))

  let initial {n : ℕ} (x : Fin n → Bool) := List.ofFn x ++ [false,true]

  have initial_ready (n : ℕ) : Ready (@initial n) (n+2) := by
    refine ⟨fun x => by simp [initial], ?_⟩
    intro b
    cases b
    · refine ⟨n, by omega, fun x => ?_⟩
      simp [initial,readWire,List.getD_eq_getElem?_getD]
    · refine ⟨n+1, by omega, fun x => ?_⟩
      simp [initial,readWire,List.getD_eq_getElem?_getD]

  have realize {n s : ℕ} {f : Fn (Fin n)} (h : Builds f s) :
      ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ s ∧
        ∀ x : Fin n → Bool, K.eval (List.ofFn x) = f x := by
    have hi (i : Fin n) : Has (@initial n) (n+2) (fun x => x i) := by
      refine ⟨i, by omega, fun x => ?_⟩
      unfold initial
      rw [read_append _ (by simp)]
      simp [readWire,List.getD_eq_getElem?_getD]
    obtain ⟨gs, ho, hl, i, hi', he⟩ := h (initial_ready n) _ hi
    exact ⟨⟨gs,i⟩,⟨ho,hi'⟩,hl,he⟩

  refine ⟨@Builds, @mono, @build_rename, @realize, @any_build, ?_⟩
  · intro m n s f g hg A u p hu
    have hh (i : Fin m) : Builds (fun x : Fin m × Fin n → Bool => g (fun j => x (i,j))) s := by
      intro A u p hv
      exact build_rename (fun j => (i,j)) hg hv
    exact @build_sub (Fin m × Fin n) m s (cost m) f
      (fun i x => g (fun j => x (i,j))) (fun {_ _ _} => any_build f) hh A u p hu

-- A formula on padded inputs can be pulled back without adding leaves.
lemma rename_lower {V W : Type} [Nonempty V] {s : ℕ}
    {f : (V → Bool) → Bool} {e : V → W}
    (h : ∀ F : Formula V, (∀ x, F.eval x = f x) → s ≤ F.leaves)
    (he : Function.Injective e) :
    ∀ F : Formula W, (∀ x, F.eval x = f (x ∘ e)) → s ≤ F.leaves := by
  let p := Function.invFun e
  have pull (F : Formula W) :
      ∃ G : Formula V, G.leaves = F.leaves ∧ ∀ x, G.eval x = F.eval (x ∘ p) := by
    induction F with
    | const b => exact ⟨.const b, rfl, fun _ => rfl⟩
    | lit i b => exact ⟨.lit (p i) b, rfl, fun _ => rfl⟩
    | and F G hf hg =>
      obtain ⟨F',ef,hf'⟩ := hf
      obtain ⟨G',eg,hg'⟩ := hg
      exact ⟨.and F' G', congrArg₂ Nat.add ef eg,
        fun x => congrArg₂ Bool.and (hf' x) (hg' x)⟩
    | or F G hf hg =>
      obtain ⟨F',ef,hf'⟩ := hf
      obtain ⟨G',eg,hg'⟩ := hg
      exact ⟨.or F' G', congrArg₂ Nat.add ef eg,
        fun x => congrArg₂ Bool.or (hf' x) (hg' x)⟩
  intro F hF
  obtain ⟨G,hG,ev⟩ := pull F
  rw [← hG]
  apply h G
  intro x
  rw [ev, hF]
  exact congrArg f (funext fun i => congrArg x (Function.leftInverse_invFun he i))

-- Select a hardest affordable function at each length. This avoids any
-- need for distinct witness lengths for different polynomial budgets.
lemma family_of_instances
    (h : ∀ c k : ℕ, ∃ n : ℕ, ∃ g : (Fin n → Bool) → Bool,
      (∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ n ∧
        ∀ x : Fin n → Bool, K.eval (List.ofFn x) = g x) ∧
      ∀ G : Formula (Fin n), (∀ x, G.eval x = g x) → c * (n+1)^k < G.leaves) :
    ∃ f : (n : ℕ) → (Fin n → Bool) → Bool,
    (∃ C : ℕ, ∀ n, ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ C * n ∧
      ∀ x : Fin n → Bool, K.eval (List.ofFn x) = f n x) ∧
    ∀ c k : ℕ, ∃ n, ∀ F : Formula (Fin n), (∀ x, F.eval x = f n x) → c * (n + 1) ^ k < F.leaves := by
  classical
  let cheap {n : ℕ} (g : (Fin n → Bool) → Bool) :=
    ∃ K : Circuit, K.Valid n ∧ K.gates.length ≤ n ∧
      ∀ x : Fin n → Bool, K.eval (List.ofFn x) = g x
  let score {n : ℕ} (f : (Fin n → Bool) → Bool) : WithTop ℕ :=
    ⨅ F : Formula (Fin n), ⨅ _ : ∀ x, F.eval x = f x, (F.leaves : WithTop ℕ)
  have champion (n : ℕ) : ∃ f : (Fin n → Bool) → Bool, cheap f ∧
      ∀ g : (Fin n → Bool) → Bool, cheap g → score g ≤ score f := by
    let S := Finset.univ.filter (@cheap n)
    have hS : S.Nonempty := by
      let K : Circuit := ⟨[], 0⟩
      refine ⟨fun x => K.eval (List.ofFn x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨K, by simp [K, Circuit.Valid], Nat.zero_le _, fun _ => rfl⟩
    obtain ⟨f,hf,hmax⟩ := S.exists_max_image score hS
    exact ⟨f, (Finset.mem_filter.mp hf).2, fun g hg =>
      hmax g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)⟩
  choose f hf hmax using champion
  refine ⟨f, ⟨1, fun n => by rw [one_mul]; exact hf n⟩, ?_⟩
  intro c k
  obtain ⟨n,g,hg,hard⟩ := h c k
  have hh : ((c * (n+1)^k + 1 : ℕ) : WithTop ℕ) ≤ score g := by
    simp only [score, le_iInf_iff]
    intro G hG
    exact WithTop.coe_le_coe.mpr (hard G hG)
  have hh' := hh.trans (hmax n g hg)
  refine ⟨n, fun F hF => ?_⟩
  have hle : score (f n) ≤ (F.leaves : WithTop ℕ) :=
    iInf_le_of_le F (iInf_le_of_le hF le_rfl)
  exact WithTop.coe_le_coe.mp (hh'.trans hle)

-- For a fixed number of layers the input growth fits inside one factor b.
lemma scale_exists (d c R : ℕ) (hd : 8 ≤ d) :
    ∃ r ≥ R, 1 ≤ r ∧ c ≤ 2^r ∧ (16*r+1)^d ≤ 2^r := by
  let u := 32*d + c + R + 1
  let r := (u+u)*d
  have hu : 32*d + 1 ≤ u := by unfold u; omega
  have hr : u ≤ r := by unfold r; nlinarith
  have hr' : 1 ≤ r := by omega
  have hrR : R ≤ r := by unfold u at hr; omega
  have hc : c ≤ r := by unfold u at hr; omega
  refine ⟨r, hrR, hr', hc.trans (Nat.le_of_lt Nat.lt_two_pow_self), ?_⟩
  unfold r
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have hu' : u < 2^u := Nat.lt_two_pow_self
  have he := Nat.mul_self_lt_mul_self_iff.mpr hu'
  have h : 16 * ((u+u)*d) ≤ u*u := by nlinarith only [hu]
  exact Nat.lt_of_le_of_lt h he

-- The padded length N is at most b^35. Taking d = 36k + 8 beats the budget.
lemma choose_scale (c k R : ℕ) :
    let d := 36*k+8
    ∃ r ≥ R, 1 ≤ r ∧
      let b := 2^r
      let m := 16*r
      let N := (m+1)^d * 4^(m+1)
      c * (N+1)^k < b^d := by
  intro d
  obtain ⟨r,hrR,hr',hc,hw⟩ := scale_exists d c R (by unfold d; omega)
  refine ⟨r, hrR, hr', ?_⟩
  intro b m N
  have hb : r < b := Nat.lt_two_pow_self
  have hb2 : 2 ≤ b := by omega
  have hcost : 4^(m+1) ≤ b^34 := by
    change (2^2)^(m+1) ≤ (2^r)^34
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  have hN : N ≤ b^35 := by
    rw [pow_succ' b 34]
    exact Nat.mul_le_mul hw hcost
  have hN' : N+1 ≤ b^36 := by
    have hh : b^35 < b^36 := Nat.pow_lt_pow_right hb2 (by decide)
    omega
  calc
    _ ≤ b * (b^36)^k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hN' _)
    _ = b^(36*k+1) := by rw [pow_succ' b (36*k), pow_mul b 36 k]
    _ < b^d := Nat.pow_lt_pow_right hb2 (by unfold d; omega)

-- Start at level eight by counting, then add one block layer at a time.
set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → type_of% @OMA.S_formulas_vs_linear_circuits.main := by
  intro h₁ h₂
  classical
  obtain ⟨B,mono,mapB,finish,table,block⟩ := circuit_calculus
  have levels (d : ℕ) (hd : 8 ≤ d) :
      ∃ R : ℕ, ∀ r ≥ R,
        let b := 2^r
        let m := 16*r
        ∃ g : (Fin (m^d) → Bool) → Bool,
          B g ((m+1)^d * 4^(m+1)) ∧
          ∀ G : Formula (Fin (m^d)), (∀ x, G.eval x = g x) → b^d ≤ G.leaves := by
    induction d, hd using Nat.le_induction with
    | base =>
      refine ⟨1, ?_⟩
      intro r hr b m
      have hm : 0 < m := by unfold m; omega
      have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      have hsize : 2^(b^12) ≤ (Finset.univ : Finset ((Fin m → Bool) → Bool)).card := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        apply Nat.pow_le_pow_right (by decide)
        unfold b
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by unfold m; omega)
      obtain ⟨f,_,hf⟩ := hard_in_set m (b^8) _ (lt_of_lt_of_le (code_budget r hr) hsize)
      have e : m ≤ m^8 := Nat.le_self_pow (by decide) _
      refine ⟨_, mono (mapB (Fin.castLE e) (table f)) ?_, rename_lower hf (Fin.castLE_injective e)⟩
      exact Nat.le_mul_of_pos_left _ (by positivity)
    | succ d hd ih =>
      obtain ⟨R,hR⟩ := ih
      obtain ⟨S,hS⟩ := gain h₁ h₂ d hd
      refine ⟨R+S+1, ?_⟩
      intro r hr b m
      have hm : 0 < m := by unfold m; omega
      have hn : 0 < m^d := pow_pos hm _
      have : Nonempty (Fin m × Fin (m^d)) := ⟨(⟨0,hm⟩, ⟨0,hn⟩)⟩
      obtain ⟨g,hg,hg'⟩ := hR r (by omega)
      obtain ⟨f,hf⟩ := hS r (by omega) g hg'
      rw [pow_succ' m d]
      refine ⟨_, mono (mapB finProdFinEquiv (block f g hg)) ?_,
        rename_lower hf finProdFinEquiv.injective⟩
      change m * ((m+1)^d * 4^(m+1)) + 4^(m+1) ≤ (m+1)^(d+1) * 4^(m+1)
      rw [pow_succ' (m+1) d, Nat.mul_assoc (m+1) ((m+1)^d), Nat.add_mul m 1, one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (show 0 < (m+1)^d by positivity)) _
  apply family_of_instances
  intro c k
  let d := 36*k+8
  obtain ⟨R,hR⟩ := levels d (by unfold d; omega)
  obtain ⟨r,hr,hr',hs⟩ := choose_scale c k R
  let m := 16*r
  let N := (m+1)^d * 4^(m+1)
  have hm : 0 < m := by unfold m; omega
  have : Nonempty (Fin (m^d)) := ⟨⟨0, pow_pos hm _⟩⟩
  have he : m^d ≤ N := le_trans (Nat.pow_le_pow_left (Nat.le_succ m) d)
    (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨g,hg,hard⟩ := hR r hr
  refine ⟨N, _, finish (mapB (Fin.castLE he) hg), fun G hG => ?_⟩
  exact lt_of_lt_of_le hs (rename_lower hard (Fin.castLE_injective he) G hG)

end OMA.R_formulas_vs_linear_circuits_R1
